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

public import Papers.arxiv_2407_12688.CubicClasses

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Separable

/-!
# Even-Characteristic Permutation Polynomials of the Form $f_1(X)$

This module formalizes the even-characteristic auxiliary root-counting lemmas (Lemma 3.1,
Lemma 3.2, and Remark 3.3) and the complete permutation characterization of the first polynomial
family $f_1(X) = (a + a^{2^k}) X^{2^m} + (a^{1 + 2^{2m}} + a^{2^k(1 + 2^{2m})}) X +
\mathrm{Tr}_m^{3m}(X)^s$ over $\mathbb{F}_{2^{3m}}$ (Theorem 3.4) from Sartaj Ul Hasan and
Ramandeep Kaur, *Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`):

1. **Auxiliary even-characteristic polynomials (`evenCharAuxPoly`, `evenCharConjPoly`)**:
   $h(X) = X^{q + 1} + (A + 1) X + A$ and $X^{q + 1} + (A + 1) X^q + A$ ($q = 2^m$) over
   $\mathbb{F}_{2^{3m}}$, together with their evaluation and root-at-$1$ identities.
2. **Root counts on $\mu_{q^2 + q + 1}$ (Lemmas 3.1–3.2 and Remark 3.3)**:
   * `mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne`,
     `natCard_unitCircle_roots_evenCharAuxPoly_of_ne`: when $A \neq 0$ and
     $A^{q + 1} + A + 1 \neq 0$, $1$ is the unique root of $h(X)$ in $\mu_{q^2 + q + 1}$.
   * `eval_evenCharAuxPoly_eq_zero_mem_unitCircle`, `natCard_roots_evenCharAuxPoly_of_eq`: when
     $A \neq 0$ and $A^{q + 1} + A + 1 = 0$, $h(X)$ has $q + 1$ distinct roots in
     $\mathbb{F}_{q^3}$, all lying in $\mu_{q^2 + q + 1}$.
   * `eval_evenCharConjPoly_ne_zero_of_ne`, `eval_evenCharConjPoly_ne_zero_of_odd`: for
     $A \in \mathbb{F}_q^*$ with $A^2 + A + 1 \neq 0$ (in particular, whenever $m$ is odd),
     $1$ is the unique root of $X^{q + 1} + (A + 1) X^q + A$ in $\mu_{q^2 + q + 1}$.
3. **Theorem 3.4 (`isPermutation_permPolyF1_iff_of_mod_three_eq_two`,
   `isPermutation_permPolyF1_iff_of_odd`)**: for $0 < m, k, s$,
   $\nu_3(k) \le \nu_3(m)$, and $a \in \mu_{q^2 + q + 1} \subseteq \mathbb{F}_{2^{3m}}$,
   `permPolyF1 m k s a` permutes $\mathbb{F}_{2^{3m}}$ if and only if $a \neq 1$ and
   $\gcd(s, 2^m - 1) = 1$, both when $2^m \equiv 2 \pmod 3$ and whenever $k$ is odd (covering
   $2^m \equiv 1 \pmod 3$ with $2 \nmid k$).
4. **Non-vacuity witnesses (`exists_isPermutation_permPolyF1_galoisField_two_three`,
   `exists_isPermutation_permPolyF1_galoisField_two_three_k_two`,
   `exists_isPermutation_permPolyF1_galoisField_two_six`)**: concrete witnesses covering
   $m = 1, k = 1$, $m = 1, k = 2$, and $m = 2, k = 1$.

## Main declarations

* `Papers.arxiv_2407_12688.evenCharAuxPoly`, `Papers.arxiv_2407_12688.evenCharConjPoly`.
* `Papers.arxiv_2407_12688.mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne`,
  `Papers.arxiv_2407_12688.natCard_unitCircle_roots_evenCharAuxPoly_of_ne`,
  `Papers.arxiv_2407_12688.eval_evenCharAuxPoly_eq_zero_mem_unitCircle`,
  `Papers.arxiv_2407_12688.natCard_roots_evenCharAuxPoly_of_eq`.
* `Papers.arxiv_2407_12688.eval_evenCharConjPoly_ne_zero_of_ne`,
  `Papers.arxiv_2407_12688.natCard_unitCircle_roots_evenCharConjPoly_of_ne`,
  `Papers.arxiv_2407_12688.eval_evenCharConjPoly_ne_zero_of_odd`,
  `Papers.arxiv_2407_12688.natCard_unitCircle_roots_evenCharConjPoly_of_odd`.
* `Papers.arxiv_2407_12688.isPermutation_permPolyF1_iff_of_mod_three_eq_two`,
  `Papers.arxiv_2407_12688.isPermutation_permPolyF1_iff_of_odd`.

## Source correspondence

* `main.tex`:
  * Lemma 3.1: `evenCharAuxPoly`,
    `mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne`,
    `natCard_unitCircle_roots_evenCharAuxPoly_of_ne`,
    `eval_evenCharAuxPoly_eq_zero_mem_unitCircle`, `natCard_roots_evenCharAuxPoly_of_eq`.
  * Lemma 3.2 and Remark 3.3: `evenCharConjPoly`,
    `eval_evenCharConjPoly_ne_zero_of_ne`,
    `mem_unitCircle_and_eval_evenCharConjPoly_eq_zero_iff_of_ne`,
    `natCard_unitCircle_roots_evenCharConjPoly_of_ne`,
    `eval_evenCharConjPoly_ne_zero_of_odd`, `natCard_unitCircle_roots_evenCharConjPoly_of_odd`.
  * Theorem 3.4: `isPermutation_permPolyF1_iff_of_mod_three_eq_two`,
    `isPermutation_permPolyF1_iff_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Characteristic-2 Helpers and Auxiliary Polynomials -/

section Helpers

private lemma charTwo_add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2]
    (x y : R) (m : ℕ) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, add_pow_two, two_mul, CharTwo.add_self_eq_zero, zero_mul,
      add_zero, ← pow_mul, ← pow_mul, ← pow_succ]

private lemma charTwo_sq_add_self_add_one_ne_zero_of_mod_three_eq_two {m : ℕ}
    (hmod : (2 ^ m) % 3 = 2) {A : GaloisField 2 (3 * m)}
    (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0) :
    A ^ 2 + A + 1 ≠ 0 := by
  intro hA2
  have hA3 : A ^ 3 = 1 := by
    have hmul : A ^ 3 - 1 = (A - 1) * (A ^ 2 + A + 1) := by ring
    rw [hA2, mul_zero, sub_eq_zero] at hmul
    exact hmul
  have hAq1 : A ^ (2 ^ m - 1) = 1 := by
    apply mul_right_cancel₀ hA0
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, mem_baseField_iff.mp hA_mem, one_mul]
  have hq1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmod1 : (2 ^ m - 1) % 3 = 1 := by
    have h := Nat.add_mod (2 ^ m - 1) 1 3
    rw [Nat.sub_add_cancel hq1, hmod] at h
    omega
  have hdiv : 2 ^ m - 1 = 3 * ((2 ^ m - 1) / 3) + 1 := by
    have hd := Nat.div_add_mod (2 ^ m - 1) 3
    rw [hmod1] at hd
    exact hd.symm
  have hA1 : A = 1 := by
    have h := hAq1
    rw [hdiv, pow_add, pow_mul, hA3, one_pow, one_mul, pow_one] at h
    exact h
  rw [hA1, one_pow, CharTwo.add_self_eq_zero, zero_add] at hA2
  exact one_ne_zero hA2

private lemma two_pow_mod_three_of_odd {k : ℕ} (hk : Odd k) : (2 ^ k) % 3 = 2 := by
  rcases hk with ⟨t, rfl⟩
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
  norm_num

end Helpers

section AuxPolynomials

/-- The auxiliary polynomial $h(X) = X^{2^m + 1} + (A + 1) X + A \in \mathbb{F}_{2^{3m}}[X]$
used in Lemma 3.1 and the first determinant condition of Theorem 3.4. -/
noncomputable def evenCharAuxPoly (m : ℕ) (A : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  X ^ (2 ^ m + 1) + C (A + 1) * X + C A

/-- Definitional unfolding of `evenCharAuxPoly`. -/
theorem evenCharAuxPoly_def (m : ℕ) (A : GaloisField 2 (3 * m)) :
    evenCharAuxPoly m A = X ^ (2 ^ m + 1) + C (A + 1) * X + C A := by
  rfl

/-- Evaluating `evenCharAuxPoly m A` at $x \in \mathbb{F}_{2^{3m}}$. -/
@[simp, grind =]
theorem eval_evenCharAuxPoly (m : ℕ) (A x : GaloisField 2 (3 * m)) :
    (evenCharAuxPoly m A).eval x = x ^ (2 ^ m + 1) + (A + 1) * x + A := by
  simp [evenCharAuxPoly_def]

/-- Evaluating `evenCharAuxPoly m A` at $1$ yields $0$ in characteristic $2$. -/
theorem eval_evenCharAuxPoly_one (m : ℕ) (A : GaloisField 2 (3 * m)) :
    (evenCharAuxPoly m A).eval 1 = 0 := by
  rw [eval_evenCharAuxPoly, one_pow, mul_one]
  calc
    (1 : GaloisField 2 (3 * m)) + (A + 1) + A = (1 + 1) + (A + A) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- The conjugate auxiliary polynomial
$X^{2^m + 1} + (A + 1) X^{2^m} + A \in \mathbb{F}_{2^{3m}}[X]$ used in Lemma 3.2, Remark 3.3,
and the second determinant condition of Theorem 3.4. -/
noncomputable def evenCharConjPoly (m : ℕ) (A : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  X ^ (2 ^ m + 1) + C (A + 1) * X ^ (2 ^ m) + C A

/-- Definitional unfolding of `evenCharConjPoly`. -/
theorem evenCharConjPoly_def (m : ℕ) (A : GaloisField 2 (3 * m)) :
    evenCharConjPoly m A = X ^ (2 ^ m + 1) + C (A + 1) * X ^ (2 ^ m) + C A := by
  rfl

/-- Evaluating `evenCharConjPoly m A` at $x \in \mathbb{F}_{2^{3m}}$. -/
@[simp, grind =]
theorem eval_evenCharConjPoly (m : ℕ) (A x : GaloisField 2 (3 * m)) :
    (evenCharConjPoly m A).eval x = x ^ (2 ^ m + 1) + (A + 1) * x ^ (2 ^ m) + A := by
  simp [evenCharConjPoly_def]

/-- Evaluating `evenCharConjPoly m A` at $1$ yields $0$ in characteristic $2$. -/
theorem eval_evenCharConjPoly_one (m : ℕ) (A : GaloisField 2 (3 * m)) :
    (evenCharConjPoly m A).eval 1 = 0 := by
  rw [eval_evenCharConjPoly, one_pow, one_pow, mul_one]
  calc
    (1 : GaloisField 2 (3 * m)) + (A + 1) + A = (1 + 1) + (A + A) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

end AuxPolynomials

/-! ### 2. Lemma 3.1: Roots of $h(X) = X^{q + 1} + (A + 1) X + A$ -/

section Lemma31

/-- **Lemma 3.1 (1)**: for $A \in \mathbb{F}_{2^{3m}}$ with
$A^{2^m + 1} + A + 1 \neq 0$, and $x \in \mu_{q^2 + q + 1}$ ($q = 2^m$), $h(x) = 0$ holds if and
only if $x = 1$. -/
theorem mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA : A ^ (2 ^ m + 1) + A + 1 ≠ 0)
    {x : GaloisField 2 (3 * m)}
    (hx : x ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) :
    (evenCharAuxPoly m A).eval x = 0 ↔ x = 1 := by
  refine ⟨fun heval ↦ ?_, fun hx1 ↦ hx1 ▸ eval_evenCharAuxPoly_one m A⟩
  rw [eval_evenCharAuxPoly] at heval
  have hpow1 : x ^ (2 ^ m + 1) = (A + 1) * x + A := by
    rw [← CharTwo.add_eq_zero, ← add_assoc]; exact heval
  have hpow2 : (x ^ (2 ^ m + 1) + (A + 1) * x + A) ^ (2 ^ m) = 0 := by
    rw [heval, zero_pow (pow_ne_zero m two_ne_zero)]
  rw [charTwo_add_pow_two_pow, charTwo_add_pow_two_pow, mul_pow, charTwo_add_pow_two_pow,
    one_pow, ← pow_mul, show (2 ^ m + 1) * 2 ^ m = (2 ^ m) ^ 2 + 2 ^ m by ring] at hpow2
  have hpow3 :
      x * (x ^ ((2 ^ m) ^ 2 + 2 ^ m) + (A ^ (2 ^ m) + 1) * x ^ (2 ^ m) + A ^ (2 ^ m)) = 0 := by
    rw [hpow2, mul_zero]
  have hxnorm : x ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) = 1 := mem_unitCircle.mp hx
  have hsum :
      (A ^ (2 ^ m + 1) + A + 1) * (x + 1) +
        x * (x ^ ((2 ^ m) ^ 2 + 2 ^ m) + (A ^ (2 ^ m) + 1) * x ^ (2 ^ m) + A ^ (2 ^ m)) = 0 := by
    conv_lhs =>
      rhs
      rw [mul_add, mul_add, ← pow_succ', hxnorm, mul_left_comm x (A ^ (2 ^ m) + 1) (x ^ (2 ^ m)),
        ← pow_succ' x (2 ^ m)]
    rw [hpow1, pow_succ A (2 ^ m)]
    set Z := 1 + A + A * A ^ (2 ^ m) + A * A ^ (2 ^ m) * x + A * x + x
    have hring :
        (A ^ (2 ^ m) * A + A + 1) * (x + 1) +
            (1 + (A ^ (2 ^ m) + 1) * ((A + 1) * x + A) + x * A ^ (2 ^ m)) =
          (Z + Z) + (A ^ (2 ^ m) * x + A ^ (2 ^ m) * x) := by
      dsimp [Z]; ring
    rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
  rw [hpow3, add_zero] at hsum
  exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hA)

/-- **Lemma 3.1 (1), root count**: when $A^{2^m + 1} + A + 1 \neq 0$,
`evenCharAuxPoly m A` has exactly one root in
$\mu_{q^2 + q + 1} \subseteq \mathbb{F}_{2^{3m}}$. -/
theorem natCard_unitCircle_roots_evenCharAuxPoly_of_ne {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA : A ^ (2 ^ m + 1) + A + 1 ≠ 0) :
    Nat.card {x : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharAuxPoly m A).eval x.1 = 0} = 1 := by
  let x₀ : {x : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharAuxPoly m A).eval x.1 = 0} :=
    ⟨⟨1, one_mem_unitCircle _⟩, eval_evenCharAuxPoly_one m A⟩
  have _ : Unique {x : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharAuxPoly m A).eval x.1 = 0} :=
    ⟨⟨x₀⟩, fun y ↦ Subtype.ext (Subtype.ext
      ((mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne hA y.1.2).mp y.2))⟩
  exact Nat.card_unique

private noncomputable def evenCharNormalizedPoly (m : ℕ) : (GaloisField 2 (3 * m))[X] :=
  X ^ (2 ^ m + 1) + X + 1

private lemma eval_evenCharNormalizedPoly (m : ℕ) (z : GaloisField 2 (3 * m)) :
    (evenCharNormalizedPoly m).eval z = z ^ (2 ^ m + 1) + z + 1 := by
  simp [evenCharNormalizedPoly]

private lemma natDegree_evenCharNormalizedPoly {m : ℕ} :
    (evenCharNormalizedPoly m).natDegree = 2 ^ m + 1 := by
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hdeg_lin : (X + 1 : (GaloisField 2 (3 * m))[X]).natDegree <
      (X ^ (2 ^ m + 1) : (GaloisField 2 (3 * m))[X]).natDegree := by
    have hle : (X + 1 : (GaloisField 2 (3 * m))[X]).natDegree ≤ 1 := by simp
    rw [natDegree_X_pow]
    omega
  rw [evenCharNormalizedPoly, add_assoc, natDegree_add_eq_left_of_natDegree_lt hdeg_lin,
    natDegree_X_pow]

private lemma evenCharNormalizedPoly_ne_zero {m : ℕ} :
    evenCharNormalizedPoly m ≠ 0 := by
  intro h
  have hdeg := natDegree_evenCharNormalizedPoly (m := m)
  rw [h, natDegree_zero] at hdeg
  exact Nat.succ_ne_zero _ hdeg.symm

private lemma evenCharNormalizedPoly_dvd_X_pow_sub_one (m : ℕ) :
    evenCharNormalizedPoly m ∣ X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) - 1 := by
  let P := evenCharNormalizedPoly m
  have hP : P = X ^ (2 ^ m + 1) + X + 1 := rfl
  have hPpow : P ^ (2 ^ m) = X ^ ((2 ^ m) ^ 2 + 2 ^ m) + X ^ (2 ^ m) + 1 := by
    rw [hP, charTwo_add_pow_two_pow, charTwo_add_pow_two_pow, one_pow,
      ← pow_mul, show (2 ^ m + 1) * 2 ^ m = (2 ^ m) ^ 2 + 2 ^ m by ring]
  have hsum : (X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) - 1) + (X * P ^ (2 ^ m) + P) = 0 := by
    rw [hPpow, hP, CharTwo.sub_eq_add]
    have hring :
        ((X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) + 1 : (GaloisField 2 (3 * m))[X]) +
            (X * (X ^ ((2 ^ m) ^ 2 + 2 ^ m) + X ^ (2 ^ m) + 1) + (X ^ (2 ^ m + 1) + X + 1))) =
          (X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) + X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1)) +
            ((X ^ (2 ^ m + 1) + X ^ (2 ^ m + 1)) + ((X + X) + (1 + 1))) := by
      rw [pow_succ' (X : (GaloisField 2 (3 * m))[X]) ((2 ^ m) ^ 2 + 2 ^ m),
        pow_succ' (X : (GaloisField 2 (3 * m))[X]) (2 ^ m)]
      ring
    rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
      CharTwo.add_self_eq_zero, add_zero, add_zero, add_zero]
  have hsub : X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) - 1 = X * P ^ (2 ^ m) + P :=
    CharTwo.add_eq_zero.mp hsum
  refine ⟨X * P ^ (2 ^ m - 1) + 1, ?_⟩
  rw [hsub]
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ m), pow_succ']
  ring

private lemma X_pow_cubic_sub_one_dvd_X_pow_card_sub_X {m : ℕ} (hm : 0 < m) :
    (X ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) - 1 : (GaloisField 2 (3 * m))[X]) ∣
      X ^ Nat.card (GaloisField 2 (3 * m)) - X := by
  have hcard : Nat.card (GaloisField 2 (3 * m)) = (2 ^ m) ^ 3 := by
    rw [GaloisField.card 2 (3 * m) (by omega), mul_comm 3 m, pow_mul]
  have hdvd : (2 ^ m) ^ 2 + 2 ^ m + 1 ∣ (2 ^ m) ^ 3 - 1 := by
    refine ⟨2 ^ m - 1, ?_⟩
    zify [Nat.one_le_two_pow, Nat.one_le_pow 3 (2 ^ m) (by positivity)]
    ring
  have hmul :
      (X ^ Nat.card (GaloisField 2 (3 * m)) - X : (GaloisField 2 (3 * m))[X]) =
        X * (X ^ ((2 ^ m) ^ 3 - 1) - 1) := by
    rw [hcard, mul_sub, mul_one, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow 3 (2 ^ m) (by positivity))]
  rw [hmul]
  exact dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdvd) X

private lemma natCard_roots_evenCharNormalizedPoly {m : ℕ} (hm : 0 < m) :
    Nat.card {z : GaloisField 2 (3 * m) // (evenCharNormalizedPoly m).eval z = 0} =
      2 ^ m + 1 := by
  classical
  let P := evenCharNormalizedPoly m
  have hgt : 1 < Nat.card (GaloisField 2 (3 * m)) := by
    rw [GaloisField.card 2 (3 * m) (by omega)]
    exact Nat.one_lt_pow (by omega) (by decide)
  have hsplit : P.Splits :=
    Polynomial.splits_X_pow_nat_card_sub_X.of_dvd (Polynomial.X_pow_sub_X_ne_zero hgt)
      ((evenCharNormalizedPoly_dvd_X_pow_sub_one m).trans
        (X_pow_cubic_sub_one_dvd_X_pow_card_sub_X hm))
  have hnot_dvd : ¬ 2 ∣ ((2 ^ m) ^ 2 + 2 ^ m + 1) := by
    have heven : 2 ∣ 2 ^ m * (2 ^ m + 1) := (Nat.even_mul_succ_self (2 ^ m)).two_dvd
    rw [show (2 ^ m) ^ 2 + 2 ^ m = 2 ^ m * (2 ^ m + 1) by ring]
    omega
  have hne : (((2 ^ m) ^ 2 + 2 ^ m + 1 : ℕ) : GaloisField 2 (3 * m)) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff (GaloisField 2 (3 * m)) 2]
  have hsep : P.Separable :=
    (Polynomial.X_pow_sub_one_separable_iff.mpr hne).of_dvd
      (evenCharNormalizedPoly_dvd_X_pow_sub_one m)
  have hcard : P.roots.toFinset.card = 2 ^ m + 1 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hsplit.natDegree_eq_card_roots, natDegree_evenCharNormalizedPoly]
  have hiff : ∀ z : GaloisField 2 (3 * m), P.eval z = 0 ↔ z ∈ P.roots.toFinset := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots evenCharNormalizedPoly_ne_zero,
      Polynomial.IsRoot.def]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
    Fintype.card_coe, hcard]

private lemma pow_cubic_eq_one_of_aux_eq_zero {m : ℕ} {A : GaloisField 2 (3 * m)}
    (hA : A ^ (2 ^ m + 1) + A + 1 = 0) :
    A ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) := by
  rw [mem_unitCircle]
  have hA1 : A ^ (2 ^ m + 1) = A + 1 := by
    rw [← CharTwo.add_eq_zero, ← add_assoc]; exact hA
  have hAq : A ^ ((2 ^ m) ^ 2 + 2 ^ m) = A ^ (2 ^ m) + 1 := by
    rw [show (2 ^ m) ^ 2 + 2 ^ m = (2 ^ m + 1) * 2 ^ m by ring, pow_mul, hA1,
      charTwo_add_pow_two_pow, one_pow]
  calc
    A ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) = A ^ ((2 ^ m) ^ 2 + 2 ^ m) * A := pow_succ A _
    _ = (A ^ (2 ^ m) + 1) * A := by rw [hAq]
    _ = A ^ (2 ^ m + 1) + A := by rw [add_mul, one_mul, pow_succ A (2 ^ m)]
    _ = (A + 1) + A := by rw [hA1]
    _ = 1 := by rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

private lemma eval_evenCharAuxPoly_eq_mul_normalized {m : ℕ} {A : GaloisField 2 (3 * m)}
    (hA : A ^ (2 ^ m + 1) + A + 1 = 0) (x : GaloisField 2 (3 * m)) :
    (evenCharAuxPoly m A).eval x =
      A * (evenCharNormalizedPoly m).eval (A ^ (2 ^ m) * x) := by
  have hAnorm : A ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) = 1 :=
    mem_unitCircle.mp (pow_cubic_eq_one_of_aux_eq_zero hA)
  have hA1 : A ^ (2 ^ m + 1) = A + 1 := by
    rw [← CharTwo.add_eq_zero, ← add_assoc]; exact hA
  rw [eval_evenCharAuxPoly, eval_evenCharNormalizedPoly, mul_pow, ← pow_mul,
    show 2 ^ m * (2 ^ m + 1) = (2 ^ m) ^ 2 + 2 ^ m by ring]
  calc
    x ^ (2 ^ m + 1) + (A + 1) * x + A
        = A ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) * x ^ (2 ^ m + 1) + A ^ (2 ^ m + 1) * x + A := by
          rw [hAnorm, one_mul, hA1]
    _ = A * (A ^ ((2 ^ m) ^ 2 + 2 ^ m) * x ^ (2 ^ m + 1) + A ^ (2 ^ m) * x + 1) := by
          rw [pow_succ A ((2 ^ m) ^ 2 + 2 ^ m), pow_succ A (2 ^ m)]; ring

/-- **Lemma 3.1 (2), unit-circle containment**: if $A \neq 0$ and
$A^{2^m + 1} + A + 1 = 0$, then every root $\beta \in \mathbb{F}_{2^{3m}}$ of
`evenCharAuxPoly m A` belongs to $\mu_{q^2 + q + 1}$ ($q = 2^m$). -/
theorem eval_evenCharAuxPoly_eq_zero_mem_unitCircle {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA0 : A ≠ 0) (hA : A ^ (2 ^ m + 1) + A + 1 = 0)
    {β : GaloisField 2 (3 * m)} (hβ : (evenCharAuxPoly m A).eval β = 0) :
    β ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) := by
  rw [eval_evenCharAuxPoly_eq_mul_normalized hA, mul_eq_zero] at hβ
  have hnorm : (A ^ (2 ^ m) * β) ^ (2 ^ m + 1) + A ^ (2 ^ m) * β + 1 = 0 := by
    simpa [eval_evenCharNormalizedPoly] using hβ.resolve_left hA0
  have hprod_mem := pow_cubic_eq_one_of_aux_eq_zero hnorm
  have hAq_mem := pow_q_mem_cubicUnitCircle (pow_cubic_eq_one_of_aux_eq_zero hA)
  have hβ_eq : β = (A ^ (2 ^ m))⁻¹ * (A ^ (2 ^ m) * β) := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hA0), one_mul]
  rw [hβ_eq]
  exact mul_mem_unitCircle (inv_mem_unitCircle hAq_mem) hprod_mem

/-- **Lemma 3.1 (2), exact root counts**: if $0 < m$, $A \neq 0$, and $A^{2^m + 1} + A + 1 = 0$,
then `evenCharAuxPoly m A` has exactly $2^m + 1$ roots in $\mathbb{F}_{2^{3m}}$ and all
$2^m + 1$ roots lie in $\mu_{q^2 + q + 1}$. -/
theorem natCard_roots_evenCharAuxPoly_of_eq {m : ℕ} (hm : 0 < m)
    {A : GaloisField 2 (3 * m)} (hA0 : A ≠ 0) (hA : A ^ (2 ^ m + 1) + A + 1 = 0) :
    Nat.card {x : GaloisField 2 (3 * m) // (evenCharAuxPoly m A).eval x = 0} = 2 ^ m + 1 ∧
      Nat.card {x : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
        (evenCharAuxPoly m A).eval x.1 = 0} = 2 ^ m + 1 := by
  have hAq0 : A ^ (2 ^ m) ≠ 0 := pow_ne_zero _ hA0
  let e₁ : {x : GaloisField 2 (3 * m) // (evenCharAuxPoly m A).eval x = 0} ≃
      {z : GaloisField 2 (3 * m) // (evenCharNormalizedPoly m).eval z = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨A ^ (2 ^ m) * x, by
        rw [eval_evenCharAuxPoly_eq_mul_normalized hA, mul_eq_zero] at hx
        exact hx.resolve_left hA0⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(A ^ (2 ^ m))⁻¹ * z, by
        rw [eval_evenCharAuxPoly_eq_mul_normalized hA, ← mul_assoc, mul_inv_cancel₀ hAq0, one_mul,
          hz, mul_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
        dsimp; rw [← mul_assoc, inv_mul_cancel₀ hAq0, one_mul])
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by
        dsimp; rw [← mul_assoc, mul_inv_cancel₀ hAq0, one_mul]) }
  have hcard₁ :
      Nat.card {x : GaloisField 2 (3 * m) // (evenCharAuxPoly m A).eval x = 0} = 2 ^ m + 1 := by
    rw [Nat.card_congr e₁, natCard_roots_evenCharNormalizedPoly hm]
  let e₂ : {x : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
        (evenCharAuxPoly m A).eval x.1 = 0} ≃
      {x : GaloisField 2 (3 * m) // (evenCharAuxPoly m A).eval x = 0} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, eval_evenCharAuxPoly_eq_zero_mem_unitCircle hA0 hA x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨hcard₁, (Nat.card_congr e₂).trans hcard₁⟩

end Lemma31

/-! ### 3. Lemma 3.2 and Remark 3.3: Roots of $X^{q + 1} + (A + 1) X^q + A$ -/

section Lemma32

/-- **Remark 3.3**: for $A \in \mathbb{F}_{2^m}^* \subseteq \mathbb{F}_{2^{3m}}$
with $A^2 + A + 1 \neq 0$, and $\alpha \in \mu_{q^2 + q + 1} \setminus \{1\}$ ($q = 2^m$),
`(evenCharConjPoly m A).eval α ≠ 0`. -/
theorem eval_evenCharConjPoly_ne_zero_of_ne {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0)
    (hA2 : A ^ 2 + A + 1 ≠ 0) {α : GaloisField 2 (3 * m)}
    (hα : α ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) (hα1 : α ≠ 1) :
    (evenCharConjPoly m A).eval α ≠ 0 := by
  intro heval
  rw [eval_evenCharConjPoly] at heval
  have hAq : A ^ (2 ^ m) = A := mem_baseField_iff.mp hA_mem
  have hAq2 : A ^ (2 ^ (m * 2)) = A := by rw [pow_mul 2 m 2, sq, pow_mul, hAq, hAq]
  have hα3 : α ^ ((2 ^ m) ^ 3) = α := pow_cube_eq_self hα
  have hαnorm : α ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) = 1 := mem_unitCircle.mp hα
  have hpow2 : (α ^ (2 ^ m + 1) + (A + 1) * α ^ (2 ^ m) + A) ^ (2 ^ (m * 2)) = 0 := by
    rw [heval, zero_pow (pow_ne_zero _ two_ne_zero)]
  rw [charTwo_add_pow_two_pow, charTwo_add_pow_two_pow, mul_pow, charTwo_add_pow_two_pow,
    one_pow, hAq2, ← pow_mul, ← pow_mul,
    show (2 ^ m + 1) * 2 ^ (m * 2) = (2 ^ m) ^ 3 + (2 ^ m) ^ 2 by rw [pow_mul]; ring,
    show 2 ^ m * 2 ^ (m * 2) = (2 ^ m) ^ 3 by rw [pow_mul]; ring, pow_add, hα3] at hpow2
  have hmul : α ^ (2 ^ m) * (α * α ^ ((2 ^ m) ^ 2) + (A + 1) * α + A) = 0 := by
    rw [hpow2, mul_zero]
  have h13 : (A + 1) * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m) + 1 = 0 := by
    calc
      (A + 1) * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m) + 1
          = (A + 1) * (α ^ (2 ^ m) * α) + A * α ^ (2 ^ m) +
              α ^ ((2 ^ m) ^ 2 + 2 ^ m + 1) := by rw [pow_succ, hαnorm]
      _ = α ^ (2 ^ m) * (α * α ^ ((2 ^ m) ^ 2) + (A + 1) * α + A) := by
            rw [show (2 ^ m) ^ 2 + 2 ^ m + 1 = 2 ^ m + ((2 ^ m) ^ 2 + 1) by ring, pow_add,
              pow_succ']; ring
      _ = 0 := hmul
  have h14 : α ^ (2 ^ m + 1) + A⁻¹ * α ^ (2 ^ m) + 1 + A⁻¹ = 0 := by
    have hzero :
        A * α ^ (2 ^ m) + α ^ (2 ^ m + 1) + (A * α ^ (2 ^ m) + α ^ (2 ^ m + 1)) = 0 :=
      CharTwo.add_self_eq_zero _
    have hring :
        (A * α ^ (2 ^ m + 1) + α ^ (2 ^ m) + A + 1) +
            (A * α ^ (2 ^ m) + α ^ (2 ^ m + 1) + (A * α ^ (2 ^ m) + α ^ (2 ^ m + 1))) =
          (α ^ (2 ^ m + 1) + (A + 1) * α ^ (2 ^ m) + A) +
            ((A + 1) * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m) + 1) := by ring
    calc
      α ^ (2 ^ m + 1) + A⁻¹ * α ^ (2 ^ m) + 1 + A⁻¹
          = A⁻¹ * (A * α ^ (2 ^ m + 1) + α ^ (2 ^ m) + A + 1) := by
            rw [mul_add, mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hA0, one_mul, mul_one]
      _ = A⁻¹ * ((α ^ (2 ^ m + 1) + (A + 1) * α ^ (2 ^ m) + A) +
            ((A + 1) * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m) + 1)) := by
            rw [← hring, hzero, add_zero]
      _ = 0 := by rw [heval, h13, add_zero, mul_zero]
  have h15 : (A ^ 2 + A + 1) * (α ^ (2 ^ m) + 1) = 0 := by
    have hzero : A * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m + 1) = 0 := CharTwo.add_self_eq_zero _
    have hring :
        (A ^ 2 + A + 1) * (α ^ (2 ^ m) + 1) +
            (A * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m + 1)) =
          A * α ^ (2 ^ m + 1) + A * ((A + 1) * α ^ (2 ^ m)) + A * A +
            (A * α ^ (2 ^ m + 1) + α ^ (2 ^ m) + A + 1) := by ring
    calc
      (A ^ 2 + A + 1) * (α ^ (2 ^ m) + 1)
          = (A ^ 2 + A + 1) * (α ^ (2 ^ m) + 1) +
              (A * α ^ (2 ^ m + 1) + A * α ^ (2 ^ m + 1)) := by rw [hzero, add_zero]
      _ = A * ((α ^ (2 ^ m + 1) + (A + 1) * α ^ (2 ^ m) + A) +
            (α ^ (2 ^ m + 1) + A⁻¹ * α ^ (2 ^ m) + 1 + A⁻¹)) := by
            conv_rhs =>
              simp only [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hA0, one_mul]
            rw [hring]
            ring
      _ = 0 := by rw [heval, h14, add_zero, mul_zero]
  rcases mul_eq_zero.mp h15 with hzero | hαq
  · exact hA2 hzero
  · exact hα1 ((pow_q_eq_one_iff hα).mp (CharTwo.add_eq_zero.mp hαq))

/-- Equivalence form of Remark 3.3 on $\mu_{q^2 + q + 1}$. -/
theorem mem_unitCircle_and_eval_evenCharConjPoly_eq_zero_iff_of_ne {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0)
    (hA2 : A ^ 2 + A + 1 ≠ 0) {α : GaloisField 2 (3 * m)}
    (hα : α ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) :
    (evenCharConjPoly m A).eval α = 0 ↔ α = 1 :=
  ⟨fun heval ↦ by_contra fun hα1 ↦
      eval_evenCharConjPoly_ne_zero_of_ne hA_mem hA0 hA2 hα hα1 heval,
    fun hα1 ↦ hα1 ▸ eval_evenCharConjPoly_one m A⟩

/-- **Remark 3.3, root count**: when $A \in \mathbb{F}_{2^m}^*$ and
$A^2 + A + 1 \neq 0$, `evenCharConjPoly m A` has exactly one root in $\mu_{q^2 + q + 1}$. -/
theorem natCard_unitCircle_roots_evenCharConjPoly_of_ne {m : ℕ}
    {A : GaloisField 2 (3 * m)} (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0)
    (hA2 : A ^ 2 + A + 1 ≠ 0) :
    Nat.card {α : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharConjPoly m A).eval α.1 = 0} = 1 := by
  let α₀ : {α : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharConjPoly m A).eval α.1 = 0} :=
    ⟨⟨1, one_mem_unitCircle _⟩, eval_evenCharConjPoly_one m A⟩
  have _ : Unique {α : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharConjPoly m A).eval α.1 = 0} :=
    ⟨⟨α₀⟩, fun y ↦ Subtype.ext (Subtype.ext
      ((mem_unitCircle_and_eval_evenCharConjPoly_eq_zero_iff_of_ne
        hA_mem hA0 hA2 y.1.2).mp y.2))⟩
  exact Nat.card_unique

/-- **Lemma 3.2**: when $m$ is odd, $A \in \mathbb{F}_{2^m}^* \subseteq \mathbb{F}_{2^{3m}}$,
and $\alpha \in \mu_{q^2 + q + 1} \setminus \{1\}$ ($q = 2^m$),
`(evenCharConjPoly m A).eval α ≠ 0`. -/
theorem eval_evenCharConjPoly_ne_zero_of_odd {m : ℕ} (hm : Odd m)
    {A : GaloisField 2 (3 * m)} (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0)
    {α : GaloisField 2 (3 * m)}
    (hα : α ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) (hα1 : α ≠ 1) :
    (evenCharConjPoly m A).eval α ≠ 0 :=
  eval_evenCharConjPoly_ne_zero_of_ne hA_mem hA0
    (charTwo_sq_add_self_add_one_ne_zero_of_mod_three_eq_two
      (two_pow_mod_three_of_odd hm) hA_mem hA0)
    hα hα1

/-- **Lemma 3.2, root count**: when $m$ is odd and $A \in \mathbb{F}_{2^m}^*$,
`evenCharConjPoly m A` has exactly one root in $\mu_{q^2 + q + 1}$. -/
theorem natCard_unitCircle_roots_evenCharConjPoly_of_odd {m : ℕ} (hm : Odd m)
    {A : GaloisField 2 (3 * m)} (hA_mem : A ∈ baseField 2 m (3 * m)) (hA0 : A ≠ 0) :
    Nat.card {α : unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) //
      (evenCharConjPoly m A).eval α.1 = 0} = 1 :=
  natCard_unitCircle_roots_evenCharConjPoly_of_ne hA_mem hA0
    (charTwo_sq_add_self_add_one_ne_zero_of_mod_three_eq_two
      (two_pow_mod_three_of_odd hm) hA_mem hA0)

end Lemma32

/-! ### 4. Theorem 3.4: Permutation Criterion for $f_1(X)$ -/

section Theorem34

private lemma gcd_three_mul_eq_of_padicValNat_le {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hval : padicValNat 3 k ≤ padicValNat 3 m) :
    Nat.gcd k (3 * m) = Nat.gcd k m := by
  refine Nat.dvd_antisymm ?_
    (Nat.dvd_gcd (Nat.gcd_dvd_left k m) (dvd_trans (Nat.gcd_dvd_right k m) (dvd_mul_left m 3)))
  refine Nat.dvd_gcd (Nat.gcd_dvd_left k (3 * m)) ?_
  set d := Nat.gcd k (3 * m)
  set g := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hm
  have hg_d : g ∣ d := Nat.gcd_dvd_left d m
  have hg_m : g ∣ m := Nat.gcd_dvd_right d m
  have hcop : (d / g).Coprime (m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_mul : (d / g) * g ∣ (3 * (m / g)) * g := by
    rw [Nat.div_mul_cancel hg_d, mul_assoc, Nat.div_mul_cancel hg_m]
    exact Nat.gcd_dvd_right k (3 * m)
  have hdvd3 : d / g ∣ 3 :=
    hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_right hg_pos).mp hdvd_mul)
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (d / g) hdvd3 with h1 | h3
  · rw [← Nat.div_mul_cancel hg_d, h1, one_mul]
    exact hg_m
  · exfalso
    have hd_eq : d = 3 * g := by rw [← h3, Nat.div_mul_cancel hg_d]
    have hnot_dvd : ¬ 3 ∣ (m / g) := by
      intro h3m
      have hdm : d ∣ m := by
        rw [hd_eq, ← Nat.div_mul_cancel hg_m]
        exact Nat.mul_dvd_mul_right h3m g
      have := Nat.le_of_dvd hg_pos (Nat.dvd_gcd (dvd_refl d) hdm)
      omega
    have hm_val : padicValNat 3 m = padicValNat 3 g := by
      have hm_eq : m = (m / g) * g := (Nat.div_mul_cancel hg_m).symm
      have hm_div_ne : m / g ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hm_eq; omega
      rw [Nat.padicValNat_def, Nat.padicValNat_def]
      conv_lhs => rw [hm_eq]
      rw [Nat.multiplicity_mul hm_div_ne hg_pos.ne',
        multiplicity_eq_zero_of_not_dvd hnot_dvd, zero_add]
    have hdk : 3 * g ∣ k := hd_eq ▸ Nat.gcd_dvd_left k (3 * m)
    rcases hdk with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; omega
    have hk_val : padicValNat 3 k = 1 + padicValNat 3 g + padicValNat 3 r := by
      rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def, hr, mul_assoc,
        Nat.multiplicity_mul (by decide) (mul_ne_zero hg_pos.ne' hr0),
        Nat.multiplicity_mul hg_pos.ne' hr0, Nat.Prime.multiplicity_self, add_assoc]
    omega

private lemma charTwo_cubicDet_eq {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (x y : R) :
    (x - 1) * ((x * y) ^ (2 ^ k) - 1) - (x ^ (2 ^ k) - 1) * (x * y - 1) =
      (x + 1) * x * (y + 1) * ((x * (y + 1)) ^ (2 ^ k - 1) + (x + 1) ^ (2 ^ k - 1)) := by
  set r := 2 ^ k - 1
  have hr : r + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hxp : (x + 1) ^ (2 ^ k) = x ^ (2 ^ k) + 1 := by
    rw [charTwo_add_pow_two_pow, one_pow]
  have hyp : (y + 1) ^ (2 ^ k) = y ^ (2 ^ k) + 1 := by
    rw [charTwo_add_pow_two_pow, one_pow]
  have hRHS :
      (x + 1) * x * (y + 1) * ((x * (y + 1)) ^ r + (x + 1) ^ r) =
        (x + 1) * (x ^ (2 ^ k) * (y ^ (2 ^ k) + 1)) + x * (y + 1) * (x ^ (2 ^ k) + 1) := by
    calc
      (x + 1) * x * (y + 1) * ((x * (y + 1)) ^ r + (x + 1) ^ r)
          = (x + 1) * ((x * (y + 1)) ^ (r + 1)) + x * (y + 1) * (x + 1) ^ (r + 1) := by
            rw [pow_succ', pow_succ']; ring
      _ = (x + 1) * (x ^ (2 ^ k) * (y ^ (2 ^ k) + 1)) + x * (y + 1) * (x ^ (2 ^ k) + 1) := by
            rw [hr, mul_pow, hxp, hyp]
  rw [hRHS]
  simp only [CharTwo.sub_eq_add, mul_pow]
  set X' := x ^ (2 ^ k)
  set Y' := y ^ (2 ^ k)
  have hdiff :
      ((x + 1) * (X' * Y' + 1) + (X' + 1) * (x * y + 1)) +
        ((x + 1) * (X' * (Y' + 1)) + x * (y + 1) * (X' + 1)) = 0 := by
    calc
      ((x + 1) * (X' * Y' + 1) + (X' + 1) * (x * y + 1)) +
          ((x + 1) * (X' * (Y' + 1)) + x * (y + 1) * (X' + 1))
          = 2 * (x * X' * Y' + X' * Y' + x * X' + x * y * X' + x * y + x + X' + 1) := by ring
      _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]
  exact CharTwo.add_eq_zero.mp hdiff

private lemma exists_baseField_param_of_cubicDet_eq_zero {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hval : padicValNat 3 k ≤ padicValNat 3 m)
    (hcond : (2 ^ m) % 3 = 2 ∨ Odd k)
    {x y : GaloisField 2 (3 * m)} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy1 : x * y ≠ 1)
    (hdet : (x - 1) * ((x * y) ^ (2 ^ k) - 1) - (x ^ (2 ^ k) - 1) * (x * y - 1) = 0) :
    ∃ A ∈ baseField 2 m (3 * m),
      A ≠ 0 ∧ A ^ 2 + A + 1 ≠ 0 ∧ A * (x * y) + x + (A + 1) = 0 := by
  have hx1_0 : x + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp hx1
  have hy1_0 : y + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp hy1
  rw [charTwo_cubicDet_eq k x y, mul_eq_zero] at hdet
  have hfactor : (x * (y + 1)) ^ (2 ^ k - 1) + (x + 1) ^ (2 ^ k - 1) = 0 :=
    hdet.resolve_left (mul_ne_zero (mul_ne_zero hx1_0 hx0) hy1_0)
  set ω : GaloisField 2 (3 * m) := x * (y + 1) / (x + 1)
  have hω0 : ω ≠ 0 := div_ne_zero (mul_ne_zero hx0 hy1_0) hx1_0
  have hωk : ω ^ (2 ^ k - 1) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx1_0)]
    exact CharTwo.add_eq_zero.mp hfactor
  have hω1 : ω ≠ 1 := by
    intro h1
    have hxy : x * y + x = x + 1 := by
      have hmul : x * (y + 1) = x + 1 := (div_eq_one_iff_eq hx1_0).mp h1
      rwa [mul_add, mul_one] at hmul
    have hxy0 : x * y + 1 = 0 := by
      calc
        x * y + 1 = (x * y + x) + (x + 1) := by
          rw [add_assoc, ← add_assoc x x 1, CharTwo.add_self_eq_zero, zero_add]
        _ = 0 := by rw [hxy, CharTwo.add_self_eq_zero]
    exact hxy1 (CharTwo.add_eq_zero.mp hxy0)
  have hω_3m : ω ^ (2 ^ (3 * m) - 1) = 1 := by
    rw [← GaloisField.card 2 (3 * m) (by omega)]
    let _ : Fintype (GaloisField 2 (3 * m)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one ω hω0
  have hω_gcd : ω ^ (2 ^ Nat.gcd k (3 * m) - 1) = 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one 2 k (3 * m), ← orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hωk)
      (orderOf_dvd_iff_pow_eq_one.mpr hω_3m)
  have hω_m1 : ω ^ (2 ^ m - 1) = 1 := by
    rw [gcd_three_mul_eq_of_padicValNat_le hk hm hval, ← orderOf_dvd_iff_pow_eq_one] at hω_gcd
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact hω_gcd.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (Nat.gcd_dvd_right k m))
  have hω_mem : ω ∈ baseField 2 m (3 * m) := by
    rw [mem_baseField_iff, ← Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ m), pow_succ',
      hω_m1, mul_one]
  set A : GaloisField 2 (3 * m) := (ω + 1)⁻¹
  have hω1_0 : ω + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp hω1
  have hA_mem : A ∈ baseField 2 m (3 * m) :=
    (baseField 2 m (3 * m)).inv_mem ((baseField 2 m (3 * m)).add_mem hω_mem (one_mem _))
  have hA0 : A ≠ 0 := inv_ne_zero hω1_0
  have hA2 : A ^ 2 + A + 1 ≠ 0 := by
    rcases hcond with hmod | hk_odd
    · exact charTwo_sq_add_self_add_one_ne_zero_of_mod_three_eq_two hmod hA_mem hA0
    · intro hA2
      have hω2 : ω ^ 2 + ω + 1 = 0 := by
        have hzero : (1 : GaloisField 2 (3 * m)) + 1 = 0 := CharTwo.add_self_eq_zero 1
        have hmul : (ω + 1) ^ 2 * (A ^ 2 + A + 1) = ω ^ 2 + ω + 1 := by
          calc
            (ω + 1) ^ 2 * (A ^ 2 + A + 1)
                = ((ω + 1) * A) ^ 2 + (ω + 1) * ((ω + 1) * A) + (ω + 1) ^ 2 := by ring
            _ = 1 + (ω + 1) + (ω ^ 2 + 1) := by
                  rw [mul_inv_cancel₀ hω1_0, one_pow, mul_one, add_pow_two, two_mul,
                    CharTwo.add_self_eq_zero, zero_mul, add_zero, one_pow]
            _ = ω ^ 2 + ω + 1 + (1 + 1) := by ring
            _ = ω ^ 2 + ω + 1 := by rw [hzero, add_zero]
        rw [hA2, mul_zero] at hmul
        exact hmul.symm
      have hω3 : ω ^ 3 = 1 := by
        have hmul : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
        rw [hω2, mul_zero, sub_eq_zero] at hmul
        exact hmul
      have hmodk : (2 ^ k) % 3 = 2 := two_pow_mod_three_of_odd hk_odd
      have hqk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmod1 : (2 ^ k - 1) % 3 = 1 := by
        have h := Nat.add_mod (2 ^ k - 1) 1 3
        rw [Nat.sub_add_cancel hqk, hmodk] at h
        omega
      have hdiv : 2 ^ k - 1 = 3 * ((2 ^ k - 1) / 3) + 1 := by
        have hd := Nat.div_add_mod (2 ^ k - 1) 3
        rw [hmod1] at hd
        exact hd.symm
      have h1 : ω = 1 := by
        have h := hωk
        rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one] at h
        exact h
      exact hω1 h1
  have hA_eq : A * (x * y) + x + (A + 1) = 0 := by
    apply mul_left_cancel₀ hω1_0
    rw [mul_zero]
    have hωmul : ω * (x + 1) = x * (y + 1) := div_mul_cancel₀ (x * (y + 1)) hx1_0
    have hring :
        (ω + 1) * (A * (x * y) + x + (A + 1)) =
          ((ω + 1) * A) * (x * y + 1) + (ω + 1) * (x + 1) := by ring
    rw [hring, mul_inv_cancel₀ hω1_0, one_mul, add_mul, one_mul, hωmul]
    have hring2 :
        (x * y + 1) + (x * (y + 1) + (x + 1)) =
          (x * y + x + 1) + (x * y + x + 1) := by ring
    rw [hring2, CharTwo.add_self_eq_zero]
  exact ⟨A, hA_mem, hA0, hA2, hA_eq⟩

private lemma isPermutation_permPolyF1_iff_of_cond {m k s : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hs : 0 < s) (hval : padicValNat 3 k ≤ padicValNat 3 m)
    (hcond : (2 ^ m) % 3 = 2 ∨ Odd k) {a : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) :
    (permPolyF1 m k s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (2 ^ m - 1) := by
  have hb : a ^ (2 ^ k) ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1) :=
    pow_mem_unitCircle ha (2 ^ k)
  rw [permPolyF1_eq_localMethodPoly hm k s a, isPermutation_cubicLocalMethod_iff hm hs ha hb]
  constructor
  · rintro ⟨hcop, hD1, _hD2⟩
    refine ⟨?_, hcop⟩
    rintro rfl
    apply hD1
    rw [det_cubicD1]
    simp
  · rintro ⟨ha1, hcop⟩
    refine ⟨hcop, ?_, ?_⟩
    · intro hD1
      rw [det_cubicD1] at hD1
      set q := 2 ^ m
      set x := a ^ q
      set y := a ^ (q ^ 2)
      have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
      have hx0 : x ≠ 0 := pow_ne_zero q ha0
      have hx1 : x ≠ 1 := mt (pow_q_eq_one_iff ha).mp ha1
      have hy1 : y ≠ 1 := mt (pow_sq_eq_one_iff ha).mp ha1
      have hxy : x * y = a ^ (q + q ^ 2) := (pow_add a q (q ^ 2)).symm
      have hxy1 : x * y ≠ 1 := hxy ▸ mt (pow_add_sq_eq_one_iff ha).mp ha1
      have h1 : (a ^ (2 ^ k)) ^ q = x ^ (2 ^ k) := by
        rw [← pow_mul, mul_comm (2 ^ k) q, pow_mul]
      have h2 : (a ^ (2 ^ k)) ^ (q + q ^ 2) = (x * y) ^ (2 ^ k) := by
        rw [← pow_mul, mul_comm (2 ^ k) (q + q ^ 2), pow_mul, hxy]
      have hdet : (x - 1) * ((x * y) ^ (2 ^ k) - 1) - (x ^ (2 ^ k) - 1) * (x * y - 1) = 0 := by
        rwa [h1, h2, ← hxy] at hD1
      obtain ⟨A, hA_mem, hA0, hA2, hA_eq⟩ :=
        exists_baseField_param_of_cubicDet_eq_zero hm hk hval hcond hx0 hx1 hy1 hxy1 hdet
      have hA_aux : A ^ (2 ^ m + 1) + A + 1 ≠ 0 := by
        rwa [pow_succ', mem_baseField_iff.mp hA_mem, ← sq]
      have heval : (evenCharAuxPoly m A).eval a = 0 := by
        have hmul : a * (A * (x * y) + x + (A + 1)) = 0 := by rw [hA_eq, mul_zero]
        have hinv : x * y = a⁻¹ := hxy ▸ (inv_eq_pow_add_sq ha).symm
        rw [hinv, mul_add, mul_add, mul_left_comm a A a⁻¹, mul_inv_cancel₀ ha0, mul_one,
          ← pow_succ'] at hmul
        rw [eval_evenCharAuxPoly]
        calc
          a ^ (2 ^ m + 1) + (A + 1) * a + A = A + a ^ (2 ^ m + 1) + a * (A + 1) := by ring
          _ = 0 := hmul
      exact ha1 ((mem_unitCircle_and_eval_evenCharAuxPoly_eq_zero_iff_of_ne
        hA_aux ha).mp heval)
    · intro hD2
      rw [det_cubicD2] at hD2
      set q := 2 ^ m
      set x := a
      set y := a ^ (q ^ 2)
      have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
      have hy1 : y ≠ 1 := mt (pow_sq_eq_one_iff ha).mp ha1
      have hxy : x * y = a ^ (1 + q ^ 2) := by
        change a * a ^ (q ^ 2) = a ^ (1 + q ^ 2)
        rw [pow_add, pow_one]
      have hxy1 : x * y ≠ 1 := hxy ▸ mt (pow_one_add_sq_eq_one_iff ha).mp ha1
      have h2 : (a ^ (2 ^ k)) ^ (1 + q ^ 2) = (x * y) ^ (2 ^ k) := by
        rw [← pow_mul, mul_comm (2 ^ k) (1 + q ^ 2), pow_mul, hxy]
      have hdet : (x - 1) * ((x * y) ^ (2 ^ k) - 1) - (x ^ (2 ^ k) - 1) * (x * y - 1) = 0 := by
        rwa [h2, ← hxy] at hD2
      obtain ⟨A, hA_mem, hA0, hA2, hA_eq⟩ :=
        exists_baseField_param_of_cubicDet_eq_zero hm hk hval hcond ha0 ha1 hy1 hxy1 hdet
      have heval : (evenCharConjPoly m A).eval a = 0 := by
        have hmul : a ^ (2 ^ m) * (A * (x * y) + x + (A + 1)) = 0 := by rw [hA_eq, mul_zero]
        have hinv : x * y = (a ^ (2 ^ m))⁻¹ := hxy ▸ pow_one_add_sq_eq_inv_pow ha
        rw [hinv, mul_add, mul_add, mul_left_comm (a ^ (2 ^ m)) A (a ^ (2 ^ m))⁻¹,
          mul_inv_cancel₀ (pow_ne_zero (2 ^ m) ha0), mul_one] at hmul
        rw [eval_evenCharConjPoly]
        calc
          a ^ (2 ^ m + 1) + (A + 1) * a ^ (2 ^ m) + A
              = A + a ^ (2 ^ m) * a + a ^ (2 ^ m) * (A + 1) := by rw [pow_succ]; ring
          _ = 0 := hmul
      exact eval_evenCharConjPoly_ne_zero_of_ne hA_mem hA0 hA2 ha ha1 heval

/-- **Theorem 3.4 (1)**: for $0 < m, k, s$ with $\nu_3(k) \le \nu_3(m)$, $2^m \equiv 2 \pmod 3$,
and $a \in \mu_{q^2 + q + 1} \subseteq \mathbb{F}_{2^{3m}}$ ($q = 2^m$), `permPolyF1 m k s a`
permutes $\mathbb{F}_{2^{3m}}$ if and only if $a \neq 1$ and $\gcd(s, 2^m - 1) = 1$. -/
theorem isPermutation_permPolyF1_iff_of_mod_three_eq_two {m k s : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hs : 0 < s) (hval : padicValNat 3 k ≤ padicValNat 3 m) (hmod : (2 ^ m) % 3 = 2)
    {a : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) :
    (permPolyF1 m k s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (2 ^ m - 1) :=
  isPermutation_permPolyF1_iff_of_cond hm hk hs hval (Or.inl hmod) ha

/-- **Theorem 3.4 (2)** (generalized to arbitrary $m > 0$): for $0 < m, k, s$ with
$\nu_3(k) \le \nu_3(m)$, $k$ odd, and $a \in \mu_{q^2 + q + 1} \subseteq \mathbb{F}_{2^{3m}}$
($q = 2^m$), `permPolyF1 m k s a` permutes $\mathbb{F}_{2^{3m}}$ if and only if $a \neq 1$ and
$\gcd(s, 2^m - 1) = 1$. -/
theorem isPermutation_permPolyF1_iff_of_odd {m k s : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hs : 0 < s) (hval : padicValNat 3 k ≤ padicValNat 3 m)
    (hk_odd : Odd k) {a : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1)) :
    (permPolyF1 m k s a).IsPermutation ↔ a ≠ 1 ∧ s.Coprime (2 ^ m - 1) :=
  isPermutation_permPolyF1_iff_of_cond hm hk hs hval (Or.inr hk_odd) ha

end Theorem34

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for Theorem 3.4 (1) over $\mathbb{F}_{2^3}$ with $m = 1, k = 1, s = 3$. -/
theorem exists_isPermutation_permPolyF1_galoisField_two_three :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1),
      a ≠ 1 ∧ (permPolyF1 1 1 3 a).IsPermutation := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  refine ⟨a, ha, ha1, ?_⟩
  exact (isPermutation_permPolyF1_iff_of_mod_three_eq_two (by decide) (by decide) (by decide)
    le_rfl (by decide) ha).mpr ⟨ha1, by decide⟩

/-- Non-vacuity witness for Theorem 3.4 (1) over $\mathbb{F}_{2^3}$ with $k > 1$
($m = 1, k = 2, s = 3$). -/
theorem exists_isPermutation_permPolyF1_galoisField_two_three_k_two :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 1)) ((2 ^ 1) ^ 2 + 2 ^ 1 + 1),
      a ≠ 1 ∧ (permPolyF1 1 2 3 a).IsPermutation := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 1)
  have hval : padicValNat 3 2 ≤ padicValNat 3 1 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
    exact Nat.zero_le _
  refine ⟨a, ha, ha1, ?_⟩
  exact (isPermutation_permPolyF1_iff_of_mod_three_eq_two (by decide) (by decide) (by decide)
    hval (by decide) ha).mpr ⟨ha1, by decide⟩

/-- Non-vacuity witness for Theorem 3.4 (2) over $\mathbb{F}_{2^6}$ with $q = 4 \equiv 1 \pmod 3$
($m = 2, k = 1, s = 2$). -/
theorem exists_isPermutation_permPolyF1_galoisField_two_six :
    ∃ a ∈ unitCircle (GaloisField 2 (3 * 2)) ((2 ^ 2) ^ 2 + 2 ^ 2 + 1),
      a ≠ 1 ∧ (permPolyF1 2 1 2 a).IsPermutation := by
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 2 (by decide : 0 < 2)
  have hval : padicValNat 3 1 ≤ padicValNat 3 2 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
    exact Nat.zero_le _
  refine ⟨a, ha, ha1, ?_⟩
  exact (isPermutation_permPolyF1_iff_of_odd (by decide) (by decide) (by decide)
    hval odd_one ha).mpr ⟨ha1, by decide⟩

end Witnesses

end Papers.arxiv_2407_12688
