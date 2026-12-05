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

public import Papers.arxiv_2407_12688.Preliminaries

/-!
# Cubic Local-Method Reduction and the Six Polynomial Classes $f_1, \dots, f_6$

This module develops the cubic ($n = 3$) Wu–Yuan local-method reduction and defines the six
polynomial families $f_1, \dots, f_6$ (Section 3 and Table 2) from Sartaj Ul Hasan and Ramandeep
Kaur, *Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`):

1. **Cubic local-method determinants and criterion (`cubicD1`, `det_cubicD1`, `det_cubicD2`,
   `localMethodPoly_cubic_eq`, `isPermutation_cubicLocalMethod_iff`)**: explicit $3 \times 3$
   determinant formulas for $D_1$ and $D_2$ at twist triple $(a, b, 1)$, unit weights, and
   exponents $(1, 1, s)$, and specialization of Wu–Yuan's permutation criterion to
   `GaloisField p (3 * m)`.
2. **The six polynomial classes (`linPartF1`–`linPartF6`, `permPolyF1`–`permPolyF6`,
   `permPolyF1_eq_localMethodPoly`–`permPolyF6_eq_localMethodPoly`)**: definitions, evaluation and
   linearized APIs, and exact local-method decompositions of all six families $f_1, \dots, f_6$.

## Main declarations

* `Papers.arxiv_2407_12688.cubicD1`, `Papers.arxiv_2407_12688.localMethodD1_cubic_eq`,
  `Papers.arxiv_2407_12688.det_cubicD1`, `Papers.arxiv_2407_12688.det_cubicD2`,
  `Papers.arxiv_2407_12688.localMethodPoly_cubic_eq`,
  `Papers.arxiv_2407_12688.isPermutation_cubicLocalMethod_iff`.
* `Papers.arxiv_2407_12688.linPartF1`–`Papers.arxiv_2407_12688.linPartF6`,
  `Papers.arxiv_2407_12688.permPolyF1`–`Papers.arxiv_2407_12688.permPolyF6`,
  `Papers.arxiv_2407_12688.permPolyF1_eq_localMethodPoly`–
  `Papers.arxiv_2407_12688.permPolyF6_eq_localMethodPoly`.

## Source correspondence

* `main.tex` (`\label{L22}`,
  `\label{T31}`–`\label{T36}`, and Table `\ref{T2}`): `cubicD1`, `localMethodD1_cubic_eq`,
  `localMethodD1_cubic_eq_one`, `cubicD1_apply`, `det_cubicD1`, `det_cubicD1_of_one`,
  `det_cubicD2`, `localMethodPoly_cubic_eq`, `isPermutation_cubicLocalMethod_iff`,
  `permPolyF1_eq_localMethodPoly`–`permPolyF6_eq_localMethodPoly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Cubic Local-Method Determinants and Permutation Criterion -/

section CubicLocalMethod

/-- The $s$-independent $3 \times 3$ first Wu–Yuan structure matrix
`FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, 1]` associated to the cubic twist triple
$(a, b, 1)$ and unit weights. -/
def cubicD1 {R : Type*} [CommRing R] (q : ℕ) (a b : R) : Matrix (Fin 3) (Fin 3) R :=
  FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, 1]

/-- Definitional unfolding of `cubicD1`. -/
theorem cubicD1_def {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    cubicD1 q a b = FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, 1] := by
  rfl

/-- Since the third twist parameter is $1$, `FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s]`
is independent of $s$ and equals `cubicD1 q a b`. -/
@[simp]
theorem localMethodD1_cubic_eq {R : Type*} [CommRing R] (q s : ℕ) (a b : R) :
    FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s] = cubicD1 q a b := by
  ext r i
  rw [cubicD1_def, FiniteField.localMethodD1_apply, FiniteField.localMethodD1_apply]
  fin_cases i <;> simp

/-- In particular, `FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s]` equals its specialization
at $s = 1$. -/
theorem localMethodD1_cubic_eq_one {R : Type*} [CommRing R] (q s : ℕ) (a b : R) :
    FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s] =
      FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, 1] := by
  simp

/-- Entrywise evaluation of `cubicD1`. -/
@[simp, grind =]
theorem cubicD1_apply {R : Type*} [CommRing R] (q : ℕ) (a b : R) (r i : Fin 3) :
    cubicD1 q a b r i = (![a, b, 1] i) ^ (∑ j ∈ Finset.Icc 1 (r : ℕ), q ^ j) := by
  rw [cubicD1_def, FiniteField.localMethodD1_apply]
  fin_cases i <;> simp

/-- Explicit $3 \times 3$ determinant formula for `FiniteField.localMethodD1` at $(a, b, 1)$:
$\det D_1 = (a^q - 1)(b^{q + q^2} - 1) - (b^q - 1)(a^{q + q^2} - 1)$. -/
theorem det_cubicD1 {R : Type*} [CommRing R] (q s : ℕ) (a b : R) :
    (FiniteField.localMethodD1 q 3 ![a, b, 1] 1 ![1, 1, s]).det =
      (a ^ q - 1) * (b ^ (q + q ^ 2) - 1) - (b ^ q - 1) * (a ^ (q + q ^ 2) - 1) := by
  have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by rfl
  have hIcc1 : ∑ j ∈ Finset.Icc 1 1, q ^ j = q := by simp
  have hIcc2 : ∑ j ∈ Finset.Icc 1 2, q ^ j = q + q ^ 2 := by
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
  rw [Matrix.det_fin_three]
  simp only [FiniteField.localMethodD1_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Pi.one_apply, ite_self, one_pow, one_mul, hIcc0, Finset.sum_empty, mul_zero, pow_zero,
    hIcc1, hIcc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Determinant of `cubicD1 q a b`. -/
theorem det_cubicD1_of_one {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    (cubicD1 q a b).det =
      (a ^ q - 1) * (b ^ (q + q ^ 2) - 1) - (b ^ q - 1) * (a ^ (q + q ^ 2) - 1) := by
  simpa only [localMethodD1_cubic_eq] using det_cubicD1 q 1 a b

/-- Explicit $3 \times 3$ determinant formula for `FiniteField.localMethodD2` at $(a, b, 1)$:
$\det D_2 = (a - 1)(b^{1 + q^2} - 1) - (b - 1)(a^{1 + q^2} - 1)$. -/
theorem det_cubicD2 {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    (FiniteField.localMethodD2 q 3 ![a, b, 1]).det =
      (a - 1) * (b ^ (1 + q ^ 2) - 1) - (b - 1) * (a ^ (1 + q ^ 2) - 1) := by
  rw [Matrix.det_fin_three]
  simp only [FiniteField.localMethodD2_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    FiniteField.localTraceCoeff_zero, FiniteField.localTraceCoeff_one,
    FiniteField.localTraceCoeff_three_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow]
  ring

/-- Over any commutative ring $R$, the cubic local-method polynomial associated to twist triple
$(a, b, 1)$, unit weights, and exponents $(1, 1, s)$ expands as
$2 X^{q^2} + (a + b) X^q + (a^{1 + q^2} + b^{1 + q^2}) X + A_1(X)^s$. -/
theorem localMethodPoly_cubic_eq {R : Type*} [CommRing R] (q s : ℕ) (a b : R) :
    FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s] =
      2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X +
        (FiniteField.localTracePoly q 3 1) ^ s := by
  rw [FiniteField.localMethodPoly_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Pi.one_apply, ite_self, map_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, pow_one, FiniteField.localTracePoly_three q a,
    FiniteField.localTracePoly_three q b, map_add]
  ring

/-- **Cubic specialization of Wu–Yuan's permutation criterion**: for $0 < m$, $0 < s$, and
$a, b \in \mu_{q^2 + q + 1} \subseteq \mathbb{F}_{q^3}$ ($q = p^m$),
`FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]` permutes `GaloisField p (3 * m)`
if and only if $\gcd(s, p^m - 1) = 1$, $\det D_1 \neq 0$, and $\det D_2 \neq 0$. -/
theorem isPermutation_cubicLocalMethod_iff {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation ↔
      s.Coprime (p ^ m - 1) ∧
        (FiniteField.localMethodD1 (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).det ≠ 0 ∧
        (FiniteField.localMethodD2 (p ^ m) 3 ![a, b, 1]).det ≠ 0 := by
  have hsum : ∑ k ∈ Finset.range 3, (p ^ m) ^ k = (p ^ m) ^ 2 + p ^ m + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have ha_vec : ∀ i : Fin 3,
      ![a, b, 1] i ∈ unitCircle (GaloisField p (3 * m)) (∑ k ∈ Finset.range 3, (p ^ m) ^ k) := by
    intro i
    rw [hsum]
    fin_cases i
    · exact ha
    · exact hb
    · exact one_mem_unitCircle _
  have hexps : ∀ i : Fin 3, 0 < (![1, 1, s] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i
    · exact zero_lt_one
    · exact zero_lt_one
    · exact hs
  rw [isPermutation_localMethodPoly_galoisField_iff hm (by decide : 1 < 3) ha_vec hexps,
    Fin.prod_univ_three, Matrix.det_mul, mul_ne_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul]

end CubicLocalMethod

/-! ### 2. The Six Polynomial Classes $f_1, \dots, f_6$ -/

section SixClasses

private lemma isQLinearized_cubic_trinomial {R : Type*} [Semiring R] (q : ℕ) (c₂ c₁ c₀ : R) :
    (C c₂ * X ^ (q ^ 2) + C c₁ * X ^ q + C c₀ * X).IsQLinearized q :=
  ((Polynomial.IsQLinearized.C_mul_X_pow q 2 c₂).add
    (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 c₁)).add
    (Polynomial.IsQLinearized.C_mul_X q c₀)

private lemma isQLinearized_two_mul_cubic_trinomial {R : Type*} [Semiring R] (q : ℕ) (c₁ c₀ : R) :
    (2 * X ^ (q ^ 2) + C c₁ * X ^ q + C c₀ * X).IsQLinearized q := by
  simpa only [map_ofNat] using isQLinearized_cubic_trinomial q (2 : R) c₁ c₀

/-- The linearized part $L_1(X) = (a + a^{2^k}) X^{2^m} + (a^{1 + 2^{2m}} + a^{2^k(1 + 2^{2m})}) X$
of the first cubic trace-plus-linearized family $f_1(X)$ over $\mathbb{F}_{2^{3m}}$. -/
noncomputable def linPartF1 (m k : ℕ) (a : GaloisField 2 (3 * m)) : (GaloisField 2 (3 * m))[X] :=
  C (a + a ^ (2 ^ k)) * X ^ (2 ^ m) +
    C (a ^ (1 + (2 ^ m) ^ 2) + a ^ (2 ^ k * (1 + (2 ^ m) ^ 2))) * X

/-- Definitional unfolding of `linPartF1`. -/
theorem linPartF1_def (m k : ℕ) (a : GaloisField 2 (3 * m)) :
    linPartF1 m k a =
      C (a + a ^ (2 ^ k)) * X ^ (2 ^ m) +
        C (a ^ (1 + (2 ^ m) ^ 2) + a ^ (2 ^ k * (1 + (2 ^ m) ^ 2))) * X := by rfl

/-- Evaluating `linPartF1` at $x \in \mathbb{F}_{2^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF1 (m k : ℕ) (a x : GaloisField 2 (3 * m)) :
    (linPartF1 m k a).eval x =
      (a + a ^ (2 ^ k)) * x ^ (2 ^ m) +
        (a ^ (1 + (2 ^ m) ^ 2) + a ^ (2 ^ k * (1 + (2 ^ m) ^ 2))) * x := by simp [linPartF1_def]

/-- `linPartF1 m k a` is $(2^m)$-linearized. -/
theorem isQLinearized_linPartF1 (m k : ℕ) (a : GaloisField 2 (3 * m)) :
    (linPartF1 m k a).IsQLinearized (2 ^ m) := by
  rw [linPartF1_def]
  exact Polynomial.IsQLinearized.add
    (by simpa only [pow_one] using
      Polynomial.IsQLinearized.C_mul_X_pow (2 ^ m) 1 (a + a ^ (2 ^ k)))
    (Polynomial.IsQLinearized.C_mul_X (2 ^ m) _)

/-- `linPartF1 m k a` is $2$-linearized. -/
theorem isQLinearized_two_linPartF1 (m k : ℕ) (a : GaloisField 2 (3 * m)) :
    (linPartF1 m k a).IsQLinearized 2 :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF1 m k a)

/-- The first cubic polynomial family $f_1(X) = L_1(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{2^{3m}}$. -/
noncomputable def permPolyF1 (m k s : ℕ) (a : GaloisField 2 (3 * m)) :
    (GaloisField 2 (3 * m))[X] :=
  linPartF1 m k a + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF1`. -/
theorem permPolyF1_def (m k s : ℕ) (a : GaloisField 2 (3 * m)) :
    permPolyF1 m k s a =
      linPartF1 m k a + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF1` at $x \in \mathbb{F}_{2^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF1 (m k s : ℕ) (a x : GaloisField 2 (3 * m)) :
    (permPolyF1 m k s a).eval x =
      (linPartF1 m k a).eval x +
        ((relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)).eval x) ^ s := by simp [permPolyF1_def]

/-- For $0 < m$, `permPolyF1 m k s a` coincides with the cubic local-method polynomial
`FiniteField.localMethodPoly (2 ^ m) 3 ![a, a ^ (2 ^ k), 1] 1 ![1, 1, s]`. -/
theorem permPolyF1_eq_localMethodPoly {m : ℕ} (hm : 0 < m) (k s : ℕ)
    (a : GaloisField 2 (3 * m)) :
    permPolyF1 m k s a =
      FiniteField.localMethodPoly (2 ^ m) 3 ![a, a ^ (2 ^ k), 1] 1 ![1, 1, s] := by
  have htwo : (2 : (GaloisField 2 (3 * m))[X]) = 0 := CharP.cast_eq_zero _ 2
  rw [localMethodPoly_cubic_eq, htwo, zero_mul, zero_add, ← pow_mul a,
    ← relTracePoly_three_mul_eq_localTracePoly_one _ 2 hm, ← linPartF1_def, permPolyF1_def]

/-- The linearized part $L_2(X) = 2 X^{q^2} + (a + a^q) X^q + (a^{1 + q^2} + a^{1 + q}) X$
($q = p^m$) of the second cubic polynomial family $f_2(X)$ over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def linPartF2 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (p ^ m)) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + p ^ m)) * X

/-- Definitional unfolding of `linPartF2`. -/
theorem linPartF2_def (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    linPartF2 p m a =
      2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (p ^ m)) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + p ^ m)) * X := by rfl

/-- Evaluating `linPartF2` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF2 (p m : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (linPartF2 p m a).eval x =
      2 * x ^ ((p ^ m) ^ 2) + (a + a ^ (p ^ m)) * x ^ (p ^ m) +
        (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + p ^ m)) * x := by simp [linPartF2_def]

/-- `linPartF2 p m a` is $(p^m)$-linearized. -/
theorem isQLinearized_linPartF2 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF2 p m a).IsQLinearized (p ^ m) :=
  isQLinearized_two_mul_cubic_trinomial (p ^ m) _ _

/-- `linPartF2 p m a` is $p$-linearized. -/
theorem isQLinearized_prime_linPartF2 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF2 p m a).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF2 p m a)

/-- The second cubic polynomial family $f_2(X) = L_2(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{p^{3m}}$. -/
noncomputable def permPolyF2 (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  linPartF2 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF2`. -/
theorem permPolyF2_def (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    permPolyF2 p m s a =
      linPartF2 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF2` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF2 (p m s : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (permPolyF2 p m s a).eval x =
      (linPartF2 p m a).eval x +
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by simp [permPolyF2_def]

/-- For $0 < m$ and $a \in \mu_{q^2 + q + 1}$ ($q = p^m$), `permPolyF2 p m s a` coincides with
`FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (p ^ m), 1] 1 ![1, 1, s]`. -/
theorem permPolyF2_eq_localMethodPoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s : ℕ)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    permPolyF2 p m s a =
      FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (p ^ m), 1] 1 ![1, 1, s] := by
  set q := p ^ m
  have hb : (a ^ q) ^ (1 + q ^ 2) = a ^ (1 + q) := by
    rw [← pow_mul, show q * (1 + q ^ 2) = q + q ^ 3 by ring, pow_add, pow_cube_eq_self ha,
      ← pow_succ, add_comm]
  rw [localMethodPoly_cubic_eq, hb, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm,
    ← linPartF2_def, permPolyF2_def]

/-- The linearized part $L_3(X) = 2 X^{q^2} + (a + a^{2 + q}) X^q + (a^{1 + q^2} + a^{2 + q^2}) X$
($q = p^m$) of the third cubic polynomial family $f_3(X)$ over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def linPartF3 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (2 + p ^ m)) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 + (p ^ m) ^ 2)) * X

/-- Definitional unfolding of `linPartF3`. -/
theorem linPartF3_def (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    linPartF3 p m a =
      2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (2 + p ^ m)) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 + (p ^ m) ^ 2)) * X := by rfl

/-- Evaluating `linPartF3` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF3 (p m : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (linPartF3 p m a).eval x =
      2 * x ^ ((p ^ m) ^ 2) + (a + a ^ (2 + p ^ m)) * x ^ (p ^ m) +
        (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 + (p ^ m) ^ 2)) * x := by simp [linPartF3_def]

/-- `linPartF3 p m a` is $(p^m)$-linearized. -/
theorem isQLinearized_linPartF3 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF3 p m a).IsQLinearized (p ^ m) :=
  isQLinearized_two_mul_cubic_trinomial (p ^ m) _ _

/-- `linPartF3 p m a` is $p$-linearized. -/
theorem isQLinearized_prime_linPartF3 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF3 p m a).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF3 p m a)

/-- The third cubic polynomial family $f_3(X) = L_3(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{p^{3m}}$. -/
noncomputable def permPolyF3 (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  linPartF3 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF3`. -/
theorem permPolyF3_def (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    permPolyF3 p m s a =
      linPartF3 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF3` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF3 (p m s : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (permPolyF3 p m s a).eval x =
      (linPartF3 p m a).eval x +
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by simp [permPolyF3_def]

/-- For $0 < m$ and $a \in \mu_{q^2 + q + 1}$ ($q = p^m$), `permPolyF3 p m s a` coincides with
`FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (2 + p ^ m), 1] 1 ![1, 1, s]`. -/
theorem permPolyF3_eq_localMethodPoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s : ℕ)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    permPolyF3 p m s a =
      FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (2 + p ^ m), 1] 1 ![1, 1, s] := by
  set q := p ^ m
  have hb : (a ^ (2 + q)) ^ (1 + q ^ 2) = a ^ (2 + q ^ 2) := by
    rw [← pow_mul, show (2 + q) * (1 + q ^ 2) = (2 + 2 * q ^ 2 + q) + q ^ 3 by ring, pow_add,
      pow_cube_eq_self ha, ← pow_succ,
      show 2 + 2 * q ^ 2 + q + 1 = (q ^ 2 + q + 1) + (2 + q ^ 2) by ring,
      pow_add, mem_unitCircle.mp ha, one_mul]
  rw [localMethodPoly_cubic_eq, hb, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm,
    ← linPartF3_def, permPolyF3_def]

/-- The linearized part
$L_4(X) = 2 X^{q^2} + (a + a^{2 + q^2}) X^q + (a^{1 + q^2} + a^{1 + 2 q^2}) X$ ($q = p^m$) of the
fourth cubic polynomial family $f_4(X)$ over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def linPartF4 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (2 + (p ^ m) ^ 2)) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + 2 * (p ^ m) ^ 2)) * X

/-- Definitional unfolding of `linPartF4`. -/
theorem linPartF4_def (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    linPartF4 p m a =
      2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (2 + (p ^ m) ^ 2)) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + 2 * (p ^ m) ^ 2)) * X := by rfl

/-- Evaluating `linPartF4` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF4 (p m : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (linPartF4 p m a).eval x =
      2 * x ^ ((p ^ m) ^ 2) + (a + a ^ (2 + (p ^ m) ^ 2)) * x ^ (p ^ m) +
        (a ^ (1 + (p ^ m) ^ 2) + a ^ (1 + 2 * (p ^ m) ^ 2)) * x := by simp [linPartF4_def]

/-- `linPartF4 p m a` is $(p^m)$-linearized. -/
theorem isQLinearized_linPartF4 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF4 p m a).IsQLinearized (p ^ m) :=
  isQLinearized_two_mul_cubic_trinomial (p ^ m) _ _

/-- `linPartF4 p m a` is $p$-linearized. -/
theorem isQLinearized_prime_linPartF4 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF4 p m a).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF4 p m a)

/-- The fourth cubic polynomial family $f_4(X) = L_4(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{p^{3m}}$. -/
noncomputable def permPolyF4 (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  linPartF4 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF4`. -/
theorem permPolyF4_def (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    permPolyF4 p m s a =
      linPartF4 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF4` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF4 (p m s : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (permPolyF4 p m s a).eval x =
      (linPartF4 p m a).eval x +
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by simp [permPolyF4_def]

/-- For $0 < m$ and $a \in \mu_{q^2 + q + 1}$ ($q = p^m$), `permPolyF4 p m s a` coincides with
`FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (2 + (p ^ m) ^ 2), 1] 1 ![1, 1, s]`. -/
theorem permPolyF4_eq_localMethodPoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s : ℕ)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    permPolyF4 p m s a =
      FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (2 + (p ^ m) ^ 2), 1] 1 ![1, 1, s] := by
  set q := p ^ m
  have hb : (a ^ (2 + q ^ 2)) ^ (1 + q ^ 2) = a ^ (1 + 2 * q ^ 2) := by
    rw [← pow_mul, show (2 + q ^ 2) * (1 + q ^ 2) = (2 + 3 * q ^ 2) + q ^ 3 * q by ring, pow_add,
      pow_mul, pow_cube_eq_self ha, ← pow_add,
      show (2 + 3 * q ^ 2) + q = (q ^ 2 + q + 1) + (1 + 2 * q ^ 2) by ring,
      pow_add, mem_unitCircle.mp ha, one_mul]
  rw [localMethodPoly_cubic_eq, hb, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm,
    ← linPartF4_def, permPolyF4_def]

/-- The linearized part
$L_5(X) = 2 X^{q^2} + (a + a^2) X^q + (a^{1 + q^2} + a^{2(1 + q^2)}) X$ ($q = p^m$) of the fifth
cubic polynomial family $f_5(X)$ over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def linPartF5 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ 2) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 * (1 + (p ^ m) ^ 2))) * X

/-- Definitional unfolding of `linPartF5`. -/
theorem linPartF5_def (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    linPartF5 p m a =
      2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ 2) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 * (1 + (p ^ m) ^ 2))) * X := by rfl

/-- Evaluating `linPartF5` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF5 (p m : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (linPartF5 p m a).eval x =
      2 * x ^ ((p ^ m) ^ 2) + (a + a ^ 2) * x ^ (p ^ m) +
        (a ^ (1 + (p ^ m) ^ 2) + a ^ (2 * (1 + (p ^ m) ^ 2))) * x := by simp [linPartF5_def]

/-- `linPartF5 p m a` is $(p^m)$-linearized. -/
theorem isQLinearized_linPartF5 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF5 p m a).IsQLinearized (p ^ m) :=
  isQLinearized_two_mul_cubic_trinomial (p ^ m) _ _

/-- `linPartF5 p m a` is $p$-linearized. -/
theorem isQLinearized_prime_linPartF5 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF5 p m a).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF5 p m a)

/-- The fifth cubic polynomial family $f_5(X) = L_5(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{p^{3m}}$. -/
noncomputable def permPolyF5 (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  linPartF5 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF5`. -/
theorem permPolyF5_def (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    permPolyF5 p m s a =
      linPartF5 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF5` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF5 (p m s : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (permPolyF5 p m s a).eval x =
      (linPartF5 p m a).eval x +
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by simp [permPolyF5_def]

/-- For $0 < m$, `permPolyF5 p m s a` coincides with
`FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ 2, 1] 1 ![1, 1, s]`. -/
theorem permPolyF5_eq_localMethodPoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s : ℕ)
    (a : GaloisField p (3 * m)) :
    permPolyF5 p m s a =
      FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ 2, 1] 1 ![1, 1, s] := by
  rw [localMethodPoly_cubic_eq, ← pow_mul a,
    ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm, ← linPartF5_def, permPolyF5_def]

/-- The linearized part $L_6(X) = 2 X^{q^2} + (a + a^{q + q^2}) X^q + (a^{1 + q^2} + a^q) X$
($q = p^m$) of the sixth cubic polynomial family $f_6(X)$ over $\mathbb{F}_{p^{3m}}$. -/
noncomputable def linPartF6 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (p ^ m + (p ^ m) ^ 2)) * X ^ (p ^ m) +
    C (a ^ (1 + (p ^ m) ^ 2) + a ^ (p ^ m)) * X

/-- Definitional unfolding of `linPartF6`. -/
theorem linPartF6_def (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    linPartF6 p m a =
      2 * X ^ ((p ^ m) ^ 2) + C (a + a ^ (p ^ m + (p ^ m) ^ 2)) * X ^ (p ^ m) +
        C (a ^ (1 + (p ^ m) ^ 2) + a ^ (p ^ m)) * X := by rfl

/-- Evaluating `linPartF6` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_linPartF6 (p m : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (linPartF6 p m a).eval x =
      2 * x ^ ((p ^ m) ^ 2) + (a + a ^ (p ^ m + (p ^ m) ^ 2)) * x ^ (p ^ m) +
        (a ^ (1 + (p ^ m) ^ 2) + a ^ (p ^ m)) * x := by simp [linPartF6_def]

/-- `linPartF6 p m a` is $(p^m)$-linearized. -/
theorem isQLinearized_linPartF6 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF6 p m a).IsQLinearized (p ^ m) :=
  isQLinearized_two_mul_cubic_trinomial (p ^ m) _ _

/-- `linPartF6 p m a` is $p$-linearized. -/
theorem isQLinearized_prime_linPartF6 (p m : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (linPartF6 p m a).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_linPartF6 p m a)

/-- The sixth cubic polynomial family $f_6(X) = L_6(X) + \mathrm{Tr}_m^{3m}(X)^s$ over
$\mathbb{F}_{p^{3m}}$. -/
noncomputable def permPolyF6 (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    (GaloisField p (3 * m))[X] :=
  linPartF6 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s

/-- Definitional unfolding of `permPolyF6`. -/
theorem permPolyF6_def (p m s : ℕ) [Fact p.Prime] (a : GaloisField p (3 * m)) :
    permPolyF6 p m s a =
      linPartF6 p m a + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s := by rfl

/-- Evaluating `permPolyF6` at $x \in \mathbb{F}_{p^{3m}}$. -/
@[simp, grind =]
theorem eval_permPolyF6 (p m s : ℕ) [Fact p.Prime] (a x : GaloisField p (3 * m)) :
    (permPolyF6 p m s a).eval x =
      (linPartF6 p m a).eval x +
        ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s := by simp [permPolyF6_def]

/-- For $0 < m$ and $a \in \mu_{q^2 + q + 1}$ ($q = p^m$), `permPolyF6 p m s a` coincides with
`FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (p ^ m + (p ^ m) ^ 2), 1] 1 ![1, 1, s]`. -/
theorem permPolyF6_eq_localMethodPoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s : ℕ)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) :
    permPolyF6 p m s a =
      FiniteField.localMethodPoly (p ^ m) 3 ![a, a ^ (p ^ m + (p ^ m) ^ 2), 1] 1 ![1, 1, s] := by
  have hb : (a ^ (p ^ m + (p ^ m) ^ 2)) ^ (1 + (p ^ m) ^ 2) = a ^ (p ^ m) := by
    rw [← inv_eq_pow_add_sq ha, inv_pow, pow_one_add_sq_eq_inv_pow ha, inv_inv]
  rw [localMethodPoly_cubic_eq, hb, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm,
    ← linPartF6_def, permPolyF6_def]

end SixClasses

end Papers.arxiv_2407_12688
