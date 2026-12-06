module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kruchinin, Maria Y. Perminova,
   "Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan
   and Harmonic Numbers", arXiv:2406.02937, https://arxiv.org/abs/2406.02937. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02937.CatalanGeneratingFunctions
public import Papers.arxiv_2406_02937.HarmonicGeneratingFunctions

/-!
# Multisection Generating Functions for Generalized Fibonacci, Lucas, Catalan, and Harmonic Numbers

This module formalizes Subsection 4.1 and Section 5 (lines 583–744) of Vladimir V. Kruchinin and
Maria Y. Perminova, *"Identities and Generating Functions of Products of Generalized Fibonacci
numbers, Catalan and Harmonic Numbers"* (`arXiv:2406.02937v1`):

* **Proposition 8** (`\label{MsecFib}`, `main.tex:586-612`): the rational generating series
  equation for generalized Fibonacci multisections $F_{a,b}(m n + j)$ ($0 \le j \le m$):
  $$\left(1 - L_{a,b}(m) X + (-b)^m X^2\right) \sum_{n=0}^\infty F_{a,b}(m n + j) X^n =
    F_{a,b}(j) + (-b)^j F_{a,b}(m - j) X.$$
* Equation (12) (`\label{MsecLuc}`, `main.tex:614-618`): the rational generating series equation
  for generalized Lucas multisections $L_{a,b}(m n + j)$ ($0 \le j \le m$):
  $$\left(1 - L_{a,b}(m) X + (-b)^m X^2\right) \sum_{n=0}^\infty L_{a,b}(m n + j) X^n =
    L_{a,b}(j) - (-b)^j L_{a,b}(m - j) X.$$
* The $j = 0$ reparametrization $F_{a,b}(m n) = F_{a,b}(m) F_{L_{a,b}(m), -(-b)^m}(n)$
  (`main.tex:620`) and the Pell bisection ($m = 2$, `main.tex:622-632`) and Jacobsthal trisection
  ($m = 3$, `main.tex:633-643`) generating function specializations.
* The general multisection basis decompositions (`main.tex:644-683`)
  $$F_{a,b}(m n + j) =
    F_{a,b}(j) F_{L(m), -(-b)^m}(n + 1) + (-b)^j F_{a,b}(m - j) F_{L(m), -(-b)^m}(n),$$
  $$L_{a,b}(m n + j) =
    L_{a,b}(j) F_{L(m), -(-b)^m}(n + 1) - (-b)^j L_{a,b}(m - j) F_{L(m), -(-b)^m}(n),$$
  and all four resulting product generating series identities for $H(n) F_{a,b}(m n + j)$,
  $C(n) F_{a,b}(m n + j)$, $H(n) L_{a,b}(m n + j)$, and $C(n) L_{a,b}(m n + j)$
  (`main.tex:665-683, 734-743`), together with Examples 1–4 (`main.tex:684-700`).
-/

public section

namespace Papers.arxiv_2406_02937

open PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Proposition 8 and Equation (12): Multisection generating series (`main.tex:586-618`) -/

/-- Formal power series $Q_F(X) = \sum_{n=0}^\infty F_{a,b}(m n + j) X^n$ for the $(m, j)$
multisection of generalized Fibonacci numbers (`main.tex:587-591, 727`). -/
def multisectionGenFibSeries (a b : R) (m j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ genFib a b (m * n + j)

/-- Unapplied definitional unfolding for `multisectionGenFibSeries`. -/
theorem multisectionGenFibSeries_def (a b : R) (m j : ℕ) :
    multisectionGenFibSeries a b m j =
      PowerSeries.mk fun n ↦ genFib a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] Q_F(X) = F_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_multisectionGenFibSeries (a b : R) (m j n : ℕ) :
    PowerSeries.coeff n (multisectionGenFibSeries a b m j) = genFib a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient $[X^0] Q_F(X) = F_{a,b}(j)$. -/
@[simp]
theorem constantCoeff_multisectionGenFibSeries (a b : R) (m j : ℕ) :
    PowerSeries.constantCoeff (multisectionGenFibSeries a b m j) = genFib a b j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_multisectionGenFibSeries,
    mul_zero, zero_add]

/-- **Proposition 8** (`\label{MsecFib}`, `main.tex:586-612`):
for all $a, b \in R$ and $j \le m$, the multisection generating series
$Q_F(X) = \sum_{n=0}^\infty F_{a,b}(m n + j) X^n$ satisfies
$$\left(1 - L_{a,b}(m) X + (-b)^m X^2\right) Q_F(X) =
  F_{a,b}(j) + (-b)^j F_{a,b}(m - j) X.$$ -/
theorem one_sub_mul_multisectionGenFibSeries (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    (1 - C (genLucas a b m) * X + C ((-b) ^ m) * X ^ 2) *
        multisectionGenFibSeries a b m j =
      C (genFib a b j) + C ((-b) ^ j * genFib a b (m - j)) * X := by
  ext n
  rcases n with _ | _ | k
  · simp [add_mul, sub_mul]
  · rw [add_mul, sub_mul, map_add, map_sub, one_mul, coeff_multisectionGenFibSeries,
      zero_add, mul_one,
      mul_assoc (C (genLucas a b m)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenFibSeries, mul_zero, zero_add,
      mul_assoc (C ((-b) ^ m)), sq X, mul_assoc X, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      map_add, PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      genFib_add_eq_genLucas_mul_add a b hjm]
    ring
  · rw [add_mul, sub_mul, map_add, map_sub, one_mul, coeff_multisectionGenFibSeries,
      mul_assoc (C (genLucas a b m)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenFibSeries, mul_assoc (C ((-b) ^ m)), sq X, mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenFibSeries, genFib_mul_add_two_add, map_add,
      PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-- Special case $j = 0$ of Proposition 8 (`main.tex:600-602`):
$$\left(1 - L_{a,b}(m) X + (-b)^m X^2\right) \sum_{n=0}^\infty F_{a,b}(m n) X^n =
  F_{a,b}(m) X.$$ -/
theorem one_sub_mul_multisectionGenFibSeries_zero (a b : R) (m : ℕ) :
    (1 - C (genLucas a b m) * X + C ((-b) ^ m) * X ^ 2) *
        multisectionGenFibSeries a b m 0 =
      C (genFib a b m) * X := by
  have h := one_sub_mul_multisectionGenFibSeries a b (Nat.zero_le m)
  simpa using h

/-- Multiple-angle recurrence for generalized Lucas numbers $L_{a,b}(m n + j)$:
for all $m, n, j \in \mathbb{N}$,
$$L_{a,b}(m (n + 2) + j) =
  L_{a,b}(m) L_{a,b}(m (n + 1) + j) - (-b)^m L_{a,b}(m n + j).$$ -/
theorem genLucas_mul_add_two_add (a b : R) (m n j : ℕ) :
    genLucas a b (m * (n + 2) + j) =
      genLucas a b m * genLucas a b (m * (n + 1) + j) - (-b) ^ m * genLucas a b (m * n + j) := by
  have hle : m ≤ m * (n + 1) + j := by
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * (n + 1) := Nat.mul_le_mul_left m (by omega)
      _ ≤ m * (n + 1) + j := Nat.le_add_right _ _
  have h := genLucas_add_eq_genLucas_mul_sub a b hle
  have h1 : (m * (n + 1) + j) + m = m * (n + 2) + j := by ring
  have h2 : m * (n + 1) + j - m = m * n + j := by
    rw [show m * (n + 1) + j = (m * n + j) + m by ring, Nat.add_sub_cancel]
  rw [h1, h2] at h
  linear_combination h

/-- Formal power series $Q_L(X) = \sum_{n=0}^\infty L_{a,b}(m n + j) X^n$ for the $(m, j)$
multisection of generalized Lucas numbers (Equation (12),
`main.tex:614-618, 731`). -/
def multisectionGenLucasSeries (a b : R) (m j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ genLucas a b (m * n + j)

/-- Unapplied definitional unfolding for `multisectionGenLucasSeries`. -/
theorem multisectionGenLucasSeries_def (a b : R) (m j : ℕ) :
    multisectionGenLucasSeries a b m j =
      PowerSeries.mk fun n ↦ genLucas a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] Q_L(X) = L_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_multisectionGenLucasSeries (a b : R) (m j n : ℕ) :
    PowerSeries.coeff n (multisectionGenLucasSeries a b m j) = genLucas a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient $[X^0] Q_L(X) = L_{a,b}(j)$. -/
@[simp]
theorem constantCoeff_multisectionGenLucasSeries (a b : R) (m j : ℕ) :
    PowerSeries.constantCoeff (multisectionGenLucasSeries a b m j) = genLucas a b j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_multisectionGenLucasSeries,
    mul_zero, zero_add]

/-- Rational generating function equation for generalized Lucas multisections
(Equation (12), `main.tex:614-618`):
for all $a, b \in R$ and $j \le m$,
$$\left(1 - L_{a,b}(m) X + (-b)^m X^2\right) Q_L(X) =
  L_{a,b}(j) - (-b)^j L_{a,b}(m - j) X.$$ -/
theorem one_sub_mul_multisectionGenLucasSeries (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    (1 - C (genLucas a b m) * X + C ((-b) ^ m) * X ^ 2) *
        multisectionGenLucasSeries a b m j =
      C (genLucas a b j) - C ((-b) ^ j * genLucas a b (m - j)) * X := by
  ext n
  rcases n with _ | _ | k
  · simp [add_mul, sub_mul]
  · rw [add_mul, sub_mul, map_add, map_sub, one_mul, coeff_multisectionGenLucasSeries,
      zero_add, mul_one,
      mul_assoc (C (genLucas a b m)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenLucasSeries, mul_zero, zero_add,
      mul_assoc (C ((-b) ^ m)), sq X, mul_assoc X, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      map_sub, PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      genLucas_add_eq_genLucas_mul_sub a b hjm]
    ring
  · rw [add_mul, sub_mul, map_add, map_sub, one_mul, coeff_multisectionGenLucasSeries,
      mul_assoc (C (genLucas a b m)), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenLucasSeries, mul_assoc (C ((-b) ^ m)), sq X, mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_multisectionGenLucasSeries, genLucas_mul_add_two_add, map_sub,
      PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-! ### Multisection reparametrization at $j = 0$ and general $j \le m$ (`main.tex:620-683`) -/

/-- Reparametrization of the $j = 0$ multisection $F_{a,b}(m n)$ as a scalar multiple of the
generalized Fibonacci sequence with parameters $a' = L_{a,b}(m)$ and $b' = -(-b)^m$
(`main.tex:620`):
$$F_{a,b}(m n) = F_{a,b}(m) F_{L_{a,b}(m), -(-b)^m}(n).$$ -/
theorem genFib_mul_eq_mul_genFib (a b : R) (m n : ℕ) :
    genFib a b (m * n) = genFib a b m * genFib (genLucas a b m) (-((-b) ^ m)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec := genFib_mul_add_two_add a b m k 0
    rw [add_zero, add_zero, add_zero] at hrec
    rw [hrec, genFib_add_two, ih1, ih0]
    ring

/-- Power series form of the $j = 0$ multisection reparametrization (`main.tex:620`):
$$\sum_{n=0}^\infty F_{a,b}(m n) X^n = F_{a,b}(m) F_{L_{a,b}(m), -(-b)^m}(X).$$ -/
theorem multisectionGenFibSeries_zero_eq (a b : R) (m : ℕ) :
    multisectionGenFibSeries a b m 0 =
      C (genFib a b m) * genFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  ext n
  rw [coeff_multisectionGenFibSeries, add_zero, PowerSeries.coeff_C_mul, coeff_genFibSeries,
    genFib_mul_eq_mul_genFib]

/-- Proposition 4 specialized to multisection indices (`main.tex:646`):
for $j \le m$,
$$F_{a,b}(m n + j) F_{a,b}(m) - F_{a,b}(j) F_{a,b}(m (n + 1)) =
  (-1)^j b^j F_{a,b}(m n) F_{a,b}(m - j).$$ -/
theorem genFib_mul_add_mul_sub (a b : R) (n : ℕ) {m j : ℕ} (hjm : j ≤ m) :
    genFib a b (m * n + j) * genFib a b m - genFib a b j * genFib a b (m * (n + 1)) =
      (-1) ^ j * b ^ j * genFib a b (m * n) * genFib a b (m - j) := by
  have h := genFib_add_mul_sub_genFib_mul_add a b (m * n) hjm
  rwa [show m * n + m = m * (n + 1) by ring] at h

/-- **General Fibonacci multisection decomposition** (`main.tex:605, 650`):
for all $a, b \in R$, $n \in \mathbb{N}$, and $j \le m$,
$$F_{a,b}(m n + j) =
  F_{a,b}(j) F_{L_{a,b}(m), -(-b)^m}(n + 1) +
    (-b)^j F_{a,b}(m - j) F_{L_{a,b}(m), -(-b)^m}(n).$$ -/
theorem genFib_mul_add_eq_multisection_basis (a b : R) (n : ℕ) {m j : ℕ} (hjm : j ≤ m) :
    genFib a b (m * n + j) =
      genFib a b j * genFib (genLucas a b m) (-((-b) ^ m)) (n + 1) +
        (-b) ^ j * genFib a b (m - j) * genFib (genLucas a b m) (-((-b) ^ m)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [mul_one, genFib_two, genFib_one, mul_one, mul_comm (genFib a b j),
      genFib_add_eq_genLucas_mul_add a b hjm]
  | more k ih0 ih1 =>
    have hrec := genFib_mul_add_two_add a b m k j
    have hF1 := genFib_add_two (genLucas a b m) (-((-b) ^ m)) k
    have hF2 := genFib_add_two (genLucas a b m) (-((-b) ^ m)) (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hF1 ih1
    rw [show k + 1 + 2 = k + 3 by omega, show k + 2 + 1 = k + 3 by omega] at hF2 ⊢
    linear_combination hrec + genLucas a b m * ih1 - (-b) ^ m * ih0 -
      genFib a b j * hF2 - (-b) ^ j * genFib a b (m - j) * hF1

/-- **General Lucas multisection decomposition** (`main.tex:674-683`):
for all $a, b \in R$, $n \in \mathbb{N}$, and $j \le m$,
$$L_{a,b}(m n + j) =
  L_{a,b}(j) F_{L_{a,b}(m), -(-b)^m}(n + 1) -
    (-b)^j L_{a,b}(m - j) F_{L_{a,b}(m), -(-b)^m}(n).$$ -/
theorem genLucas_mul_add_eq_multisection_basis (a b : R) (n : ℕ) {m j : ℕ} (hjm : j ≤ m) :
    genLucas a b (m * n + j) =
      genLucas a b j * genFib (genLucas a b m) (-((-b) ^ m)) (n + 1) -
        (-b) ^ j * genLucas a b (m - j) * genFib (genLucas a b m) (-((-b) ^ m)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [mul_one, genFib_two, genFib_one, mul_one, mul_comm (genLucas a b j),
      genLucas_add_eq_genLucas_mul_sub a b hjm]
  | more k ih0 ih1 =>
    have hrec := genLucas_mul_add_two_add a b m k j
    have hF1 := genFib_add_two (genLucas a b m) (-((-b) ^ m)) k
    have hF2 := genFib_add_two (genLucas a b m) (-((-b) ^ m)) (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hF1 ih1
    rw [show k + 1 + 2 = k + 3 by omega, show k + 2 + 1 = k + 3 by omega] at hF2 ⊢
    linear_combination hrec + genLucas a b m * ih1 - (-b) ^ m * ih0 -
      genLucas a b j * hF2 + (-b) ^ j * genLucas a b (m - j) * hF1

/-! ### Multisection product generating functions with Catalan numbers (`main.tex:670, 682`) -/

/-- Formal power series $\sum_{n=0}^\infty C(n) F_{a,b}(m n + j) X^n$ for the product of Catalan
numbers and the $(m, j)$ multisection of generalized Fibonacci numbers (`main.tex:670, 738`). -/
def catMultisectionGenFibSeries (a b : R) (m j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (catalan n : R) * genFib a b (m * n + j)

/-- Unapplied definitional unfolding for `catMultisectionGenFibSeries`. -/
theorem catMultisectionGenFibSeries_def (a b : R) (m j : ℕ) :
    catMultisectionGenFibSeries a b m j =
      PowerSeries.mk fun n ↦ (catalan n : R) * genFib a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] = C(n) F_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_catMultisectionGenFibSeries (a b : R) (m j n : ℕ) :
    PowerSeries.coeff n (catMultisectionGenFibSeries a b m j) =
      (catalan n : R) * genFib a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Generating function decomposition for $C(n) F_{a,b}(m n + j)$ (`main.tex:670, 738`):
for $j \le m$,
$$\sum_{n=0}^\infty C(n) F_{a,b}(m n + j) X^n =
  F_{a,b}(j) V_1\left(X, L_{a,b}(m), -(-b)^m\right) +
    (-b)^j F_{a,b}(m - j) V_3\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem catMultisectionGenFibSeries_eq (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    catMultisectionGenFibSeries a b m j =
      C (genFib a b j) * catGenFibSuccSeries (genLucas a b m) (-((-b) ^ m)) +
        C ((-b) ^ j * genFib a b (m - j)) *
          catGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  ext n
  rw [coeff_catMultisectionGenFibSeries, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_catGenFibSuccSeries, coeff_catGenFibSeries,
    genFib_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- Special case $j = 0$ of `catMultisectionGenFibSeries_eq` (`main.tex:620`):
$$\sum_{n=0}^\infty C(n) F_{a,b}(m n) X^n =
  F_{a,b}(m) V_3\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem catMultisectionGenFibSeries_zero_eq (a b : R) (m : ℕ) :
    catMultisectionGenFibSeries a b m 0 =
      C (genFib a b m) * catGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  have h := catMultisectionGenFibSeries_eq a b (Nat.zero_le m)
  simpa using h

/-- Formal power series $\sum_{n=0}^\infty C(n) L_{a,b}(m n + j) X^n$ for the product of Catalan
numbers and the $(m, j)$ multisection of generalized Lucas numbers (`main.tex:682, 742`). -/
def catMultisectionGenLucasSeries (a b : R) (m j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (catalan n : R) * genLucas a b (m * n + j)

/-- Unapplied definitional unfolding for `catMultisectionGenLucasSeries`. -/
theorem catMultisectionGenLucasSeries_def (a b : R) (m j : ℕ) :
    catMultisectionGenLucasSeries a b m j =
      PowerSeries.mk fun n ↦ (catalan n : R) * genLucas a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] = C(n) L_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_catMultisectionGenLucasSeries (a b : R) (m j n : ℕ) :
    PowerSeries.coeff n (catMultisectionGenLucasSeries a b m j) =
      (catalan n : R) * genLucas a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Generating function decomposition for $C(n) L_{a,b}(m n + j)$ (`main.tex:682, 742`):
for $j \le m$,
$$\sum_{n=0}^\infty C(n) L_{a,b}(m n + j) X^n =
  L_{a,b}(j) V_1\left(X, L_{a,b}(m), -(-b)^m\right) -
    (-b)^j L_{a,b}(m - j) V_3\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem catMultisectionGenLucasSeries_eq (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    catMultisectionGenLucasSeries a b m j =
      C (genLucas a b j) * catGenFibSuccSeries (genLucas a b m) (-((-b) ^ m)) -
        C ((-b) ^ j * genLucas a b (m - j)) *
          catGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  ext n
  rw [coeff_catMultisectionGenLucasSeries, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_catGenFibSuccSeries, coeff_catGenFibSeries,
    genLucas_mul_add_eq_multisection_basis a b n hjm]
  ring

/-! ### Concrete Catalan and multisection examples (`main.tex:622-643, 690-700`) -/

/-- Pell bisection generating function (`main.tex:622-632`, $a = 2, b = 1, m = 2, j = 0$):
with $F_{2,1}(2) = 2$, $L_{2,1}(2) = 6$, and $(-1)^2 = 1$,
$$(1 - 6 X + X^2) \sum_{n=0}^\infty P_{2 n} X^n = 2 X.$$ -/
theorem pell_bisection_genFibSeries_eq :
    (1 - C (6 : R) * X + X ^ 2) * multisectionGenFibSeries (2 : R) 1 2 0 = C (2 : R) * X := by
  have h := one_sub_mul_multisectionGenFibSeries_zero (2 : R) 1 2
  have hL2 : genLucas (2 : R) 1 2 = 6 := by
    rw [genLucas_two]
    ring
  have hF2 : genFib (2 : R) 1 2 = 2 := genFib_two (2 : R) 1
  rw [hL2, hF2] at h
  simpa using h

/-- Disproof of the literal sign $-X^2$ (in place of $+X^2 = -(-1) X^2$) in the unnumbered Pell
bisection display `main.tex:624`: at $X^3$, $[X^3]\left((1 - 6 X - X^2) \sum P_{2 n} X^n\right) =
P_6 - 6 P_4 - P_2 = 70 - 72 - 2 = -4 \ne 0 = [X^3](2 X)$. -/
theorem not_pell_bisection_genFibSeries_sub_X_sq :
    (1 - C (6 : ℤ) * X - X ^ 2) * multisectionGenFibSeries (2 : ℤ) 1 2 0 ≠ C (2 : ℤ) * X := by
  intro h
  have h2 := pell_bisection_genFibSeries_eq (R := ℤ)
  have hdiff : (2 * X ^ 2) * multisectionGenFibSeries (2 : ℤ) 1 2 0 = 0 := by
    linear_combination h2 - h
  have hc3 := congrArg (PowerSeries.coeff 3) hdiff
  rw [show (2 : ℤ⟦X⟧) * X ^ 2 * multisectionGenFibSeries (2 : ℤ) 1 2 0 =
      C (2 : ℤ) * (X * (X * multisectionGenFibSeries (2 : ℤ) 1 2 0)) by
        rw [map_ofNat, sq]; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    coeff_multisectionGenFibSeries, mul_one, add_zero, genFib_two, map_zero] at hc3
  norm_num at hc3

/-- Pell bisection with Catalan numbers (`main.tex:631`):
$$C(n) P_{2 n} = [X^n] \left(2 V_3(X, 6, -1)\right).$$ -/
theorem pell_bisection_catalan_eq :
    catMultisectionGenFibSeries (2 : R) 1 2 0 = C (2 : R) * catGenFibSeries (6 : R) (-1) := by
  have h := catMultisectionGenFibSeries_zero_eq (2 : R) 1 2
  have hL2 : genLucas (2 : R) 1 2 = 6 := by
    rw [genLucas_two]
    ring
  have hF2 : genFib (2 : R) 1 2 = 2 := genFib_two (2 : R) 1
  rw [hL2, hF2, show -((-(1 : R)) ^ 2) = -1 by ring] at h
  exact h

/-- Jacobsthal trisection generating function (`main.tex:633-636`, $a = 1, b = 2, m = 3, j = 0$):
$$(1 - 7 X - 8 X^2) \sum_{n=0}^\infty J_{3 n} X^n = 3 X.$$ -/
theorem jacobsthal_trisection_genFibSeries_eq :
    (1 - C (7 : R) * X - C (8 : R) * X ^ 2) * multisectionGenFibSeries (1 : R) 2 3 0 =
      C (3 : R) * X := by
  have h := one_sub_mul_multisectionGenFibSeries_zero (1 : R) 2 3
  have hL3 : genLucas (1 : R) 2 3 = 7 := by
    rw [genLucas_three]
    ring
  have hF3 : genFib (1 : R) 2 3 = 3 := by
    rw [genFib_three]
    ring
  have hb3 : (-(2 : R)) ^ 3 = -8 := by ring
  rw [hL3, hF3, hb3, map_neg, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- Jacobsthal trisection with Catalan numbers (`main.tex:642`):
$$C(n) J_{3 n} = [X^n] \left(3 V_3(X, 7, 8)\right).$$ -/
theorem jacobsthal_trisection_catalan_eq :
    catMultisectionGenFibSeries (1 : R) 2 3 0 = C (3 : R) * catGenFibSeries (7 : R) 8 := by
  have h := catMultisectionGenFibSeries_zero_eq (1 : R) 2 3
  have hL3 : genLucas (1 : R) 2 3 = 7 := by
    rw [genLucas_three]
    ring
  have hF3 : genFib (1 : R) 2 3 = 3 := by
    rw [genFib_three]
    ring
  rw [hL3, hF3, show -((-(2 : R)) ^ 3) = 8 by ring] at h
  exact h

/-- Example 2 in Subsection 4.1 (`main.tex:690-692`, OEIS A010892, $a = 1, b = -1, m = 4, j = 1$):
since $F_{1,-1}(1) = 1$, $F_{1,-1}(3) = 0$, $L_{1,-1}(4) = -1$, and $-(-(-1))^4 = -1$,
$$\sum_{n=0}^\infty C(n) F_{1,-1}(4 n + 1) X^n = V_1(X, -1, -1).$$ -/
theorem example2_catMultisectionGenFibSeries_eq :
    catMultisectionGenFibSeries (1 : R) (-1) 4 1 = catGenFibSuccSeries (-1 : R) (-1) := by
  have h := catMultisectionGenFibSeries_eq (1 : R) (-1) (m := 4) (j := 1) (by omega)
  have hL4 : genLucas (1 : R) (-1) 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, genLucas_add_two, genLucas_three, genLucas_two]
    ring
  have hF3 : genFib (1 : R) (-1) 3 = 0 := by
    rw [genFib_three]
    ring
  rw [hL4, show (4 : ℕ) - 1 = 3 by rfl, hF3, genFib_one,
    show -((-(-1 : R)) ^ 4) = -1 by ring] at h
  simpa using h

/-- Example 4 in Subsection 4.1 (`main.tex:698-700`, OEIS A002249, $a = 1, b = -2, m = 3, j = 1$):
since $L_{1,-2}(1) = 1$, $L_{1,-2}(2) = -3$, $L_{1,-2}(3) = -5$, and $-(-(-2))^3 = -8$,
$$\sum_{n=0}^\infty C(n) L_{1,-2}(3 n + 1) X^n =
  V_1(X, -5, -8) + 6 V_3(X, -5, -8).$$ -/
theorem example4_catMultisectionGenLucasSeries_eq :
    catMultisectionGenLucasSeries (1 : R) (-2) 3 1 =
      catGenFibSuccSeries (-5 : R) (-8) + C (6 : R) * catGenFibSeries (-5 : R) (-8) := by
  have h := catMultisectionGenLucasSeries_eq (1 : R) (-2) (m := 3) (j := 1) (by omega)
  have hL3 : genLucas (1 : R) (-2) 3 = -5 := by
    rw [genLucas_three]
    ring
  have hL2 : genLucas (1 : R) (-2) 2 = -3 := by
    rw [genLucas_two]
    ring
  rw [hL3, show (3 : ℕ) - 1 = 2 by rfl, hL2, genLucas_one, map_one, one_mul,
    show -((-(-2 : R)) ^ 3) = -8 by ring,
    show (-(-2 : R)) ^ 1 * (-3 : R) = -6 by ring,
    map_neg, neg_mul, sub_neg_eq_add] at h
  exact h

end CommRing

/-! ### Multisection product generating functions with harmonic numbers (`main.tex:657-679`) -/

section Field

variable {K : Type*} [Field K]

/-- Formal power series $\sum_{n=0}^\infty H(n) F_{a,b}(m n + j) X^n$ for the product of harmonic
numbers and the $(m, j)$ multisection of generalized Fibonacci numbers (`main.tex:666, 736`). -/
def harmMultisectionGenFibSeries (a b : K) (m j : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (m * n + j)

/-- Unapplied definitional unfolding for `harmMultisectionGenFibSeries`. -/
theorem harmMultisectionGenFibSeries_def (a b : K) (m j : ℕ) :
    harmMultisectionGenFibSeries a b m j =
      PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] = H(n) F_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_harmMultisectionGenFibSeries (a b : K) (m j n : ℕ) :
    PowerSeries.coeff n (harmMultisectionGenFibSeries a b m j) =
      (harmonic n : K) * genFib a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Generating function decomposition for $H(n) F_{a,b}(m n + j)$ (`main.tex:666, 736`):
for $j \le m$,
$$\sum_{n=0}^\infty H(n) F_{a,b}(m n + j) X^n =
  F_{a,b}(j) U_4\left(X, L_{a,b}(m), -(-b)^m\right) +
    (-b)^j F_{a,b}(m - j) U_5\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem harmMultisectionGenFibSeries_eq (a b : K) {m j : ℕ} (hjm : j ≤ m) :
    harmMultisectionGenFibSeries a b m j =
      C (genFib a b j) * harmGenFibSuccSeries (genLucas a b m) (-((-b) ^ m)) +
        C ((-b) ^ j * genFib a b (m - j)) *
          harmGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  ext n
  rw [coeff_harmMultisectionGenFibSeries, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_harmGenFibSuccSeries, coeff_harmGenFibSeries,
    genFib_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- Special case $j = 0$ of `harmMultisectionGenFibSeries_eq` (`main.tex:620, 662`):
$$\sum_{n=0}^\infty H(n) F_{a,b}(m n) X^n =
  F_{a,b}(m) U_5\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem harmMultisectionGenFibSeries_zero_eq (a b : K) (m : ℕ) :
    harmMultisectionGenFibSeries a b m 0 =
      C (genFib a b m) * harmGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  have h := harmMultisectionGenFibSeries_eq a b (Nat.zero_le m)
  simpa using h

/-- Formal power series $\sum_{n=0}^\infty H(n) F_{a,b}(m (n + 1)) X^n =
F_{a,b}(m) U_4(X, L_{a,b}(m), -(-b)^m)$ (`main.tex:658`). -/
theorem harmMultisectionGenFibSeries_self_eq (a b : K) (m : ℕ) :
    harmMultisectionGenFibSeries a b m m =
      C (genFib a b m) * harmGenFibSuccSeries (genLucas a b m) (-((-b) ^ m)) := by
  have h := harmMultisectionGenFibSeries_eq a b (le_refl m)
  simpa using h

/-- Formal power series $\sum_{n=0}^\infty H(n) L_{a,b}(m n + j) X^n$ for the product of harmonic
numbers and the $(m, j)$ multisection of generalized Lucas numbers (`main.tex:678, 740`). -/
def harmMultisectionGenLucasSeries (a b : K) (m j : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (harmonic n : K) * genLucas a b (m * n + j)

/-- Unapplied definitional unfolding for `harmMultisectionGenLucasSeries`. -/
theorem harmMultisectionGenLucasSeries_def (a b : K) (m j : ℕ) :
    harmMultisectionGenLucasSeries a b m j =
      PowerSeries.mk fun n ↦ (harmonic n : K) * genLucas a b (m * n + j) := by rfl

/-- Coefficient extraction $[X^n] = H(n) L_{a,b}(m n + j)$. -/
@[simp]
theorem coeff_harmMultisectionGenLucasSeries (a b : K) (m j n : ℕ) :
    PowerSeries.coeff n (harmMultisectionGenLucasSeries a b m j) =
      (harmonic n : K) * genLucas a b (m * n + j) :=
  PowerSeries.coeff_mk n _

/-- Generating function decomposition for $H(n) L_{a,b}(m n + j)$ (`main.tex:678, 740`):
for $j \le m$,
$$\sum_{n=0}^\infty H(n) L_{a,b}(m n + j) X^n =
  L_{a,b}(j) U_4\left(X, L_{a,b}(m), -(-b)^m\right) -
    (-b)^j L_{a,b}(m - j) U_5\left(X, L_{a,b}(m), -(-b)^m\right).$$ -/
theorem harmMultisectionGenLucasSeries_eq (a b : K) {m j : ℕ} (hjm : j ≤ m) :
    harmMultisectionGenLucasSeries a b m j =
      C (genLucas a b j) * harmGenFibSuccSeries (genLucas a b m) (-((-b) ^ m)) -
        C ((-b) ^ j * genLucas a b (m - j)) *
          harmGenFibSeries (genLucas a b m) (-((-b) ^ m)) := by
  ext n
  rw [coeff_harmMultisectionGenLucasSeries, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_harmGenFibSuccSeries, coeff_harmGenFibSeries,
    genLucas_mul_add_eq_multisection_basis a b n hjm]
  ring

/-- Pell bisection with harmonic numbers (`main.tex:628`):
$$H(n) P_{2 n} = [X^n] \left(2 U_5(X, 6, -1)\right).$$ -/
theorem pell_bisection_harmonic_eq :
    harmMultisectionGenFibSeries (2 : K) 1 2 0 = C (2 : K) * harmGenFibSeries (6 : K) (-1) := by
  have h := harmMultisectionGenFibSeries_zero_eq (2 : K) 1 2
  have hL2 : genLucas (2 : K) 1 2 = 6 := by
    rw [genLucas_two]
    ring
  have hF2 : genFib (2 : K) 1 2 = 2 := genFib_two (2 : K) 1
  rw [hL2, hF2, show -((-(1 : K)) ^ 2) = -1 by ring] at h
  exact h

/-- Jacobsthal trisection with harmonic numbers (`main.tex:639`):
$$H(n) J_{3 n} = [X^n] \left(3 U_5(X, 7, 8)\right).$$ -/
theorem jacobsthal_trisection_harmonic_eq :
    harmMultisectionGenFibSeries (1 : K) 2 3 0 = C (3 : K) * harmGenFibSeries (7 : K) 8 := by
  have h := harmMultisectionGenFibSeries_zero_eq (1 : K) 2 3
  have hL3 : genLucas (1 : K) 2 3 = 7 := by
    rw [genLucas_three]
    ring
  have hF3 : genFib (1 : K) 2 3 = 3 := by
    rw [genFib_three]
    ring
  rw [hL3, hF3, show -((-(2 : K)) ^ 3) = 8 by ring] at h
  exact h

/-- Example 1 in Subsection 4.1 (`main.tex:685-689`, Jacobsthal numbers $a = 1, b = 2, m = 4,
j = 3$): since $F_{1,2}(3) = 3$, $F_{1,2}(1) = 1$, $L_{1,2}(4) = 17$, and $-(-2)^4 = -16$,
$$\sum_{n=0}^\infty H(n) F_{1,2}(4 n + 3) X^n =
  3 U_4(X, 17, -16) - 8 U_5(X, 17, -16).$$ -/
theorem example1_harmMultisectionGenFibSeries_eq :
    harmMultisectionGenFibSeries (1 : K) 2 4 3 =
      C (3 : K) * harmGenFibSuccSeries (17 : K) (-16) -
        C (8 : K) * harmGenFibSeries (17 : K) (-16) := by
  have h := harmMultisectionGenFibSeries_eq (1 : K) 2 (m := 4) (j := 3) (by omega)
  have hL4 : genLucas (1 : K) 2 4 = 17 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, genLucas_add_two, genLucas_three, genLucas_two]
    ring
  have hF3 : genFib (1 : K) 2 3 = 3 := by
    rw [genFib_three]
    ring
  rw [hL4, hF3, show (4 : ℕ) - 3 = 1 by rfl, genFib_one,
    show -((-(2 : K)) ^ 4) = -16 by ring,
    show (-(2 : K)) ^ 3 * 1 = -8 by ring,
    map_neg, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- Example 3 in Subsection 4.1 (`main.tex:693-697`, Jacobsthal–Lucas numbers OEIS A014551,
$a = 1, b = 2, m = 2, j = 0$): since $L_{1,2}(0) = 2$, $L_{1,2}(2) = 5$, and $-(-2)^2 = -4$,
$$\sum_{n=0}^\infty H(n) L_{1,2}(2 n) X^n =
  2 U_4(X, 5, -4) - 5 U_5(X, 5, -4).$$ -/
theorem example3_harmMultisectionGenLucasSeries_eq :
    harmMultisectionGenLucasSeries (1 : K) 2 2 0 =
      C (2 : K) * harmGenFibSuccSeries (5 : K) (-4) -
        C (5 : K) * harmGenFibSeries (5 : K) (-4) := by
  have h := harmMultisectionGenLucasSeries_eq (1 : K) 2 (m := 2) (j := 0) (by omega)
  have hL2 : genLucas (1 : K) 2 2 = 5 := by
    rw [genLucas_two]
    ring
  rw [Nat.sub_zero, hL2, genLucas_zero,
    show -((-(2 : K)) ^ 2) = -4 by ring,
    show (-(2 : K)) ^ 0 * 5 = 5 by ring] at h
  exact h

end Field

end Papers.arxiv_2406_02937
