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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2406_02937.ConvolutionIdentity

/-!
# Generating Functions for Products of Generalized Fibonacci and Catalan Numbers

This module formalizes Section 4 (lines 480–582) of Vladimir V. Kruchinin and Maria Y. Perminova,
*"Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and
Harmonic Numbers"* (`arXiv:2406.02937v1`):

* Catalan self-convolution $\sum_{i=0}^n C(i) C(n - i) = C(n + 1)$ (`seqConv_catalan`,
  `main.tex:491`) and the Catalan-Fibonacci-Lucas convolution identity (Equation (8),
  `main.tex:486-488`):
  $$C(n + 1) F_{a,b}(n + 2 m) =
    \sum_{i=0}^n C(i) L_{a,b}(i + m) C(n - i) F_{a,b}(n - i + m).$$
* Formal power series $V_1(X, a, b)$, $V_2(X, a, b)$, $V_3(X, a, b)$, and $V_4(X, a, b, j)$ in
  $R\llbracket X \rrbracket$ (`main.tex:494-581`).
* **Corollary 6** (`\label{LGF1}`, `main.tex:505-529`): the power series functional equation
  $V_1 = 1 + X V_1 V_2$ and the nested radical closed-form identity
  $V_2(x, a, b) = \frac{1}{x} \left(1 - \frac{1}{V_1(x, a, b)}\right)$.
* **Corollary 7** (`main.tex:531-558`): the linear relation $V_2 = a V_1 + 2 b V_3$ and the
  nested radical closed-form derivation
  $V_3(x, a, b) = \frac{1}{2 b} \left(V_2(x, a, b) - a V_1(x, a, b)\right)$.
* Concrete specializations of $V_3(x, a, b)$ to Fibonacci-Catalan ($a = 1, b = 1, x = 1 / 8$,
  OEIS A119694, `main.tex:560-568`) and Pell-Catalan ($a = 2, b = 1, x = 1 / 16$, OEIS A372216,
  `main.tex:569-576`) numbers, and Equation (10) (`main.tex:577-581`) for $V_4(X, a, b, j)$.
-/

public section

namespace Papers.arxiv_2406_02937

open Finset PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Catalan-Fibonacci-Lucas convolution (`\label{LCatId}`, `main.tex:480-500`) -/

/-- Catalan self-convolution identity (`main.tex:491`):
$$\sum_{i=0}^n C(i) C(n - i) = C(n + 1).$$ -/
@[simp]
theorem seqConv_catalan (n : ℕ) :
    seqConv (fun i ↦ (catalan i : R)) n = (catalan (n + 1) : R) := by
  rw [seqConv_def]
  norm_cast
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (n - i))]

/-- Catalan-Fibonacci-Lucas convolution identity (Equation (8),
`main.tex:486-488`):
$$C(n + 1) F_{a,b}(n + 2 m) =
  \sum_{i=0}^n C(i) L_{a,b}(i + m) C(n - i) F_{a,b}(n - i + m).$$ -/
theorem catalan_succ_mul_genFib_add_two_mul (a b : R) (m n : ℕ) :
    (catalan (n + 1) : R) * genFib a b (n + 2 * m) =
      ∑ i ∈ range (n + 1),
        (catalan i : R) * genLucas a b (i + m) * (catalan (n - i) : R) *
          genFib a b (n - i + m) := by
  have h := seqConv_mul_genFib a b (fun i ↦ (catalan i : R)) 1 m n
  simpa using h

/-- Specialization of Equation (8) to $m = 1$ (`main.tex:519`, used in the proof of Corollary 6):
$$C(n + 1) F_{a,b}(n + 2) =
  \sum_{i=0}^n C(i) L_{a,b}(i + 1) C(n - i) F_{a,b}(n - i + 1).$$ -/
theorem catalan_succ_mul_genFib_add_two (a b : R) (n : ℕ) :
    (catalan (n + 1) : R) * genFib a b (n + 2) =
      ∑ i ∈ range (n + 1),
        (catalan i : R) * genLucas a b (i + 1) * (catalan (n - i) : R) *
          genFib a b (n - i + 1) := by
  simpa using catalan_succ_mul_genFib_add_two_mul a b 1 n

/-! ### Formal power series $V_1, V_2, V_3, V_4$ (`main.tex:494-581`) -/

/-- Formal power series $V_1(X, a, b) = \sum_{n=0}^\infty C(n) F_{a,b}(n + 1) X^n$
(`main.tex:495`, where $p(n) = [X^n] \frac{1}{1 - a X - b X^2} = F_{a,b}(n + 1)$). -/
def catGenFibSuccSeries (a b : R) : R⟦X⟧ :=
  weightedGenFibSeries a b (fun n ↦ (catalan n : R)) 1 1

/-- Unapplied definitional unfolding for `catGenFibSuccSeries`. -/
theorem catGenFibSuccSeries_def (a b : R) :
    catGenFibSuccSeries a b =
      weightedGenFibSeries a b (fun n ↦ (catalan n : R)) 1 1 := by rfl

/-- Coefficient extraction $[X^n] V_1(X, a, b) = C(n) F_{a,b}(n + 1)$. -/
@[simp]
theorem coeff_catGenFibSuccSeries (a b : R) (n : ℕ) :
    PowerSeries.coeff n (catGenFibSuccSeries a b) =
      (catalan n : R) * genFib a b (n + 1) := by
  simp [catGenFibSuccSeries_def]

/-- Constant coefficient $[X^0] V_1(X, a, b) = 1$. -/
@[simp]
theorem constantCoeff_catGenFibSuccSeries (a b : R) :
    PowerSeries.constantCoeff (catGenFibSuccSeries a b) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catGenFibSuccSeries]
  simp

/-- Formal power series $V_2(X, a, b) = \sum_{n=0}^\infty C(n) L_{a,b}(n + 1) X^n$
(`main.tex:503`). -/
def catGenLucasSuccSeries (a b : R) : R⟦X⟧ :=
  weightedGenLucasSeries a b (fun n ↦ (catalan n : R)) 1 1

/-- Unapplied definitional unfolding for `catGenLucasSuccSeries`. -/
theorem catGenLucasSuccSeries_def (a b : R) :
    catGenLucasSuccSeries a b =
      weightedGenLucasSeries a b (fun n ↦ (catalan n : R)) 1 1 := by rfl

/-- Coefficient extraction $[X^n] V_2(X, a, b) = C(n) L_{a,b}(n + 1)$. -/
@[simp]
theorem coeff_catGenLucasSuccSeries (a b : R) (n : ℕ) :
    PowerSeries.coeff n (catGenLucasSuccSeries a b) =
      (catalan n : R) * genLucas a b (n + 1) := by
  simp [catGenLucasSuccSeries_def]

/-- Constant coefficient $[X^0] V_2(X, a, b) = a$. -/
@[simp]
theorem constantCoeff_catGenLucasSuccSeries (a b : R) :
    PowerSeries.constantCoeff (catGenLucasSuccSeries a b) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catGenLucasSuccSeries]
  simp

/-- **Corollary 6** (formal power series functional equation, `main.tex:523`):
$$V_1(X, a, b) = 1 + X V_1(X, a, b) V_2(X, a, b).$$ -/
theorem catGenFibSuccSeries_eq_one_add_X_mul (a b : R) :
    catGenFibSuccSeries a b =
      1 + X * (catGenFibSuccSeries a b * catGenLucasSuccSeries a b) := by
  have hmul := convGenFibSeries_eq_mul a b (fun n ↦ (catalan n : R)) 1 1
  rw [← catGenFibSuccSeries_def, ← catGenLucasSuccSeries_def] at hmul
  rw [← hmul]
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_catGenFibSuccSeries, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ by omega, zero_add, PowerSeries.coeff_succ_X_mul,
      coeff_convGenFibSeries, seqConv_catalan, one_mul,
      show m + 2 * 1 = m + 1 + 1 by omega]

/-- Formal power series $V_3(X, a, b) = \sum_{n=0}^\infty C(n) F_{a,b}(n) X^n$
(`main.tex:533-539`). -/
def catGenFibSeries (a b : R) : R⟦X⟧ :=
  weightedGenFibSeries a b (fun n ↦ (catalan n : R)) 1 0

/-- Unapplied definitional unfolding for `catGenFibSeries`. -/
theorem catGenFibSeries_def (a b : R) :
    catGenFibSeries a b =
      weightedGenFibSeries a b (fun n ↦ (catalan n : R)) 1 0 := by rfl

/-- Coefficient extraction $[X^n] V_3(X, a, b) = C(n) F_{a,b}(n)$. -/
@[simp]
theorem coeff_catGenFibSeries (a b : R) (n : ℕ) :
    PowerSeries.coeff n (catGenFibSeries a b) = (catalan n : R) * genFib a b n := by
  simp [catGenFibSeries_def]

/-- Constant coefficient $[X^0] V_3(X, a, b) = 0$. -/
@[simp]
theorem constantCoeff_catGenFibSeries (a b : R) :
    PowerSeries.constantCoeff (catGenFibSeries a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catGenFibSeries]
  simp

/-- Term-by-term decomposition $C(n) L_{a,b}(n + 1) = a C(n) F_{a,b}(n + 1) + 2 b C(n) F_{a,b}(n)$
(`main.tex:548`, in the proof of Corollary 7). -/
theorem catalan_mul_genLucas_succ (a b : R) (n : ℕ) :
    (catalan n : R) * genLucas a b (n + 1) =
      a * ((catalan n : R) * genFib a b (n + 1)) +
        2 * b * ((catalan n : R) * genFib a b n) := by
  rw [genLucas_succ_eq_mul_genFib_add]
  ring

/-- **Corollary 7** (formal power series linear relation, `main.tex:551`):
$$V_2(X, a, b) = a V_1(X, a, b) + 2 b V_3(X, a, b).$$ -/
theorem catGenLucasSuccSeries_eq_add (a b : R) :
    catGenLucasSuccSeries a b =
      C a * catGenFibSuccSeries a b + C (2 * b) * catGenFibSeries a b := by
  ext n
  rw [coeff_catGenLucasSuccSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_catGenFibSuccSeries, coeff_catGenFibSeries, catalan_mul_genLucas_succ]

/-- Shifted product decomposition (`main.tex:577-581`):
$$C(n) F_{a,b}(n + j + 1) =
  F_{a,b}(j + 1) C(n) F_{a,b}(n + 1) + b F_{a,b}(j) C(n) F_{a,b}(n).$$ -/
theorem catalan_mul_genFib_add_succ (a b : R) (n j : ℕ) :
    (catalan n : R) * genFib a b (n + j + 1) =
      genFib a b (j + 1) * ((catalan n : R) * genFib a b (n + 1)) +
        b * genFib a b j * ((catalan n : R) * genFib a b n) := by
  have h := genFib_succ_add a b j n
  rw [show j + 1 + n = n + j + 1 by omega] at h
  rw [h]
  ring

/-- Formal power series $V_4(X, a, b, j) = \sum_{n=0}^\infty C(n) F_{a,b}(n + j + 1) X^n$
(`main.tex:577-581`). -/
def catGenFibShiftSeries (a b : R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (catalan n : R) * genFib a b (n + j + 1)

/-- Unapplied definitional unfolding for `catGenFibShiftSeries`. -/
theorem catGenFibShiftSeries_def (a b : R) (j : ℕ) :
    catGenFibShiftSeries a b j =
      PowerSeries.mk fun n ↦ (catalan n : R) * genFib a b (n + j + 1) := by rfl

/-- Coefficient extraction $[X^n] V_4(X, a, b, j) = C(n) F_{a,b}(n + j + 1)$. -/
@[simp]
theorem coeff_catGenFibShiftSeries (a b : R) (j n : ℕ) :
    PowerSeries.coeff n (catGenFibShiftSeries a b j) =
      (catalan n : R) * genFib a b (n + j + 1) :=
  PowerSeries.coeff_mk n _

/-- Generating function decomposition for $C(n) F_{a,b}(n + j + 1)$ (Equation (10),
`main.tex:580`):
$$V_4(X, a, b, j) = F_{a,b}(j + 1) V_1(X, a, b) + b F_{a,b}(j) V_3(X, a, b).$$ -/
theorem catGenFibShiftSeries_eq (a b : R) (j : ℕ) :
    catGenFibShiftSeries a b j =
      C (genFib a b (j + 1)) * catGenFibSuccSeries a b +
        C (b * genFib a b j) * catGenFibSeries a b := by
  ext n
  rw [coeff_catGenFibShiftSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_catGenFibSuccSeries, coeff_catGenFibSeries, catalan_mul_genFib_add_succ]

end CommRing

/-! ### Division form over fields (`main.tex:555`) -/

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Division form of Corollary 7 in $K\llbracket X \rrbracket$ (`main.tex:555`) when $b \ne 0$:
$$V_3(X, a, b) = \frac{1}{2 b} \left(V_2(X, a, b) - a V_1(X, a, b)\right).$$ -/
theorem catGenFibSeries_eq_sub_div (a : K) {b : K} (hb : b ≠ 0) :
    catGenFibSeries a b =
      C (1 / (2 * b)) * (catGenLucasSuccSeries a b - C a * catGenFibSuccSeries a b) := by
  have h2b : (2 : K) * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [catGenLucasSuccSeries_eq_add, add_sub_cancel_left, ← mul_assoc, ← map_mul,
    one_div_mul_cancel h2b, map_one, one_mul]

end Field

/-! ### Real nested-radical closed-form functions $V_1, V_2, V_3$ (`main.tex:494-576`) -/

section RealClosedForms

/-- Barry–Mwafise nested radical closed form for $V_1(x, a, b)$ (Equation (9),
`main.tex:495`):
$$V_1(x, a, b) =
  \frac{1}{x} \sqrt{\frac{1 - 2 a x - \sqrt{1 - 4 a x - 16 b x^2}}{2 (a^2 + 4 b)}}.$$ -/
noncomputable def V1ClosedForm (x a b : ℝ) : ℝ :=
  (1 / x) *
    Real.sqrt ((1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) /
      (2 * (a ^ 2 + 4 * b)))

/-- Unapplied definitional unfolding for `V1ClosedForm`. -/
theorem V1ClosedForm_def (x a b : ℝ) :
    V1ClosedForm x a b =
      (1 / x) *
        Real.sqrt ((1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) /
          (2 * (a ^ 2 + 4 * b))) := by rfl

/-- Nested radical closed form for $V_2(x, a, b)$ (**Corollary 6**, Equation (10),
`main.tex:505-515`):
$$V_2(x, a, b) =
  \frac{1}{x} \left(1 - \sqrt{\frac{1 - 2 a x + \sqrt{1 - 4 a x - 16 b x^2}}{2}}\right).$$ -/
noncomputable def V2ClosedForm (x a b : ℝ) : ℝ :=
  (1 / x) *
    (1 - Real.sqrt ((1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / 2))

/-- Unapplied definitional unfolding for `V2ClosedForm`. -/
theorem V2ClosedForm_def (x a b : ℝ) :
    V2ClosedForm x a b =
      (1 / x) *
        (1 - Real.sqrt ((1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / 2)) := by
  rfl

/-- Nested radical closed form for $V_3(x, a, b)$ (**Corollary 7**, `main.tex:531-539`):
$$V_3(x, a, b) = \frac{1}{2 b x} \left(1 -
  \sqrt{\frac{2 b \sqrt{1 - 4 a x - 16 b x^2} + 4 a b x + 2 b + a^2}{4 b + a^2}}\right).$$ -/
noncomputable def V3ClosedForm (x a b : ℝ) : ℝ :=
  (1 / (2 * b * x)) *
    (1 - Real.sqrt
      ((2 * b * Real.sqrt (-16 * b * x ^ 2 - 4 * a * x + 1) + 4 * a * b * x + 2 * b + a ^ 2) /
        (4 * b + a ^ 2)))

/-- Unapplied definitional unfolding for `V3ClosedForm`. -/
theorem V3ClosedForm_def (x a b : ℝ) :
    V3ClosedForm x a b =
      (1 / (2 * b * x)) *
        (1 - Real.sqrt
          ((2 * b * Real.sqrt (-16 * b * x ^ 2 - 4 * a * x + 1) + 4 * a * b * x + 2 * b + a ^ 2) /
            (4 * b + a ^ 2))) := by rfl

/-- Conjugate radical product identity underlying Corollaries 6 and 7:
when $1 - 4 a x - 16 b x^2 \ge 0$,
$$\left(1 - 2 a x - \sqrt{1 - 4 a x - 16 b x^2}\right)
  \left(1 - 2 a x + \sqrt{1 - 4 a x - 16 b x^2}\right) = 4 (a^2 + 4 b) x^2.$$ -/
theorem radical_conj_mul (x a b : ℝ) (hΔ : 0 ≤ 1 - 4 * a * x - 16 * b * x ^ 2) :
    (1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) *
      (1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) =
      4 * (a ^ 2 + 4 * b) * x ^ 2 := by
  have hsq : Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) *
      Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) = 1 - 4 * a * x - 16 * b * x ^ 2 :=
    Real.mul_self_sqrt hΔ
  calc (1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) *
        (1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2))
    _ = (1 - 2 * a * x) ^ 2 -
          Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) *
            Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) := by ring
    _ = (1 - 2 * a * x) ^ 2 - (1 - 4 * a * x - 16 * b * x ^ 2) := by rw [hsq]
    _ = 4 * (a ^ 2 + 4 * b) * x ^ 2 := by ring

/-- Reciprocal identity for `V1ClosedForm` (`main.tex:512-528`):
for $x > 0$, $a^2 + 4 b > 0$, $1 - 4 a x - 16 b x^2 \ge 0$, and
$\sqrt{1 - 4 a x - 16 b x^2} \le 1 - 2 a x$,
$$V_1(x, a, b) \sqrt{\frac{1 - 2 a x + \sqrt{1 - 4 a x - 16 b x^2}}{2}} = 1.$$ -/
theorem V1ClosedForm_mul_sqrt_eq_one (x a b : ℝ) (hx : 0 < x) (hdisc : 0 < a ^ 2 + 4 * b)
    (hΔ : 0 ≤ 1 - 4 * a * x - 16 * b * x ^ 2)
    (hpos : Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) ≤ 1 - 2 * a * x) :
    V1ClosedForm x a b *
      Real.sqrt ((1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / 2) = 1 := by
  have h1 : 0 ≤ (1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) /
      (2 * (a ^ 2 + 4 * b)) :=
    div_nonneg (sub_nonneg.mpr hpos) (by linarith)
  rw [V1ClosedForm_def, mul_assoc, ← Real.sqrt_mul h1]
  have hprod :
      ((1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) /
          (2 * (a ^ 2 + 4 * b))) *
        ((1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / 2) =
      x ^ 2 := by
    rw [div_mul_div_comm, radical_conj_mul x a b hΔ]
    have hden : 2 * (a ^ 2 + 4 * b) * 2 = 4 * (a ^ 2 + 4 * b) := by ring
    rw [hden, mul_div_cancel_left₀ _ (by linarith)]
  rw [hprod, Real.sqrt_sq (le_of_lt hx), one_div_mul_cancel (ne_of_gt hx)]

/-- **Corollary 6** (`\label{LGF1}`, `main.tex:505-529`, closed-form reciprocal derivation):
for $x > 0$, $a^2 + 4 b > 0$, $1 - 4 a x - 16 b x^2 \ge 0$, and
$\sqrt{1 - 4 a x - 16 b x^2} \le 1 - 2 a x$,
$$V_2(x, a, b) = \frac{1}{x} \left(1 - \frac{1}{V_1(x, a, b)}\right).$$ -/
theorem V2ClosedForm_eq_one_sub_inv_V1ClosedForm (x a b : ℝ) (hx : 0 < x)
    (hdisc : 0 < a ^ 2 + 4 * b) (hΔ : 0 ≤ 1 - 4 * a * x - 16 * b * x ^ 2)
    (hpos : Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2) ≤ 1 - 2 * a * x) :
    V2ClosedForm x a b = (1 / x) * (1 - 1 / V1ClosedForm x a b) := by
  have hmul := V1ClosedForm_mul_sqrt_eq_one x a b hx hdisc hΔ hpos
  have hV1_ne : V1ClosedForm x a b ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hsqrt :
      Real.sqrt ((1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / 2) =
        1 / V1ClosedForm x a b := by
    rw [eq_div_iff hV1_ne, mul_comm]
    exact hmul
  rw [V2ClosedForm_def, hsqrt]

/-- **Corollary 7** (`main.tex:531-558`, closed-form radical derivation):
for $b \ne 0$, $a^2 + 4 b \ne 0$, $x > 0$, $1 - 4 a x - 16 b x^2 \ge 0$,
$1 - 2 a x + \Delta > 0$, and $(1 - 2 a x - \Delta) / (a^2 + 4 b) \ge 0$ (where
$\Delta = \sqrt{1 - 4 a x - 16 b x^2}$),
$$V_3(x, a, b) = \frac{1}{2 b} \left(V_2(x, a, b) - a V_1(x, a, b)\right).$$ -/
theorem V3ClosedForm_eq_sub_div (x a b : ℝ) (hb : b ≠ 0) (hdisc : a ^ 2 + 4 * b ≠ 0)
    (hx : 0 < x) (hΔ : 0 ≤ 1 - 4 * a * x - 16 * b * x ^ 2)
    (hA : 0 < 1 - 2 * a * x + Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2))
    (hB : 0 ≤ (1 - 2 * a * x - Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)) / (a ^ 2 + 4 * b)) :
    V3ClosedForm x a b = (1 / (2 * b)) * (V2ClosedForm x a b - a * V1ClosedForm x a b) := by
  let Δ := Real.sqrt (1 - 4 * a * x - 16 * b * x ^ 2)
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hA_pos : 0 < (1 - 2 * a * x + Δ) / 2 := by linarith
  have hB_nonneg : 0 ≤ (1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b)) := by
    rw [show (1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b)) =
        ((1 - 2 * a * x - Δ) / (a ^ 2 + 4 * b)) / 2 by field_simp [hdisc]]
    exact div_nonneg hB (by norm_num)
  let A : ℝ := Real.sqrt ((1 - 2 * a * x + Δ) / 2)
  let B : ℝ := Real.sqrt ((1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b)))
  have hA_sqrt_pos : 0 < A := Real.sqrt_pos.mpr hA_pos
  have hB_sqrt_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hAB : A * B = x := by
    dsimp [A, B]
    rw [← Real.sqrt_mul (le_of_lt hA_pos)]
    have h1 :
        ((1 - 2 * a * x + Δ) / 2) * ((1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b))) = x ^ 2 := by
      rw [div_mul_div_comm, mul_comm (1 - 2 * a * x + Δ), radical_conj_mul x a b hΔ]
      field_simp [hdisc]
      ring
    rw [h1, Real.sqrt_sq (le_of_lt hx)]
  have hsum_sq :
      (A + a * B) ^ 2 = (2 * b * Δ + 4 * a * b * x + 2 * b + a ^ 2) / (4 * b + a ^ 2) := by
    have hsqA : A ^ 2 = (1 - 2 * a * x + Δ) / 2 := Real.sq_sqrt (le_of_lt hA_pos)
    have hsqB : B ^ 2 = (1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b)) := Real.sq_sqrt hB_nonneg
    calc (A + a * B) ^ 2
      _ = A ^ 2 + a ^ 2 * B ^ 2 + 2 * (a * (A * B)) := by ring
      _ = (1 - 2 * a * x + Δ) / 2 + a ^ 2 * ((1 - 2 * a * x - Δ) / (2 * (a ^ 2 + 4 * b))) +
            2 * (a * x) := by rw [hsqA, hsqB, hAB]
      _ = (2 * b * Δ + 4 * a * b * x + 2 * b + a ^ 2) / (4 * b + a ^ 2) := by
            have hne : 4 * b + a ^ 2 ≠ 0 := by
              intro h0
              exact hdisc (by linarith)
            field_simp [hne, hdisc]
            ring
  have hsum_pos : 0 < A + a * B := by
    have hmul : A * (A + a * B) = (1 + Δ) / 2 := by
      calc A * (A + a * B)
        _ = A ^ 2 + a * (A * B) := by ring
        _ = (1 - 2 * a * x + Δ) / 2 + a * x := by rw [Real.sq_sqrt (le_of_lt hA_pos), hAB]
        _ = (1 + Δ) / 2 := by ring
    have hpos_prod : 0 < A * (A + a * B) := by linarith
    exact (mul_pos_iff_of_pos_left hA_sqrt_pos).mp hpos_prod
  have hsum_sqrt :
      Real.sqrt ((2 * b * Δ + 4 * a * b * x + 2 * b + a ^ 2) / (4 * b + a ^ 2)) = A + a * B := by
    rw [← hsum_sq, Real.sqrt_sq (le_of_lt hsum_pos)]
  rw [V3ClosedForm_def, V2ClosedForm_def, V1ClosedForm_def,
    show -16 * b * x ^ 2 - 4 * a * x + 1 = 1 - 4 * a * x - 16 * b * x ^ 2 by ring]
  change (1 / (2 * b * x)) *
      (1 - Real.sqrt ((2 * b * Δ + 4 * a * b * x + 2 * b + a ^ 2) / (4 * b + a ^ 2))) =
    (1 / (2 * b)) * ((1 / x) * (1 - A) - a * ((1 / x) * B))
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [hsum_sqrt]
  field_simp [h2b, hx.ne']
  ring

/-- Standard Fibonacci-Catalan ($a = 1, b = 1$) specialization of $V_3(x, 1, 1)$
(`main.tex:562-563`, OEIS A119694):
$$V_3(x, 1, 1) = \frac{1}{2 x} \left(1 -
  \frac{\sqrt{2 \sqrt{1 - 4 x - 16 x^2} + 4 x + 3}}{\sqrt{5}}\right).$$ -/
theorem V3ClosedForm_one_one (x : ℝ) :
    V3ClosedForm x 1 1 =
      (1 / (2 * x)) *
        (1 - Real.sqrt (2 * Real.sqrt (1 - 4 * x - 16 * x ^ 2) + 4 * x + 3) /
          Real.sqrt 5) := by
  rw [V3ClosedForm_def,
    show -16 * (1 : ℝ) * x ^ 2 - 4 * 1 * x + 1 = 1 - 4 * x - 16 * x ^ 2 by ring,
    show 2 * (1 : ℝ) * Real.sqrt (1 - 4 * x - 16 * x ^ 2) + 4 * 1 * 1 * x + 2 * 1 + 1 ^ 2 =
      2 * Real.sqrt (1 - 4 * x - 16 * x ^ 2) + 4 * x + 3 by ring,
    show (4 : ℝ) * 1 + 1 ^ 2 = 5 by ring,
    show (2 : ℝ) * 1 * x = 2 * x by ring,
    Real.sqrt_div' _ (by norm_num)]

/-- Evaluation of the Fibonacci-Catalan generating function $V_3(1 / 8, 1, 1)$ at $x = 1 / 8$
(`main.tex:567`, OEIS A119694):
$$V_3\left(\frac{1}{8}, 1, 1\right) = 4 \left(1 - \frac{3}{\sqrt{10}}\right).$$ -/
theorem V3ClosedForm_eighth_one_one :
    V3ClosedForm (1 / 8) 1 1 = 4 * (1 - 3 / Real.sqrt 10) := by
  rw [V3ClosedForm_one_one,
    show (1 : ℝ) - 4 * (1 / 8) - 16 * (1 / 8) ^ 2 = (1 / 2) ^ 2 by ring,
    Real.sqrt_sq (by norm_num),
    show (2 : ℝ) * (1 / 2) + 4 * (1 / 8) + 3 = 9 / 2 by ring,
    Real.sqrt_div (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    div_div, ← Real.sqrt_mul (by norm_num),
    show (2 : ℝ) * 5 = 10 by norm_num]
  ring

/-- Pell-Catalan ($a = 2, b = 1$) specialization of $V_3(x, 2, 1)$
(`main.tex:571`, OEIS A372216):
$$V_3(x, 2, 1) = \frac{1}{2 x} \left(1 -
  \frac{\sqrt{2 \sqrt{1 - 8 x - 16 x^2} + 8 x + 6}}{2 \sqrt{2}}\right).$$ -/
theorem V3ClosedForm_two_one (x : ℝ) :
    V3ClosedForm x 2 1 =
      (1 / (2 * x)) *
        (1 - Real.sqrt (2 * Real.sqrt (1 - 8 * x - 16 * x ^ 2) + 8 * x + 6) /
          (2 * Real.sqrt 2)) := by
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [V3ClosedForm_def,
    show -16 * (1 : ℝ) * x ^ 2 - 4 * 2 * x + 1 = 1 - 8 * x - 16 * x ^ 2 by ring,
    show 2 * (1 : ℝ) * Real.sqrt (1 - 8 * x - 16 * x ^ 2) + 4 * 2 * 1 * x + 2 * 1 + 2 ^ 2 =
      2 * Real.sqrt (1 - 8 * x - 16 * x ^ 2) + 8 * x + 6 by ring,
    show (4 : ℝ) * 1 + 2 ^ 2 = 8 by ring,
    show (2 : ℝ) * 1 * x = 2 * x by ring,
    Real.sqrt_div' _ (by norm_num), hsqrt8]

/-- Evaluation of the Pell-Catalan generating function $V_3(1 / 16, 2, 1)$ at $x = 1 / 16$
(`main.tex:575`, OEIS A372216):
$$V_3\left(\frac{1}{16}, 2, 1\right) = 8 - 2 \sqrt{13 + \sqrt{7}}.$$ -/
theorem V3ClosedForm_sixteenth_two_one :
    V3ClosedForm (1 / 16) 2 1 = 8 - 2 * Real.sqrt (13 + Real.sqrt 7) := by
  have h1 : (1 : ℝ) - 8 * (1 / 16) - 16 * (1 / 16) ^ 2 = 7 / 4 ^ 2 := by ring
  have hsqrt_div : Real.sqrt (7 / 4 ^ 2) = Real.sqrt 7 / 4 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [V3ClosedForm_two_one, h1, hsqrt_div,
    show 2 * (Real.sqrt 7 / 4) + 8 * (1 / 16) + 6 = (13 + Real.sqrt 7) / 2 by ring,
    Real.sqrt_div' _ (by norm_num), div_div,
    show Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) by ring, h2]
  ring

end RealClosedForms

end Papers.arxiv_2406_02937
