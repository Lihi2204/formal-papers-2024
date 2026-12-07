module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezgi Polat, Yilmaz Simsek, "Formulas of
   special polynomials involving Bernoulli polynomials derived from matrix equations and Laplace
   transform", arXiv:2406.08503 (v1), https://arxiv.org/abs/2406.08503. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Polynomial Integral Operator, Matrix Representation, and Inverse Polynomial Family

This module formalizes Section 2 of Ezgi Polat and Yilmaz Simsek, *Formulas of special polynomials
involving Bernoulli polynomials derived from matrix equations and Laplace transform*
(`arXiv:2406.08503v1`), over an arbitrary commutative $\mathbb{Q}$-algebra $R$ (and over
$\mathbb{R}$ and fields $K$ of characteristic zero for analytic and inverse specializations).

## Main declarations

- `Papers.arxiv_2406_08503.integralOp`: the $R$-linear polynomial integral operator
  $\mathcal{E}[g(X); a, b, c, d]$ defined via `Polynomial.lsum`, with monomial, power, constant,
  coefficient, degree, and finite-sum expansion formulas (`integralOp_X_pow`, `coeff_integralOp`,
  `natDegree_integralOp_le`, `integralOp_sum_range`).
- `Papers.arxiv_2406_08503.eval_integralOp_eq_intervalIntegral`: identification of
  $\mathcal{E}[g(x); a, b, c, d]$ on $\mathbb{R}[X]$ with the interval integral
  $\int_{a x + b}^{c x + d} g(u)\,du$.
- `Papers.arxiv_2406_08503.integralOp_one_zero_one_one_bernoulli`: action of
  $\mathcal{E}[\cdot; 1, 0, 1, 1]$ sending the $n$-th Bernoulli polynomial $B_n(X)$ to $X^n$.
- `Papers.arxiv_2406_08503.opMatrix`, `Papers.arxiv_2406_08503.squareOpMatrix`: the
  $(n + 1) \times (n + 2)$ matrix representation $M_{\mathcal{E}}(P_n; a, b, c, d)$, its lower
  triangular $(n + 1) \times (n + 1)$ specialization at $c = a$, its determinant
  $a^{n(n+1)/2} (d - b)^{n+1}$ (`det_squareOpMatrix`), and unit criterion
  (`isUnit_det_squareOpMatrix_iff`).
- `Papers.arxiv_2406_08503.qPolySeq`, `Papers.arxiv_2406_08503.qPoly`: the inverse polynomial
  family $Q_k(X; a, b, d)$ satisfying $\mathcal{E}[Q_k; a, b, a, d] = X^k$ (`integralOp_qPoly`),
  truncation stability (`qPolySeq_eq_qPoly`), and explicit low-degree formulas.

## Source correspondence

- `main.tex` (Section 2, lines 167–382, `arXiv:2406.08503v1`):
  - Eq. `(2.1)` (`main.tex:183–185`): `integralOp`, `eval_integralOp_eq_intervalIntegral`
  - Eq. `(2.2)` (`main.tex:193–196`): `integralOp_X_pow`
  - Remark 1 (`main.tex:198–202`): `integralOp_one_zero_one_one_bernoulli`
  - Eq. `(2.3)` (`main.tex:210–223`): `integralOp_sum_range`
  - Theorem 1 / Eq. `(2.4)` (`main.tex:229–253`): `opMatrix`, `coeff_integralOp_sum_monomial`,
    `integralOp_sum_monomial_eq_sum_opMatrix`
  - Square specialization (`c = a`, `main.tex:255–257`): `squareOpMatrix`,
    `opMatrix_last_col_self_eq_zero`, `blockTriangular_squareOpMatrix`, `det_squareOpMatrix`,
    `isUnit_det_squareOpMatrix_iff`, `integralOp_sum_monomial_self_eq_sum_squareOpMatrix`
  - Definition 1 / Eq. `(2.11)` (`main.tex:258–280`): `qPolySeq`, `qPoly`, `qPolySeq_eq_qPoly`,
    `integralOp_qPoly`
  - Example 1 (`main.tex:282–328`): `example1_det_squareOpMatrix`,
    `example1_inv_squareOpMatrix`, `example1_qPoly_zero`, `example1_qPoly_one`,
    `errata_example1_literal_entry`
  - Example 2 (`main.tex:330–382`): `example2_inv_squareOpMatrix`, `example2_qPoly`

## Formalization notes

- **Eq. `(2.3)` (`main.tex:210–223`) generic and $x^n$ terms**: the generic $x^{k+1}$ sum in
  `main.tex` writes $\binom{j+1}{k-1}$ in place of $\binom{j+1}{k+1}$, and the $x^n$ term omits
  the $j = n$ summand $\alpha_n \frac{\binom{n+1}{n}}{n+1}(c^n d - a^n b) x^n$;
  `integralOp_sum_range` gives the exact coefficient formula matching Theorem 1.
- **Example 1 (`main.tex:288`) bottom-right matrix entry**: `main.tex` displays $c^2 - a^2$ in
  position $(1, 2)$ of $M_{\mathcal{E}}(P_2; a, b, c, d)$ instead of $\frac{c^2 - a^2}{2}$ from
  Theorem 1 (`errata_example1_literal_entry`).
- **Indexing and invertibility assumptions in Definition 1 and Examples 1–2**: `main.tex` labels
  the $(n+1)\times(n+2)$ matrix by $P_n$ in Theorem 1 (`n = 1, 2` for $2\times 3$ and $3\times 4$)
  while indexing $Q_0, \dots, Q_{n-1}$ against $P_n$ (`n = 2, 3`) in Definition 1 and Examples 1–2,
  and leaves the non-singularity hypotheses $a \neq 0$ and $b \neq d$ implicit in
  $|M_{\mathcal{E}}| \neq 0$.
-/

public section

namespace Papers.arxiv_2406_08503

open Polynomial
open scoped Matrix

section OperatorAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $R$-linear polynomial integral operator $\mathcal{E}[g(X); a, b, c, d]$ sending $X^n$ to
$\frac{(c X + d)^{n + 1} - (a X + b)^{n + 1}}{n + 1}$. -/
noncomputable def integralOp (a b c d : R) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun n ↦
    LinearMap.toSpanSingleton R R[X]
      (algebraMap ℚ R (n + 1 : ℚ)⁻¹ •
        ((C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1)))

/-- Definitional unfolding of `integralOp` via `Polynomial.lsum`. -/
theorem integralOp_def (a b c d : R) :
    integralOp a b c d =
      Polynomial.lsum fun n ↦
        LinearMap.toSpanSingleton R R[X]
          (algebraMap ℚ R (n + 1 : ℚ)⁻¹ •
            ((C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1))) := by
  rfl

/-- Evaluation of `integralOp` on a scaled monomial $r X^n$. -/
@[simp] theorem integralOp_monomial (a b c d : R) (n : ℕ) (r : R) :
    integralOp a b c d (monomial n r) =
      r • (algebraMap ℚ R (n + 1 : ℚ)⁻¹ •
        ((C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1))) := by
  simp [integralOp_def]

/-- Evaluation of `integralOp` on the monomial $X^n$. -/
@[simp] theorem integralOp_X_pow (a b c d : R) (n : ℕ) :
    integralOp a b c d (X ^ n) =
      algebraMap ℚ R (n + 1 : ℚ)⁻¹ •
        ((C c * X + C d) ^ (n + 1) - (C a * X + C b) ^ (n + 1)) := by
  rw [← monomial_one_right_eq_X_pow, integralOp_monomial, one_smul]

/-- Evaluation of `integralOp` on a constant polynomial $C(r)$. -/
@[simp] theorem integralOp_C (a b c d r : R) :
    integralOp a b c d (C r) = r • ((C c * X + C d) - (C a * X + C b)) := by
  rw [← monomial_zero_left, integralOp_monomial]
  simp

/-- Evaluation of `integralOp` on the constant polynomial $1$. -/
@[simp] theorem integralOp_one (a b c d : R) :
    integralOp a b c d 1 = (C c * X + C d) - (C a * X + C b) := by
  rw [← C_1, integralOp_C, one_smul]

/-- Evaluation of `integralOp` on the indeterminate $X$. -/
@[simp] theorem integralOp_X (a b c d : R) :
    integralOp a b c d X =
      algebraMap ℚ R (2⁻¹ : ℚ) • ((C c * X + C d) ^ 2 - (C a * X + C b) ^ 2) := by
  simpa [one_add_one_eq_two] using integralOp_X_pow a b c d 1

/-- Base-change compatibility of `integralOp` along any ring homomorphism $\varphi : R \to+* S$
between commutative $\mathbb{Q}$-algebras. -/
theorem map_integralOp {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (a b c d : R) (g : R[X]) :
    (integralOp a b c d g).map φ =
      integralOp (φ a) (φ b) (φ c) (φ d) (g.map φ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n r =>
    have hrat : φ (algebraMap ℚ R (n + 1 : ℚ)⁻¹) = algebraMap ℚ S (n + 1 : ℚ)⁻¹ :=
      DFunLike.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
    simp only [Polynomial.map_monomial, integralOp_monomial, Polynomial.smul_eq_C_mul,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hrat]

omit [Algebra ℚ R] in
private lemma coeff_C_mul_X_add_C_pow (c d : R) (m k : ℕ) :
    ((C c * X + C d) ^ m).coeff k =
      if k ≤ m then (m.choose k : R) * c ^ k * d ^ (m - k) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ b ∈ Finset.range (m + 1),
      ((C c * X) ^ b * C d ^ (m - b) * (m.choose b : R[X])).coeff k =
        if k = b then (m.choose b : R) * c ^ b * d ^ (m - b) else 0 := by
    intro b _
    have h1 : (C c * X) ^ b * C d ^ (m - b) * (m.choose b : R[X]) =
        C ((m.choose b : R) * c ^ b * d ^ (m - b)) * X ^ b := by
      rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast (C : R →+* R[X]), map_mul, map_mul]
      ring
    rw [h1, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The $k$-th coefficient of $\mathcal{E}[X^n; a, b, c, d]$. -/
theorem coeff_integralOp_X_pow (a b c d : R) (n k : ℕ) :
    (integralOp a b c d (X ^ n)).coeff k =
      if k ≤ n + 1 then
        algebraMap ℚ R (((n + 1).choose k : ℚ) / (n + 1 : ℚ)) *
          (c ^ k * d ^ (n + 1 - k) - a ^ k * b ^ (n + 1 - k))
      else 0 := by
  rw [integralOp_X_pow, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_sub,
    coeff_C_mul_X_add_C_pow, coeff_C_mul_X_add_C_pow]
  split_ifs with hk
  · rw [← map_natCast (algebraMap ℚ R), div_eq_inv_mul, map_mul]
    ring
  · simp

/-- Explicit coefficient formula for $\mathcal{E}[g; a, b, c, d]$ at degree $k$. -/
theorem coeff_integralOp (a b c d : R) (g : R[X]) (k : ℕ) :
    (integralOp a b c d g).coeff k =
      ∑ i ∈ Finset.Ico (k - 1) (g.natDegree + 1),
        g.coeff i * algebraMap ℚ R (((i + 1).choose k : ℚ) / (i + 1 : ℚ)) *
          (c ^ k * d ^ (i + 1 - k) - a ^ k * b ^ (i + 1 - k)) := by
  conv_lhs => rw [g.as_sum_range]
  rw [map_sum, finsetSum_coeff]
  have hfilter :
      Finset.Ico (k - 1) (g.natDegree + 1) =
        (Finset.range (g.natDegree + 1)).filter (fun i ↦ k ≤ i + 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integralOp_monomial, ← integralOp_X_pow, Polynomial.smul_eq_C_mul, coeff_C_mul,
    coeff_integralOp_X_pow]
  split_ifs with hk
  · ring
  · simp

/-- Upper bound $\mathrm{natDegree}(\mathcal{E}[g; a, b, c, d]) \le \mathrm{natDegree}(g) + 1$. -/
theorem natDegree_integralOp_le (a b c d : R) (g : R[X]) :
    (integralOp a b c d g).natDegree ≤ g.natDegree + 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_integralOp, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- Expanded polynomial formula for
$\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; a, b, c, d\bigr]$. -/
theorem integralOp_sum_range (a b c d : R) (n : ℕ) (α : ℕ → R) :
    integralOp a b c d (∑ i ∈ Finset.range (n + 1), α i • X ^ i) =
      ∑ k ∈ Finset.range (n + 2),
        (∑ i ∈ Finset.Ico (k - 1) (n + 1),
          α i * algebraMap ℚ R (((i + 1).choose k : ℚ) / (i + 1 : ℚ)) *
            (c ^ k * d ^ (i + 1 - k) - a ^ k * b ^ (i + 1 - k))) • X ^ k := by
  ext k
  rw [map_sum, finsetSum_coeff, finsetSum_coeff]
  have hfilter :
      Finset.Ico (k - 1) (n + 1) =
        (Finset.range (n + 1)).filter (fun i ↦ k ≤ i + 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  by_cases hk : k < n + 2
  · have hrhs :
        ∑ m ∈ Finset.range (n + 2),
          ((∑ i ∈ Finset.Ico (m - 1) (n + 1),
            α i * algebraMap ℚ R (((i + 1).choose m : ℚ) / (i + 1 : ℚ)) *
              (c ^ m * d ^ (i + 1 - m) - a ^ m * b ^ (i + 1 - m))) • (X ^ m : R[X])).coeff k =
          ∑ i ∈ Finset.Ico (k - 1) (n + 1),
            α i * algebraMap ℚ R (((i + 1).choose k : ℚ) / (i + 1 : ℚ)) *
              (c ^ k * d ^ (i + 1 - k) - a ^ k * b ^ (i + 1 - k)) := by
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro m _ hm
        rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hm.symm, mul_zero]
      · intro hnk
        exact absurd (Finset.mem_range.mpr hk) hnk
    rw [hrhs, hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_integralOp_X_pow]
    split_ifs with hki
    · ring
    · simp
  · have hge : n + 2 ≤ k := not_lt.mp hk
    have hrhs :
        ∑ m ∈ Finset.range (n + 2),
          ((∑ i ∈ Finset.Ico (m - 1) (n + 1),
            α i * algebraMap ℚ R (((i + 1).choose m : ℚ) / (i + 1 : ℚ)) *
              (c ^ m * d ^ (i + 1 - m) - a ^ m * b ^ (i + 1 - m))) • (X ^ m : R[X])).coeff k =
          0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < k := lt_of_lt_of_le (Finset.mem_range.mp hm) hge
      rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hm_lt.ne', mul_zero]
    rw [hrhs]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_integralOp_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

private lemma integralOp_one_zero_one_one_bernoulli_rat (n : ℕ) :
    integralOp (1 : ℚ) 0 1 1 (Polynomial.bernoulli n) = X ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum := congrArg (integralOp (1 : ℚ) 0 1 1) (Polynomial.sum_bernoulli n)
    rw [map_sum, Finset.sum_range_succ] at hsum
    have hprev :
        ∑ k ∈ Finset.range n,
          integralOp (1 : ℚ) 0 1 1 (((n + 1).choose k : ℚ) • Polynomial.bernoulli k) =
        ∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) • X ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [LinearMap.map_smul, ih k (Finset.mem_range.mp hk)]
    have hrhs :
        integralOp (1 : ℚ) 0 1 1 (Polynomial.monomial n (n + 1 : ℚ)) =
          ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) • X ^ k := by
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      rw [integralOp_monomial, smul_smul, Algebra.algebraMap_self, RingHom.id_apply,
        mul_inv_cancel₀ hn, one_smul]
      simp only [map_one, one_mul, map_zero, add_zero, sub_eq_add_neg]
      rw [← sub_eq_add_neg, add_comm X 1, one_add_X_pow_sub_X_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_smul_eq_nsmul]
    rw [hprev, hrhs, Finset.sum_range_succ, LinearMap.map_smul, Nat.choose_succ_self_right,
      Nat.cast_add, Nat.cast_one, add_right_inj] at hsum
    exact (smul_right_inj (show (n + 1 : ℚ) ≠ 0 by positivity)).mp hsum

/-- Action of $\mathcal{E}[\cdot; 1, 0, 1, 1]$ on the $n$-th Bernoulli polynomial $B_n(X)$:
$\mathcal{E}[B_n(X); 1, 0, 1, 1] = X^n$. -/
theorem integralOp_one_zero_one_one_bernoulli (n : ℕ) :
    integralOp (1 : R) 0 1 1 ((Polynomial.bernoulli n).map (algebraMap ℚ R)) = X ^ n := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (integralOp_one_zero_one_one_bernoulli_rat n)
  rw [map_integralOp] at h
  simpa using h

end OperatorAlgebra

section RealIntervalBridge

private lemma intervalIntegrable_eval (g : ℝ[X]) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ g.eval t) MeasureTheory.volume u v := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add] using hp.add hq
  | monomial n r =>
    have hc : Continuous (fun t : ℝ ↦ r * t ^ n) := continuous_const.mul (continuous_pow n)
    simpa only [eval_monomial] using hc.intervalIntegrable u v

/-- Over $\mathbb{R}$, evaluating $\mathcal{E}[g; a, b, c, d]$ at $x$ equals the interval integral
$\int_{a x + b}^{c x + d} g(u)\,du$. -/
theorem eval_integralOp_eq_intervalIntegral (a b c d x : ℝ) (g : ℝ[X]) :
    (integralOp a b c d g).eval x =
      ∫ u in (a * x + b)..(c * x + d), g.eval u := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hint := intervalIntegral.integral_add
      (a := a * x + b) (b := c * x + d) (μ := MeasureTheory.volume)
      (f := fun t : ℝ ↦ p.eval t) (g := fun t : ℝ ↦ q.eval t)
      (intervalIntegrable_eval p _ _) (intervalIntegrable_eval q _ _)
    rw [map_add, eval_add, hp, hq, ← hint]
    simp only [eval_add]
  | monomial n r =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := by
      intro u
      have hd := HasDerivAt.div_const (hasDerivAt_pow (n + 1) u) ((n : ℝ) + 1)
      have hcast : ((n + 1 : ℕ) : ℝ) * u ^ (n + 1 - 1) / ((n : ℝ) + 1) = u ^ n := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        exact mul_div_cancel_left₀ _ hn
      rwa [hcast] at hd
    have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ n)
        MeasureTheory.volume (a * x + b) (c * x + d) :=
      (continuous_pow n).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
    simp only [eval_monomial, intervalIntegral.integral_const_mul, hftc]
    simp only [integralOp_monomial, eval_smul, eval_sub, eval_pow, eval_add, eval_mul,
      eval_C, eval_X, smul_eq_mul, map_inv₀, map_add, map_natCast, map_one]
    ring

end RealIntervalBridge

section MatrixRepresentation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $(n + 1) \times (n + 2)$ matrix $M_{\mathcal{E}}(P_n; a, b, c, d)$ representing
$\mathcal{E}[\cdot; a, b, c, d]$ from degree $\le n$ polynomials to degree $\le n + 1$
polynomials in the monomial basis $\{1, X, X^2, \dots\}$. -/
def opMatrix (n : ℕ) (a b c d : R) : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
  Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦
    if (j : ℕ) ≤ (i : ℕ) + 1 then
      algebraMap ℚ R ((((i : ℕ) + 1).choose (j : ℕ) : ℚ) / ((i : ℕ) + 1 : ℚ)) *
        (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
          a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
    else 0

/-- Definitional unfolding of `opMatrix`. -/
theorem opMatrix_def (n : ℕ) (a b c d : R) :
    opMatrix n a b c d =
      Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦
        if (j : ℕ) ≤ (i : ℕ) + 1 then
          algebraMap ℚ R ((((i : ℕ) + 1).choose (j : ℕ) : ℚ) / ((i : ℕ) + 1 : ℚ)) *
            (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
              a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
        else 0 := by
  rfl

/-- Entry formula for `opMatrix n a b c d i j`. -/
@[simp] theorem opMatrix_apply (n : ℕ) (a b c d : R) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    opMatrix n a b c d i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        algebraMap ℚ R ((((i : ℕ) + 1).choose (j : ℕ) : ℚ) / ((i : ℕ) + 1 : ℚ)) *
          (c ^ (j : ℕ) * d ^ ((i : ℕ) + 1 - (j : ℕ)) -
            a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
      else 0 := by
  rfl

/-- The $j$-th coefficient of $\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; a, b, c, d\bigr]$
equals the $j$-th entry of $(M_{\mathcal{E}}(P_n; a, b, c, d))^T \alpha$. -/
theorem coeff_integralOp_sum_monomial (n : ℕ) (a b c d : R)
    (α : Fin (n + 1) → R) (j : Fin (n + 2)) :
    (integralOp a b c d (∑ i : Fin (n + 1), α i • X ^ (i : ℕ))).coeff (j : ℕ) =
      ((opMatrix n a b c d)ᵀ *ᵥ α) j := by
  rw [map_sum, finsetSum_coeff]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_integralOp_X_pow,
    opMatrix_apply, mul_comm]

/-- Polynomial expansion of $\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; a, b, c, d\bigr]$ via
$(M_{\mathcal{E}}(P_n; a, b, c, d))^T \alpha$. -/
theorem integralOp_sum_monomial_eq_sum_opMatrix (n : ℕ) (a b c d : R)
    (α : Fin (n + 1) → R) :
    integralOp a b c d (∑ i : Fin (n + 1), α i • X ^ (i : ℕ)) =
      ∑ j : Fin (n + 2), ((opMatrix n a b c d)ᵀ *ᵥ α) j • X ^ (j : ℕ) := by
  ext k
  by_cases hk : k < n + 2
  · let j : Fin (n + 2) := ⟨k, hk⟩
    have hj : (j : ℕ) = k := rfl
    rw [← hj, coeff_integralOp_sum_monomial, finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro m _ hm
      have hne : (j : ℕ) ≠ (m : ℕ) := fun h ↦ hm (Fin.ext h.symm)
      rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  · have hge : n + 2 ≤ k := not_lt.mp hk
    rw [map_sum, finsetSum_coeff, finsetSum_coeff]
    have hlhs :
        ∑ i : Fin (n + 1), (integralOp a b c d (α i • X ^ (i : ℕ))).coeff k = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_integralOp_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    have hrhs :
        ∑ j : Fin (n + 2),
          (((opMatrix n a b c d)ᵀ *ᵥ α) j • (X ^ (j : ℕ) : R[X])).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ (j : ℕ) := by omega
      rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, ite_eq_right hne, mul_zero]
    rw [hlhs, hrhs]

/-- The $(n + 1) \times (n + 1)$ square matrix obtained from `opMatrix n a b a d` by dropping its
vanishing last column when $c = a$. -/
def squareOpMatrix (n : ℕ) (a b d : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ opMatrix n a b a d i j.castSucc

/-- Definitional unfolding of `squareOpMatrix`. -/
theorem squareOpMatrix_def (n : ℕ) (a b d : R) :
    squareOpMatrix n a b d =
      Matrix.of fun i j ↦ opMatrix n a b a d i j.castSucc := by
  rfl

/-- Entry formula for `squareOpMatrix n a b d i j`. -/
@[simp] theorem squareOpMatrix_apply (n : ℕ) (a b d : R) (i j : Fin (n + 1)) :
    squareOpMatrix n a b d i j = opMatrix n a b a d i j.castSucc := by
  rfl

/-- When $c = a$, the last column of `opMatrix n a b a d` vanishes identically. -/
theorem opMatrix_last_col_self_eq_zero (n : ℕ) (a b d : R) (i : Fin (n + 1)) :
    opMatrix n a b a d i (Fin.last (n + 1)) = 0 := by
  rw [opMatrix_apply, Fin.val_last]
  split_ifs with h
  · have hi : (i : ℕ) = n := by omega
    simp [hi]
  · rfl

/-- `squareOpMatrix n a b d` is lower triangular (`Matrix.BlockTriangular` with respect to
`OrderDual.toDual`). -/
theorem blockTriangular_squareOpMatrix (n : ℕ) (a b d : R) :
    Matrix.BlockTriangular (squareOpMatrix n a b d) OrderDual.toDual := by
  intro i j hij
  have hlt : (i : ℕ) < (j : ℕ) := hij
  rw [squareOpMatrix_apply, opMatrix_apply, Fin.val_castSucc]
  split_ifs with h
  · have heq : (j : ℕ) = (i : ℕ) + 1 := by omega
    simp [heq]
  · rfl

/-- Diagonal entries of `squareOpMatrix n a b d`: the $(i, i)$ entry is $a^i (d - b)$. -/
theorem squareOpMatrix_diag (n : ℕ) (a b d : R) (i : Fin (n + 1)) :
    squareOpMatrix n a b d i i = a ^ (i : ℕ) * (d - b) := by
  rw [squareOpMatrix_apply, opMatrix_apply, Fin.val_castSucc,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_succ _) h)]
  have hchoose : (((i : ℕ) + 1).choose (i : ℕ) : ℚ) / ((i : ℕ) + 1 : ℚ) = 1 := by
    rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, div_self (by positivity)]
  rw [hchoose, map_one, one_mul, Nat.add_sub_cancel_left, pow_one, pow_one, mul_sub]

/-- Determinant formula $\det(M_{\mathcal{E}}(P_n; a, b, a, d)) = a^{n(n+1)/2} (d - b)^{n+1}$. -/
theorem det_squareOpMatrix (n : ℕ) (a b d : R) :
    (squareOpMatrix n a b d).det = a ^ (n * (n + 1) / 2) * (d - b) ^ (n + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_squareOpMatrix n a b d)]
  simp_rw [squareOpMatrix_diag]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hsum : ∑ i : Fin (n + 1), (i : ℕ) = n * (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [hsum]

/-- Invertibility characterization of `squareOpMatrix n a b d` over any commutative
$\mathbb{Q}$-algebra $R$: $\det$ is a unit if and only if $(n = 0 \lor \mathrm{IsUnit}\,a)$ and
$\mathrm{IsUnit}\,(d - b)$. -/
theorem isUnit_det_squareOpMatrix_iff (n : ℕ) (a b d : R) :
    IsUnit (squareOpMatrix n a b d).det ↔ (n = 0 ∨ IsUnit a) ∧ IsUnit (d - b) := by
  rw [det_squareOpMatrix, IsUnit.mul_iff, isUnit_pow_succ_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have htri : n * (n + 1) / 2 ≠ 0 := by
      have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h2 : 2 ≤ n + 1 := by omega
      have hge : 2 ≤ n * (n + 1) := by nlinarith
      omega
    simp [hn, isUnit_pow_iff htri]

/-- Sufficient unit condition `IsUnit a → IsUnit (d - b) → IsUnit (squareOpMatrix n a b d).det`
for all $n \in \mathbb{N}$. -/
theorem isUnit_det_squareOpMatrix_of_isUnit (n : ℕ) {a b d : R}
    (ha : IsUnit a) (hdb : IsUnit (d - b)) :
    IsUnit (squareOpMatrix n a b d).det :=
  (isUnit_det_squareOpMatrix_iff n a b d).mpr ⟨Or.inr ha, hdb⟩

/-- Square matrix action of $\mathcal{E}[\cdot; a, b, a, d]$ on polynomials of degree $\le n$. -/
theorem integralOp_sum_monomial_self_eq_sum_squareOpMatrix (n : ℕ) (a b d : R)
    (α : Fin (n + 1) → R) :
    integralOp a b a d (∑ i : Fin (n + 1), α i • X ^ (i : ℕ)) =
      ∑ j : Fin (n + 1), ((squareOpMatrix n a b d)ᵀ *ᵥ α) j • X ^ (j : ℕ) := by
  rw [integralOp_sum_monomial_eq_sum_opMatrix, Fin.sum_univ_castSucc]
  have hlast : ((opMatrix n a b a d)ᵀ *ᵥ α) (Fin.last (n + 1)) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      opMatrix_last_col_self_eq_zero, zero_mul, Finset.sum_const_zero]
  rw [hlast, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

end MatrixRepresentation

section InversePolynomialFamily

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $i$-th polynomial in the $(n + 1)$-truncated inverse family defined via the $i$-th row of
$(M_{\mathcal{E}}(P_n; a, b, a, d))^{-1}$. -/
noncomputable def qPolySeq (n : ℕ) (a b d : R) (i : Fin (n + 1)) : R[X] :=
  ∑ j : Fin (n + 1), (squareOpMatrix n a b d)⁻¹ i j • X ^ (j : ℕ)

/-- Definitional unfolding of `qPolySeq`. -/
theorem qPolySeq_def (n : ℕ) (a b d : R) (i : Fin (n + 1)) :
    qPolySeq n a b d i =
      ∑ j : Fin (n + 1), (squareOpMatrix n a b d)⁻¹ i j • X ^ (j : ℕ) := by
  rfl

/-- The canonical $k$-th inverse polynomial $Q_k(X; a, b, d)$, defined as the last entry of the
$(k + 1)$-truncated sequence `qPolySeq k a b d`. -/
noncomputable def qPoly (k : ℕ) (a b d : R) : R[X] :=
  qPolySeq k a b d (Fin.last k)

/-- Definitional unfolding of `qPoly`. -/
theorem qPoly_def (k : ℕ) (a b d : R) :
    qPoly k a b d = qPolySeq k a b d (Fin.last k) := by
  rfl

/-- Applying $\mathcal{E}[\cdot; a, b, a, d]$ to `qPolySeq n a b d i` yields $X^i$ whenever
`squareOpMatrix n a b d` has unit determinant. -/
theorem integralOp_qPolySeq (n : ℕ) {a b d : R}
    (hdet : IsUnit (squareOpMatrix n a b d).det) (i : Fin (n + 1)) :
    integralOp a b a d (qPolySeq n a b d i) = X ^ (i : ℕ) := by
  rw [qPolySeq_def, integralOp_sum_monomial_self_eq_sum_squareOpMatrix]
  have hcol : ∀ k : Fin (n + 1),
      ((squareOpMatrix n a b d)ᵀ *ᵥ fun j ↦ (squareOpMatrix n a b d)⁻¹ i j) k =
        if i = k then 1 else 0 := by
    intro k
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdet) i) k
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, mul_comm] using hmul
  simp_rw [hcol, ite_smul, one_smul, zero_smul]
  simp

/-- Right-inverse property $\mathcal{E}[Q_k(X; a, b, d); a, b, a, d] = X^k$ for all
$k \in \mathbb{N}$ when $a$ and $d - b$ are units. -/
theorem integralOp_qPoly (k : ℕ) {a b d : R} (ha : IsUnit a) (hdb : IsUnit (d - b)) :
    integralOp a b a d (qPoly k a b d) = X ^ k := by
  rw [qPoly_def]
  simpa using integralOp_qPolySeq k (isUnit_det_squareOpMatrix_of_isUnit k ha hdb) (Fin.last k)

private lemma eq_of_integralOp_sum_monomial_eq {n : ℕ} {a b d : R}
    (hdet : IsUnit (squareOpMatrix n a b d).det) {α β : Fin (n + 1) → R}
    (heq : integralOp a b a d (∑ j : Fin (n + 1), α j • X ^ (j : ℕ)) =
      integralOp a b a d (∑ j : Fin (n + 1), β j • X ^ (j : ℕ))) :
    α = β := by
  rw [integralOp_sum_monomial_self_eq_sum_squareOpMatrix,
    integralOp_sum_monomial_self_eq_sum_squareOpMatrix] at heq
  have hvec : (squareOpMatrix n a b d)ᵀ *ᵥ α = (squareOpMatrix n a b d)ᵀ *ᵥ β := by
    ext k
    have hk := congrArg (fun p ↦ p.coeff (k : ℕ)) heq
    rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single k, Finset.sum_eq_single k] at hk
    · simpa [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow_self] using hk
    · intro m _ hm
      have hne : (k : ℕ) ≠ (m : ℕ) := fun h ↦ hm (Fin.ext h.symm)
      simp [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
    · intro m _ hm
      have hne : (k : ℕ) ≠ (m : ℕ) := fun h ↦ hm (Fin.ext h.symm)
      simp [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hdetT : IsUnit (squareOpMatrix n a b d)ᵀ.det := by
    rwa [Matrix.det_transpose]
  have hinv := congrArg (fun v ↦ ((squareOpMatrix n a b d)ᵀ)⁻¹ *ᵥ v) hvec
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT] using hinv

/-- Truncation stability: for every $i \in \mathrm{Fin}(n + 1)$, `qPolySeq n a b d i` agrees with
the canonical polynomial `qPoly i a b d` whenever `squareOpMatrix n a b d` has unit determinant. -/
theorem qPolySeq_eq_qPoly (n : ℕ) {a b d : R}
    (hdet : IsUnit (squareOpMatrix n a b d).det) (i : Fin (n + 1)) :
    qPolySeq n a b d i = qPoly (i : ℕ) a b d := by
  have hdet_i : IsUnit (squareOpMatrix (i : ℕ) a b d).det := by
    rw [isUnit_det_squareOpMatrix_iff] at hdet ⊢
    rcases hdet with ⟨hn | ha, hdb⟩
    · refine ⟨Or.inl ?_, hdb⟩
      have hi := i.2
      omega
    · exact ⟨Or.inr ha, hdb⟩
  let e : Fin ((i : ℕ) + 1) ↪ Fin (n + 1) :=
    ⟨Fin.castLE (Nat.succ_le_of_lt i.2), Fin.castLE_injective _⟩
  let β : Fin (n + 1) → R := fun j ↦
    if h : (j : ℕ) ≤ i then
      (squareOpMatrix (i : ℕ) a b d)⁻¹ (Fin.last i) ⟨j, Nat.lt_succ_of_le h⟩
    else 0
  have hq_embed : qPoly (i : ℕ) a b d = ∑ j : Fin (n + 1), β j • (X ^ (j : ℕ) : R[X]) := by
    rw [qPoly_def, qPolySeq_def]
    have hmap :
        ∑ m : Fin ((i : ℕ) + 1),
          (squareOpMatrix (i : ℕ) a b d)⁻¹ (Fin.last i) m • (X ^ (m : ℕ) : R[X]) =
        ∑ j ∈ Finset.univ.map e, β j • (X ^ (j : ℕ) : R[X]) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (e m : ℕ) ≤ i := Nat.lt_succ_iff.mp m.2
      simp only [e, β]
      split_ifs with h
      · rfl
      · exact absurd hm h
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : ¬ (j : ℕ) ≤ i := by
      intro hle
      exact hj (Finset.mem_map.mpr ⟨⟨j, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩)
    simp only [β, dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_smul]
  have hop_eq :
      integralOp a b a d (∑ j : Fin (n + 1), (squareOpMatrix n a b d)⁻¹ i j • X ^ (j : ℕ)) =
        integralOp a b a d (∑ j : Fin (n + 1), β j • X ^ (j : ℕ)) := by
    rw [← qPolySeq_def, ← hq_embed, integralOp_qPolySeq n hdet i, qPoly_def,
      integralOp_qPolySeq (i : ℕ) hdet_i (Fin.last i), Fin.val_last]
  have hcoeff := eq_of_integralOp_sum_monomial_eq hdet hop_eq
  rw [qPolySeq_def, hq_embed, hcoeff]

/-- Determinant of the $2 \times 2$ specialization `squareOpMatrix 1 a b d` ($n = 2$ in the
paper's numbering): $\det = a(b - d)^2$. -/
theorem example1_det_squareOpMatrix (a b d : R) :
    (squareOpMatrix 1 a b d).det = a * (b - d) ^ 2 := by
  rw [det_squareOpMatrix]
  norm_num
  ring

end InversePolynomialFamily

section ExamplesAndErrata

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Explicit $2 \times 2$ inverse matrix $(M_{\mathcal{E}}(P_2; a, b, a, d))^{-1}$ over a field
$K$ with $a \neq 0$ and $b \neq d$. -/
theorem example1_inv_squareOpMatrix {a b d : K} (ha : a ≠ 0) (hbd : b ≠ d) :
    (squareOpMatrix 1 a b d)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then -1 / (b - d) else 0
        else
          if j = 0 then (b + d) / (2 * (a * b - a * d)) else -1 / (a * b - a * d) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have habd : a * b - a * d ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero ha hbd'
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Matrix.of_apply, squareOpMatrix_apply, opMatrix_apply,
      Fin.val_castSucc] <;>
    norm_num
  all_goals (field_simp; ring)

/-- Explicit formula for $Q_0(X; a, b, d) = -\frac{1}{b - d}$ over a field $K$ with $b \neq d$. -/
theorem example1_qPoly_zero {a b d : K} (hbd : b ≠ d) :
    qPoly 0 a b d = C (-1 / (b - d)) := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have hinv : (squareOpMatrix 0 a b d)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ -1 / (b - d) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.one_apply, Matrix.of_apply, squareOpMatrix_apply, opMatrix_apply,
      Fin.val_castSucc]
    norm_num
    field_simp
    ring
  rw [qPoly_def, qPolySeq_def, Fin.sum_univ_one, hinv]
  simp only [Fin.val_zero, pow_zero, Matrix.of_apply, Polynomial.smul_eq_C_mul, mul_one]

/-- Explicit formula for $Q_1(X; a, b, d) = \frac{b + d}{2a(b - d)} - \frac{1}{a(b - d)} X$ over a
field $K$ with $a \neq 0$ and $b \neq d$. -/
theorem example1_qPoly_one {a b d : K} (ha : a ≠ 0) (hbd : b ≠ d) :
    qPoly 1 a b d =
      C ((b + d) / (2 * a * (b - d))) - C (1 / (a * (b - d))) * X := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have hrow0 : (squareOpMatrix 1 a b d)⁻¹ (Fin.last 1) 0 = (b + d) / (2 * a * (b - d)) := by
    rw [example1_inv_squareOpMatrix ha hbd]
    simp only [Fin.last, Matrix.of_apply]
    norm_num
    ring
  have hrow1 : (squareOpMatrix 1 a b d)⁻¹ (Fin.last 1) 1 = -(1 / (a * (b - d))) := by
    rw [example1_inv_squareOpMatrix ha hbd]
    simp only [Fin.last, Matrix.of_apply]
    norm_num
    field_simp
  rw [qPoly_def, qPolySeq_def, Fin.sum_univ_two, hrow0, hrow1]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Polynomial.smul_eq_C_mul, mul_one,
    map_neg, neg_mul, ← sub_eq_add_neg]

/-- Explicit $3 \times 3$ inverse matrix $(M_{\mathcal{E}}(P_3; a, b, a, d))^{-1}$ over a field
$K$ with $a \neq 0$ and $b \neq d$. -/
theorem example2_inv_squareOpMatrix {a b d : K} (ha : a ≠ 0) (hbd : b ≠ d) :
    (squareOpMatrix 2 a b d)⁻¹ =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then
          if j = 0 then -1 / (b - d) else 0
        else if i = 1 then
          if j = 0 then (b + d) / (2 * a * (b - d))
          else if j = 1 then -1 / (a * (b - d))
          else 0
        else
          if j = 0 then -((b ^ 2 + d ^ 2) / 6 + 2 * b * d / 3) / (a ^ 2 * (b - d))
          else if j = 1 then (b + d) / (a ^ 2 * (b - d))
          else -1 / (a ^ 2 * (b - d)) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Matrix.of_apply, squareOpMatrix_apply, opMatrix_apply,
      Fin.val_castSucc] <;>
    norm_num
  all_goals (field_simp; ring)

/-- Explicit formula for $Q_2(X; a, b, d)$ over a field $K$ with $a \neq 0$ and $b \neq d$. -/
theorem example2_qPoly {a b d : K} (ha : a ≠ 0) (hbd : b ≠ d) :
    qPoly 2 a b d =
      C (-((b ^ 2 + d ^ 2) / 6 + 2 * b * d / 3) / (a ^ 2 * (b - d))) +
        C ((b + d) / (a ^ 2 * (b - d))) * X +
        C (-1 / (a ^ 2 * (b - d))) * X ^ 2 := by
  rw [qPoly_def, qPolySeq_def, Fin.sum_univ_three, example2_inv_squareOpMatrix ha hbd]
  simp [Fin.last, add_assoc]
  simp only [Polynomial.smul_eq_C_mul, mul_one]

/-- Counterexample showing that the literal $(1, 2)$ entry $c^2 - a^2$ printed in Example 1 of
`main.tex` disagrees with the true matrix entry `(c ^ 2 - a ^ 2) / 2` of `opMatrix 1 a b c d 1 2`
at $a = 0, c = 1$. -/
theorem errata_example1_literal_entry (b d : ℚ) :
    opMatrix 1 (0 : ℚ) b 1 d 1 2 ≠ (1 : ℚ) ^ 2 - 0 ^ 2 := by
  rw [opMatrix_apply]
  norm_num

/-- Counterexample showing that omitting the $j = n$ summand in the $x^n$ coefficient of
Eq. `(2.3)` (`main.tex:221`) fails for $P_1(X) = 1 + X$ at
$(a, b, c, d) = (0, 0, 1, 1)$, where the true $X^1$ coefficient of
$\mathcal{E}[1 + X; 0, 0, 1, 1]$ is $2$ rather than $1$. -/
theorem errata_eq_AE1a_omitted_term :
    (integralOp (0 : ℚ) 0 1 1 (1 + X)).coeff 1 = 2 ∧
      (integralOp (0 : ℚ) 0 1 1 (1 + X)).coeff 1 ≠
        (1 : ℚ) * ((Nat.choose 1 1 : ℚ) / 1) * ((1 : ℚ) ^ 1 * 1 - 0 ^ 1 * 0) := by
  have hcoeff : (integralOp (0 : ℚ) 0 1 1 (1 + X)).coeff 1 = 2 := by
    have hop : integralOp (0 : ℚ) 0 1 1 (1 + X) =
        C (3 / 2 : ℚ) + C (2 : ℚ) * X + C (2⁻¹ : ℚ) * X ^ 2 := by
      rw [map_add, integralOp_one, integralOp_X]
      simp only [map_zero, zero_mul, map_one, one_mul, sub_zero, add_zero, Algebra.smul_def,
        Polynomial.algebraMap_eq, map_inv₀, map_ofNat]
      have hc1 : C (2⁻¹ : ℚ) * (2 : ℚ[X]) = 1 := by
        rw [← C_ofNat 2, ← C_mul]; norm_num
      have hc2 : (1 : ℚ[X]) + C (2⁻¹ : ℚ) = C (3 / 2 : ℚ) := by
        rw [← C_1, ← C_add]; norm_num
      calc
        X + 1 + C (2⁻¹ : ℚ) * ((X + 1 : ℚ[X]) ^ 2 - 0 ^ 2)
            = 1 + X + (X ^ 2 + 2 * X + 1) * C (2⁻¹ : ℚ) := by ring
        _ = 1 + C (2⁻¹ : ℚ) + (1 + C (2⁻¹ : ℚ) * 2) * X + C (2⁻¹ : ℚ) * X ^ 2 := by ring
        _ = C (3 / 2 : ℚ) + 2 * X + C (2⁻¹ : ℚ) * X ^ 2 := by rw [hc1, hc2]; ring
    rw [hop]
    simp [coeff_X_pow]
  exact ⟨hcoeff, by rw [hcoeff]; norm_num⟩

end ExamplesAndErrata

end Papers.arxiv_2406_08503
