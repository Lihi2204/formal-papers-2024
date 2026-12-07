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

public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2406_08503.IntegralOperator

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FinCases

/-!
# Matrix Inverse Formulas, Bell Polynomials, and Derivative Identities

This module formalizes Sections 3 and 4 (`main.tex:384–594`) of Ezgi Polat and Yilmaz Simsek,
*"Formulas of special polynomials involving Bernoulli polynomials derived from matrix equations and
Laplace transform"* (`arXiv:2406.08503v1`), over an arbitrary commutative $\mathbb{Q}$-algebra $R$.

## Main declarations

- `Papers.arxiv_2406_08503.unitStepOpMatrix`: the $(n + 1) \times (n + 1)$ unit-step matrix
  $M_{\mathcal{E}}(P_n; a, b, a, b + 1)$ (`unitStepOpMatrix_def`, `unitStepOpMatrix_apply`,
  `unitStepOpMatrix_diag`, `det_unitStepOpMatrix`, `isUnit_det_unitStepOpMatrix_iff`), together
  with `integralOp_sum_range_unitStep` and `errata_corollary1_bottom_row_denom`.
- `Papers.arxiv_2406_08503.charpolyCoeffPartition`: power-series exponential of traces
  representing characteristic polynomial coefficients via Newton's identity
  (`charpoly_coeff_eq_charpolyCoeffPartition`) and partition sum
  (`charpolyCoeffPartition_eq_sum_partitions`).
- `Papers.arxiv_2406_08503.inv_eq_sum_tracePartition`,
  `Papers.arxiv_2406_08503.inv_squareOpMatrix_eq_sum_tracePartition`: Cayley--Hamilton trace
  partition formula for $A^{-1}$ and $(M_{\mathcal{E}}(P_n; a, b, a, d))^{-1}$ (Lemma 1,
  Eq. `(3.8)`, `main.tex:446–468`), with errata witness `errata_lemma1_not_diagonal`.
- `Papers.arxiv_2406_08503.completeBellPoly`: the $m$-th complete exponential Bell polynomial
  $B_m(w_1, \dots, w_m)$, its partition expansion (`completeBellPoly_eq_sum_partitions`), and the
  Bell-polynomial matrix inverse formulas `inv_eq_sum_completeBellPoly` and
  `inv_squareOpMatrix_eq_sum_completeBellPoly` (Lemma 2, Eq. `(3.9)`, `main.tex:470–490`), with
  `errata_lemma2_dimension_sign`.
- `Papers.arxiv_2406_08503.hPolySeq`, `Papers.arxiv_2406_08503.hPoly`: the inverse polynomial
  family $H_k(X; a, b)$ (`integralOp_hPoly`, `hPolySeq_eq_qPolySeq`, `hPoly_eq_qPoly`,
  `hPolySeq_eq_hPoly`, Theorem 2 / Eq. `(3.10)`, `main.tex:495–514`), and its specialization at
  $(a, b) = (1, 0)$ to the Bernoulli polynomials (`hPoly_one_zero_eq_bernoulli`,
  `hPolySeq_one_zero_eq_bernoulli`, `integralOp_one_zero_one_one_eq_iff_eq_bernoulli`, Corollary 2 /
  Eq. `(3.11)`, `main.tex:519–547`, and Remark 2, `main.tex:549–555`).
- `Papers.arxiv_2406_08503.derivative_integralOp`,
  `Papers.arxiv_2406_08503.derivative_integralOp_sum_range`,
  `Papers.arxiv_2406_08503.derivative_integralOp_one_zero_one_one`,
  `Papers.arxiv_2406_08503.derivative_bernoulli_of_integralOp`: Section 4 derivative identities
  for $\mathcal{E}[g; a, b, c, d]$ and the deduction $\frac{d}{dx} B_n(x) = n B_{n-1}(x)$.

## Source correspondence

- `main.tex` (Sections 3–4, lines 384–594, `arXiv:2406.08503v1`):
  - Eq. `(3.1)` (`main.tex:405–414`) & Corollary 1 / Eq. `(3.3)` (`main.tex:423–439`):
    `unitStepOpMatrix`, `integralOp_sum_range_unitStep`, `errata_corollary1_bottom_row_denom`
  - Lemma 1 / Eq. `(3.8)` (`main.tex:446–468`): `charpolyCoeffPartition`,
    `charpoly_coeff_eq_charpolyCoeffPartition`, `inv_eq_sum_tracePartition`,
    `inv_squareOpMatrix_eq_sum_tracePartition`, `errata_lemma1_not_diagonal`
  - Lemma 2 / Eq. `(3.9)` (`main.tex:470–490`): `completeBellPoly`,
    `completeBellPoly_eq_sum_partitions`, `inv_eq_sum_completeBellPoly`,
    `inv_squareOpMatrix_eq_sum_completeBellPoly`, `errata_lemma2_dimension_sign`
  - Theorem 2 / Eq. `(3.10)` (`main.tex:495–514`), Corollary 2 / Eq. `(3.11)`
    (`main.tex:519–547`), Remark 2 (`main.tex:549–555`): `hPolySeq`, `hPoly`, `integralOp_hPoly`,
    `hPoly_one_zero_eq_bernoulli`, `hPolySeq_one_zero_eq_bernoulli`,
    `integralOp_one_zero_one_one_eq_iff_eq_bernoulli`
  - Section 4 (`main.tex:557–594`): `derivative_integralOp`, `derivative_integralOp_sum_range`,
    `derivative_integralOp_one_zero_one_one`, `derivative_integralOp_one_zero_one_one_sum_range`,
    `derivative_bernoulli_of_integralOp`

## Formalization notes

- **Corollary 1 (`main.tex:423–439`) bottom-row denominators**: in the last row of
  $M_{\mathcal{E}}(P_n(x); a, b, a, b + 1)$, `main.tex` prints denominator $n$ instead of $n + 1$
  for columns $j \ge 1$ (`errata_corollary1_bottom_row_denom` at $n = 2, a = 1, b = 0$, entry
  `(2, 1)` equals $1$ whereas the printed expression evaluates to $3/2$).
- **Lemma 1 (`main.tex:446–468`) diagonal claim and overall sign**: Lemma 1 states that
  $M_{\mathcal{E}}(P_n(x); a, b, c, d)$ is diagonal when $c = a$, whereas it is lower triangular
  (`errata_lemma1_not_diagonal`); additionally, the partition expansion of characteristic
  polynomial coefficients carries an overall sign $(-1)^n$ (formalized in
  `charpoly_coeff_eq_charpolyCoeffPartition` and `inv_eq_sum_tracePartition`).
- **Lemma 2 (`main.tex:470–490`) dimension, indexing, and sign**: `main.tex` prints the
  $n \times n$ sum $\sum_{j=1}^n M_{\mathcal{E}}^{j-1} \frac{(-1)^{n-1}}{(n-j)!} B_{n-j}$ rather
  than the $(n + 1) \times (n + 1)$ sum over $j = 1, \dots, n + 1$ with
  $\frac{(-1)^n}{(n+1-j)!} B_{n+1-j}$ (equivalently $j' = j - 1 = 0, \dots, n$ with
  $M_{\mathcal{E}}^{j'}$ and $\frac{(-1)^n}{(n-j')!} B_{n-j'}$); even on the literally diagonal
  $2 \times 2$ matrix `squareOpMatrix 1 (1 : ℚ) (-1) 1 = diag(2, 2)`, the printed $n = 1$ sum
  evaluates to $\frac{1}{4} I \ne \frac{1}{2} I$ (`errata_lemma2_dimension_sign`).
- **Section 4 derivative formula discrepancies (`main.tex:573–587`)**: in the general formula,
  `main.tex:573` prints $\binom{j+1}{k-1}$ for $\binom{j+1}{k+1}$ and `main.tex:575` prints
  $(c^n d - a^n b)\alpha_{n-1} x^{n-1}$ for $(c^n - a^n)\alpha_{n-1} x^{n-1} +
  n(c^n d - a^n b)\alpha_n x^{n-1}$; in the $(1, 0, 1, 1)$ case, `main.tex:582–587` starts sums at
  $j = k$ instead of $j = k + 1$ (`errata_section4_lower_index`) and omits $n\alpha_n x^{n-1}$
  (`errata_section4_derivative_omitted_term`).
-/

public section

namespace Papers.arxiv_2406_08503

open Polynomial
open scoped Matrix

section UnitStepMatrix

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $(n + 1) \times (n + 1)$ unit-step specialization $M_{\mathcal{E}}(P_n; a, b, a, b + 1)$
of `squareOpMatrix`. -/
def unitStepOpMatrix (n : ℕ) (a b : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  squareOpMatrix n a b (b + 1)

/-- Definitional unfolding of `unitStepOpMatrix`. -/
theorem unitStepOpMatrix_def (n : ℕ) (a b : R) :
    unitStepOpMatrix n a b = squareOpMatrix n a b (b + 1) := by rfl

/-- Entry formula for `unitStepOpMatrix n a b i j`. -/
@[simp] theorem unitStepOpMatrix_apply (n : ℕ) (a b : R) (i j : Fin (n + 1)) :
    unitStepOpMatrix n a b i j =
      if (j : ℕ) ≤ (i : ℕ) + 1 then
        algebraMap ℚ R ((((i : ℕ) + 1).choose (j : ℕ) : ℚ) / ((i : ℕ) + 1 : ℚ)) *
          (a ^ (j : ℕ) * (b + 1) ^ ((i : ℕ) + 1 - (j : ℕ)) -
            a ^ (j : ℕ) * b ^ ((i : ℕ) + 1 - (j : ℕ)))
      else 0 := by
  rw [unitStepOpMatrix_def, squareOpMatrix_apply, opMatrix_apply, Fin.val_castSucc]

/-- Diagonal entries of `unitStepOpMatrix n a b`: the $(i, i)$ entry is $a^i$. -/
theorem unitStepOpMatrix_diag (n : ℕ) (a b : R) (i : Fin (n + 1)) :
    unitStepOpMatrix n a b i i = a ^ (i : ℕ) := by
  rw [unitStepOpMatrix_def, squareOpMatrix_diag]; ring

/-- Determinant of `unitStepOpMatrix n a b`: $\det = a^{n(n+1)/2}$. -/
theorem det_unitStepOpMatrix (n : ℕ) (a b : R) :
    (unitStepOpMatrix n a b).det = a ^ (n * (n + 1) / 2) := by
  simp [unitStepOpMatrix_def, det_squareOpMatrix]

/-- Invertibility criterion for `unitStepOpMatrix n a b`: $\det$ is a unit iff
$n = 0 \lor \mathrm{IsUnit}\,a$. -/
theorem isUnit_det_unitStepOpMatrix_iff (n : ℕ) (a b : R) :
    IsUnit (unitStepOpMatrix n a b).det ↔ n = 0 ∨ IsUnit a := by
  simp [unitStepOpMatrix_def, isUnit_det_squareOpMatrix_iff]

/-- Polynomial expansion Eq. `(3.1)` (`main.tex:405–414`) for
$\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; a, b, a, b + 1\bigr]$. -/
theorem integralOp_sum_range_unitStep (a b : R) (n : ℕ) (α : ℕ → R) :
    integralOp a b a (b + 1) (∑ i ∈ Finset.range (n + 1), α i • X ^ i) =
      ∑ k ∈ Finset.range (n + 2),
        (∑ i ∈ Finset.Ico (k - 1) (n + 1),
          α i * algebraMap ℚ R (((i + 1).choose k : ℚ) / (i + 1 : ℚ)) *
            a ^ k * ((b + 1) ^ (i + 1 - k) - b ^ (i + 1 - k))) • X ^ k := by
  rw [integralOp_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· • X ^ k) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Counterexample for Corollary 1 (`main.tex:423–439`): at $n = 2, a = 1, b = 0$, the column-1
bottom-row entry `(2, 1)` of `unitStepOpMatrix 2 (1 : ℚ) 0` is $1$, whereas the literal
denominator $n$ printed in Corollary 1 gives $\binom{3}{1}/2 \cdot 1 \cdot (1^2 - 0^2) = 3/2$. -/
theorem errata_corollary1_bottom_row_denom :
    unitStepOpMatrix 2 (1 : ℚ) 0 2 1 = 1 ∧
      ((3 : ℕ).choose 1 : ℚ) / (2 : ℚ) * (1 : ℚ) * ((1 : ℚ) ^ 2 - (0 : ℚ) ^ 2) = 3 / 2 ∧
      unitStepOpMatrix 2 (1 : ℚ) 0 2 1 ≠
        ((3 : ℕ).choose 1 : ℚ) / (2 : ℚ) * (1 : ℚ) * ((1 : ℚ) ^ 2 - (0 : ℚ) ^ 2) :=
  ⟨by rw [unitStepOpMatrix_apply]; norm_num, by norm_num,
    by rw [unitStepOpMatrix_apply]; norm_num⟩

end UnitStepMatrix

section CayleyHamiltonPartition

/-- The $m$-th elementary trace-partition coefficient of an $(n + 1) \times (n + 1)$ matrix $A$,
defined as the coefficient of $X^m$ in
$\exp\bigl(-\sum_{v=1}^{n+1} \frac{\mathrm{tr}(A^v)}{v} X^v\bigr)$. -/
noncomputable def charpolyCoeffPartition {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  PowerSeries.coeff m ((PowerSeries.exp R).subst
    (-∑ v ∈ Finset.Icc 1 (n + 1),
      (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) • PowerSeries.X ^ v))

/-- Definitional unfolding of `charpolyCoeffPartition`. -/
theorem charpolyCoeffPartition_def {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    charpolyCoeffPartition m A =
      PowerSeries.coeff m ((PowerSeries.exp R).subst
        (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) • PowerSeries.X ^ v)) := by rfl

private lemma hasSubst_sum_Icc_smul_X_pow {R : Type*} [CommRing R]
    (k : ℕ) (c : ℕ → R) :
    PowerSeries.HasSubst (∑ v ∈ Finset.Icc 1 k, c v • (PowerSeries.X : PowerSeries R) ^ v) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sum]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hv0 : (0 : ℕ) ≠ v := Nat.ne_of_lt (Finset.mem_Icc.mp hv).1
  simp [PowerSeries.coeff_X_pow, hv0]

private lemma hasSubst_neg_of_hasSubst {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : PowerSeries.HasSubst f) : PowerSeries.HasSubst (-f) := by
  simpa [PowerSeries.HasSubst] using hf.neg

private lemma coeff_neg_sum_Icc_eq {R : Type*} [CommRing R]
    (c : ℕ → R) {N M u : ℕ} (hN : u ≤ N) (hM : u ≤ M) :
    PowerSeries.coeff u (-∑ v ∈ Finset.Icc 1 N, c v • (PowerSeries.X : PowerSeries R) ^ v) =
      PowerSeries.coeff u (-∑ v ∈ Finset.Icc 1 M, c v • (PowerSeries.X : PowerSeries R) ^ v) := by
  have hsingle : ∀ K : ℕ, u ≤ K →
      PowerSeries.coeff u (-∑ v ∈ Finset.Icc 1 K, c v • (PowerSeries.X : PowerSeries R) ^ v) =
        if u = 0 then 0 else -c u := by
    intro K huK
    simp only [map_neg, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rw [ite_eq_right (fun h ↦ absurd h hu0), Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu.symm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu0, huK⟩) hnot
  rw [hsingle N hN, hsingle M hM]

private lemma coeff_subst_exp_eq_of_coeff_le {R : Type*} [CommRing R] [Algebra ℚ R]
    {f1 f2 : PowerSeries R} (hf1 : PowerSeries.HasSubst f1) (hf2 : PowerSeries.HasSubst f2)
    (N : ℕ) (h : ∀ u ≤ N, PowerSeries.coeff u f1 = PowerSeries.coeff u f2) :
    ∀ m ≤ N, PowerSeries.coeff m ((PowerSeries.exp R).subst f1) =
      PowerSeries.coeff m ((PowerSeries.exp R).subst f2) := by
  have hpow : ∀ d u : ℕ, u ≤ N → PowerSeries.coeff u (f1 ^ d) = PowerSeries.coeff u (f2 ^ d) := by
    intro d
    induction d with
    | zero => intro u _; simp
    | succ d ihd =>
      intro u hu
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqm : q.1 + q.2 = u := Finset.mem_antidiagonal.mp hq
      rw [ihd q.1 (by omega), h q.2 (by omega)]
  intro m hm
  rw [PowerSeries.coeff_subst' hf1, PowerSeries.coeff_subst' hf2]
  refine finsum_congr fun d ↦ ?_
  rw [hpow d m hm]

private lemma coeff_subst_exp_add {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf : PowerSeries.HasSubst f) (hg : PowerSeries.HasSubst g) :
    (PowerSeries.exp R).subst (f + g) =
      (PowerSeries.exp R).subst f * (PowerSeries.exp R).subst g := by
  ext m
  obtain ⟨Nf, hNf⟩ := Filter.eventually_atTop.mp (hf.eventually_coeff_pow_eq_zero m)
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp (hg.eventually_coeff_pow_eq_zero m)
  obtain ⟨Nfg, hNfg⟩ := Filter.eventually_atTop.mp ((hf.add hg).eventually_coeff_pow_eq_zero m)
  let N := Nf + Ng + Nfg + m + 1
  have hexp_sum : ∀ {u : PowerSeries R} (hu : PowerSeries.HasSubst u) (Nu : ℕ),
      (∀ b ≥ Nu, ∀ n' ≤ m, PowerSeries.coeff n' (u ^ b) = 0) → Nu ≤ N →
      ∀ n' ≤ m, PowerSeries.coeff n' ((PowerSeries.exp R).subst u) =
        ∑ d ∈ Finset.range N,
          algebraMap ℚ R (1 / (d.factorial : ℚ)) * PowerSeries.coeff n' (u ^ d) := by
    intro u hu Nu hNu hNuN n' hn'
    rw [PowerSeries.coeff_subst' hu, finsum_eq_sum_of_support_subset (s := Finset.range N)]
    · simp [PowerSeries.coeff_exp, smul_eq_mul]
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      simp [hNu d (by omega) n' hn'] at hd
  rw [hexp_sum (hf.add hg) Nfg hNfg (by omega) m le_rfl, PowerSeries.coeff_mul]
  have hbin : ∀ d ∈ Finset.range N,
      algebraMap ℚ R (1 / (d.factorial : ℚ)) * PowerSeries.coeff m ((f + g) ^ d) =
        ∑ x ∈ Finset.range (d + 1),
          (algebraMap ℚ R (1 / (x.factorial : ℚ)) *
            algebraMap ℚ R (1 / ((d - x).factorial : ℚ))) *
            PowerSeries.coeff m (f ^ x * g ^ (d - x)) := by
    intro d _
    rw [add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxd : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hchoose : (1 / (d.factorial : ℚ)) * (d.choose x : ℚ) =
        (1 / (x.factorial : ℚ)) * (1 / ((d - x).factorial : ℚ)) := by
      rw [Nat.choose_eq_factorial_div_factorial hxd, Nat.cast_div
        (Nat.factorial_mul_factorial_dvd_factorial hxd) (by positivity), Nat.cast_mul]
      field_simp
    have hcoeff : PowerSeries.coeff m (f ^ x * g ^ (d - x) * (d.choose x : PowerSeries R)) =
        (d.choose x : R) * PowerSeries.coeff m (f ^ x * g ^ (d - x)) := by
      rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hcoeff, ← map_natCast (algebraMap ℚ R) (d.choose x), ← mul_assoc, ← map_mul, hchoose,
      map_mul]
  rw [Finset.sum_congr rfl hbin, Finset.sum_sigma']
  have hprod :
      ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 ((PowerSeries.exp R).subst f) *
          PowerSeries.coeff p.2 ((PowerSeries.exp R).subst g) =
      ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
        (algebraMap ℚ R (1 / (x.factorial : ℚ)) *
          algebraMap ℚ R (1 / (y.factorial : ℚ))) *
          PowerSeries.coeff m (f ^ x * g ^ y) := by
    have h1 :
        ∑ p ∈ Finset.antidiagonal m,
          PowerSeries.coeff p.1 ((PowerSeries.exp R).subst f) *
            PowerSeries.coeff p.2 ((PowerSeries.exp R).subst g) =
        ∑ p ∈ Finset.antidiagonal m, ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          (algebraMap ℚ R (1 / (x.factorial : ℚ)) *
            algebraMap ℚ R (1 / (y.factorial : ℚ))) *
            (PowerSeries.coeff p.1 (f ^ x) * PowerSeries.coeff p.2 (g ^ y)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≤ m := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
      have hp2 : p.2 ≤ m := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
      rw [hexp_sum hf Nf hNf (by omega) p.1 hp1, hexp_sum hg Ng hNg (by omega) p.2 hp2,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
  rw [hprod, ← Finset.sum_product']
  let S_lhs := (Finset.range N).sigma (fun d ↦ Finset.range (d + 1))
  let S_rhs := Finset.range N ×ˢ Finset.range N
  have hsplit :
      ∑ q ∈ S_rhs.filter (fun q ↦ q.1 + q.2 < N),
        (algebraMap ℚ R (1 / (q.1.factorial : ℚ)) *
          algebraMap ℚ R (1 / (q.2.factorial : ℚ))) *
          PowerSeries.coeff m (f ^ q.1 * g ^ q.2) =
      ∑ q ∈ S_rhs,
        (algebraMap ℚ R (1 / (q.1.factorial : ℚ)) *
          algebraMap ℚ R (1 / (q.2.factorial : ℚ))) *
          PowerSeries.coeff m (f ^ q.1 * g ^ q.2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
    simp only [S_rhs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and,
      not_lt] at hq hnot
    have hge : N ≤ q.1 + q.2 := hnot hq
    have hN_ge : Nf + Ng ≤ N := by dsimp only [N]; omega
    have hzero : PowerSeries.coeff m (f ^ q.1 * g ^ q.2) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      by_cases hq1 : Nf ≤ q.1
      · simp [hNf q.1 hq1 p.1 (by omega)]
      · simp [hNg q.2 (by omega) p.2 (by omega)]
    rw [hzero, mul_zero]
  rw [← hsplit]
  refine Finset.sum_bij (fun (q : Σ d, ℕ) _ ↦ (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq
    simp only [S_rhs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff] at hq₁ hq₂
    have h2 : q₁.2 = q₂.2 := congrArg Prod.fst heq
    have h1 : q₁.1 = q₂.1 := by have := congrArg Prod.snd heq; omega
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [S_rhs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, by simp⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨hq.2, Nat.le_add_right q.1 q.2⟩
  · intro _ _; rfl

private def iccCastEmb (k : ℕ) : Finset.Icc 1 k ↪ Finset.Icc 1 (k + 1) :=
  ⟨fun v ↦ ⟨(v : ℕ), by
      have hv := Finset.mem_Icc.mp v.2
      exact Finset.mem_Icc.mpr ⟨hv.1, by omega⟩⟩,
   fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

@[simp] private lemma coe_iccCastEmb (k : ℕ) (x : Finset.Icc 1 k) :
    ((iccCastEmb k x : Finset.Icc 1 (k + 1)) : ℕ) = (x : ℕ) :=
  rfl

private lemma univ_Icc_succ (k : ℕ) :
    (Finset.univ : Finset (Finset.Icc 1 (k + 1))) =
      insert ⟨k + 1, by simp⟩ ((Finset.univ : Finset (Finset.Icc 1 k)).map (iccCastEmb k)) := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, iccCastEmb, true_iff]
  by_cases hv : (v : ℕ) = k + 1
  · exact Or.inl (Subtype.ext hv)
  · have hv2 := Finset.mem_Icc.mp v.2
    exact Or.inr ⟨⟨(v : ℕ), Finset.mem_Icc.mpr ⟨hv2.1, by omega⟩⟩, trivial, rfl⟩

private lemma notMem_map_iccCastEmb (k : ℕ) :
    (⟨k + 1, by simp⟩ : Finset.Icc 1 (k + 1)) ∉
      (Finset.univ : Finset (Finset.Icc 1 k)).map (iccCastEmb k) := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, iccCastEmb, not_exists]
  intro x hxk
  have hval : (x : ℕ) = k + 1 := congrArg Subtype.val hxk
  have := (Finset.mem_Icc.mp x.2).2
  omega

private lemma sum_Icc_succ {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Finset.Icc 1 (k + 1) → M) :
    ∑ v : Finset.Icc 1 (k + 1), f v =
      f ⟨k + 1, by simp⟩ + ∑ v : Finset.Icc 1 k, f (iccCastEmb k v) := by
  rw [univ_Icc_succ, Finset.sum_insert (notMem_map_iccCastEmb k), Finset.sum_map]

private lemma prod_Icc_succ {M : Type*} [CommMonoid M] (k : ℕ)
    (f : Finset.Icc 1 (k + 1) → M) :
    ∏ v : Finset.Icc 1 (k + 1), f v =
      f ⟨k + 1, by simp⟩ * ∏ v : Finset.Icc 1 k, f (iccCastEmb k v) := by
  rw [univ_Icc_succ, Finset.prod_insert (notMem_map_iccCastEmb k), Finset.prod_map]

private lemma coeff_subst_exp_sum_Icc {R : Type*} [CommRing R] [Algebra ℚ R]
    (k m : ℕ) (c : ℕ → R) :
    PowerSeries.coeff m ((PowerSeries.exp R).subst
      (∑ v ∈ Finset.Icc 1 k, c v • (PowerSeries.X : PowerSeries R) ^ v)) =
      ∑ a ∈ (Finset.univ : Finset (Finset.Icc 1 k → Fin (m + 1))).filter
        (fun a ↦ ∑ v : Finset.Icc 1 k, (v : ℕ) * (a v : ℕ) = m),
        ∏ v : Finset.Icc 1 k,
          algebraMap ℚ R (1 / ((a v : ℕ).factorial : ℚ)) * c (v : ℕ) ^ (a v : ℕ) := by
  induction k generalizing m with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    simp only [hempty, Finset.sum_empty]
    have hzero : (PowerSeries.exp R).subst (0 : PowerSeries R) = 1 := by
      rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one,
        map_one]
    rw [hzero, PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm
      let a₀ : Finset.Icc 1 0 → Fin 1 := fun _ ↦ 0
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ hne
        exact absurd (_root_.funext fun (v : Finset.Icc 1 0) ↦ absurd v.2 (by simp)) hne
      · intro hmem; exact absurd (by simp [a₀]) hmem
    · symm
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hempty_univ : (Finset.univ : Finset (Finset.Icc 1 0)) = ∅ := by
        ext v; exact absurd v.2 (by simp)
      rw [hempty_univ, Finset.sum_empty] at ha
      exact absurd ha.symm hm
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k)]
    have hterm_subst :
        PowerSeries.HasSubst (c (k + 1) • (PowerSeries.X : PowerSeries R) ^ (k + 1)) :=
      (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero k)).smul' _
    rw [coeff_subst_exp_add hterm_subst (hasSubst_sum_Icc_smul_X_pow k c), PowerSeries.coeff_mul]
    have hcoeff_single : ∀ d : ℕ,
        PowerSeries.coeff d ((PowerSeries.exp R).subst
          (c (k + 1) • (PowerSeries.X : PowerSeries R) ^ (k + 1))) =
          if k + 1 ∣ d then
            algebraMap ℚ R (1 / ((d / (k + 1)).factorial : ℚ)) * c (k + 1) ^ (d / (k + 1))
          else 0 := by
      intro d
      rw [PowerSeries.coeff_subst' hterm_subst, finsum_eq_single _ (d / (k + 1))]
      · split_ifs with hd
        · have heq : (k + 1) * (d / (k + 1)) = d := Nat.mul_div_cancel' hd
          rw [smul_pow, ← pow_mul, heq, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_self]
          simp only [smul_eq_mul, one_mul, PowerSeries.coeff_exp, mul_comm]
        · have hne : d ≠ (k + 1) * (d / (k + 1)) := fun h ↦ hd ⟨d / (k + 1), h⟩
          rw [smul_pow, ← pow_mul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
            ite_eq_right (fun h ↦ absurd h hne)]; simp
      · intro r hr
        have hne : d ≠ (k + 1) * r := fun h ↦
          hr (by rw [h, Nat.mul_div_cancel_left r (Nat.succ_pos k)])
        rw [smul_pow, ← pow_mul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
          ite_eq_right (fun h ↦ absurd h hne)]; simp
    simp_rw [hcoeff_single, ih]
    let Dom := (Finset.antidiagonal m).sigma fun p ↦
      if k + 1 ∣ p.1 then
        (Finset.univ : Finset (Finset.Icc 1 k → Fin (p.2 + 1))).filter
          (fun a ↦ ∑ v : Finset.Icc 1 k, (v : ℕ) * (a v : ℕ) = p.2)
      else ∅
    have hmul_in :
        ∑ p ∈ Finset.antidiagonal m,
          (if k + 1 ∣ p.1 then
            algebraMap ℚ R (1 / ((p.1 / (k + 1)).factorial : ℚ)) * c (k + 1) ^ (p.1 / (k + 1))
          else 0) *
          ∑ a ∈ (Finset.univ : Finset (Finset.Icc 1 k → Fin (p.2 + 1))).filter
            (fun a ↦ ∑ v : Finset.Icc 1 k, (v : ℕ) * (a v : ℕ) = p.2),
            ∏ v : Finset.Icc 1 k,
              algebraMap ℚ R (1 / ((a v : ℕ).factorial : ℚ)) * c (v : ℕ) ^ (a v : ℕ) =
        ∑ q ∈ Dom,
          (algebraMap ℚ R (1 / ((q.1.1 / (k + 1)).factorial : ℚ)) *
            c (k + 1) ^ (q.1.1 / (k + 1))) *
            ∏ v : Finset.Icc 1 k,
              algebraMap ℚ R (1 / ((q.2 v : ℕ).factorial : ℚ)) * c (v : ℕ) ^ (q.2 v : ℕ) := by
      have hpush : ∀ p : ℕ × ℕ,
          (if k + 1 ∣ p.1 then
            algebraMap ℚ R (1 / ((p.1 / (k + 1)).factorial : ℚ)) * c (k + 1) ^ (p.1 / (k + 1))
          else 0) *
          ∑ a ∈ (Finset.univ : Finset (Finset.Icc 1 k → Fin (p.2 + 1))).filter
            (fun a ↦ ∑ v : Finset.Icc 1 k, (v : ℕ) * (a v : ℕ) = p.2),
            ∏ v : Finset.Icc 1 k,
              algebraMap ℚ R (1 / ((a v : ℕ).factorial : ℚ)) * c (v : ℕ) ^ (a v : ℕ) =
          ∑ a ∈ (if k + 1 ∣ p.1 then
            (Finset.univ : Finset (Finset.Icc 1 k → Fin (p.2 + 1))).filter
              (fun a ↦ ∑ v : Finset.Icc 1 k, (v : ℕ) * (a v : ℕ) = p.2)
          else ∅),
            (algebraMap ℚ R (1 / ((p.1 / (k + 1)).factorial : ℚ)) *
              c (k + 1) ^ (p.1 / (k + 1))) *
              ∏ v : Finset.Icc 1 k,
                algebraMap ℚ R (1 / ((a v : ℕ).factorial : ℚ)) * c (v : ℕ) ^ (a v : ℕ) := by
        intro p; split_ifs <;> simp [Finset.mul_sum]
      simp_rw [hpush]; dsimp only [Dom]; rw [Finset.sum_sigma']
    rw [hmul_in]
    let fwd (q : Σ p : ℕ × ℕ, Finset.Icc 1 k → Fin (p.2 + 1)) (hq : q ∈ Dom) :
        Finset.Icc 1 (k + 1) → Fin (m + 1) := fun v ↦
      if hv : (v : ℕ) = k + 1 then
        ⟨q.1.1 / (k + 1), by
          simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hq
          have : q.1.1 / (k + 1) ≤ q.1.1 := Nat.div_le_self _ _; omega⟩
      else
        have hv2 := Finset.mem_Icc.mp v.2
        have hv_mem : (v : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hv2.1, by omega⟩
        ⟨(q.2 ⟨(v : ℕ), hv_mem⟩ : ℕ), by
          simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hq
          have hlt := (q.2 ⟨(v : ℕ), hv_mem⟩).2; omega⟩
    refine Finset.sum_bij fwd ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := hq; simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hq'
      split_ifs at hq' with hd
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
        rw [sum_Icc_succ]
        have htop : (fwd q hq ⟨k + 1, by simp⟩ : ℕ) = q.1.1 / (k + 1) := by simp [fwd]
        have hrest :
            ∑ x : Finset.Icc 1 k, (x : ℕ) * (fwd q hq (iccCastEmb k x) : ℕ) =
            ∑ x : Finset.Icc 1 k, (x : ℕ) * (q.2 x : ℕ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            have hxne : (x : ℕ) ≠ k + 1 := by have := (Finset.mem_Icc.mp x.2).2; omega
            simp [fwd, hxne]
        simp only [coe_iccCastEmb]; rw [htop, hrest, hq'.2, Nat.mul_div_cancel' hd, hq'.1]
      · simp at hq'
    · intro q₁ hq₁ q₂ hq₂ heq
      have hq₁' := hq₁; have hq₂' := hq₂
      simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hq₁' hq₂'
      split_ifs at hq₁' with hd₁
      · split_ifs at hq₂' with hd₂
        · obtain ⟨p1, b1⟩ := q₁; obtain ⟨p2, b2⟩ := q₂; dsimp only at hq₁' hq₂'
          have hk1 : p1.1 = p2.1 := by
            have hval : (fwd ⟨p1, b1⟩ hq₁ ⟨k + 1, by simp⟩ : ℕ) =
                (fwd ⟨p2, b2⟩ hq₂ ⟨k + 1, by simp⟩ : ℕ) :=
              congrArg (fun f ↦ (f ⟨k + 1, by simp⟩ : ℕ)) heq
            simp only [fwd, dite_true] at hval
            rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hval]
          cases Prod.ext hk1 (by omega : p1.2 = p2.2)
          have hb_eq : b1 = b2 := by
            ext x
            have hxne : (x : ℕ) ≠ k + 1 := by have := (Finset.mem_Icc.mp x.2).2; omega
            have hval : (fwd ⟨p1, b1⟩ hq₁ (iccCastEmb k x) : ℕ) =
                (fwd ⟨p1, b2⟩ hq₂ (iccCastEmb k x) : ℕ) :=
              congrArg (fun f ↦ (f (iccCastEmb k x) : ℕ)) heq
            simpa only [fwd, coe_iccCastEmb, hxne, ↓reduceDIte] using hval
          exact Sigma.ext rfl (heq_of_eq hb_eq)
        · simp at hq₂'
      · simp at hq₁'
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      let r := (a ⟨k + 1, by simp⟩ : ℕ); let p1 := (k + 1) * r
      let p2 := ∑ v : Finset.Icc 1 k, (v : ℕ) * (a (iccCastEmb k v) : ℕ)
      have hsum_split : p1 + p2 = m := by have h := ha; rw [sum_Icc_succ] at h; exact h
      let b : Finset.Icc 1 k → Fin (p2 + 1) := fun v ↦
        ⟨(a (iccCastEmb k v) : ℕ), by
          have hle : (v : ℕ) * (a (iccCastEmb k v) : ℕ) ≤ p2 :=
            Finset.single_le_sum (f := fun u : Finset.Icc 1 k ↦ (u : ℕ) * (a (iccCastEmb k u) : ℕ))
              (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ v)
          have hv1 : 1 ≤ (v : ℕ) := (Finset.mem_Icc.mp v.2).1; nlinarith⟩
      have hmem : (⟨(p1, p2), b⟩ : Σ p : ℕ × ℕ, Finset.Icc 1 k → Fin (p.2 + 1)) ∈ Dom := by
        simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal]
        refine ⟨hsum_split, ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r, rfl⟩ h)]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      refine ⟨⟨(p1, p2), b⟩, hmem, ?_⟩
      ext v
      by_cases hv : (v : ℕ) = k + 1
      · simp only [fwd, hv, dite_true, p1, r, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
        exact congrArg (fun u : Finset.Icc 1 (k + 1) ↦ (a u : ℕ)) (Subtype.ext hv.symm)
      · simp only [fwd, hv, dite_false, b]; rfl
    · intro q hq
      have hq' := hq; simp only [Dom, Finset.mem_sigma, Finset.mem_antidiagonal] at hq'
      split_ifs at hq' with hd
      · rw [prod_Icc_succ]; simp only [fwd, coe_iccCastEmb, dite_true]
        refine congrArg _ (Finset.prod_congr rfl fun x _ ↦ ?_)
        have hxne : (x : ℕ) ≠ k + 1 := by have := (Finset.mem_Icc.mp x.2).2; omega
        simp [hxne]
      · simp at hq'

/-- Partition-sum expansion of `charpolyCoeffPartition m A` over all tuples
$a : \{1, \dots, n + 1\} \to \{0, \dots, m\}$ satisfying $\sum_{v=1}^{n+1} v a_v = m$. -/
theorem charpolyCoeffPartition_eq_sum_partitions {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    charpolyCoeffPartition m A =
      ∑ a ∈ (Finset.univ : Finset (Finset.Icc 1 (n + 1) → Fin (m + 1))).filter
        (fun a ↦ ∑ v : Finset.Icc 1 (n + 1), (v : ℕ) * (a v : ℕ) = m),
        ∏ v : Finset.Icc 1 (n + 1),
          algebraMap ℚ R ((-1 : ℚ) ^ (a v : ℕ) /
            (((v : ℕ) : ℚ) ^ (a v : ℕ) * ((a v : ℕ).factorial : ℚ))) *
            (Matrix.trace (A ^ (v : ℕ))) ^ (a v : ℕ) := by
  rw [charpolyCoeffPartition_def]
  have hneg :
      -(∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) •
            (PowerSeries.X : PowerSeries R) ^ v) =
        ∑ v ∈ Finset.Icc 1 (n + 1),
          (-(algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v))) •
            (PowerSeries.X : PowerSeries R) ^ v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [neg_smul]
  rw [hneg, coeff_subst_exp_sum_Icc]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [neg_pow, show (-1 : R) ^ (a v : ℕ) = algebraMap ℚ R ((-1 : ℚ) ^ (a v : ℕ)) by simp,
    mul_pow, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul, ← map_mul]
  congr 2
  rw [one_div_pow ((v : ℕ) : ℚ) (a v : ℕ)]
  ring

private lemma coeff_subst_exp_log_neg_smul_X {R : Type*} [CommRing R] [Algebra ℚ R]
    (r : R) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.exp R).subst
      (-∑ v ∈ Finset.Icc 1 (k + 1),
        (algebraMap ℚ R (1 / (v : ℚ)) * r ^ v) • (PowerSeries.X : PowerSeries R) ^ v)) =
      if k = 0 then 1 else if k = 1 then -r else 0 := by
  have hsub : PowerSeries.HasSubst (-(r • (PowerSeries.X : PowerSeries R))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog_eq :
      (PowerSeries.exp R).subst
        ((PowerSeries.log R).subst (-(r • (PowerSeries.X : PowerSeries R)))) =
        (1 : PowerSeries R) - r • (PowerSeries.X : PowerSeries R) := by
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub,
      PowerSeries.subst_exp_log R, PowerSeries.subst_add hsub, ← map_one (PowerSeries.C (R := R)),
      PowerSeries.subst_C (1 : R), PowerSeries.subst_X hsub, ← sub_eq_add_neg]; rfl
  have hlog_coeff : ∀ v ≤ k + 1,
      PowerSeries.coeff v ((PowerSeries.log R).subst (-(r • (PowerSeries.X : PowerSeries R)))) =
        PowerSeries.coeff v (-∑ u ∈ Finset.Icc 1 (k + 1),
          (algebraMap ℚ R (1 / (u : ℚ)) * r ^ u) • (PowerSeries.X : PowerSeries R) ^ u) := by
    intro v hv
    rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ v]
    · rw [← neg_smul, smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      simp only [PowerSeries.coeff_log, ↓reduceIte, mul_one, smul_eq_mul, map_neg, map_sum,
        PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have hmem : v ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv0, hv⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0, Finset.sum_eq_single v]
        · simp only [↓reduceIte, mul_one]
          rw [neg_pow r v]
          have hsign : (-1 : R) ^ (v + 1) * (-1 : R) ^ v = -1 := by
            rw [← pow_add, show v + 1 + v = 2 * v + 1 by omega, pow_add, pow_mul]; norm_num
          rw [div_eq_mul_inv, map_mul, map_pow, one_div, map_neg, map_one, ← mul_assoc,
            mul_comm _ ((-1 : R) ^ v), ← mul_assoc, mul_comm ((-1 : R) ^ v) _, hsign, neg_one_mul]
          ring
        · intro u _ huv; simp [huv.symm]
        · intro hnot; exact absurd hmem hnot
    · intro d hd
      rw [← neg_smul, smul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
      simp [hd.symm]
  have hf1 : PowerSeries.HasSubst (-∑ v ∈ Finset.Icc 1 (k + 1),
      (algebraMap ℚ R (1 / (v : ℚ)) * r ^ v) • (PowerSeries.X : PowerSeries R) ^ v) :=
    hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (k + 1) _)
  have hf2 :
      PowerSeries.HasSubst ((PowerSeries.log R).subst (-(r • (PowerSeries.X : PowerSeries R)))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hlog_coeff 0 (Nat.zero_le _)]
      simp only [map_neg, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun u hu ↦ by
        have hu0 : u ≠ 0 := by have := (Finset.mem_Icc.mp hu).1; omega
        simp [hu0.symm])
  rw [coeff_subst_exp_eq_of_coeff_le hf1 hf2 (k + 1) (fun v hv ↦ (hlog_coeff v hv).symm) k
      (Nat.le_succ k), hlog_eq, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_X]
  split_ifs <;> simp_all

private lemma upperTriangular_pow_diag {K : Type*} [CommRing K] {N : ℕ}
    (T : Matrix (Fin N) (Fin N) K) (hT : ∀ i j : Fin N, j < i → T i j = 0) :
    ∀ v : ℕ, (∀ i j : Fin N, j < i → (T ^ v) i j = 0) ∧ ∀ i : Fin N, (T ^ v) i i = (T i i) ^ v
  | 0 => by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
    simp [hij.ne']
  | v + 1 => by
    obtain ⟨ih_lt, ih_diag⟩ := upperTriangular_pow_diag T hT v
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k < i
      · rw [ih_lt i k hki, zero_mul]
      · rw [hT k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]
    · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih_diag i, ← pow_succ]
      · intro k _ hki
        rcases lt_trichotomy k i with hlt | rfl | hgt
        · rw [ih_lt i k hlt, zero_mul]
        · exact absurd rfl hki
        · rw [hT k i hgt, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma coeff_prod_one_sub_smul_X_eq_zero {K : Type*} [CommRing K] {ι : Type*}
    (f : ι → K) (t : Finset ι) (d : ℕ) (hd : t.card < d) :
    PowerSeries.coeff d (∏ i ∈ t, (1 - f i • (PowerSeries.X : PowerSeries K))) = 0 := by
  classical
  induction t using Finset.induction_on generalizing d with
  | empty =>
    rcases eq_or_ne d 0 with rfl | hd0
    · simp at hd
    · simp [hd0]
  | @insert b t hb iht =>
    rw [Finset.card_insert_of_notMem hb] at hd
    rcases d with _ | d
    · omega
    · rw [Finset.prod_insert hb, sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul,
        PowerSeries.coeff_succ_X_mul, iht (d + 1) (by omega), iht d (by omega), smul_zero, sub_zero]

private lemma charpoly_coeff_eq_charpolyCoeffPartition_of_isUpperTriangular
    {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hT : ∀ i j : Fin (n + 1), j < i → T i j = 0) {m : ℕ} (hm : m ≤ n + 1) :
    T.charpoly.coeff (n + 1 - m) = charpolyCoeffPartition m T := by
  have hpow := upperTriangular_pow_diag T hT
  have htrace : ∀ v : ℕ, Matrix.trace (T ^ v) = ∑ i : Fin (n + 1), (T i i) ^ v := by
    intro v; simp only [Matrix.trace, Matrix.diag, (hpow v).2]
  have hchar : T.charpoly = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (T i i)) :=
    Matrix.charpoly_of_isUpperTriangular T hT
  have hprod_ps :
      PowerSeries.coeff m (∏ i : Fin (n + 1), (1 - (T i i) • (PowerSeries.X : PowerSeries K))) =
        (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (T i i))).coeff (n + 1 - m) := by
    suffices hgen : ∀ (s : Finset (Fin (n + 1))) (r : ℕ), r ≤ s.card →
        PowerSeries.coeff r (∏ i ∈ s, (1 - (T i i) • (PowerSeries.X : PowerSeries K))) =
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (T i i))).coeff (s.card - r) by
      simpa using hgen Finset.univ m (by simpa using hm)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro r hr
      simp only [Finset.card_empty, Nat.le_zero] at hr
      subst hr; simp
    | @insert a s ha ih =>
      intro r hr
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      rw [Finset.card_insert_of_notMem ha] at hr
      rcases r with _ | r
      · simp only [PowerSeries.coeff_zero_X_mul, smul_zero, sub_zero, Nat.sub_zero,
          Polynomial.coeff_X_mul, ih 0 (Nat.zero_le _)]
        have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (T i i))).natDegree ≤ s.card := by
          calc
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (T i i))).natDegree
              ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (T i i)).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum
              (f := fun i ↦ (Polynomial.X - Polynomial.C (T i i)).natDegree)
              (g := fun _ ↦ 1) fun i _ ↦
              (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
            _ = s.card := by simp
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_succ_self _)),
          mul_zero, sub_zero]
      · rw [PowerSeries.coeff_succ_X_mul, smul_eq_mul, ih r (by omega),
          show s.card + 1 - (r + 1) = s.card - r by omega]
        by_cases hrs : r + 1 ≤ s.card
        · rw [show s.card - r = (s.card - (r + 1)) + 1 by omega, Polynomial.coeff_X_mul,
            ih (r + 1) hrs]
        · have hzero1 := coeff_prod_one_sub_smul_X_eq_zero (fun i ↦ T i i) s (r + 1) (not_le.mp hrs)
          have hlt : s.card < r + 1 := not_le.mp hrs
          have h0 : s.card - r = 0 := by omega
          rw [h0, Polynomial.coeff_X_mul_zero, hzero1]
  rw [hchar, ← hprod_ps, charpolyCoeffPartition_def]
  have hsum_trace :
      -∑ v ∈ Finset.Icc 1 (n + 1),
        (algebraMap ℚ K (1 / (v : ℚ)) * Matrix.trace (T ^ v)) •
          (PowerSeries.X : PowerSeries K) ^ v =
      ∑ i : Fin (n + 1),
        (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ K (1 / (v : ℚ)) * (T i i) ^ v) • (PowerSeries.X : PowerSeries K) ^ v) := by
    simp_rw [htrace, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_neg_distrib]
  rw [hsum_trace]
  have hexp_prod :
      (PowerSeries.exp K).subst (∑ i : Fin (n + 1),
        (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ K (1 / (v : ℚ)) * (T i i) ^ v) • (PowerSeries.X : PowerSeries K) ^ v)) =
      ∏ i : Fin (n + 1),
        (PowerSeries.exp K).subst (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ K (1 / (v : ℚ)) * (T i i) ^ v) • (PowerSeries.X : PowerSeries K) ^ v) := by
    generalize hs : (Finset.univ : Finset (Fin (n + 1))) = s; clear hs
    induction s using Finset.induction_on with
    | empty => simp [PowerSeries.subst_zero_eq_C_constantCoeff]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha,
        coeff_subst_exp_add (hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (n + 1) _)) _,
        ih]
      refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_neg, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
        ite_eq_right (fun h ↦ absurd h.symm hx0), smul_zero]
  rw [hexp_prod]
  suffices hfactor : ∀ (s : Finset (Fin (n + 1))) (r : ℕ), r ≤ n + 1 →
      PowerSeries.coeff r (∏ i ∈ s,
        (PowerSeries.exp K).subst (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ K (1 / (v : ℚ)) * (T i i) ^ v) • (PowerSeries.X : PowerSeries K) ^ v)) =
      PowerSeries.coeff r (∏ i ∈ s, (1 - (T i i) • (PowerSeries.X : PowerSeries K))) by
    exact (hfactor Finset.univ m hm).symm
  intro s
  induction s using Finset.induction_on with
  | empty => intro r _; simp
  | @insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : p.1 + p.2 = r := Finset.mem_antidiagonal.mp hp
    have hp1 : p.1 ≤ r := by omega
    rw [ih p.2 (by omega)]
    congr 1
    rw [coeff_subst_exp_eq_of_coeff_le
      (hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (n + 1) _))
      (hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (p.1 + 1) _))
      p.1 (fun u hu ↦ coeff_neg_sum_Icc_eq _ (by omega) (by omega)) p.1 le_rfl,
      coeff_subst_exp_log_neg_smul_X, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_smul,
      PowerSeries.coeff_X]
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · simp [hp0]
    · rcases eq_or_ne p.1 1 with hp1' | hp1' <;> simp [hp0, hp1']

private lemma exists_isUpperTriangular_conj {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) K),
      ∃ (P T : Matrix (Fin k) (Fin k) K),
        IsUnit P.det ∧ (∀ i j : Fin k, j < i → T i j = 0) ∧ P⁻¹ * M * P = T
  | 0, _ => ⟨1, 0, by simp, fun i _ hij ↦ absurd hij (not_lt_of_ge (by simp)),
      by ext i; exact Fin.elim0 i⟩
  | k + 1, M => by
    have hdeg : M.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    obtain ⟨lam, hroot⟩ := IsAlgClosed.exists_root M.charpoly hdeg
    have hspec : lam ∈ spectrum K M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
    have hnot_unit : ¬ IsUnit (M - lam • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K)) := by
      intro hu; apply hspec
      have hneg := hu.neg; rwa [neg_sub, ← Algebra.algebraMap_eq_smul_one] at hneg
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot_unit
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hnot_unit
    have hMv : M *ᵥ v = lam • v := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_mul
    have hex : ∃ i₀ : Fin (k + 1), v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
    let Q : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i j ↦ if σ i = j then 1 else 0
    let Q_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
    have hQQ : Q * Q_inv = 1 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [Q, Q_inv, Matrix.one_apply]
      · intro m _ hm; simp [Q, hm.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hQ_det : IsUnit Q.det :=
      IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hQQ, Matrix.det_one])
    have hQ_inv_eq : Q⁻¹ = Q_inv := Matrix.inv_eq_right_inv hQQ
    let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Q⁻¹ * M * Q
    let v' : Fin (k + 1) → K := Q⁻¹ *ᵥ v
    have hv'0 : v' 0 ≠ 0 := by
      simp only [v', hQ_inv_eq, Matrix.mulVec, dotProduct, Q_inv, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm 0)]
      · simp [σ, hi₀]
      · intro j _ hj; simp [hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hM'v' : M' *ᵥ v' = lam • v' := by
      have hQv' : Q *ᵥ v' = v := by
        simp only [v', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_det, Matrix.one_mulVec]
      simp only [M', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQv', hMv, Matrix.mulVec_smul]
      rfl
    let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun i j ↦ if j = 0 then v' i else if i = j then 1 else 0
    have hP₀_tri : Matrix.BlockTriangular P₀ OrderDual.toDual := by
      intro i j hij
      have hlt : (i : ℕ) < (j : ℕ) := hij
      simp [P₀, show j ≠ 0 by intro h; simp [h] at hlt, show i ≠ j by intro h; simp [h] at hlt]
    have hP₀_det : IsUnit P₀.det := by
      rw [Matrix.det_of_isLowerTriangular P₀ hP₀_tri, Fin.prod_univ_succ]
      simp only [P₀, Matrix.of_apply, ↓reduceIte, Fin.succ_ne_zero, Finset.prod_const_one, mul_one]
      exact isUnit_iff_ne_zero.mpr hv'0
    let M'' : Matrix (Fin (k + 1)) (Fin (k + 1)) K := P₀⁻¹ * M' * P₀
    have hM''_col0 : ∀ i : Fin (k + 1), M'' i 0 = if i = 0 then lam else 0 := by
      have hP₀_e0 : P₀ *ᵥ Pi.single 0 1 = v' := by
        ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp [P₀]
        · intro j _ hj; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hvec : M'' *ᵥ Pi.single 0 1 = lam • Pi.single 0 1 := by
        have h1 : M'' *ᵥ Pi.single 0 1 = P₀⁻¹ *ᵥ (M' *ᵥ (P₀ *ᵥ Pi.single 0 1)) := by
          simp only [M'', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [h1, hP₀_e0, hM'v', Matrix.mulVec_smul, ← hP₀_e0, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hP₀_det, Matrix.one_mulVec]
      intro i; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hvec i
    let B : Matrix (Fin k) (Fin k) K := Matrix.of fun i j ↦ M'' i.succ j.succ
    obtain ⟨P₁, T₁, hP₁_det, hT₁_tri, hB_conj⟩ := exists_isUpperTriangular_conj k B
    let P₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ P₁ i' j') j) i
    let P₂_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ P₁⁻¹ i' j') j) i
    have hP₂_mul_inv : P₂ * P₂_inv = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [P₂, P₂_inv]
      · simp [P₂, P₂_inv, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · simp [P₂, P₂_inv, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hP₁_det) i') j'
        simpa [P₂, P₂_inv, Matrix.mul_apply, Matrix.one_apply] using hmul
    have hP₂_det : IsUnit P₂.det :=
      IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hP₂_mul_inv, Matrix.det_one])
    have hP₂_inv_eq : P₂⁻¹ = P₂_inv := Matrix.inv_eq_right_inv hP₂_mul_inv
    let T : Matrix (Fin (k + 1)) (Fin (k + 1)) K := P₂⁻¹ * M'' * P₂
    have hT_tri : ∀ i j : Fin (k + 1), j < i → T i j = 0 := by
      intro i j hij; simp only [T, hP₂_inv_eq, Matrix.mul_apply, Fin.sum_univ_succ]; revert j hij
      refine Fin.cases (fun j hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le j))) (fun i' ↦ ?_) i
      refine Fin.cases (fun _ ↦ by simp [P₂, P₂_inv, hM''_col0]) (fun j' hij ↦ ?_)
      have hsub : T₁ i' j' = 0 := hT₁_tri i' j' (Fin.succ_lt_succ_iff.mp hij)
      rw [← hB_conj, Matrix.mul_apply] at hsub
      simpa [P₂, P₂_inv, B, Matrix.mul_apply, Fin.sum_univ_succ, hM''_col0] using hsub
    exact ⟨Q * P₀ * P₂, T,
      by rw [Matrix.det_mul, Matrix.det_mul]; exact (hQ_det.mul hP₀_det).mul hP₂_det,
      hT_tri, by simp only [T, M'', M', Matrix.mul_inv_rev, Matrix.mul_assoc]⟩

private lemma map_charpolyCoeffPartition {n : ℕ} {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (m : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    φ (charpolyCoeffPartition m A) = charpolyCoeffPartition m (A.map φ) := by
  have hrat : ∀ q : ℚ, φ (algebraMap ℚ R q) = algebraMap ℚ S q :=
    fun q ↦ DFunLike.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) q
  have hsubst : PowerSeries.HasSubst (-∑ v ∈ Finset.Icc 1 (n + 1),
      (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) •
        (PowerSeries.X : PowerSeries R) ^ v) :=
    hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (n + 1) _)
  have hmap_subst :
      PowerSeries.map φ ((PowerSeries.exp R).subst
        (-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) •
            (PowerSeries.X : PowerSeries R) ^ v)) =
      ((PowerSeries.exp R).map φ).subst
        ((-∑ v ∈ Finset.Icc 1 (n + 1),
          (algebraMap ℚ R (1 / (v : ℚ)) * Matrix.trace (A ^ v)) •
            (PowerSeries.X : PowerSeries R) ^ v).map φ) :=
    PowerSeries.map_subst (h := φ) hsubst (PowerSeries.exp R)
  rw [charpolyCoeffPartition_def, charpolyCoeffPartition_def, ← PowerSeries.coeff_map,
    hmap_subst, PowerSeries.map_exp]
  congr 2; ext d
  rw [PowerSeries.coeff_map, map_neg, map_neg, map_neg]
  induction Finset.Icc 1 (n + 1) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, map_add]
    refine congrArg Neg.neg (congrArg₂ (· + ·) ?_ (neg_inj.mp ih))
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow]
    split_ifs with had
    · subst had; rw [← Matrix.map_pow]; simp [Matrix.trace, smul_eq_mul, hrat]
    · simp only [smul_zero, map_zero]

/-- Newton's identity relating characteristic polynomial coefficients to trace partitions:
for every $m \le n + 1$, the coefficient of $X^{n + 1 - m}$ in $\mathrm{charpoly}(A)$ equals
`charpolyCoeffPartition m A`. -/
theorem charpoly_coeff_eq_charpolyCoeffPartition {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {m : ℕ} (hm : m ≤ n + 1) :
    A.charpoly.coeff (n + 1 - m) = charpolyCoeffPartition m A := by
  let S₀ := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) S₀ :=
    Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) ℚ
  suffices huniv : U.charpoly.coeff (n + 1 - m) = charpolyCoeffPartition m U by
    let φ : S₀ →+* R := MvPolynomial.eval₂Hom (algebraMap ℚ R) (fun p ↦ A p.1 p.2)
    have hU_map : U.map φ = A := by ext i j; exact MvPolynomial.eval₂_X _ _ _
    have hchar : (A.charpoly).coeff (n + 1 - m) = φ (U.charpoly.coeff (n + 1 - m)) := by
      rw [← hU_map, Matrix.charpoly_map U φ, Polynomial.coeff_map]
    rw [hchar, huniv, map_charpolyCoeffPartition, hU_map]
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply MvPolynomial.funext
  intro M
  let ψ : S₀ →+* ℂ := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun p ↦ M p)
  have heval_eq : ∀ P : S₀, MvPolynomial.eval M (MvPolynomial.map (algebraMap ℚ ℂ) P) = ψ P :=
    fun P ↦ by simp [ψ, MvPolynomial.eval_map, MvPolynomial.eval₂Hom]
  rw [heval_eq, heval_eq]
  have hU_map : U.map ψ = Matrix.of M.curry := by ext i j; exact MvPolynomial.eval₂_X _ _ _
  rw [map_charpolyCoeffPartition, hU_map, ← Polynomial.coeff_map ψ, ← Matrix.charpoly_map U ψ,
    hU_map]
  obtain ⟨P, T, hP_det, hT_tri, hconj⟩ := exists_isUpperTriangular_conj (n + 1) (Matrix.of M.curry)
  have hM_eq : Matrix.of M.curry = P * T * P⁻¹ := by
    rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_det,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_det, Matrix.mul_one]
  have hchar_T : (Matrix.of M.curry).charpoly = T.charpoly := by
    have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hP_det
    have hconj_u : (hP_unit.unit : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * T *
        (hP_unit.unit : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)⁻¹ = Matrix.of M.curry := by
      rw [hP_unit.unit_spec, hM_eq]
    rw [← hconj_u]; exact Matrix.charpoly_units_conj hP_unit.unit T
  have htrace_T : ∀ v : ℕ, Matrix.trace ((Matrix.of M.curry) ^ v) = Matrix.trace (T ^ v) := by
    intro v
    have hpow_conj : (Matrix.of M.curry) ^ v = P * T ^ v * P⁻¹ := by
      rw [hM_eq]
      induction v with
      | zero => simp [Matrix.mul_nonsing_inv _ hP_det]
      | succ v ihv =>
        calc
          (P * T * P⁻¹) ^ (v + 1) = (P * T * P⁻¹) ^ v * (P * T * P⁻¹) := pow_succ _ v
          _ = (P * T ^ v * P⁻¹) * (P * T * P⁻¹) := by rw [ihv]
          _ = P * (T ^ v * (P⁻¹ * P) * T) * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * T ^ (v + 1) * P⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.mul_one, ← pow_succ]
    rw [hpow_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_det,
      Matrix.one_mul]
  have hpart_T : charpolyCoeffPartition m (Matrix.of M.curry) = charpolyCoeffPartition m T := by
    simp only [charpolyCoeffPartition_def, htrace_T]
  rw [hchar_T, hpart_T]
  exact charpoly_coeff_eq_charpolyCoeffPartition_of_isUpperTriangular T hT_tri hm

/-- Lemma 1 (Eq. `(3.8)`, `main.tex:446–468`): Cayley--Hamilton trace-partition inverse formula
for any $(n + 1) \times (n + 1)$ matrix $A$ with unit determinant over a commutative
$\mathbb{Q}$-algebra $R$:
$A^{-1} = (\det A)^{-1} \sum_{j=0}^n (-1)^n c_{n-j}(A) A^j$. -/
theorem inv_eq_sum_tracePartition {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hdet : IsUnit A.det) :
    A⁻¹ = Ring.inverse A.det • ∑ j : Fin (n + 1),
      ((-1 : R) ^ n * charpolyCoeffPartition (n - (j : ℕ)) A) • A ^ (j : ℕ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hch := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Finset.sum_range_succ'] at hch
    have hcoeff0 : A.charpoly.coeff 0 = (-1 : R) ^ (n + 1) * A.det := by
      have h := Matrix.det_eq_sign_charpoly_coeff A
      rw [Fintype.card_fin] at h
      rw [h, ← mul_assoc, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul]
      norm_num
    simp only [pow_zero, hcoeff0] at hch
    have hsum_shift :
        ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff (k + 1) • A ^ (k + 1) =
          (-1 : R) ^ n • (A * ∑ j : Fin (n + 1),
            ((-1 : R) ^ n * A.charpoly.coeff ((j : ℕ) + 1)) • A ^ (j : ℕ)) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_smul_comm, smul_smul, ← mul_assoc, ← pow_add,
        show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    have hmul_one :
        A * (Ring.inverse A.det • ∑ j : Fin (n + 1),
          ((-1 : R) ^ n * charpolyCoeffPartition (n - (j : ℕ)) A) • A ^ (j : ℕ)) = 1 := by
      have hcoeff_eq :
          ∑ j : Fin (n + 1), ((-1 : R) ^ n * charpolyCoeffPartition (n - (j : ℕ)) A) • A ^ (j : ℕ) =
          ∑ j : Fin (n + 1), ((-1 : R) ^ n * A.charpoly.coeff ((j : ℕ) + 1)) • A ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
        have hidx : n + 1 - (n - (j : ℕ)) = (j : ℕ) + 1 := by omega
        rw [← charpoly_coeff_eq_charpolyCoeffPartition A (by omega), hidx]
      rw [hcoeff_eq, mul_smul_comm]
      have hstep :
          A * ∑ j : Fin (n + 1), ((-1 : R) ^ n * A.charpoly.coeff ((j : ℕ) + 1)) • A ^ (j : ℕ) =
            A.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
        have h1 :
            (-1 : R) ^ n • (A * ∑ j : Fin (n + 1),
              ((-1 : R) ^ n * A.charpoly.coeff ((j : ℕ) + 1)) • A ^ (j : ℕ)) =
            -(((-1 : R) ^ (n + 1) * A.det) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) := by
          rw [← hsum_shift]
          exact eq_neg_of_add_eq_zero_left hch
        have h2 := congrArg (fun M ↦ (-1 : R) ^ n • M) h1
        rw [smul_smul, ← pow_add, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow,
          one_smul] at h2
        rw [h2, smul_neg, smul_smul, pow_succ, ← mul_assoc, ← mul_assoc, ← pow_add,
          show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_smul,
          neg_neg]
      rw [hstep, smul_smul, Ring.inverse_mul_cancel _ hdet, one_smul]
    exact Matrix.inv_eq_right_inv hmul_one

/-- Specialization of Lemma 1 (`main.tex:446–468`) to `squareOpMatrix n a b d`. -/
theorem inv_squareOpMatrix_eq_sum_tracePartition {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b d : R) (hdet : IsUnit (squareOpMatrix n a b d).det) :
    (squareOpMatrix n a b d)⁻¹ =
      Ring.inverse (squareOpMatrix n a b d).det • ∑ j : Fin (n + 1),
        ((-1 : R) ^ n * charpolyCoeffPartition (n - (j : ℕ)) (squareOpMatrix n a b d)) •
          (squareOpMatrix n a b d) ^ (j : ℕ) :=
  inv_eq_sum_tracePartition (squareOpMatrix n a b d) hdet

/-- Counterexample for Lemma 1 (`main.tex:447`): `squareOpMatrix 1 (1 : ℚ) 0 1` is lower
triangular rather than diagonal (`(1, 0)` entry is `1 / 2 ≠ 0`). -/
theorem errata_lemma1_not_diagonal :
    squareOpMatrix 1 (1 : ℚ) 0 1 1 0 = 1 / 2 ∧ squareOpMatrix 1 (1 : ℚ) 0 1 1 0 ≠ 0 := by
  have h : squareOpMatrix 1 (1 : ℚ) 0 1 1 0 = 1 / 2 := by
    rw [squareOpMatrix_apply, opMatrix_apply]; norm_num
  exact ⟨h, by norm_num [h]⟩

/-- The $m$-th complete exponential Bell polynomial $B_m(w_1, \dots, w_m)$, defined as $m!$ times
the coefficient of $X^m$ in $\exp\bigl(\sum_{j=1}^m \frac{w_j}{j!} X^j\bigr)$. -/
noncomputable def completeBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (w : ℕ → R) : R :=
  (m.factorial : R) *
    PowerSeries.coeff m ((PowerSeries.exp R).subst
      (∑ j ∈ Finset.Icc 1 m,
        (algebraMap ℚ R (1 / (j.factorial : ℚ)) * w j) • PowerSeries.X ^ j))

/-- Definitional unfolding of `completeBellPoly`. -/
theorem completeBellPoly_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (w : ℕ → R) :
    completeBellPoly m w =
      (m.factorial : R) *
        PowerSeries.coeff m ((PowerSeries.exp R).subst
          (∑ j ∈ Finset.Icc 1 m,
            (algebraMap ℚ R (1 / (j.factorial : ℚ)) * w j) • PowerSeries.X ^ j)) := by rfl

/-- Partition-sum formula for the $m$-th complete exponential Bell polynomial:
$B_m(w_1, \dots, w_m) = m! \sum_{\sum_{j=1}^m j k_j = m}
\prod_{j=1}^m \frac{w_j^{k_j}}{(j!)^{k_j} k_j!}$. -/
theorem completeBellPoly_eq_sum_partitions {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (w : ℕ → R) :
    completeBellPoly m w =
      (m.factorial : R) *
        ∑ k ∈ (Finset.univ : Finset (Finset.Icc 1 m → Fin (m + 1))).filter
          (fun k ↦ ∑ j : Finset.Icc 1 m, (j : ℕ) * (k j : ℕ) = m),
          ∏ j : Finset.Icc 1 m,
            algebraMap ℚ R (1 / (((j : ℕ).factorial : ℚ) ^ (k j : ℕ) *
              ((k j : ℕ).factorial : ℚ))) * w (j : ℕ) ^ (k j : ℕ) := by
  rw [completeBellPoly_def, coeff_subst_exp_sum_Icc]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
  congr 2
  rw [one_div_pow ((j : ℕ).factorial : ℚ) (k j : ℕ), one_div_mul_one_div]
  congr 1; rw [mul_comm]

/-- Relation between `completeBellPoly` at $w_k = -(k-1)!\mathrm{tr}(A^k)$ and
`charpolyCoeffPartition m A` for $m \le n + 1$. -/
theorem charpolyCoeffPartition_eq_completeBellPoly {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {m : ℕ} (hm : m ≤ n + 1) :
    charpolyCoeffPartition m A =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        completeBellPoly m (fun k ↦ -(((k - 1).factorial : R) * Matrix.trace (A ^ k))) := by
  rw [completeBellPoly_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul, charpolyCoeffPartition_def]
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      (algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        (-(((j - 1).factorial : R) * Matrix.trace (A ^ j)))) •
          (PowerSeries.X : PowerSeries R) ^ j =
      (-(algebraMap ℚ R (1 / (j : ℚ)) * Matrix.trace (A ^ j))) •
        (PowerSeries.X : PowerSeries R) ^ j := by
    intro j hj
    congr 1
    rw [mul_neg, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (j - 1).factorial, ← map_mul]
    congr 2
    have hfj : (j.factorial : ℚ) = (j : ℚ) * ((j - 1).factorial : ℚ) := by
      cases j with
      | zero => simp at hj
      | succ j => simp [Nat.factorial_succ]
    rw [hfj]; field_simp
  rw [Finset.sum_congr rfl hterm]
  have hsum_neg :
      ∑ j ∈ Finset.Icc 1 m,
        (-(algebraMap ℚ R (1 / (j : ℚ)) * Matrix.trace (A ^ j))) •
          (PowerSeries.X : PowerSeries R) ^ j =
      -∑ j ∈ Finset.Icc 1 m,
        (algebraMap ℚ R (1 / (j : ℚ)) * Matrix.trace (A ^ j)) •
          (PowerSeries.X : PowerSeries R) ^ j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul]
  rw [hsum_neg]
  exact coeff_subst_exp_eq_of_coeff_le
    (hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow (n + 1) _))
    (hasSubst_neg_of_hasSubst (hasSubst_sum_Icc_smul_X_pow m _))
    m (fun u hu ↦ coeff_neg_sum_Icc_eq _ (by omega) hu) m le_rfl

/-- Lemma 2 (Eq. `(3.9)`, `main.tex:470–490`): complete exponential Bell polynomial formula for the
inverse of an $(n + 1) \times (n + 1)$ matrix $A$ with unit determinant:
$A^{-1} = (\det A)^{-1} \sum_{j=0}^n \frac{(-1)^n}{(n - j)!} B_{n-j}(w_1, \dots, w_{n-j}) A^j$,
where $w_k = -(k - 1)! \mathrm{tr}(A^k)$. -/
theorem inv_eq_sum_completeBellPoly {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hdet : IsUnit A.det) :
    A⁻¹ = Ring.inverse A.det • ∑ j : Fin (n + 1),
      ((-1 : R) ^ n * algebraMap ℚ R (1 / ((n - (j : ℕ)).factorial : ℚ)) *
        completeBellPoly (n - (j : ℕ))
          (fun k ↦ -(((k - 1).factorial : R) * Matrix.trace (A ^ k)))) • A ^ (j : ℕ) := by
  rw [inv_eq_sum_tracePartition A hdet]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  rw [charpolyCoeffPartition_eq_completeBellPoly A (by omega), mul_assoc]

/-- Specialization of Lemma 2 (`main.tex:470–490`) to `squareOpMatrix n a b d`. -/
theorem inv_squareOpMatrix_eq_sum_completeBellPoly {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b d : R) (hdet : IsUnit (squareOpMatrix n a b d).det) :
    (squareOpMatrix n a b d)⁻¹ =
      Ring.inverse (squareOpMatrix n a b d).det • ∑ j : Fin (n + 1),
        ((-1 : R) ^ n * algebraMap ℚ R (1 / ((n - (j : ℕ)).factorial : ℚ)) *
          completeBellPoly (n - (j : ℕ))
            (fun k ↦ -(((k - 1).factorial : R) *
              Matrix.trace ((squareOpMatrix n a b d) ^ k)))) •
          (squareOpMatrix n a b d) ^ (j : ℕ) :=
  inv_eq_sum_completeBellPoly (squareOpMatrix n a b d) hdet

/-- Counterexample for Lemma 2 (`main.tex:470–490`): at $n = 1$ on the literally diagonal matrix
$A = \text{squareOpMatrix } 1\ (1 : \mathbb{Q})\ (-1)\ 1 = \mathrm{diag}(2, 2)$ (with unit
determinant), summing over $j = 1, \dots, n$ with factor $(-1)^{n-1}/(n-j)!$ yields
$\frac{1}{4} I$, whereas $A^{-1} = \frac{1}{2} I$. -/
theorem errata_lemma2_dimension_sign :
    let A := squareOpMatrix 1 (1 : ℚ) (-1) 1
    (∀ i j : Fin 2, i ≠ j → A i j = 0) ∧
    IsUnit A.det ∧
    A.det⁻¹ • (((-1 : ℚ) ^ (1 - 1) / ((1 - 1).factorial : ℚ) *
      completeBellPoly (1 - 1) (fun k ↦ -(((k - 1).factorial : ℚ) * Matrix.trace (A ^ k)))) •
        A ^ (1 - 1)) ≠ A⁻¹ := by
  intro A
  have hdiag : ∀ i j : Fin 2, i ≠ j → A i j = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A, squareOpMatrix_apply, opMatrix_apply]
  have hdet : IsUnit A.det := isUnit_det_squareOpMatrix_of_isUnit 1 isUnit_one (by norm_num)
  refine ⟨hdiag, hdet, fun hEq ↦ ?_⟩
  have hmul := congrArg (fun M ↦ A * M) hEq
  rw [Matrix.mul_nonsing_inv _ hdet] at hmul
  have hdet4 : A.det = 4 := by simp [A, det_squareOpMatrix]; norm_num
  have hbell0 :
      completeBellPoly 0 (fun k ↦ -(((k - 1).factorial : ℚ) * Matrix.trace (A ^ k))) = 1 := by
    simp [completeBellPoly_def, PowerSeries.subst_zero_eq_C_constantCoeff]
  have hlhs :
      A * (A.det⁻¹ • (((-1 : ℚ) ^ (1 - 1) / ((1 - 1).factorial : ℚ) *
        completeBellPoly (1 - 1) (fun k ↦ -(((k - 1).factorial : ℚ) * Matrix.trace (A ^ k)))) •
          A ^ (1 - 1))) = (1 / 4 : ℚ) • A := by simp [hdet4, hbell0]
  rw [hlhs] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  have hA00 : A 0 0 = 2 := by simp [A, squareOpMatrix_apply, opMatrix_apply]; norm_num
  simp [hA00] at h00
  norm_num at h00

end CayleyHamiltonPartition

section HPolynomialsAndBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Theorem 2 (Eq. `(3.10)`, `main.tex:495–514`): the $i$-th polynomial in the $(n + 1)$-truncated
inverse family defined by the $i$-th row of $(M_{\mathcal{E}}(P_n; a, b, a, b + 1))^{-1}$. -/
noncomputable def hPolySeq (n : ℕ) (a b : R) (i : Fin (n + 1)) : R[X] :=
  ∑ j : Fin (n + 1), (unitStepOpMatrix n a b)⁻¹ i j • X ^ (j : ℕ)

/-- Definitional unfolding of `hPolySeq`. -/
theorem hPolySeq_def (n : ℕ) (a b : R) (i : Fin (n + 1)) :
    hPolySeq n a b i =
      ∑ j : Fin (n + 1), (unitStepOpMatrix n a b)⁻¹ i j • X ^ (j : ℕ) := by rfl

/-- The $k$-th polynomial $H_k(X; a, b)$ in the unit-step inverse family. -/
noncomputable def hPoly (k : ℕ) (a b : R) : R[X] :=
  hPolySeq k a b (Fin.last k)

/-- Definitional unfolding of `hPoly`. -/
theorem hPoly_def (k : ℕ) (a b : R) :
    hPoly k a b = hPolySeq k a b (Fin.last k) := by rfl

/-- Identification of `hPolySeq n a b` with `qPolySeq n a b (b + 1)`. -/
theorem hPolySeq_eq_qPolySeq (n : ℕ) (a b : R) (i : Fin (n + 1)) :
    hPolySeq n a b i = qPolySeq n a b (b + 1) i := by
  rw [hPolySeq_def, qPolySeq_def, unitStepOpMatrix_def]

/-- Identification of `hPoly k a b` with `qPoly k a b (b + 1)`. -/
theorem hPoly_eq_qPoly (k : ℕ) (a b : R) :
    hPoly k a b = qPoly k a b (b + 1) := by
  rw [hPoly_def, qPoly_def, hPolySeq_eq_qPolySeq]

/-- Truncation stability for `hPolySeq`: `hPolySeq n a b i = hPoly (i : ℕ) a b` whenever
`unitStepOpMatrix n a b` has unit determinant. -/
theorem hPolySeq_eq_hPoly (n : ℕ) {a b : R}
    (hdet : IsUnit (unitStepOpMatrix n a b).det) (i : Fin (n + 1)) :
    hPolySeq n a b i = hPoly (i : ℕ) a b := by
  rw [unitStepOpMatrix_def] at hdet
  rw [hPolySeq_eq_qPolySeq, hPoly_eq_qPoly]
  exact qPolySeq_eq_qPoly n hdet i

/-- Right-inverse property $\mathcal{E}[H_k(X; a, b); a, b, a, b + 1] = X^k$ whenever $a$ is a
unit. -/
theorem integralOp_hPoly (k : ℕ) {a b : R} (ha : IsUnit a) :
    integralOp a b a (b + 1) (hPoly k a b) = X ^ k := by
  rw [hPoly_eq_qPoly]
  exact integralOp_qPoly k ha (by simp)

private lemma natDegree_hPoly_le (k : ℕ) (a b : R) : (hPoly k a b).natDegree ≤ k := by
  rw [hPoly_def, hPolySeq_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le k).mpr ⟨Nat.zero_le k, ?_⟩)
  exact fun j _ ↦ (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le (j : ℕ)).trans (Nat.lt_succ_iff.mp j.2))

private lemma natDegree_bernoulli_le (k : ℕ) : (Polynomial.bernoulli k).natDegree ≤ k :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [Polynomial.coeff_bernoulli, ite_eq_right_iff]; intro hle; omega

private lemma eq_of_integralOp_one_zero_one_one_eq {k : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    (heq : integralOp (1 : R) 0 1 1 p = integralOp (1 : R) 0 1 1 q) : p = q := by
  have hpoly_sum : ∀ r : R[X], r.natDegree ≤ k →
      r = ∑ j : Fin (k + 1), r.coeff (j : ℕ) • X ^ (j : ℕ) := by
    intro r hr
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ r.coeff m • X ^ m)]
    simp_rw [smul_X_eq_monomial]
    exact Polynomial.as_sum_range' r (k + 1) (Nat.lt_succ_of_le hr)
  have hcoeff_at : ∀ r : R[X], r.natDegree ≤ k → ∀ m : Fin (k + 1),
      (integralOp (1 : R) 0 1 1 r).coeff (m : ℕ) =
        ((squareOpMatrix k (1 : R) 0 1)ᵀ *ᵥ (fun j : Fin (k + 1) ↦ r.coeff (j : ℕ))) m := by
    intro r hr m; conv_lhs => rw [hpoly_sum r hr]
    rw [integralOp_sum_monomial_self_eq_sum_squareOpMatrix, finsetSum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro j _ hj
      rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_X_pow,
        ite_eq_right (show (m : ℕ) ≠ (j : ℕ) by intro h; exact hj (Fin.ext h.symm)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  have hdet : IsUnit (squareOpMatrix k (1 : R) 0 1).det :=
    isUnit_det_squareOpMatrix_of_isUnit k isUnit_one (by simp)
  have hvec : (squareOpMatrix k (1 : R) 0 1)ᵀ *ᵥ (fun j : Fin (k + 1) ↦ p.coeff (j : ℕ)) =
      (squareOpMatrix k (1 : R) 0 1)ᵀ *ᵥ (fun j : Fin (k + 1) ↦ q.coeff (j : ℕ)) := by
    ext m; rw [← hcoeff_at p hp m, ← hcoeff_at q hq m, heq]
  have hdetT : IsUnit (squareOpMatrix k (1 : R) 0 1)ᵀ.det := by rwa [Matrix.det_transpose]
  have hcoeff := congrArg (fun v ↦ ((squareOpMatrix k (1 : R) 0 1)ᵀ)⁻¹ *ᵥ v) hvec
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec] at hcoeff
  rw [hpoly_sum p hp, hpoly_sum q hq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hcoeff j]

/-- Corollary 2 (Eq. `(3.11)`, `main.tex:519–547`) & Remark 2 (`main.tex:549–555`): at
$(a, b) = (1, 0)$, the $k$-th polynomial $H_k(X; 1, 0)$ equals the $k$-th Bernoulli polynomial
$B_k(X)$. -/
theorem hPoly_one_zero_eq_bernoulli (k : ℕ) :
    hPoly k (1 : R) 0 = (Polynomial.bernoulli k).map (algebraMap ℚ R) := by
  refine eq_of_integralOp_one_zero_one_one_eq (natDegree_hPoly_le k 1 0)
    (Polynomial.natDegree_map_le.trans (natDegree_bernoulli_le k)) ?_
  have h1 := integralOp_hPoly k (isUnit_one : IsUnit (1 : R)) (b := 0)
  rw [zero_add] at h1; rw [h1, integralOp_one_zero_one_one_bernoulli]

/-- Corollary 2 (Eq. `(3.11)`, `main.tex:519–547`): every entry `hPolySeq n (1 : R) 0 i` of the
matrix-inverse polynomial vector equals the Bernoulli polynomial $B_i(X)$. -/
theorem hPolySeq_one_zero_eq_bernoulli (n : ℕ) (i : Fin (n + 1)) :
    hPolySeq n (1 : R) 0 i = (Polynomial.bernoulli (i : ℕ)).map (algebraMap ℚ R) := by
  have hdet : IsUnit (unitStepOpMatrix n (1 : R) 0).det := by
    rw [isUnit_det_unitStepOpMatrix_iff]; exact Or.inr isUnit_one
  rw [hPolySeq_eq_hPoly n hdet i, hPoly_one_zero_eq_bernoulli]

/-- Remark 2 (`main.tex:549–555`): uniqueness of the Bernoulli polynomial as the preimage of $X^k$
under $\mathcal{E}[\cdot; 1, 0, 1, 1]$ in $R[X]$. -/
theorem integralOp_one_zero_one_one_eq_iff_eq_bernoulli {k : ℕ} {g : R[X]} :
    integralOp (1 : R) 0 1 1 g = X ^ k ↔ g = (Polynomial.bernoulli k).map (algebraMap ℚ R) := by
  constructor
  · intro heq
    have hg : g.natDegree ≤ k := by
      by_contra hlt
      have hgt : k < g.natDegree := Nat.lt_of_not_ge hlt
      have hg0 : g ≠ 0 := by rintro rfl; simp at hgt
      have hcoeff_lhs : (integralOp (1 : R) 0 1 1 g).coeff g.natDegree = g.coeff g.natDegree := by
        rw [coeff_integralOp, Finset.sum_eq_single g.natDegree]
        · rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
            div_self (by positivity : (g.natDegree : ℚ) + 1 ≠ 0)]
          simp
        · intro i hi hne
          rw [Finset.mem_Ico] at hi
          have hzero : i + 1 - g.natDegree = 0 := by omega
          simp [hzero]
        · intro hmem
          exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff g.natDegree) heq
      rw [hcoeff_lhs, Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hgt).symm,
        Polynomial.coeff_natDegree] at hcoeff
      exact g.leadingCoeff_ne_zero.mpr hg0 hcoeff
    refine eq_of_integralOp_one_zero_one_one_eq hg
      (Polynomial.natDegree_map_le.trans (natDegree_bernoulli_le k)) ?_
    rw [heq, integralOp_one_zero_one_one_bernoulli]
  · rintro rfl; exact integralOp_one_zero_one_one_bernoulli k

end HPolynomialsAndBernoulli

section DerivativeFormulas

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Section 4 (`main.tex:557–577`): general derivative formula
$\frac{d}{dX}\mathcal{E}[g(X); a, b, c, d] = c\,g(cX + d) - a\,g(aX + b)$. -/
theorem derivative_integralOp (a b c d : R) (g : R[X]) :
    Polynomial.derivative (integralOp a b c d g) =
      c • g.comp (C c * X + C d) - a • g.comp (C a * X + C b) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.add_comp, smul_add, hp, hq]; abel
  | monomial n r =>
    have hpow_deriv : ∀ u v : R,
        Polynomial.derivative ((C u * X + C v) ^ (n + 1)) =
          ((n + 1 : ℕ) : R[X]) * (C u * X + C v) ^ n * C u := fun u v ↦ by
      rw [Polynomial.derivative_pow]; simp [Polynomial.derivative_add, Polynomial.derivative_mul]
    rw [integralOp_monomial, Polynomial.derivative_smul, Polynomial.derivative_smul,
      Polynomial.derivative_sub, hpow_deriv c d, hpow_deriv a b, smul_sub]
    have hcancel : ∀ u v : R,
        algebraMap ℚ R (n + 1 : ℚ)⁻¹ • (((n + 1 : ℕ) : R[X]) * (C u * X + C v) ^ n * C u) =
          u • (C u * X + C v) ^ n := fun u v ↦ by
      have hcast : ((n + 1 : ℕ) : R[X]) = C (algebraMap ℚ R (n + 1 : ℚ)) := by simp
      rw [hcast, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
        ← C_mul, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, C_1, one_mul, mul_comm]
    rw [hcancel c d, hcancel a b, Polynomial.monomial_comp, Polynomial.monomial_comp]
    simp only [Polynomial.smul_eq_C_mul]; ring

private lemma integralOp_derivative (a b c d : R) (g : R[X]) :
    integralOp a b c d (Polynomial.derivative g) =
      g.comp (C c * X + C d) - g.comp (C a * X + C b) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.add_comp, hp, hq]; abel
  | monomial n r =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Polynomial.derivative_monomial, integralOp_monomial, Polynomial.monomial_comp,
        Polynomial.monomial_comp]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      have hcast : ((m + 1 : ℕ) : R) = algebraMap ℚ R (m + 1 : ℚ) := by simp
      simp only [hcast, Polynomial.smul_eq_C_mul]
      rw [← mul_assoc, ← map_mul C, mul_assoc r, ← map_mul, mul_inv_cancel₀ (by positivity),
        map_one, mul_one, mul_sub]

/-- Section 4 (`main.tex:565–577`): coefficient expansion of
$\frac{d}{dX}\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; a, b, c, d\bigr]$. -/
theorem derivative_integralOp_sum_range (a b c d : R) (n : ℕ) (α : ℕ → R) :
    Polynomial.derivative (integralOp a b c d (∑ i ∈ Finset.range (n + 1), α i • X ^ i)) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Ico k (n + 1),
          α i * algebraMap ℚ R (((i + 1).choose (k + 1) * (k + 1) : ℚ) / (i + 1 : ℚ)) *
            (c ^ (k + 1) * d ^ (i - k) - a ^ (k + 1) * b ^ (i - k))) • X ^ k := by
  rw [integralOp_sum_range, Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [pow_zero, Polynomial.derivative_smul, Polynomial.derivative_one, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul, smul_comm,
    ← smul_assoc]
  refine congrArg (· • X ^ k) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by simp
  have hmul : algebraMap ℚ R (((i + 1).choose (k + 1) : ℚ) / (i + 1 : ℚ)) *
      algebraMap ℚ R ((k + 1 : ℕ) : ℚ) =
      algebraMap ℚ R (((i + 1).choose (k + 1) * (k + 1) : ℚ) / (i + 1 : ℚ)) := by
    rw [← map_mul, div_mul_eq_mul_div, Nat.cast_add_one k]
  rw [hcast, smul_eq_mul, ← hmul]; simp only [Nat.add_sub_add_right]; ring

/-- Section 4 (`main.tex:579–588`): specialization $\frac{d}{dX}\mathcal{E}[g(X); 1, 0, 1, 1] =
g(X + 1) - g(X)$. -/
theorem derivative_integralOp_one_zero_one_one (g : R[X]) :
    Polynomial.derivative (integralOp (1 : R) 0 1 1 g) = g.comp (X + 1) - g := by
  rw [derivative_integralOp]; simp

/-- Section 4 (`main.tex:579–588`): coefficient expansion of
$\frac{d}{dX}\mathcal{E}\bigl[\sum_{i=0}^n \alpha_i X^i; 1, 0, 1, 1\bigr]$. -/
theorem derivative_integralOp_one_zero_one_one_sum_range (n : ℕ) (α : ℕ → R) :
    Polynomial.derivative (integralOp (1 : R) 0 1 1 (∑ i ∈ Finset.range (n + 1), α i • X ^ i)) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Ico (k + 1) (n + 1),
          α i * algebraMap ℚ R (((i + 1).choose (k + 1) * (k + 1) : ℚ) / (i + 1 : ℚ))) • X ^ k := by
  rw [derivative_integralOp_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ congrArg (· • X ^ k) ?_
  have hk' : k < n + 1 := Finset.mem_range.mp hk
  have hIco : Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  simp only [one_pow, Nat.sub_self, pow_zero, mul_one, sub_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [zero_pow (by have := (Finset.mem_Ico.mp hi).1; omega : i - k ≠ 0)]

/-- Section 4 (`main.tex:589–593`): derivation of the Bernoulli derivative identity
$\frac{d}{dX} B_n(X) = n B_{n-1}(X)$ via $\mathcal{E}[\cdot; 1, 0, 1, 1]$. -/
theorem derivative_bernoulli_of_integralOp : ∀ n : ℕ,
    (Polynomial.bernoulli n).derivative = (n : ℚ) • Polynomial.bernoulli (n - 1)
  | 0 => by simp
  | n + 1 => by
    have hbern : ∀ m : ℕ, integralOp (1 : ℚ) 0 1 1 (Polynomial.bernoulli m) = X ^ m :=
      fun m ↦ by simpa using integralOp_one_zero_one_one_bernoulli (R := ℚ) m
    have hlhs : integralOp (1 : ℚ) 0 1 1 ((Polynomial.bernoulli (n + 1)).derivative) =
        ((n + 1 : ℕ) : ℚ) • X ^ n := by
      have h1 : integralOp (1 : ℚ) 0 1 1 ((Polynomial.bernoulli (n + 1)).derivative) =
          Polynomial.derivative (integralOp (1 : ℚ) 0 1 1 (Polynomial.bernoulli (n + 1))) := by
        rw [derivative_integralOp_one_zero_one_one]
        simpa using integralOp_derivative (1 : ℚ) 0 1 1 (Polynomial.bernoulli (n + 1))
      rw [h1, hbern (n + 1), Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        ← Polynomial.smul_eq_C_mul]
    have hdeg1 : (Polynomial.bernoulli (n + 1)).derivative.natDegree ≤ n :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_of_le_add (natDegree_bernoulli_le _))
    have hdeg2 : (((n + 1 : ℕ) : ℚ) • Polynomial.bernoulli n).natDegree ≤ n :=
      (Polynomial.natDegree_smul_le _ _).trans (natDegree_bernoulli_le n)
    rw [Nat.add_sub_cancel]
    exact eq_of_integralOp_one_zero_one_one_eq hdeg1 hdeg2
      (hlhs.trans (by rw [LinearMap.map_smul, hbern n]))

/-- Counterexample showing that in the $(1, 0, 1, 1)$ derivative formula of Section 4
(`main.tex:582`), starting the constant-term sum at $j = 0$ rather than $j = 1$ disagrees with
$\frac{d}{dX}\mathcal{E}[1; 1, 0, 1, 1] = 0$ at $n = 0, P_0(X) = 1$. -/
theorem errata_section4_lower_index :
    (Polynomial.derivative (integralOp (1 : ℚ) 0 1 1 1)).coeff 0 = 0 ∧
      (∑ j ∈ Finset.range 1, ((j + 1).choose 1 : ℚ) * 1 / (j + 1 : ℚ)) = 1 := by
  rw [derivative_integralOp_one_zero_one_one]; simp

/-- Counterexample showing that writing $\alpha_{n-1} x^{n-1}$ instead of $n \alpha_n x^{n-1}$ in
the $x^{n-1}$ term of the $(1, 0, 1, 1)$ derivative formula (`main.tex:587`) fails for $n = 2,
P_2(X) = X^2$, where $\frac{d}{dX}\mathcal{E}[X^2; 1, 0, 1, 1] = 2 X + 1$ has $X^1$ coefficient
$2 \ne 0$. -/
theorem errata_section4_derivative_omitted_term :
    (Polynomial.derivative (integralOp (1 : ℚ) 0 1 1 (X ^ 2))).coeff 1 = 2 ∧
      (Polynomial.derivative (integralOp (1 : ℚ) 0 1 1 (X ^ 2))).coeff 1 ≠ 0 := by
  have hp : (X + 1 : ℚ[X]) ^ 2 - X ^ 2 = C (2 : ℚ) * X + 1 := by rw [C_ofNat 2]; ring
  have h : (Polynomial.derivative (integralOp (1 : ℚ) 0 1 1 (X ^ 2))).coeff 1 = 2 := by
    rw [derivative_integralOp_one_zero_one_one]; simp [hp, coeff_one]
  exact ⟨h, by rw [h]; norm_num⟩

end DerivativeFormulas
end Papers.arxiv_2406_08503
