module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Doron Zeilberger, "Bijective and
   Automated Approaches to Abel Sums", arXiv:2405.00881, https://arxiv.org/abs/2405.00881v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differential Recurrences and Rational-Logarithmic Kernel Theory for Abel Sums

This module formalizes under standard Lean axioms the differential-recurrence theory of Part II
("Getting differential recurrences") of Gil Kalai and Doron Zeilberger, *Bijective and Automated
Approaches to Abel Sums* (`arXiv:2405.00881v1`).

Rather than seeking pure shift recurrences for hypergeometric-kernel sums, the authors treat $r$
and $s$ as continuous variables and construct pairs of linear differential-recurrence equations in
$\partial / \partial r$ and $\partial / \partial s$ for general sums
$$a_n(r, s) = \sum_{k=0}^{n} F_{n,k} K(r, s, n, k)$$
whose kernels have rational logarithmic derivatives in $(r, s)$ and $k$. Specializing to the
binomial Abel kernel $(r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$ yields an explicit pair of
first-order differential-recurrence equations (`PaperD` sample output), from which Abel's original
identity at $x = 1$, $p = 0$, $q = 0$ follows automatically by solving an initial-value ODE in $s$.

## Main declarations

* `Papers.arxiv_2405_00881.kernelSum`: general kernel sum
  $\sum_{k=0}^{n} F_{n,k} K(r, s, n, k)$.
* `Papers.arxiv_2405_00881.kernelDiff_recurrence_r_of_summand`,
  `Papers.arxiv_2405_00881.kernelDiff_recurrence_s_of_summand`: summation transfer of higher-order
  analytic differential-recurrence operators (`iteratedDeriv`) in $r$ and $s$ from the summand to
  `kernelSum` over any nontrivially normed field.
* `Papers.arxiv_2405_00881.kernelLogDerivNum`,
  `Papers.arxiv_2405_00881.kernelLogDerivNum_pow_mul_iterate`,
  `Papers.arxiv_2405_00881.natDegree_kernelLogDerivNum_le`: cleared numerator sequence $P_i$ for
  iterated derivatives of a kernel satisfying $B \cdot \partial K = A \cdot K$, its exact algebraic
  iteration law $B^i \cdot \partial^{[i]} K = P_i \cdot K$, and the linear $k$-degree bound
  $\deg_k(P_i) \le i d$.
* `Papers.arxiv_2405_00881.RatLogDerivKernel`,
  `Papers.arxiv_2405_00881.kernelDiff_exists_op_of_field`,
  `Papers.arxiv_2405_00881.kernelDiff_exists_op_of_domain`: existence of nonzero
  differential-recurrence operators via finite-rank linear algebra whenever $(L + 1)(M + 1)$
  exceeds the cleared numerator $k$-degree plus one, instantiated concretely on the paper's Abel
  kernel in both $r$ (`abelRatLogDerivKernelR`) and $s$ (`abelRatLogDerivKernelS`).
* `Papers.arxiv_2405_00881.abelDiffPoly`,
  `Papers.arxiv_2405_00881.abelDiffPoly_pderiv_r_recurrence`,
  `Papers.arxiv_2405_00881.abelDiffPoly_pderiv_s_recurrence`: bivariate polynomial specialization
  over any commutative ring and unconditional algebraic proofs of both `PaperD` PDEs via
  `MvPolynomial.pderiv`.
* `Papers.arxiv_2405_00881.abelDiffSum`,
  `Papers.arxiv_2405_00881.abelDiffSum_deriv_r_recurrence`,
  `Papers.arxiv_2405_00881.abelDiffSum_deriv_r_recurrence_of_one_le`,
  `Papers.arxiv_2405_00881.abelDiffSum_deriv_s_recurrence`,
  `Papers.arxiv_2405_00881.abelDiffSum_deriv_s_recurrence_of_nonneg`: general integer-exponent
  Abel sum and analytic proofs of both `PaperD` differential-recurrence equations using `deriv` over
  nontrivially normed fields.
* `Papers.arxiv_2405_00881.abel_diff_uniqueness_real`,
  `Papers.arxiv_2405_00881.abelDiffSum_zero_zero_one_eq`: ODE uniqueness determination and the
  standalone differential proof of Abel's original identity
  $\sum_{k=0}^{n} \binom{n}{k} (r + k)^{k - 1} (s - k)^{n - k} = (r + s)^n / r$ over $\mathbb{R}$.

## Source correspondence

* General kernel sum (`main.tex` line 325): `kernelSum`, `kernelSum_def`.
* Differential-recurrence equations in $r$ and $s$ and summation from summand operators (`main.tex`
  lines 314–320, 329): `kernelDiff_recurrence_r_of_summand`,
  `kernelDiff_recurrence_s_of_summand`.
* Rational logarithmic derivative mechanism and solvability for sufficiently large orders
  (`main.tex` lines 325–330): `kernelLogDerivNum_pow_mul_iterate`,
  `natDegree_kernelLogDerivNum_le`, `RatLogDerivKernel`, `kernelDiff_exists_op_of_field`,
  `kernelDiff_exists_op_of_domain`, `kernelDiff_order_bound_linear`, `abelRatLogDerivKernelR`,
  `abelRatLogDerivKernelS`, `abelRatLogDerivKernelR_exists_op`,
  `abelRatLogDerivKernelS_exists_op`.
* `PaperD` sample output for $F_{n,k} = \binom{n}{k}$ and the Abel kernel (`main.tex` lines
  338–355): `abelDiffPoly`, `abelDiffPoly_pderiv_r_recurrence`, `abelDiffPoly_pderiv_s_recurrence`,
  `abelDiffSum`, `abelDiffSum_deriv_r_recurrence`, `abelDiffSum_deriv_r_recurrence_of_one_le`,
  `abelDiffSum_deriv_s_recurrence`, `abelDiffSum_deriv_s_recurrence_of_nonneg`.
* Uniqueness from differential recurrences and initial values (`main.tex` line 321) and automatic
  differential proof of Abel's original identity Eq. (8) at $x = 1, p = 0, q = 0$ (`main.tex` lines
  160–161, 357–358): `abelDiffSum_deriv_s_zero_zero`, `abelDiffSum_eval_neg_self`,
  `abel_diff_uniqueness_real`, `abelDiffSum_zero_zero_one_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00881

/-! ### 1. General Differential-Recurrence Sums and Summation Transfer -/

/-- The general finite hypergeometric-kernel sum
$\sum_{k=0}^{n} F(n, k)\, \mathrm{ker}(r, s, n, k)$ in two continuous parameters $r$ and $s$. -/
def kernelSum {K : Type*} [AddCommMonoid K] [Mul K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (n : ℕ) (r s : K) : K :=
  ∑ k ∈ Finset.range (n + 1), F n k * ker r s n k

/-- Definitional unfolding of `kernelSum` as a finite sum over `Finset.range (n + 1)`. -/
theorem kernelSum_def {K : Type*} [AddCommMonoid K] [Mul K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (n : ℕ) (r s : K) :
    kernelSum F ker n r s = ∑ k ∈ Finset.range (n + 1), F n k * ker r s n k := by
  rfl

@[simp, grind =]
theorem kernelSum_zero {K : Type*} [AddCommMonoid K] [Mul K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (r s : K) :
    kernelSum F ker 0 r s = F 0 0 * ker r s 0 0 := by
  simp [kernelSum]

/-- Recurrence splitting `kernelSum F ker (n + 1) r s` off its top `k = n + 1` term. -/
theorem kernelSum_succ {K : Type*} [AddCommMonoid K] [Mul K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (n : ℕ) (r s : K) :
    kernelSum F ker (n + 1) r s =
      (∑ k ∈ Finset.range (n + 1), F (n + 1) k * ker r s (n + 1) k) +
        F (n + 1) (n + 1) * ker r s (n + 1) (n + 1) := by
  rw [kernelSum, Finset.sum_range_succ]

/-- Extending a finite sum over `range (m + 1)` to `range (N + 1)` when `m ≤ N` via an indicator
guard `k ≤ m`. -/
private theorem sum_range_eq_sum_range_ite {α : Type*} [AddCommMonoid α]
    {m N : ℕ} (hm : m ≤ N) (g : ℕ → α) :
    ∑ k ∈ Finset.range (m + 1), g k =
      ∑ k ∈ Finset.range (N + 1), if k ≤ m then g k else 0 := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.add_le_add_right hm 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    simp [hk]
  · intro k _ hnot
    rw [Finset.mem_range, Nat.lt_succ_iff] at hnot
    simp [hnot]

/-- Termwise iterated $r$-differentiation of `kernelSum` when each summand kernel is $C^i$ at $r$.
-/
theorem kernelDiff_iteratedDeriv_r_eq_sum {K : Type*} [NontriviallyNormedField K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (m i : ℕ) (r s : K)
    (hreg : ∀ k ≤ m, ContDiffAt K i (fun r' ↦ ker r' s m k) r) :
    iteratedDeriv i (fun r' ↦ kernelSum F ker m r' s) r =
      ∑ k ∈ Finset.range (m + 1), F m k * iteratedDeriv i (fun r' ↦ ker r' s m k) r := by
  simp only [kernelSum]
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_congr rfl fun k _ =>
      iteratedDeriv_const_mul_field (F m k) (fun r' ↦ ker r' s m k)
  · intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    exact contDiffAt_const.mul (hreg k hk)

/-- Termwise iterated $s$-differentiation of `kernelSum` when each summand kernel is $C^i$ at $s$.
-/
theorem kernelDiff_iteratedDeriv_s_eq_sum {K : Type*} [NontriviallyNormedField K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) (m i : ℕ) (r s : K)
    (hreg : ∀ k ≤ m, ContDiffAt K i (fun s' ↦ ker r s' m k) s) :
    iteratedDeriv i (fun s' ↦ kernelSum F ker m r s') s =
      ∑ k ∈ Finset.range (m + 1), F m k * iteratedDeriv i (fun s' ↦ ker r s' m k) s :=
  kernelDiff_iteratedDeriv_r_eq_sum F (fun s' r' m' k' ↦ ker r' s' m' k') m i s r hreg

/-- Summation transfer for higher-order $r$-differential-recurrence operators: if the coefficients
`b` annihilate every summand (extended by zero for $k > n + j$), then `kernelSum F ker` satisfies
the corresponding linear $r$-differential recurrence of order $(L, M)$. -/
theorem kernelDiff_recurrence_r_of_summand {K : Type*} [NontriviallyNormedField K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) {L M : ℕ}
    (b : Fin (L + 1) → Fin (M + 1) → K) (n : ℕ) (r s : K)
    (hreg : ∀ (j : Fin (M + 1)), ∀ k ≤ n + j.1,
      ContDiffAt K L (fun r' ↦ ker r' s (n + j.1) k) r)
    (hann : ∀ k ≤ n + M,
      ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
        b i j * iteratedDeriv i.1
          (fun r' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r' s (n + j.1) k else 0) r = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
      b i j * iteratedDeriv i.1 (fun r' ↦ kernelSum F ker (n + j.1) r' s) r = 0 := by
  have hterm : ∀ (i : Fin (L + 1)) (j : Fin (M + 1)),
      iteratedDeriv i.1 (fun r' ↦ kernelSum F ker (n + j.1) r' s) r =
        ∑ k ∈ Finset.range (n + M + 1), iteratedDeriv i.1
          (fun r' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r' s (n + j.1) k else 0) r := by
    intro i j
    have hiL : (i.1 : WithTop ℕ∞) ≤ (L : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_of_lt_succ i.2
    rw [kernelDiff_iteratedDeriv_r_eq_sum F ker (n + j.1) i.1 r s
      (fun k hk ↦ (hreg j k hk).of_le hiL)]
    rw [sum_range_eq_sum_range_ite (Nat.add_le_add_left (Nat.le_of_lt_succ j.2) n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hkj
    · exact (iteratedDeriv_const_mul_field (F (n + j.1) k)
        (fun r' ↦ ker r' s (n + j.1) k)).symm
    · simp
  simp_rw [hterm, Finset.mul_sum]
  calc
    (∑ i : Fin (L + 1), ∑ j : Fin (M + 1), ∑ k ∈ Finset.range (n + M + 1),
        b i j * iteratedDeriv i.1
          (fun r' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r' s (n + j.1) k else 0) r)
        = ∑ i : Fin (L + 1), ∑ k ∈ Finset.range (n + M + 1), ∑ j : Fin (M + 1),
            b i j * iteratedDeriv i.1
              (fun r' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r' s (n + j.1) k else 0) r :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n + M + 1), ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
          b i j * iteratedDeriv i.1
            (fun r' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r' s (n + j.1) k else 0) r :=
          Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun k hk ↦
          hann k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Summation transfer for higher-order $s$-differential-recurrence operators: if the coefficients
`c` annihilate every summand (extended by zero for $k > n + j$), then `kernelSum F ker` satisfies
the corresponding linear $s$-differential recurrence of order $(L, M)$. -/
theorem kernelDiff_recurrence_s_of_summand {K : Type*} [NontriviallyNormedField K]
    (F : ℕ → ℕ → K) (ker : K → K → ℕ → ℕ → K) {L M : ℕ}
    (c : Fin (L + 1) → Fin (M + 1) → K) (n : ℕ) (r s : K)
    (hreg : ∀ (j : Fin (M + 1)), ∀ k ≤ n + j.1,
      ContDiffAt K L (fun s' ↦ ker r s' (n + j.1) k) s)
    (hann : ∀ k ≤ n + M,
      ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
        c i j * iteratedDeriv i.1
          (fun s' ↦ if k ≤ n + j.1 then F (n + j.1) k * ker r s' (n + j.1) k else 0) s = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
      c i j * iteratedDeriv i.1 (fun s' ↦ kernelSum F ker (n + j.1) r s') s = 0 :=
  kernelDiff_recurrence_r_of_summand F (fun s' r' m' k' ↦ ker r' s' m' k') c n s r hreg hann

/-! ### 2. Rational Logarithmic Derivative Kernel Theory and Instantiation -/

/-- Coefficientwise lift of a ring derivation `d : Derivation ℤ A A` to the univariate polynomial
ring `Polynomial A` (where the polynomial indeterminate represents the summation index $k$, so
`X` is killed by the continuous-parameter derivation). -/
noncomputable def kernelPolyDeriv {A : Type*} [CommRing A]
    (d : Derivation ℤ A A) : Derivation ℤ (Polynomial A) (Polynomial A) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

@[simp, grind =]
theorem kernelPolyDeriv_coeff {A : Type*} [CommRing A]
    (d : Derivation ℤ A A) (Q : Polynomial A) (m : ℕ) :
    (kernelPolyDeriv d Q).coeff m = d (Q.coeff m) := by
  rfl

@[simp, grind =]
theorem kernelPolyDeriv_C {A : Type*} [CommRing A]
    (d : Derivation ℤ A A) (a : A) :
    kernelPolyDeriv d (Polynomial.C a) = Polynomial.C (d a) := by
  ext m
  rcases m with _ | m <;> simp

@[simp, grind =]
theorem kernelPolyDeriv_X {A : Type*} [CommRing A]
    (d : Derivation ℤ A A) :
    kernelPolyDeriv d (Polynomial.X : Polynomial A) = 0 := by
  ext m
  simp [Polynomial.coeff_X, apply_ite d]

/-- Applying a coefficientwise derivation `kernelPolyDeriv d` never increases the polynomial degree
in $k$. -/
theorem natDegree_kernelPolyDeriv_le {A : Type*} [CommRing A]
    (d : Derivation ℤ A A) (Q : Polynomial A) :
    (kernelPolyDeriv d Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [kernelPolyDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]

/-- Cleared numerator sequence $P_i \in A[k]$ for the $i$-th derivative of a kernel $K$ satisfying
$B \cdot \partial K = A_{\mathrm{num}} \cdot K$, so that $B^i \cdot \partial^{[i]} K = P_i \cdot K$.
-/
noncomputable def kernelLogDerivNum {A : Type*} [CommRing A]
    (D : Derivation ℤ (Polynomial A) (Polynomial A))
    (numP denP : Polynomial A) : ℕ → Polynomial A
  | 0 => 1
  | i + 1 =>
      D (kernelLogDerivNum D numP denP i) * denP -
        (i : Polynomial A) * kernelLogDerivNum D numP denP i * D denP +
        kernelLogDerivNum D numP denP i * numP

@[simp, grind =]
theorem kernelLogDerivNum_zero {A : Type*} [CommRing A]
    (D : Derivation ℤ (Polynomial A) (Polynomial A)) (numP denP : Polynomial A) :
    kernelLogDerivNum D numP denP 0 = 1 := by
  rfl

@[simp, grind =]
theorem kernelLogDerivNum_succ {A : Type*} [CommRing A]
    (D : Derivation ℤ (Polynomial A) (Polynomial A)) (numP denP : Polynomial A) (i : ℕ) :
    kernelLogDerivNum D numP denP (i + 1) =
      D (kernelLogDerivNum D numP denP i) * denP -
        (i : Polynomial A) * kernelLogDerivNum D numP denP i * D denP +
        kernelLogDerivNum D numP denP i * numP := by
  rfl

/-- Exact algebraic iteration identity for rational logarithmic derivatives: in any commutative
ring `S` equipped with a derivation `dS` compatible with `D` along `φ : Polynomial A →+* S`, if an
element `kerEl : S` satisfies the cleared logarithmic-derivative equation
`φ denP * dS kerEl = φ numP * kerEl`, then `(φ denP) ^ i * dS^[i] kerEl = φ (P_i) * kerEl` for all
`i : ℕ`. -/
theorem kernelLogDerivNum_pow_mul_iterate {A S : Type*} [CommRing A] [CommRing S]
    (D : Derivation ℤ (Polynomial A) (Polynomial A))
    (dS : Derivation ℤ S S) (φ : Polynomial A →+* S)
    (hφ : ∀ Q, dS (φ Q) = φ (D Q))
    (numP denP : Polynomial A) (kerEl : S)
    (hker : φ denP * dS kerEl = φ numP * kerEl) (i : ℕ) :
    φ denP ^ i * (dS : S → S)^[i] kerEl = φ (kernelLogDerivNum D numP denP i) * kerEl := by
  induction i with
  | zero => simp
  | succ i ih =>
    set yi : S := (dS : S → S)^[i] kerEl
    have hdiff := congrArg dS ih
    rw [dS.leibniz, dS.leibniz, dS.leibniz_pow, hφ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, smul_eq_mul] at hdiff
    have hmul := congrArg (φ denP * ·) hdiff
    have hpow_term :
        φ denP * (↑i * (φ denP ^ (i - 1) * φ (D denP))) * yi =
          ↑i * φ (kernelLogDerivNum D numP denP i) * φ (D denP) * kerEl := by
      rcases i with _ | i
      · simp
      · calc
          φ denP * (↑(i + 1) * (φ denP ^ i * φ (D denP))) * yi
              = ↑(i + 1) * (φ denP ^ (i + 1) * yi) * φ (D denP) := by
                rw [pow_succ']; ring
          _ = ↑(i + 1) * (φ (kernelLogDerivNum D numP denP (i + 1)) * kerEl) * φ (D denP) := by
                rw [ih]
          _ = ↑(i + 1) * φ (kernelLogDerivNum D numP denP (i + 1)) * φ (D denP) * kerEl := by
                ring
    have hlhs :
        φ denP * (φ denP ^ i * dS yi + yi * (↑i * (φ denP ^ (i - 1) * φ (D denP)))) =
          φ denP ^ (i + 1) * (dS : S → S)^[i + 1] kerEl +
            ↑i * φ (kernelLogDerivNum D numP denP i) * φ (D denP) * kerEl := by
      rw [Function.iterate_succ_apply', pow_succ']
      linear_combination hpow_term
    have hrhs :
        φ denP * (φ (kernelLogDerivNum D numP denP i) * dS kerEl +
            kerEl • dS (φ (kernelLogDerivNum D numP denP i))) =
          (φ (D (kernelLogDerivNum D numP denP i)) * φ denP +
            φ (kernelLogDerivNum D numP denP i) * φ numP) * kerEl := by
      rw [hφ, smul_eq_mul]
      calc
        φ denP * (φ (kernelLogDerivNum D numP denP i) * dS kerEl +
            kerEl * φ (D (kernelLogDerivNum D numP denP i)))
            = φ (D (kernelLogDerivNum D numP denP i)) * φ denP * kerEl +
                φ (kernelLogDerivNum D numP denP i) * (φ denP * dS kerEl) := by ring
        _ = (φ (D (kernelLogDerivNum D numP denP i)) * φ denP +
              φ (kernelLogDerivNum D numP denP i) * φ numP) * kerEl := by rw [hker]; ring
    rw [hlhs, hrhs] at hmul
    rw [kernelLogDerivNum_succ]
    simp only [map_add, map_sub, map_mul, map_natCast]
    linear_combination hmul

/-- Rational logarithmic derivative tower degree bound: if `D` does not increase `natDegree` and
both `numP` and `denP` have degree at most `d`, then `kernelLogDerivNum D numP denP i` has degree
at most `i * d`. -/
theorem natDegree_kernelLogDerivNum_le {A : Type*} [CommRing A]
    (D : Derivation ℤ (Polynomial A) (Polynomial A))
    (hD : ∀ Q, (D Q).natDegree ≤ Q.natDegree)
    {numP denP : Polynomial A} {d : ℕ}
    (hnum : numP.natDegree ≤ d) (hden : denP.natDegree ≤ d) (i : ℕ) :
    (kernelLogDerivNum D numP denP i).natDegree ≤ i * d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [kernelLogDerivNum_succ]
    set Pi := kernelLogDerivNum D numP denP i
    have hmul_id : i * d + d = (i + 1) * d := by ring
    have h1 : (D Pi * denP).natDegree ≤ (i + 1) * d :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add ((hD Pi).trans ih) hden).trans_eq hmul_id)
    have h2 : ((i : Polynomial A) * Pi * D denP).natDegree ≤ (i + 1) * d :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_natCast, zero_add]; exact ih))
          ((hD denP).trans hden)).trans_eq hmul_id)
    have h3 : (Pi * numP).natDegree ≤ (i + 1) * d :=
      Polynomial.natDegree_mul_le.trans ((Nat.add_le_add ih hnum).trans_eq hmul_id)
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)

/-- A hypergeometric-kernel family of derivative order `L` and shift order `M` whose logarithmic
derivative $\partial K_{n+j} / K_{n+j} = A_j(k) / B(k)$ and shift ratio
$(F_{n+j,k} K_{n+j,k}) / (F_{n,k} K_{n,k}) = U_j(k) / V_M(k)$ are rational in the summation index
$k$ with bounded $k$-degrees over a coefficient ring `A`. -/
@[ext]
structure RatLogDerivKernel (A : Type*) [CommRing A] (L M : ℕ) where
  /-- Ring derivation on the continuous-parameter coefficient ring `A`. -/
  coeffDeriv : Derivation ℤ A A
  /-- Numerator $A_j(k)$ of $\partial K_{n+j} / K_{n+j}$ for $0 \le j \le M$. -/
  logNum : Fin (M + 1) → Polynomial A
  /-- Common denominator $B(k)$ of $\partial K_{n+j} / K_{n+j}$. -/
  logDen : Polynomial A
  /-- Cleared numerator $U_j(k)$ of $(F_{n+j,k} K_{n+j,k}) / (F_{n,k} K_{n,k})$. -/
  shiftNum : Fin (M + 1) → Polynomial A
  /-- Common denominator $V_M(k)$ of $(F_{n+j,k} K_{n+j,k}) / (F_{n,k} K_{n,k})$. -/
  shiftDen : Polynomial A
  /-- Degree bound in $k$ on `logNum j` and `logDen`. -/
  logDeg : ℕ
  /-- Degree bound in $k$ on `shiftNum j`. -/
  shiftDeg : ℕ
  /-- Every logarithmic-derivative numerator has $k$-degree at most `logDeg`. -/
  natDegree_logNum_le : ∀ j, (logNum j).natDegree ≤ logDeg
  /-- The common logarithmic-derivative denominator has $k$-degree at most `logDeg`. -/
  natDegree_logDen_le : logDen.natDegree ≤ logDeg
  /-- Every shift numerator has $k$-degree at most `shiftDeg`. -/
  natDegree_shiftNum_le : ∀ j, (shiftNum j).natDegree ≤ shiftDeg

/-- The cleared numerator polynomial in $A[k]$ for the $(i, j)$-th basis term
$\partial^i (F_{n+j,k} K_{n+j,k})$ after factoring out $F_{n,k} K_{n,k} / (B(k)^L V_M(k))$. -/
noncomputable def RatLogDerivKernel.clearedNum {A : Type*} [CommRing A] {L M : ℕ}
    (ker : RatLogDerivKernel A L M) (i : Fin (L + 1)) (j : Fin (M + 1)) : Polynomial A :=
  kernelLogDerivNum (kernelPolyDeriv ker.coeffDeriv) (ker.logNum j) ker.logDen i.1 *
    ker.logDen ^ (L - i.1) * ker.shiftNum j

theorem RatLogDerivKernel.clearedNum_def {A : Type*} [CommRing A] {L M : ℕ}
    (ker : RatLogDerivKernel A L M) (i : Fin (L + 1)) (j : Fin (M + 1)) :
    ker.clearedNum i j =
      kernelLogDerivNum (kernelPolyDeriv ker.coeffDeriv) (ker.logNum j) ker.logDen i.1 *
        ker.logDen ^ (L - i.1) * ker.shiftNum j := by
  rfl

/-- Uniform $k$-degree bound on all cleared basis numerators `ker.clearedNum i j`: the $i$-th
derivative contributes at most $i \cdot \mathrm{logDeg}$, clearing $B(k)^i$ to $B(k)^L$ contributes
at most $(L - i) \cdot \mathrm{logDeg}$, and $U_j(k)$ contributes at most $\mathrm{shiftDeg}$,
yielding $L \cdot \mathrm{logDeg} + \mathrm{shiftDeg}$ independent of $(i, j)$. -/
theorem RatLogDerivKernel.natDegree_clearedNum_le {A : Type*} [CommRing A] {L M : ℕ}
    (ker : RatLogDerivKernel A L M) (i : Fin (L + 1)) (j : Fin (M + 1)) :
    (ker.clearedNum i j).natDegree ≤ L * ker.logDeg + ker.shiftDeg := by
  have hi : i.1 ≤ L := Nat.le_of_lt_succ i.2
  have hP : (kernelLogDerivNum (kernelPolyDeriv ker.coeffDeriv)
      (ker.logNum j) ker.logDen i.1).natDegree ≤ i.1 * ker.logDeg :=
    natDegree_kernelLogDerivNum_le _ (natDegree_kernelPolyDeriv_le _)
      (ker.natDegree_logNum_le j) ker.natDegree_logDen_le i.1
  have hB : (ker.logDen ^ (L - i.1)).natDegree ≤ (L - i.1) * ker.logDeg :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (L - i.1) ker.natDegree_logDen_le)
  calc
    (ker.clearedNum i j).natDegree
        ≤ i.1 * ker.logDeg + (L - i.1) * ker.logDeg + ker.shiftDeg :=
          Polynomial.natDegree_mul_le.trans <| Nat.add_le_add
            (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hB))
            (ker.natDegree_shiftNum_le j)
    _ = L * ker.logDeg + ker.shiftDeg := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hi]

/-- Core finite-rank linear algebra lemma: any family of $(L + 1)(M + 1)$ polynomials over a field
`E` of degree at most `N` admits a nonzero `E`-linear relation whenever
`N + 1 < (L + 1) * (M + 1)`. -/
private theorem exists_ne_zero_poly_rel_of_lt {E : Type*} [Field E] {L M N : ℕ}
    (fam : Fin (L + 1) → Fin (M + 1) → Polynomial E)
    (hdeg : ∀ i j, (fam i j).natDegree ≤ N)
    (hdim : N + 1 < (L + 1) * (M + 1)) :
    ∃ b : Fin (L + 1) → Fin (M + 1) → E,
      b ≠ 0 ∧ ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (b i j) * fam i j = 0 := by
  have hmem : ∀ i j, fam i j ∈ Polynomial.degreeLT E (N + 1) := fun i j ↦ by
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le (hdeg i j)
  let φ : (Fin (L + 1) × Fin (M + 1) → E) →ₗ[E] Polynomial.degreeLT E (N + 1) :=
    { toFun := fun v ↦
        ⟨∑ p : Fin (L + 1) × Fin (M + 1), v p • fam p.1 p.2,
          Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (v p) (hmem p.1 p.2)⟩
      map_add' := fun u v ↦ by ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext; simp [mul_smul, Finset.smul_sum] }
  let ψ : (Fin (L + 1) × Fin (M + 1) → E) →ₗ[E] (Fin (N + 1) → E) :=
    (Polynomial.degreeLTEquiv E (N + 1)).toLinearMap.comp φ
  have hnot_inj : ¬ Function.Injective ψ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hle
    omega
  rw [← LinearMap.ker_eq_bot] at hnot_inj
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_inj
  refine ⟨fun i j ↦ v (i, j), fun hb0 ↦ hv_ne (by ext ⟨i, j⟩; exact congr_fun (congr_fun hb0 i) j),
    ?_⟩
  rw [LinearMap.mem_ker] at hv_mem
  have hφ0 : φ v = 0 := (Polynomial.degreeLTEquiv E (N + 1)).injective (by simpa [ψ] using hv_mem)
  simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Polynomial.smul_eq_C_mul,
    Submodule.coe_zero] using congrArg Subtype.val hφ0

/-- Existence of a nonzero differential-recurrence operator over any field `E`: when the number of
operator coefficients `(L + 1) * (M + 1)` exceeds `L * ker.logDeg + ker.shiftDeg + 1`, there is a
nonzero `b` annihilating the cleared numerator polynomial in $k$ identically. -/
theorem kernelDiff_exists_op_of_field {E : Type*} [Field E] {L M : ℕ}
    (ker : RatLogDerivKernel E L M)
    (hdim : L * ker.logDeg + ker.shiftDeg + 1 < (L + 1) * (M + 1)) :
    ∃ b : Fin (L + 1) → Fin (M + 1) → E,
      b ≠ 0 ∧
        ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (b i j) * ker.clearedNum i j = 0 :=
  exists_ne_zero_poly_rel_of_lt ker.clearedNum ker.natDegree_clearedNum_le hdim

/-- Existence of a nonzero integral/polynomial differential-recurrence operator over any integral
domain `A` (such as `MvPolynomial (Fin 2) K` in the continuous variables $(r, s)$): clearing
denominators in `FractionRing A` yields a nonzero operator `b : Fin (L + 1) → Fin (M + 1) → A`
annihilating the cleared numerator polynomial in `Polynomial A`. -/
theorem kernelDiff_exists_op_of_domain {A : Type*} [CommRing A] [IsDomain A] {L M : ℕ}
    (ker : RatLogDerivKernel A L M)
    (hdim : L * ker.logDeg + ker.shiftDeg + 1 < (L + 1) * (M + 1)) :
    ∃ b : Fin (L + 1) → Fin (M + 1) → A,
      b ≠ 0 ∧
        ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (b i j) * ker.clearedNum i j = 0 := by
  let E := FractionRing A
  let famE : Fin (L + 1) → Fin (M + 1) → Polynomial E :=
    fun i j ↦ (ker.clearedNum i j).map (algebraMap A E)
  have hdegE : ∀ i j, (famE i j).natDegree ≤ L * ker.logDeg + ker.shiftDeg := fun i j ↦
    Polynomial.natDegree_map_le.trans (ker.natDegree_clearedNum_le i j)
  obtain ⟨bE, hbE_ne, hbE_rel⟩ := exists_ne_zero_poly_rel_of_lt famE hdegE hdim
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun p : Fin (L + 1) × Fin (M + 1) ↦ bE p.1 p.2)
  choose b hb using fun i j ↦ hd (i, j)
  have hd_ne : (d : A) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hinj : Function.Injective (algebraMap A E) := IsFractionRing.injective A E
  refine ⟨b, ?_, ?_⟩
  · intro hb0
    have ⟨i, j, hij⟩ : ∃ i j, bE i j ≠ 0 := by
      by_contra! hall
      exact hbE_ne (funext fun i ↦ funext fun j ↦ hall i j)
    have hbij : b i j = 0 := by simp [hb0]
    have hsmul : (d : A) • bE i j = 0 := by rw [← hb i j, hbij, map_zero]
    rw [Algebra.smul_def, mul_eq_zero] at hsmul
    rcases hsmul with hd0 | h0
    · exact hd_ne (hinj (by rwa [map_zero]))
    · exact hij h0
  · apply Polynomial.map_injective (algebraMap A E) hinj
    rw [Polynomial.map_zero, Polynomial.map_sum]
    calc
      ∑ i : Fin (L + 1),
          Polynomial.map (algebraMap A E)
            (∑ j : Fin (M + 1), Polynomial.C (b i j) * ker.clearedNum i j)
          = ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
              Polynomial.C (algebraMap A E (b i j)) * famE i j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Polynomial.map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.map_mul, Polynomial.map_C]
      _ = Polynomial.C (algebraMap A E (d : A)) *
            ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (bE i j) * famE i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [hb i j, Algebra.smul_def, Polynomial.C_mul, mul_assoc]
      _ = 0 := by rw [hbE_rel, mul_zero]

/-- Explicit order sufficiency for linear shift degree growth: for any logarithmic degree bound `d`
and linear shift degree parameters `d', d₀` (`shiftDeg ≤ d' * M + d₀`), choosing `L = d' + 1` and
`M = (d' + 1) * d + d₀ + 1` strictly satisfies the solvability inequality
`L * d + (d' * M + d₀) + 1 < (L + 1) * (M + 1)`. -/
theorem kernelDiff_order_bound_linear (d d' d₀ : ℕ) :
    let L := d' + 1
    let M := (d' + 1) * d + d₀ + 1
    L * d + (d' * M + d₀) + 1 < (L + 1) * (M + 1) := by
  dsimp only
  have h1 : (d' + 1) * d + (d' * ((d' + 1) * d + d₀ + 1) + d₀) + 1 =
      (d' + 1) * ((d' + 1) * d + d₀ + 1) := by ring
  have h2 : (d' + 1 + 1) * ((d' + 1) * d + d₀ + 1 + 1) =
      (d' + 1) * ((d' + 1) * d + d₀ + 1) + ((d' + 1) * d + d₀ + d' + 3) := by ring
  omega

/-- Cleared numerator polynomial $U_j(k) \in (R[r, s])[k]$ for the hypergeometric-Abel shift ratio
$\frac{\binom{n+j}{k} (s - k)^j}{\binom{n}{k}} = \frac{U_j(k)}{V_M(k)}$, where $X_0 = r$ and
$X_1 = s$. -/
noncomputable def abelKernelShiftNum (R : Type*) [CommRing R]
    (n M : ℕ) (j : Fin (M + 1)) : Polynomial (MvPolynomial (Fin 2) R) :=
  (∏ m ∈ Finset.range j.1, (n + m + 1 : Polynomial (MvPolynomial (Fin 2) R))) *
    (∏ m ∈ Finset.Ico j.1 M,
      ((n + m + 1 : Polynomial (MvPolynomial (Fin 2) R)) - Polynomial.X)) *
    (Polynomial.C (MvPolynomial.X 1) - Polynomial.X) ^ j.1

/-- Common denominator polynomial $V_M(k) = \prod_{m=0}^{M-1} (n + m + 1 - k)$ for the
hypergeometric-Abel shift ratios of order at most $M$. -/
noncomputable def abelKernelShiftDen (R : Type*) [CommRing R]
    (n M : ℕ) : Polynomial (MvPolynomial (Fin 2) R) :=
  ∏ m ∈ Finset.range M, ((n + m + 1 : Polynomial (MvPolynomial (Fin 2) R)) - Polynomial.X)

private theorem natDegree_sub_X_le_one {A : Type*} [CommRing A] (c : Polynomial A)
    (hc : c.natDegree = 0) : (c - Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) Polynomial.natDegree_X_le)

private theorem natDegree_prod_le_card {A ι : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (hf : ∀ m ∈ s, (f m).natDegree ≤ 1) :
    (∏ m ∈ s, f m).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact Polynomial.natDegree_mul_le.trans <|
      (Nat.add_le_add (hf a (Finset.mem_insert_self a t))
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))).trans_eq (Nat.add_comm _ _)

private theorem natDegree_abelKernelShiftNum_le (R : Type*) [CommRing R]
    (n M : ℕ) (j : Fin (M + 1)) :
    (abelKernelShiftNum R n M j).natDegree ≤ M := by
  let P1 : Polynomial (MvPolynomial (Fin 2) R) :=
    ∏ m ∈ Finset.range j.1, (n + m + 1 : Polynomial (MvPolynomial (Fin 2) R))
  let P2 : Polynomial (MvPolynomial (Fin 2) R) :=
    ∏ m ∈ Finset.Ico j.1 M, ((n + m + 1 : Polynomial (MvPolynomial (Fin 2) R)) - Polynomial.X)
  let P3 : Polynomial (MvPolynomial (Fin 2) R) :=
    (Polynomial.C (MvPolynomial.X 1) - Polynomial.X) ^ j.1
  have hj : j.1 ≤ M := Nat.le_of_lt_succ j.2
  have hcast_deg : ∀ r : ℕ,
      ((n + r + 1 : Polynomial (MvPolynomial (Fin 2) R))).natDegree = 0 := fun r ↦ by
    have hcast : ((n + r + 1 : ℕ) : Polynomial (MvPolynomial (Fin 2) R)) =
        (n : Polynomial _) + (r : Polynomial _) + 1 := by push_cast; rfl
    rw [← hcast, Polynomial.natDegree_natCast]
  have h1 : P1.natDegree = 0 := by
    dsimp only [P1]
    apply Nat.eq_zero_of_le_zero
    induction j.1 with
    | zero => simp
    | succ r ihr =>
      rw [Finset.prod_range_succ]
      exact Polynomial.natDegree_mul_le.trans (by rw [hcast_deg r, add_zero]; exact ihr)
  have h2 : P2.natDegree ≤ M - j.1 := by
    simpa [P2, Nat.card_Ico] using natDegree_prod_le_card (Finset.Ico j.1 M) _ fun m _ ↦
      natDegree_sub_X_le_one _ (hcast_deg m)
  have h3 : P3.natDegree ≤ j.1 :=
    Polynomial.natDegree_pow_le.trans <|
      (Nat.mul_le_mul_left j.1 (natDegree_sub_X_le_one _ (Polynomial.natDegree_C _))).trans_eq
        (Nat.mul_one j.1)
  change (P1 * P2 * P3).natDegree ≤ M
  exact Polynomial.natDegree_mul_le.trans <|
    (Nat.add_le_add (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1.le h2)) h3).trans
      (by omega)

/-- Casted Pascal identity `((n + 1) : R) * n.choose k = (n + 1 - k) * (n + 1).choose k` valid for
all `k ≤ n + 1` in any commutative ring `R`. -/
private theorem nat_succ_mul_choose_cast {R : Type*} [CommRing R] (n : ℕ) {k : ℕ}
    (hk : k ≤ n + 1) :
    ((n : R) + 1) * (n.choose k : R) = ((n : R) + 1 - (k : R)) * ((n + 1).choose k : R) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] at h
  linear_combination h

/-- Exact evaluation certificate for `abelKernelShiftNum` and `abelKernelShiftDen`: for every index
$k$ and shift $0 \le j \le M$, evaluating at $k$ gives the exact cleared Pascal-kernel relation
$\binom{n}{k} U_j(k) = \binom{n+j}{k} V_M(k) (s - k)^j$ in `MvPolynomial (Fin 2) R`. -/
theorem abelKernelShift_identity (R : Type*) [CommRing R] (n M : ℕ)
    (j : Fin (M + 1)) (k : ℕ) :
    (n.choose k : MvPolynomial (Fin 2) R) *
        (abelKernelShiftNum R n M j).eval (k : MvPolynomial (Fin 2) R) =
      ((n + j.1).choose k : MvPolynomial (Fin 2) R) *
        (abelKernelShiftDen R n M).eval (k : MvPolynomial (Fin 2) R) *
        (MvPolynomial.X 1 - (k : MvPolynomial (Fin 2) R)) ^ j.1 := by
  have hj : j.1 ≤ M := Nat.le_of_lt_succ j.2
  have hpascal : ∀ t : ℕ,
      (n.choose k : MvPolynomial (Fin 2) R) *
          ∏ m ∈ Finset.range t, ((n + m + 1 : MvPolynomial (Fin 2) R)) =
        ((n + t).choose k : MvPolynomial (Fin 2) R) *
          ∏ m ∈ Finset.range t, ((n + m + 1 : MvPolynomial (Fin 2) R) - k) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, iht]
      have hstep : ((n + t).choose k : MvPolynomial (Fin 2) R) * (n + t + 1) =
          ((n + t + 1).choose k : MvPolynomial (Fin 2) R) *
            ((n + t + 1 : MvPolynomial (Fin 2) R) - k) := by
        rcases le_or_gt k (n + t + 1) with hle | hgt
        · have hp := nat_succ_mul_choose_cast (R := MvPolynomial (Fin 2) R) (n + t) hle
          push_cast at hp
          linear_combination hp
        · simp [Nat.choose_eq_zero_of_lt (by omega : n + t < k), Nat.choose_eq_zero_of_lt hgt]
      calc
        ((n + t).choose k : MvPolynomial (Fin 2) R) *
            (∏ m ∈ Finset.range t, ((n + m + 1 : MvPolynomial (Fin 2) R) - k)) * (n + t + 1)
            = (((n + t).choose k : MvPolynomial (Fin 2) R) * (n + t + 1)) *
                ∏ m ∈ Finset.range t, ((n + m + 1 : MvPolynomial (Fin 2) R) - k) := by ring
        _ = ((n + t + 1).choose k : MvPolynomial (Fin 2) R) *
              ((∏ m ∈ Finset.range t, ((n + m + 1 : MvPolynomial (Fin 2) R) - k)) *
                ((n + t + 1 : MvPolynomial (Fin 2) R) - k)) := by rw [hstep]; ring
  unfold abelKernelShiftNum abelKernelShiftDen
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_natCast,
    Polynomial.eval_one]
  rw [← mul_assoc, ← mul_assoc, hpascal j.1]
  have hsplit := Finset.prod_range_mul_prod_Ico
    (fun m ↦ ((n + m + 1 : MvPolynomial (Fin 2) R) - k)) hj
  linear_combination ((n + j.1).choose k : MvPolynomial (Fin 2) R) *
    (MvPolynomial.X 1 - (k : MvPolynomial (Fin 2) R)) ^ j.1 * hsplit

/-- Concrete instantiation of `RatLogDerivKernel` for the $\partial / \partial r$ derivation on
the binomial Abel kernel $\binom{n}{k} (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$, where
$\frac{\partial_r K}{K} = \frac{k - 1 + p}{r + k}$ has $k$-degree $1$ and the cleared shift
numerators have $k$-degree at most $M$. -/
noncomputable def abelRatLogDerivKernelR (R : Type*) [CommRing R]
    (p : ℤ) (n L M : ℕ) : RatLogDerivKernel (MvPolynomial (Fin 2) R) L M where
  coeffDeriv := (MvPolynomial.pderiv 0).restrictScalars ℤ
  logNum _ := Polynomial.X + Polynomial.C ((p - 1 : ℤ) : MvPolynomial (Fin 2) R)
  logDen := Polynomial.X + Polynomial.C (MvPolynomial.X 0)
  shiftNum := abelKernelShiftNum R n M
  shiftDen := abelKernelShiftDen R n M
  logDeg := 1
  shiftDeg := M
  natDegree_logNum_le _ := (Polynomial.natDegree_add_le _ _).trans
    (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  natDegree_logDen_le := (Polynomial.natDegree_add_le _ _).trans
    (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
  natDegree_shiftNum_le := natDegree_abelKernelShiftNum_le R n M

/-- Concrete instantiation of `RatLogDerivKernel` for the $\partial / \partial s$ derivation on
the binomial Abel kernel $\binom{n}{k} (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$, where
$\frac{\partial_s K_{n+j}}{K_{n+j}} = \frac{n + j - k + q}{s - k}$ has $k$-degree $1$ and the
cleared shift numerators have $k$-degree at most $M$. -/
noncomputable def abelRatLogDerivKernelS (R : Type*) [CommRing R]
    (q : ℤ) (n L M : ℕ) : RatLogDerivKernel (MvPolynomial (Fin 2) R) L M where
  coeffDeriv := (MvPolynomial.pderiv 1).restrictScalars ℤ
  logNum j := Polynomial.C (((n : ℤ) + (j.1 : ℤ) + q : ℤ) : MvPolynomial (Fin 2) R) - Polynomial.X
  logDen := Polynomial.C (MvPolynomial.X 1) - Polynomial.X
  shiftNum := abelKernelShiftNum R n M
  shiftDen := abelKernelShiftDen R n M
  logDeg := 1
  shiftDeg := M
  natDegree_logNum_le _ := natDegree_sub_X_le_one _ (Polynomial.natDegree_C _)
  natDegree_logDen_le := natDegree_sub_X_le_one _ (Polynomial.natDegree_C _)
  natDegree_shiftNum_le := natDegree_abelKernelShiftNum_le R n M

/-- For every positive derivative order `1 ≤ L` and shift order `1 ≤ M` (in particular already at
first order `L = 1, M = 1`), the binomial Abel kernel admits a nonzero polynomial
$r$-differential-recurrence operator over `MvPolynomial (Fin 2) R`. -/
theorem abelRatLogDerivKernelR_exists_op {R : Type*} [CommRing R] [IsDomain R]
    (p : ℤ) (n : ℕ) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    ∃ b : Fin (L + 1) → Fin (M + 1) → MvPolynomial (Fin 2) R,
      b ≠ 0 ∧
        ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
          Polynomial.C (b i j) * (abelRatLogDerivKernelR R p n L M).clearedNum i j = 0 := by
  apply kernelDiff_exists_op_of_domain
  change L * 1 + M + 1 < (L + 1) * (M + 1)
  have hmul : 1 ≤ L * M := Nat.mul_le_mul hL hM
  nlinarith

/-- For every positive derivative order `1 ≤ L` and shift order `1 ≤ M` (in particular already at
first order `L = 1, M = 1`), the binomial Abel kernel admits a nonzero polynomial
$s$-differential-recurrence operator over `MvPolynomial (Fin 2) R`. -/
theorem abelRatLogDerivKernelS_exists_op {R : Type*} [CommRing R] [IsDomain R]
    (q : ℤ) (n : ℕ) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    ∃ c : Fin (L + 1) → Fin (M + 1) → MvPolynomial (Fin 2) R,
      c ≠ 0 ∧
        ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
          Polynomial.C (c i j) * (abelRatLogDerivKernelS R q n L M).clearedNum i j = 0 := by
  apply kernelDiff_exists_op_of_domain
  change L * 1 + M + 1 < (L + 1) * (M + 1)
  have hmul : 1 ≤ L * M := Nat.mul_le_mul hL hM
  nlinarith

/-! ### 3. `PaperD` Sample Output: Algebraic Polynomial PDEs and Analytic `deriv` PDEs -/

/-- Bivariate polynomial specialization of the binomial Abel sum over any commutative ring `R`,
for nonnegative exponent shifts `p, q : ℕ` (corresponding to integer parameters $p_{\mathrm{int}} =
p + 1 \ge 1$ and $q_{\mathrm{int}} = q \ge 0$), with `X 0` representing $r$ and `X 1` representing
$s$. -/
noncomputable def abelDiffPoly {R : Type*} [CommRing R] (p q : ℕ) (x : R) (n : ℕ) :
    MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C ((n.choose k : R) * x ^ k) *
      (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (k + p) *
      (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (n - k + q)

/-- Definitional unfolding of `abelDiffPoly` as a finite sum in `MvPolynomial (Fin 2) R`. -/
theorem abelDiffPoly_def {R : Type*} [CommRing R] (p q : ℕ) (x : R) (n : ℕ) :
    abelDiffPoly p q x n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C ((n.choose k : R) * x ^ k) *
          (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (k + p) *
          (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (n - k + q) := by
  rfl

/-- Extending a binomial-weighted sum from `range (n + 1)` to `range (n + 2)` since
`n.choose (n + 1) = 0`. -/
private theorem sum_range_succ_choose_mul {R : Type*} [Semiring R] (n : ℕ) (g : ℕ → R) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * g k) =
      ∑ k ∈ Finset.range (n + 2), (n.choose k : R) * g k := by
  rw [Finset.sum_range_succ (f := fun k ↦ (n.choose k : R) * g k) (n + 1),
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]

private theorem pderiv_abel_term_0 {R : Type*} [CommRing R] (c : R) (k a b : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
      (MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ a *
        (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ b) =
      MvPolynomial.C c *
        ((a : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (a - 1)) *
        (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ b := by
  have h1 : MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ a) =
      (a : MvPolynomial (Fin 2) R) * (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (a - 1) := by
    rw [MvPolynomial.pderiv_pow]; simp
  have h2 : MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ b) = 0 := by
    rw [MvPolynomial.pderiv_pow]; simp
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    h1, h2, mul_zero, add_zero]

private theorem pderiv_abel_term_1 {R : Type*} [CommRing R] (c : R) (k a b : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
      (MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ a *
        (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ b) =
      MvPolynomial.C c * (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ a *
        ((b : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (b - 1)) := by
  have h1 : MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ a) = 0 := by
    rw [MvPolynomial.pderiv_pow]; simp
  have h2 : MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ b) =
      (b : MvPolynomial (Fin 2) R) * (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (b - 1) := by
    rw [MvPolynomial.pderiv_pow]; simp
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    h1, mul_zero, zero_mul, zero_add, h2]

/-- Algebraic `MvPolynomial.pderiv 0` ($r$-partial derivative) differential-recurrence equation for
`abelDiffPoly p q x` over any commutative ring `R` (at integer shift $p_{\mathrm{int}} = p + 1$). -/
theorem abelDiffPoly_pderiv_r_recurrence {R : Type*} [CommRing R]
    (p q : ℕ) (x : R) (n : ℕ) :
    let P : MvPolynomial (Fin 2) R := MvPolynomial.C ((p : R) + 1);
    let N : MvPolynomial (Fin 2) R := MvPolynomial.C (n : R);
    let rP : MvPolynomial (Fin 2) R := MvPolynomial.X 0;
    let sP : MvPolynomial (Fin 2) R := MvPolynomial.X 1;
    -(P * N + N * sP - N + P + sP - 1) * abelDiffPoly p q x n +
      (N * rP + N * sP + rP + sP) * MvPolynomial.pderiv 0 (abelDiffPoly p q x n) +
      (N + P) * abelDiffPoly p q x (n + 1) -
      (N + rP + 1) * MvPolynomial.pderiv 0 (abelDiffPoly p q x (n + 1)) = 0 := by
  dsimp only
  have han : abelDiffPoly p q x n =
      ∑ k ∈ Finset.range (n + 2),
        MvPolynomial.C ((n.choose k : R) * x ^ k) *
          (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (k + p) *
          (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (n - k + q) := by
    rw [abelDiffPoly, Finset.sum_range_succ (n := n + 1), Nat.choose_succ_self, Nat.cast_zero,
      zero_mul, map_zero, zero_mul, zero_mul, add_zero]
  rw [han, abelDiffPoly, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [pderiv_abel_term_0, pderiv_abel_term_0]
  have hpas : ((n : MvPolynomial (Fin 2) R) + 1) * (n.choose k : MvPolynomial (Fin 2) R) =
      ((n : MvPolynomial (Fin 2) R) + 1 - (k : MvPolynomial (Fin 2) R)) *
        ((n + 1).choose k : MvPolynomial (Fin 2) R) := by
    simpa [map_add, map_sub, map_one, map_natCast] using congrArg (MvPolynomial.C (σ := Fin 2))
      (nat_succ_mul_choose_cast (R := R) n hk)
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, map_zero, mul_zero, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, map_add, map_natCast, map_one,
      Nat.cast_add]
    have hpos : 0 < n + 1 + p := by omega
    have hpow : (MvPolynomial.X 0 + ((n : MvPolynomial (Fin 2) R) + 1)) ^ (n + 1 + p) =
        (MvPolynomial.X 0 + ((n : MvPolynomial (Fin 2) R) + 1)) *
          (MvPolynomial.X 0 + ((n : MvPolynomial (Fin 2) R) + 1)) ^ (n + 1 + p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hpow]; ring
  · rw [show n + 1 - k + q = (n - k + q) + 1 by omega, pow_succ', MvPolynomial.C_mul,
      MvPolynomial.C_mul]
    simp only [map_add, map_one, map_natCast, Nat.cast_add]
    rcases Nat.eq_zero_or_pos (k + p) with hkp0 | hkp_pos
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ p = 0 := ⟨by omega, by omega⟩
      simp only [add_zero, pow_zero, Nat.cast_zero, zero_add, sub_zero, one_mul,
        zero_mul, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      ring
    · have hpow : (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) ^ (k + p) =
          (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) *
            (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) ^ (k + p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hkp_pos, pow_succ']
      rw [hpow]
      set rk : MvPolynomial (Fin 2) R :=
        (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) ^ (k + p - 1)
      set sk : MvPolynomial (Fin 2) R :=
        (MvPolynomial.X 1 - (k : MvPolynomial (Fin 2) R)) ^ (n - k + q)
      linear_combination
        ((-(p + MvPolynomial.X 1) * (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) +
            (MvPolynomial.X 0 + MvPolynomial.X 1) * ((k : MvPolynomial (Fin 2) R) + p)) *
          (MvPolynomial.C (x ^ k) * rk * sk)) * hpas

/-- Algebraic `MvPolynomial.pderiv 1` ($s$-partial derivative) differential-recurrence equation for
`abelDiffPoly p q x` over any commutative ring `R`. -/
theorem abelDiffPoly_pderiv_s_recurrence {R : Type*} [CommRing R]
    (p q : ℕ) (x : R) (n : ℕ) :
    let Q : MvPolynomial (Fin 2) R := MvPolynomial.C (q : R);
    let N : MvPolynomial (Fin 2) R := MvPolynomial.C (n : R);
    let sP : MvPolynomial (Fin 2) R := MvPolynomial.X 1;
    -(N + 1) * (Q + N - sP + 1) * abelDiffPoly p q x n +
      Q * abelDiffPoly p q x (n + 1) +
      (N - sP + 1) * MvPolynomial.pderiv 1 (abelDiffPoly p q x (n + 1)) = 0 := by
  dsimp only
  have han : abelDiffPoly p q x n =
      ∑ k ∈ Finset.range (n + 2),
        MvPolynomial.C ((n.choose k : R) * x ^ k) *
          (MvPolynomial.X 0 + MvPolynomial.C (k : R)) ^ (k + p) *
          (MvPolynomial.X 1 - MvPolynomial.C (k : R)) ^ (n - k + q) := by
    rw [abelDiffPoly, Finset.sum_range_succ (n := n + 1), Nat.choose_succ_self, Nat.cast_zero,
      zero_mul, map_zero, zero_mul, zero_mul, add_zero]
  rw [han, abelDiffPoly, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  rw [pderiv_abel_term_1]
  have hpas : ((n : MvPolynomial (Fin 2) R) + 1) * (n.choose k : MvPolynomial (Fin 2) R) =
      ((n : MvPolynomial (Fin 2) R) + 1 - k) * ((n + 1).choose k : MvPolynomial (Fin 2) R) := by
    simpa [map_add, map_sub, map_one, map_natCast] using congrArg (MvPolynomial.C (σ := Fin 2))
      (nat_succ_mul_choose_cast (R := R) n hk)
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, map_zero, mul_zero, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, map_natCast]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp
    · have hpow : (MvPolynomial.X 1 - ((n : MvPolynomial (Fin 2) R) + 1)) ^ q =
          (MvPolynomial.X 1 - ((n : MvPolynomial (Fin 2) R) + 1)) *
            (MvPolynomial.X 1 - ((n : MvPolynomial (Fin 2) R) + 1)) ^ (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, pow_succ']
      rw [show (((n + 1 : ℕ) : MvPolynomial (Fin 2) R)) = (n : MvPolynomial (Fin 2) R) + 1 by
        push_cast; rfl]
      rw [hpow]; ring
  · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
    rw [show n + 1 - k + q = (n - k + q) + 1 by omega, Nat.add_sub_cancel, pow_succ',
      MvPolynomial.C_mul, MvPolynomial.C_mul]
    simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one, map_natCast]
    linear_combination
      (-((q : MvPolynomial (Fin 2) R) + (n : MvPolynomial (Fin 2) R) - MvPolynomial.X 1 + 1) *
        (MvPolynomial.C (x ^ k) * (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) R)) ^ (k + p) *
          (MvPolynomial.X 1 - (k : MvPolynomial (Fin 2) R)) ^ (n - k + q))) * hpas

/-- The general integer-exponent binomial Abel sum
$$a_n(r, s) = \sum_{k=0}^{n} \binom{n}{k} (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$$
over any field `K`. -/
def abelDiffSum {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
      (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k

/-- Definitional unfolding of `abelDiffSum` as a finite sum over `Finset.range (n + 1)`. -/
theorem abelDiffSum_def {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    abelDiffSum p q x n r s =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k := by
  rfl

@[simp, grind =]
theorem abelDiffSum_zero {K : Type*} [Field K] (p q : ℤ) (x r s : K) :
    abelDiffSum p q x 0 r s = r ^ (p - 1) * s ^ q := by
  simp [abelDiffSum, sub_eq_neg_add, add_comm]

/-- `abelDiffSum` is an instance of `kernelSum` with hypergeometric factor $F_{n,k} = \binom{n}{k}$
and the binomial Abel kernel. -/
theorem abelDiffSum_eq_kernelSum {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    abelDiffSum p q x n r s =
      kernelSum (fun m k ↦ (m.choose k : K))
        (fun r' s' m k ↦
          (r' + (k : K)) ^ ((k : ℤ) - 1 + p) *
            (s' - (k : K)) ^ ((m : ℤ) - (k : ℤ) + q) * x ^ k)
        n r s := by
  simp only [abelDiffSum, kernelSum, mul_assoc]

/-- Evaluating the bivariate polynomial `abelDiffPoly p q x n` at `(r, s)` recovers
`abelDiffSum (p + 1) q x n r s`. -/
theorem abelDiffPoly_aeval_eq_abelDiffSum {K : Type*} [Field K]
    (p q : ℕ) (x : K) (n : ℕ) (r s : K) :
    MvPolynomial.aeval ![r, s] (abelDiffPoly p q x n) =
      abelDiffSum ((p : ℤ) + 1) (q : ℤ) x n r s := by
  rw [abelDiffPoly, abelDiffSum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  simp only [map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.algebraMap_self,
    RingHom.id_apply]
  have he1 : ((k : ℤ) - 1 + ((p : ℤ) + 1)) = ((k + p : ℕ) : ℤ) := by omega
  have he2 : ((n : ℤ) - (k : ℤ) + (q : ℤ)) = ((n - k + q : ℕ) : ℤ) := by omega
  rw [he1, he2, zpow_natCast, zpow_natCast]
  ring

private theorem hasDerivAt_shift_add_zpow {K : Type*} [NontriviallyNormedField K]
    (c : K) (m : ℤ) (r : K) (h : r + c ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (fun r' ↦ (r' + c) ^ m) ((m : K) * (r + c) ^ (m - 1)) r := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    HasDerivAt.comp (𝕜 := K) r (hasDerivAt_zpow m (r + c) h) ((hasDerivAt_id r).add_const c)

private theorem hasDerivAt_shift_sub_zpow {K : Type*} [NontriviallyNormedField K]
    (c : K) (m : ℤ) (s : K) (h : s - c ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (fun s' ↦ (s' - c) ^ m) ((m : K) * (s - c) ^ (m - 1)) s := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    HasDerivAt.comp (𝕜 := K) s (hasDerivAt_zpow m (s - c) h) ((hasDerivAt_id s).sub_const c)

/-- Analytic `HasDerivAt` formula for `r' ↦ abelDiffSum p q x n r' s` away from negative-exponent
$r$-poles (valid at all `r` whenever `1 ≤ p`). -/
theorem hasDerivAt_abelDiffSum_r {K : Type*} [NontriviallyNormedField K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K)
    (hr : ∀ k ≤ n, (k : ℤ) - 1 + p < 0 → r + (k : K) ≠ 0) :
    HasDerivAt (fun r' ↦ abelDiffSum p q x n r' s)
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) *
          ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k) r := by
  unfold abelDiffSum
  refine HasDerivAt.fun_sum fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hor : r + (k : K) ≠ 0 ∨ 0 ≤ (k : ℤ) - 1 + p :=
    (lt_or_ge ((k : ℤ) - 1 + p) 0).imp_left (hr k hk)
  have hd := hasDerivAt_shift_add_zpow (k : K) ((k : ℤ) - 1 + p) r hor
  rw [show (k : ℤ) - 1 + p - 1 = (k : ℤ) - 2 + p by omega] at hd
  simpa only [mul_assoc] using
    (hd.const_mul (n.choose k : K)).mul_const
      ((s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k)

/-- Analytic `HasDerivAt` formula for `s' ↦ abelDiffSum p q x n r s'` away from negative-exponent
$s$-poles (valid at all `s` whenever `0 ≤ q`). -/
theorem hasDerivAt_abelDiffSum_s {K : Type*} [NontriviallyNormedField K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K)
    (hs : ∀ k ≤ n, (n : ℤ) - (k : ℤ) + q < 0 → s - (k : K) ≠ 0) :
    HasDerivAt (fun s' ↦ abelDiffSum p q x n r s')
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          ((((n : ℤ) - (k : ℤ) + q : ℤ) : K) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) - 1 + q)) *
          x ^ k) s := by
  unfold abelDiffSum
  refine HasDerivAt.fun_sum fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hor : s - (k : K) ≠ 0 ∨ 0 ≤ (n : ℤ) - (k : ℤ) + q :=
    (lt_or_ge ((n : ℤ) - (k : ℤ) + q) 0).imp_left (hs k hk)
  have hd := hasDerivAt_shift_sub_zpow (k : K) ((n : ℤ) - (k : ℤ) + q) s hor
  rw [show (n : ℤ) - (k : ℤ) + q - 1 = (n : ℤ) - (k : ℤ) - 1 + q by omega] at hd
  simpa only [mul_assoc] using
    (hd.const_mul ((n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p))).mul_const (x ^ k)

/-- Helper law `z ^ (e + 1) = z * z ^ e` valid in any field whenever `z ≠ 0` or `0 ≤ e`. -/
private theorem zpow_add_one_of_ne_or_nonneg {K : Type*} [Field K]
    (z : K) (e : ℤ) (h : z ≠ 0 ∨ 0 ≤ e) :
    z ^ (e + 1) = z * z ^ e := by
  rcases h with hne | hnonneg
  · rw [zpow_add_one₀ hne, mul_comm]
  · lift e to ℕ using hnonneg
    norm_cast
    rw [pow_succ']

/-- Exact first-order $r$-differential-recurrence equation (`PaperD` output) for `abelDiffSum` over
any characteristic-zero nontrivially normed field `K`, away from negative-exponent poles of $a_n$
and $a_{n+1}$. -/
theorem abelDiffSum_deriv_r_recurrence {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K)
    (hr : ∀ k ≤ n + 1, (k : ℤ) - 1 + p < 0 → r + (k : K) ≠ 0)
    (hs : ∀ k ≤ n, (n : ℤ) - (k : ℤ) + q < 0 → s - (k : K) ≠ 0) :
    -((p : K) * (n : K) + (n : K) * s - (n : K) + (p : K) + s - 1) *
        abelDiffSum p q x n r s +
      ((n : K) * r + (n : K) * s + r + s) *
        deriv (fun r' ↦ abelDiffSum p q x n r' s) r +
      ((n : K) + (p : K)) * abelDiffSum p q x (n + 1) r s -
      ((n : K) + r + 1) *
        deriv (fun r' ↦ abelDiffSum p q x (n + 1) r' s) r = 0 := by
  rw [(hasDerivAt_abelDiffSum_r p q x n r s (fun k hk ↦ hr k (Nat.le_succ_of_le hk))).deriv,
    (hasDerivAt_abelDiffSum_r p q x (n + 1) r s hr).deriv]
  have han0 : abelDiffSum p q x n r s =
      ∑ k ∈ Finset.range (n + 2),
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k := by
    simpa only [abelDiffSum, mul_assoc] using sum_range_succ_choose_mul n
      (fun k ↦ (r + (k : K)) ^ ((k : ℤ) - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k)
  have hdn0 :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) *
          ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k) =
      ∑ k ∈ Finset.range (n + 2),
        (n.choose k : K) *
          ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k := by
    simpa only [mul_assoc] using sum_range_succ_choose_mul n
      (fun k ↦ ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) *
        (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k)
  rw [han0, hdn0, abelDiffSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hpas := nat_succ_mul_choose_cast (R := K) n hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_add]
    rw [show ((n : ℤ) + 1 - 1 + p) = (n : ℤ) + p by omega,
      show ((n : ℤ) + 1 - 2 + p) = (n : ℤ) + p - 1 by omega]
    by_cases hr0 : r + ((n : K) + 1) = 0
    · have hnonneg : 0 ≤ (n : ℤ) + p := by
        by_contra hneg
        exact hr (n + 1) le_rfl (by omega) (by simpa [Nat.cast_add] using hr0)
      rcases eq_or_lt_of_le hnonneg with heq | hpos
      · have hnp0 : ((n : K) + (p : K)) = 0 := by exact_mod_cast heq.symm
        simp [← heq, hnp0]
      · have hr_pow : (r + ((n : K) + 1)) ^ ((n : ℤ) + p) = 0 := by
          rw [hr0, zero_zpow _ (ne_of_gt hpos)]
        have hlin : (n : K) + r + 1 = 0 := by linear_combination hr0
        rw [hr_pow, hlin]
        ring
    · have hr_pow : (r + ((n : K) + 1)) ^ ((n : ℤ) + p) =
          (r + ((n : K) + 1)) * (r + ((n : K) + 1)) ^ ((n : ℤ) + p - 1) := by
        simpa using zpow_add_one_of_ne_or_nonneg (r + ((n : K) + 1)) ((n : ℤ) + p - 1) (Or.inl hr0)
      rw [hr_pow]; push_cast; ring
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
    have hs_or : s - (k : K) ≠ 0 ∨ 0 ≤ (n : ℤ) - (k : ℤ) + q :=
      (lt_or_ge ((n : ℤ) - (k : ℤ) + q) 0).imp_left (hs k hkn)
    have hs_pow : (s - (k : K)) ^ (((n + 1 : ℕ) : ℤ) - (k : ℤ) + q) =
        (s - (k : K)) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) := by
      rw [show (((n + 1 : ℕ) : ℤ) - (k : ℤ) + q) = ((n : ℤ) - (k : ℤ) + q) + 1 by omega]
      exact zpow_add_one_of_ne_or_nonneg (s - (k : K)) ((n : ℤ) - (k : ℤ) + q) hs_or
    rw [hs_pow]
    set Sk : K := (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k
    have hc1 : -((p : K) * (n : K) + (n : K) * s - (n : K) + (p : K) + s - 1) *
        ((n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k) =
        -((p : K) + s - 1) * (((n : K) + 1) * (n.choose k : K)) *
          (r + (k : K)) ^ ((k : ℤ) - 1 + p) * Sk := by dsimp only [Sk]; ring
    have hc2 : ((n : K) * r + (n : K) * s + r + s) *
        ((n.choose k : K) *
          ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k) =
        (r + s) * (((n : K) + 1) * (n.choose k : K)) *
          ((((k : ℤ) - 1 + p : ℤ) : K) * (r + (k : K)) ^ ((k : ℤ) - 2 + p)) * Sk := by
      dsimp only [Sk]; ring
    rw [hc1, hc2, hpas]
    by_cases hrk : r + (k : K) = 0
    · have hm_nonneg : 0 ≤ (k : ℤ) - 1 + p := by
        by_contra hneg
        exact hr k hk (by omega) hrk
      have hr_eq : r = -(k : K) := eq_neg_of_add_eq_zero_left hrk
      by_cases hm0 : (k : ℤ) - 1 + p = 0
      · have hp_eq : (p : K) = 1 - (k : K) := by
          exact_mod_cast (show p = 1 - (k : ℤ) by omega)
        rw [hm0, zpow_zero, Int.cast_zero, zero_mul, mul_zero, zero_mul, add_zero, hr_eq, hp_eq]
        dsimp only [Sk]; ring
      · by_cases hm1 : (k : ℤ) - 1 + p = 1
        · have hm2 : (k : ℤ) - 2 + p = 0 := by omega
          have hp_eq : (p : K) = 2 - (k : K) := by
            exact_mod_cast (show p = 2 - (k : ℤ) by omega)
          rw [hm1, hm2, hrk, zpow_one, zpow_zero, Int.cast_one, hr_eq, hp_eq]
          dsimp only [Sk]; ring
        · have hm1_ne : (k : ℤ) - 1 + p ≠ 0 := hm0
          have hm2_ne : (k : ℤ) - 2 + p ≠ 0 := by omega
          rw [hrk, zero_zpow _ hm1_ne, zero_zpow _ hm2_ne]
          dsimp only [Sk]; ring
    · have hr_pow : (r + (k : K)) ^ ((k : ℤ) - 1 + p) =
          (r + (k : K)) * (r + (k : K)) ^ ((k : ℤ) - 2 + p) := by
        rw [show (k : ℤ) - 1 + p = ((k : ℤ) - 2 + p) + 1 by omega]
        exact zpow_add_one_of_ne_or_nonneg (r + (k : K)) ((k : ℤ) - 2 + p) (Or.inl hrk)
      rw [hr_pow]; dsimp only [Sk]; push_cast; ring

/-- Specialization of `abelDiffSum_deriv_r_recurrence` when `0 ≤ q`, requiring only the $r$-pole
hypothesis `hr`. -/
theorem abelDiffSum_deriv_r_recurrence_of_nonneg_q
    {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K) (hq : 0 ≤ q)
    (hr : ∀ k ≤ n + 1, (k : ℤ) - 1 + p < 0 → r + (k : K) ≠ 0) :
    -((p : K) * (n : K) + (n : K) * s - (n : K) + (p : K) + s - 1) *
        abelDiffSum p q x n r s +
      ((n : K) * r + (n : K) * s + r + s) *
        deriv (fun r' ↦ abelDiffSum p q x n r' s) r +
      ((n : K) + (p : K)) * abelDiffSum p q x (n + 1) r s -
      ((n : K) + r + 1) *
        deriv (fun r' ↦ abelDiffSum p q x (n + 1) r' s) r = 0 :=
  abelDiffSum_deriv_r_recurrence p q x n r s hr fun _ _ hneg ↦ by omega

/-- Pole-free corollary of `abelDiffSum_deriv_r_recurrence` when `1 ≤ p` and `0 ≤ q`: the
$r$-differential-recurrence equation holds unconditionally at every point `(r, s)`. -/
theorem abelDiffSum_deriv_r_recurrence_of_one_le
    {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K) (hp : 1 ≤ p) (hq : 0 ≤ q) :
    -((p : K) * (n : K) + (n : K) * s - (n : K) + (p : K) + s - 1) *
        abelDiffSum p q x n r s +
      ((n : K) * r + (n : K) * s + r + s) *
        deriv (fun r' ↦ abelDiffSum p q x n r' s) r +
      ((n : K) + (p : K)) * abelDiffSum p q x (n + 1) r s -
      ((n : K) + r + 1) *
        deriv (fun r' ↦ abelDiffSum p q x (n + 1) r' s) r = 0 :=
  abelDiffSum_deriv_r_recurrence_of_nonneg_q p q x n r s hq fun _ _ hneg ↦ by omega

/-- Exact first-order $s$-differential-recurrence equation (`PaperD` output) for `abelDiffSum` over
any nontrivially normed field `K`, away from negative-exponent $s$-poles of $a_n$ and $a_{n+1}$. -/
theorem abelDiffSum_deriv_s_recurrence {K : Type*} [NontriviallyNormedField K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K)
    (hs₀ : ∀ k ≤ n, (n : ℤ) - (k : ℤ) + q < 0 → s - (k : K) ≠ 0)
    (hs₁ : ∀ k ≤ n + 1, (n : ℤ) + 1 - (k : ℤ) + q < 0 → s - (k : K) ≠ 0) :
    -((n : K) + 1) * ((q : K) + (n : K) - s + 1) * abelDiffSum p q x n r s +
      (q : K) * abelDiffSum p q x (n + 1) r s +
      ((n : K) - s + 1) * deriv (fun s' ↦ abelDiffSum p q x (n + 1) r s') s = 0 := by
  rw [(hasDerivAt_abelDiffSum_s p q x (n + 1) r s fun k hk hneg ↦
    hs₁ k hk (by push_cast at hneg; omega)).deriv]
  have han0 : abelDiffSum p q x n r s =
      ∑ k ∈ Finset.range (n + 2),
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k := by
    simpa only [abelDiffSum, mul_assoc] using sum_range_succ_choose_mul n
      (fun k ↦ (r + (k : K)) ^ ((k : ℤ) - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k)
  rw [han0, abelDiffSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hpas := nat_succ_mul_choose_cast (R := K) n hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_add]
    rw [show ((n : ℤ) + 1 - ((n : ℤ) + 1) + q) = q by omega,
      show ((n : ℤ) + 1 - ((n : ℤ) + 1) - 1 + q) = q - 1 by omega]
    by_cases hsn : s - ((n : K) + 1) = 0
    · have hq_nonneg : 0 ≤ q := by
        by_contra hq_neg
        exact hs₁ (n + 1) le_rfl (by omega) (by simpa [Nat.cast_add] using hsn)
      rcases eq_or_lt_of_le hq_nonneg with rfl | hq_pos
      · simp
      · have hs_pow : (s - ((n : K) + 1)) ^ q = 0 := by
          rw [hsn, zero_zpow _ (ne_of_gt hq_pos)]
        have hlin : (n : K) - s + 1 = 0 := by linear_combination -hsn
        rw [hs_pow, hlin]
        ring
    · have hs_pow : (s - ((n : K) + 1)) ^ q =
          (s - ((n : K) + 1)) * (s - ((n : K) + 1)) ^ (q - 1) := by
        simpa using zpow_add_one_of_ne_or_nonneg (s - ((n : K) + 1)) (q - 1) (Or.inl hsn)
      rw [hs_pow]; ring
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
    rw [show (((n + 1 : ℕ) : ℤ) - (k : ℤ) + q) = ((n : ℤ) - (k : ℤ) + q) + 1 by omega,
      show (((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1 + q) = (n : ℤ) - (k : ℤ) + q by omega]
    have hs_or : s - (k : K) ≠ 0 ∨ 0 ≤ (n : ℤ) - (k : ℤ) + q :=
      (lt_or_ge ((n : ℤ) - (k : ℤ) + q) 0).imp_left (hs₀ k hkn)
    rw [zpow_add_one_of_ne_or_nonneg (s - (k : K)) ((n : ℤ) - (k : ℤ) + q) hs_or]
    have hc1 : -((n : K) + 1) * ((q : K) + (n : K) - s + 1) *
        ((n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k) =
        -((q : K) + (n : K) - s + 1) * (((n : K) + 1) * (n.choose k : K)) *
          (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) * x ^ k := by ring
    rw [hc1, hpas]; push_cast; ring

/-- Pole-free corollary of `abelDiffSum_deriv_s_recurrence` when `0 ≤ q`: the
$s$-differential-recurrence equation holds unconditionally for all `(r, s, x)` over any nontrivially
normed field `K`. -/
theorem abelDiffSum_deriv_s_recurrence_of_nonneg
    {K : Type*} [NontriviallyNormedField K]
    (p q : ℤ) (x : K) (n : ℕ) (r s : K) (hq : 0 ≤ q) :
    -((n : K) + 1) * ((q : K) + (n : K) - s + 1) * abelDiffSum p q x n r s +
      (q : K) * abelDiffSum p q x (n + 1) r s +
      ((n : K) - s + 1) * deriv (fun s' ↦ abelDiffSum p q x (n + 1) r s') s = 0 :=
  abelDiffSum_deriv_s_recurrence p q x n r s (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega)

/-! ### 4. ODE Uniqueness and Standalone Differential Proof of Abel's Identity -/

/-- Continuity of `s' ↦ abelDiffSum p 0 x m r s'` over any nontrivially normed field `K`. -/
private theorem continuous_abelDiffSum_s_zero_q {K : Type*} [NontriviallyNormedField K]
    (p : ℤ) (x : K) (m : ℕ) (r : K) :
    Continuous (fun s' ↦ abelDiffSum p 0 x m r s') := by
  have heq : (fun s' ↦ abelDiffSum p 0 x m r s') =
      fun s' ↦ ∑ k ∈ Finset.range (m + 1),
        (m.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          (s' - (k : K)) ^ (m - k) * x ^ k := by
    ext s'
    rw [abelDiffSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [show ((m : ℤ) - (k : ℤ) + 0) = ((m - k : ℕ) : ℤ) by omega, zpow_natCast]
  rw [heq]
  fun_prop

/-- Continuity of `s' ↦ deriv (fun t ↦ abelDiffSum p 0 x m r t) s'` over any nontrivially normed
field `K`. -/
private theorem continuous_deriv_abelDiffSum_s_zero_q {K : Type*} [NontriviallyNormedField K]
    (p : ℤ) (x : K) (m : ℕ) (r : K) :
    Continuous (fun s' ↦ deriv (fun t ↦ abelDiffSum p 0 x m r t) s') := by
  have heq : (fun s' ↦ deriv (fun t ↦ abelDiffSum p 0 x m r t) s') =
      fun s' ↦ ∑ k ∈ Finset.range m,
        (m.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + p) *
          ((((m : ℤ) - (k : ℤ) : ℤ) : K) * (s' - (k : K)) ^ (m - 1 - k)) * x ^ k := by
    ext s'
    rw [(hasDerivAt_abelDiffSum_s p 0 x m r s' fun _ hk _ ↦ by omega).deriv,
      Finset.sum_range_succ]
    simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show ((m : ℤ) - (k : ℤ) - 1) = ((m - 1 - k : ℕ) : ℤ) by omega, zpow_natCast]
  rw [heq]
  fun_prop

/-- Specializing `abelDiffSum_deriv_s_recurrence_of_nonneg` to `p = 0, q = 0, x = 1` over `ℝ`
yields the exact ODE `deriv (s' ↦ abelDiffSum 0 0 1 (n + 1) r s') s = (n + 1) * abelDiffSum 0 0 1 n
r s` for all `r, s : ℝ` (canceling `n - s + 1` for `s ≠ n + 1` and extending to `s = n + 1` by
continuity). -/
theorem abelDiffSum_deriv_s_zero_zero (n : ℕ) (r s : ℝ) :
    deriv (fun s' ↦ abelDiffSum 0 0 1 (n + 1) r s') s =
      ((n : ℝ) + 1) * abelDiffSum 0 0 1 n r s := by
  have hoff : ∀ t : ℝ, t ≠ (n : ℝ) + 1 →
      deriv (fun s' ↦ abelDiffSum 0 0 1 (n + 1) r s') t =
        ((n : ℝ) + 1) * abelDiffSum 0 0 1 n r t := by
    intro t ht
    have hrec := abelDiffSum_deriv_s_recurrence_of_nonneg 0 0 (1 : ℝ) n r t le_rfl
    simp only [Int.cast_zero, zero_add, zero_mul] at hrec
    have hfac : ((n : ℝ) - t + 1) *
        (deriv (fun s' ↦ abelDiffSum 0 0 1 (n + 1) r s') t -
          ((n : ℝ) + 1) * abelDiffSum 0 0 1 n r t) = 0 := by linear_combination hrec
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left fun h0 ↦ ht (by linarith))
  by_cases hs : s = (n : ℝ) + 1
  · subst hs
    set g : ℝ → ℝ := fun t ↦
      deriv (fun s' ↦ abelDiffSum 0 0 1 (n + 1) r s') t -
        ((n : ℝ) + 1) * abelDiffSum 0 0 1 n r t
    have hg_cont : Continuous g :=
      (continuous_deriv_abelDiffSum_s_zero_q 0 1 (n + 1) r).sub
        (continuous_const.mul (continuous_abelDiffSum_s_zero_q 0 1 n r))
    have hseq : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) + 1 + 1 / ((m : ℝ) + 1))
        Filter.atTop (nhds ((n : ℝ) + 1)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcomp := (hg_cont.tendsto ((n : ℝ) + 1)).comp hseq
    have hzero_seq : (g ∘ fun m : ℕ ↦ (n : ℝ) + 1 + 1 / ((m : ℝ) + 1)) = fun _ ↦ 0 := by
      ext m
      change g ((n : ℝ) + 1 + 1 / ((m : ℝ) + 1)) = 0
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact sub_eq_zero.mpr (hoff _ (by linarith))
    rw [hzero_seq] at hcomp
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomp tendsto_const_nhds)
  · exact hoff s hs

/-- Elementary finite-difference vanishing lemma: for any `j < m` over a commutative ring `R`,
$\sum_{k=0}^{m} (-1)^{m - k} \binom{m}{k} k^j = 0$. -/
private theorem alternating_choose_pow_sum_eq_zero {R : Type*} [CommRing R] :
    ∀ (m j : ℕ), j < m →
      ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * (k : R) ^ j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, 0, _ => by
    have h := add_pow (1 : R) (-1 : R) (m + 1)
    rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m)] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm
  | m + 1, j + 1, hj => by
    have hjm : j < m := Nat.lt_of_succ_lt_succ hj
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), mul_zero, add_zero]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) ^ (j + 1) =
          ((m + 1 : ℕ) : R) *
            ((-1 : R) ^ (m - k) * (m.choose k : R) * ((k : R) + 1) ^ j) := fun k _ ↦ by
      have hpas := congrArg (Nat.cast (R := R)) (Nat.add_one_mul_choose_eq m k)
      rw [Nat.add_sub_add_right, pow_succ ((k + 1 : ℕ) : R) j]
      push_cast at hpas ⊢
      linear_combination ((-1 : R) ^ (m - k) * ((k : R) + 1) ^ j) * hpas.symm
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hexpand :
        (∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * ((k : R) + 1) ^ j) =
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : R) *
              ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * (k : R) ^ i := by
      simp_rw [add_pow (R := R) _ 1 j, one_pow, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexpand, Finset.sum_eq_zero fun i hi => ?_, mul_zero]
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [alternating_choose_pow_sum_eq_zero m i (Nat.lt_of_le_of_lt hi hjm), mul_zero]

/-- Boundary vanishing `abelDiffSum 0 0 1 (n + 1) r (-r) = 0` at `s = -r` for any `r ≠ 0` over any
field `K`. -/
theorem abelDiffSum_eval_neg_self {K : Type*} [Field K]
    (n : ℕ) (r : K) (hr : r ≠ 0) :
    abelDiffSum 0 0 1 (n + 1) r (-r) = 0 := by
  rw [abelDiffSum]
  have hterm : ∀ k ∈ Finset.range (n + 2),
      ((n + 1).choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1 + 0) *
          (-r - (k : K)) ^ (((n + 1 : ℕ) : ℤ) - (k : ℤ) + 0) * (1 : K) ^ k =
        (-1 : K) ^ (n + 1 - k) * ((n + 1).choose k : K) * (r + (k : K)) ^ n := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [show (((n + 1 : ℕ) : ℤ) - (k : ℤ) + 0) = ((n + 1 - k : ℕ) : ℤ) by omega,
      zpow_natCast, show (-r - (k : K)) = (-1 : K) * (r + (k : K)) by ring,
      mul_pow, one_pow, mul_one, add_zero]
    rcases k with _ | k
    · simp only [Nat.cast_zero, add_zero, zero_sub, zpow_neg_one, Nat.sub_zero]
      have hr_pow : r ^ (n + 1) = r * r ^ n := pow_succ' r n
      rw [hr_pow]
      calc
        ((n + 1).choose 0 : K) * r⁻¹ * ((-1 : K) ^ (n + 1) * (r * r ^ n))
            = (-1 : K) ^ (n + 1) * ((n + 1).choose 0 : K) * ((r⁻¹ * r) * r ^ n) := by ring
        _ = (-1 : K) ^ (n + 1) * ((n + 1).choose 0 : K) * r ^ n := by
              rw [inv_mul_cancel₀ hr, one_mul]
    · rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast]
      calc
        ((n + 1).choose (k + 1) : K) * (r + ((k + 1 : ℕ) : K)) ^ k *
            ((-1 : K) ^ (n + 1 - (k + 1)) * (r + ((k + 1 : ℕ) : K)) ^ (n + 1 - (k + 1)))
            = (-1 : K) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : K) *
                ((r + ((k + 1 : ℕ) : K)) ^ k *
                  (r + ((k + 1 : ℕ) : K)) ^ (n + 1 - (k + 1))) := by ring
        _ = (-1 : K) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : K) *
              (r + ((k + 1 : ℕ) : K)) ^ n := by
              rw [← pow_add, show k + (n + 1 - (k + 1)) = n by omega]
  rw [Finset.sum_congr rfl hterm]
  have hexpand :
      (∑ k ∈ Finset.range (n + 2),
        (-1 : K) ^ (n + 1 - k) * ((n + 1).choose k : K) * (r + (k : K)) ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : K) * r ^ (n - j) *
          ∑ k ∈ Finset.range (n + 2),
            (-1 : K) ^ (n + 1 - k) * ((n + 1).choose k : K) * (k : K) ^ j := by
    have hbinom : ∀ k : ℕ, (r + (k : K)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (k : K) ^ j * r ^ (n - j) * (n.choose j : K) := fun k ↦ by
      rw [add_comm r (k : K), add_pow]
    simp_rw [hbinom, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexpand]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [alternating_choose_pow_sum_eq_zero (n + 1) j hj, mul_zero]

/-- Initial-value ODE uniqueness over `ℝ`: any sequence of differentiable functions `b n r : ℝ → ℝ`
satisfying `b 0 r s = r⁻¹`, `b (n + 1) r (-r) = 0`, and
`deriv (b (n + 1) r) s = (n + 1) * b n r s` is uniquely given by
`b n r s = (r + s) ^ n / r`. -/
theorem abel_diff_uniqueness_real (b : ℕ → ℝ → ℝ → ℝ) (r : ℝ)
    (hb0 : ∀ s, b 0 r s = r⁻¹)
    (hinit : ∀ n, b (n + 1) r (-r) = 0)
    (hdiff : ∀ n, Differentiable ℝ (b (n + 1) r))
    (hode : ∀ n s, deriv (b (n + 1) r) s = ((n : ℝ) + 1) * b n r s) :
    ∀ (n : ℕ) (s : ℝ), b n r s = (r + s) ^ n / r := by
  intro n
  induction n with
  | zero =>
    intro s
    simp [hb0 s, one_div]
  | succ n ih =>
    set g : ℝ → ℝ := fun s ↦ b (n + 1) r s - (r + s) ^ (n + 1) / r
    have hg_hasDeriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
      have h1 : HasDerivAt (b (n + 1) r) (((n : ℝ) + 1) * ((r + s) ^ n / r)) s := by
        rw [← ih s, ← hode n s]
        exact (hdiff n s).hasDerivAt
      have h2 : HasDerivAt (fun s' ↦ (r + s') ^ (n + 1) / r)
          (((n : ℝ) + 1) * ((r + s) ^ n / r)) s := by
        have hpow : HasDerivAt (fun s' ↦ (r + s') ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (r + s) ^ n * 1) s :=
          HasDerivAt.comp (𝕜 := ℝ) s (hasDerivAt_pow (n + 1) (r + s))
            ((hasDerivAt_id s).const_add r)
        simpa [Nat.cast_add, Nat.cast_one, mul_div_assoc] using hpow.div_const r
      simpa only [sub_self] using HasDerivAt.fun_sub h1 h2
    have hg_diff : Differentiable ℝ g := fun s ↦ (hg_hasDeriv s).differentiableAt
    have hg_deriv : ∀ s : ℝ, deriv g s = 0 := fun s ↦ (hg_hasDeriv s).deriv
    intro s
    have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv s (-r)
    have hval : g (-r) = 0 := by simp [g, hinit n, zero_pow (Nat.succ_ne_zero n)]
    exact sub_eq_zero.mp (hconst.trans hval)

/-- Standalone automatic differential proof of Abel's original identity over `ℝ`: for every `n : ℕ`,
`r ≠ 0`, and `s : ℝ`,
$$\sum_{k=0}^{n} \binom{n}{k} (r + k)^{k - 1} (s - k)^{n - k} = \frac{(r + s)^n}{r}.$$ -/
theorem abelDiffSum_zero_zero_one_eq (n : ℕ) (r s : ℝ) (hr : r ≠ 0) :
    abelDiffSum 0 0 1 n r s = (r + s) ^ n / r :=
  abel_diff_uniqueness_real (abelDiffSum 0 0 1) r
    (fun _ ↦ by simp)
    (fun m ↦ abelDiffSum_eval_neg_self m r hr)
    (fun m t ↦ (hasDerivAt_abelDiffSum_s 0 0 1 (m + 1) r t fun _ _ _ ↦ by omega).differentiableAt)
    (fun m t ↦ abelDiffSum_deriv_s_zero_zero m r t)
    n s

end Papers.arxiv_2405_00881
