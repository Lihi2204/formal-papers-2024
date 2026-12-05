module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Type-B analogue
   of Bell numbers using Rota's Umbral calculus approach", arXiv:2406.16393 (arXiv:2406.16393v1),
   https://arxiv.org/abs/2406.16393, DOI: https://doi.org/10.4204/EPTCS.403.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Worpitzky
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_16393.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gamma-Positivity of Ordered Bell Polynomials of Type $B$

This module formalizes Section 4 of Eli Bagno and David Garber, *"Type-B analogue of Bell numbers
using Rota's Umbral calculus approach"* (`arXiv:2406.16393v1`), under standard Lean axioms.

## Main declarations

* `orderedRotaFunctionalB`, `orderedRotaFunctionalB_def`,
  `orderedRotaFunctionalB_descPochhammerB`, `orderedRotaFunctionalB_unique`: the ordered type-$B$
  umbral linear functional $L^o : \mathbb{R}[X] \to \mathbb{R}$ uniquely determined on the
  type-$B$ falling-factorial basis by $L^o((X)^B_k) = 2^k k!\, u^k$.
* `orderedBellBPoly_eq_orderedRotaFunctionalB_X_pow`: the umbral moment identity
  $B_n^{B,o}(u) = L^o(X^n)$.
* `brenti_worpitzky_typeB`: Brenti's type-$B$ Worpitzky identity
  $(1 + 2m)^n = \sum_{k=0}^n \binom{n + m - k}{n} E^B_{n, k}$.
* `descPochhammer_comp_add`, `descPochhammer_eval_add`, `descPochhammer_comp_add_symm`: Roman's
  umbral binomial (Chu–Vandermonde) identity
  $(p + q)_n = \sum_{k=0}^n \binom{n}{k} (p)_k (q)_{n - k}$ for classical falling factorials over
  any commutative ring, together with scalar evaluation and reflected indexing.
* `orderedBellBPoly_gamma_expansion`, `orderedBellBPoly_gamma_coeff_pos`,
  `orderedBellB_eq_sum_eulerianB_mul_two_pow`: gamma-positivity expansion
  $B_n^{B,o}(u) = \sum_{k=0}^n E^B_{n, k} u^k (1 + u)^{n - k}$, strict positivity of all gamma
  coefficients $E^B_{n, k} > 0$ for $0 \le k \le n$, and the $u = 1$ specialization
  $B_n^{B,o} = \sum_{k=0}^n E^B_{n, k} 2^{n - k}$.
* `orderedBellBPoly_two_gamma_witness`, `orderedBellB_three_gamma_witness`: concrete $n = 2$ and
  $n = 3$ gamma-expansion witnesses.

## Source correspondence

Source file: `rota-gascom24.tex`, Section 4
(`\label{sec Tanny gamma positivity type B}`, lines 297–335):

* Ordered umbral linear functional $L^o((x)_k^B) = 2^k k!\, u^k$
  (Equation `\label{def ordered L}`, lines 299–305): `orderedRotaFunctionalB`,
  `orderedRotaFunctionalB_def`, `orderedRotaFunctionalB_descPochhammerB`,
  `orderedRotaFunctionalB_unique`.
* Umbral moment identity $L^o(x^n) = B_n^{B,o}(u)$ (line 306):
  `orderedBellBPoly_eq_orderedRotaFunctionalB_X_pow`.
* Brenti's type-$B$ Worpitzky identity $(1 + 2m)^n = \sum_{k=0}^n \binom{n + m - k}{n} E^B_{n,k}$
  (lines 308–312): `brenti_worpitzky_typeB` (and polynomial lift `SignedPerm.worpitzkyB_poly`).
* Roman's falling-factorial binomial identity
  $(a + b)_n = \sum_{k=0}^n \binom{n}{k} (a)_k (b)_{n - k}$ (line 334):
  `descPochhammer_comp_add`, `descPochhammer_eval_add`, `descPochhammer_comp_add_symm`.
* Proposition 4.1 (lines 317–335): `orderedBellBPoly_gamma_expansion`,
  `orderedBellBPoly_gamma_coeff_pos`, `orderedBellB_eq_sum_eulerianB_mul_two_pow`,
  `orderedBellBPoly_two_gamma_witness`, `orderedBellB_three_gamma_witness`.
-/

public section

namespace Papers.arxiv_2406_16393

open scoped Finset
open Combinatorics Combinatorics.TypeBPartition SignedPerm Polynomial

/-! ### Ordered type-$B$ umbral linear functional $L^o$ and moment identity -/

/-- The ordered type-$B$ umbral linear functional `L^o : ℝ[X] →ₗ[ℝ] ℝ` at parameter `u : ℝ`,
uniquely determined on the type-$B$ falling-factorial basis by
`L^o((X)^B_k) = 2^k * k! * u^k` for every `k : ℕ`. -/
noncomputable def orderedRotaFunctionalB (u : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (descPochhammerBBasis ℝ).constr ℝ (fun k : ℕ ↦ (2 : ℝ) ^ k * (k.factorial : ℝ) * u ^ k)

/-- Unfolded definition of the ordered type-$B$ umbral linear functional
`orderedRotaFunctionalB`. -/
theorem orderedRotaFunctionalB_def (u : ℝ) :
    orderedRotaFunctionalB u =
      (descPochhammerBBasis ℝ).constr ℝ
        (fun k : ℕ ↦ (2 : ℝ) ^ k * (k.factorial : ℝ) * u ^ k) := by
  rfl

/-- Evaluation of `orderedRotaFunctionalB u` on the `k`-th type-$B$ falling-factorial polynomial
`(X)^B_k`. -/
@[simp]
theorem orderedRotaFunctionalB_descPochhammerB (u : ℝ) (k : ℕ) :
    orderedRotaFunctionalB u (descPochhammerB ℝ k) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * u ^ k := by
  have h :=
    (descPochhammerBBasis ℝ).constr_basis ℝ
      (fun j : ℕ ↦ (2 : ℝ) ^ j * (j.factorial : ℝ) * u ^ j) k
  simpa [orderedRotaFunctionalB_def] using h

/-- Uniqueness of the ordered type-$B$ umbral linear functional: any `ℝ`-linear map `f` on `ℝ[X]`
satisfying `f ((X)^B_k) = 2^k * k! * u^k` for all `k : ℕ` equals `orderedRotaFunctionalB u`. -/
theorem orderedRotaFunctionalB_unique (u : ℝ) (f : ℝ[X] →ₗ[ℝ] ℝ)
    (hf : ∀ k : ℕ, f (descPochhammerB ℝ k) = (2 : ℝ) ^ k * (k.factorial : ℝ) * u ^ k) :
    f = orderedRotaFunctionalB u := by
  apply (descPochhammerBBasis ℝ).ext
  intro k
  simp [hf k]

/-- Moment identity for the ordered type-$B$ umbral functional: evaluating
`orderedRotaFunctionalB u` on `X ^ n` recovers the `n`-th ordered type-$B$ Bell polynomial
`orderedBellBPoly n u`. -/
theorem orderedBellBPoly_eq_orderedRotaFunctionalB_X_pow (u : ℝ) (n : ℕ) :
    orderedBellBPoly n u = orderedRotaFunctionalB u (X ^ n) := by
  rw [X_pow_eq_sum_stirlingB_descPochhammerB ℝ n, map_sum, orderedBellBPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul :
      (stirlingB n k : ℝ[X]) * descPochhammerB ℝ k =
        (stirlingB n k : ℝ) • descPochhammerB ℝ k := by
    rw [← C_eq_natCast, smul_eq_C_mul]
  rw [hsmul, map_smul, orderedRotaFunctionalB_descPochhammerB, smul_eq_mul]
  ring

/-! ### Brenti's Worpitzky identity and Roman's umbral binomial identity -/

/-- Brenti's Worpitzky identity for the type-$B$ Eulerian numbers:
`(1 + 2 * m) ^ n = ∑_{k=0}^n \binom{n + m - k}{n} E^B_{n, k}` for all `m, n : ℕ`. -/
theorem brenti_worpitzky_typeB (m n : ℕ) :
    (1 + 2 * m) ^ n = ∑ k ∈ Finset.range (n + 1), (n + m - k).choose n * eulerianB n k :=
  worpitzkyB_nat n m

/-- Roman's umbral binomial (Chu–Vandermonde) identity for classical falling-factorial
polynomials over any commutative ring `R`:
`(p + q)_n = ∑_{k=0}^n \binom{n}{k} (p)_k (q)_{n - k}`. -/
theorem descPochhammer_comp_add {R : Type*} [CommRing R] (n : ℕ) (p q : R[X]) :
    (descPochhammer R n).comp (p + q) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R[X]) * (descPochhammer R k).comp p *
          (descPochhammer R (n - k)).comp q := by
  induction n with
  | zero =>
    simp [descPochhammer_zero]
  | succ n ih =>
    let F : ℕ → R[X] := fun j ↦
      (descPochhammer R j).comp p * (descPochhammer R (n + 1 - j)).comp q
    have hsucc_comp : ∀ (m : ℕ) (r : R[X]),
        (descPochhammer R m).comp r * (r - (m : R[X])) =
          (descPochhammer R (m + 1)).comp r := by
      intro m r
      rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp]
    have hstep :
        (descPochhammer R (n + 1)).comp (p + q) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : R[X]) * F (k + 1) + (n.choose k : R[X]) * F k) := by
      rw [← hsucc_comp n (p + q), ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn_cast : (n : R[X]) = (k : R[X]) + ((n - k : ℕ) : R[X]) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
      have hsplit_factor :
          p + q - (n : R[X]) = (p - (k : R[X])) + (q - ((n - k : ℕ) : R[X])) := by
        rw [hn_cast]
        ring
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k + 1 = n + 1 - k := by omega
      calc
        (n.choose k : R[X]) * (descPochhammer R k).comp p *
            (descPochhammer R (n - k)).comp q * (p + q - (n : R[X]))
            = (n.choose k : R[X]) *
                (((descPochhammer R k).comp p * (p - (k : R[X]))) *
                  (descPochhammer R (n - k)).comp q) +
              (n.choose k : R[X]) *
                ((descPochhammer R k).comp p *
                  ((descPochhammer R (n - k)).comp q * (q - ((n - k : ℕ) : R[X])))) := by
              rw [hsplit_factor]
              ring
        _ = (n.choose k : R[X]) * F (k + 1) + (n.choose k : R[X]) * F k := by
              rw [hsucc_comp k p, hsucc_comp (n - k) q, hsub2]
              simp only [F, hsub1]
    rw [hstep, Finset.sum_add_distrib]
    have hA :
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * F (k + 1) =
          (∑ k ∈ Finset.range n, (n.choose k : R[X]) * F (k + 1)) + F (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
    have hB :
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R[X]) * F k =
          (∑ k ∈ Finset.range n, (n.choose (k + 1) : R[X]) * F (k + 1)) + F 0 := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hRHS :
        ∑ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : R[X]) * (descPochhammer R k).comp p *
              (descPochhammer R (n + 1 - k)).comp q =
          (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : R[X]) * F (k + 1)) +
            F 0 + F (n + 1) := by
      have hmulF :
          ∑ k ∈ Finset.range (n + 2),
              ((n + 1).choose k : R[X]) * (descPochhammer R k).comp p *
                (descPochhammer R (n + 1 - k)).comp q =
            ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : R[X]) * F k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [F, mul_assoc]
      rw [hmulF, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hPascal :
        (∑ k ∈ Finset.range n, (n.choose k : R[X]) * F (k + 1)) +
          (∑ k ∈ Finset.range n, (n.choose (k + 1) : R[X]) * F (k + 1)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : R[X]) * F (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, ← Nat.cast_add, ← Nat.choose_succ_succ]
    rw [hA, hB, hRHS]
    calc
      ((∑ k ∈ Finset.range n, (n.choose k : R[X]) * F (k + 1)) + F (n + 1)) +
          ((∑ k ∈ Finset.range n, (n.choose (k + 1) : R[X]) * F (k + 1)) + F 0)
          = ((∑ k ∈ Finset.range n, (n.choose k : R[X]) * F (k + 1)) +
              (∑ k ∈ Finset.range n, (n.choose (k + 1) : R[X]) * F (k + 1))) +
            F 0 + F (n + 1) := by ring
      _ = (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : R[X]) * F (k + 1)) +
            F 0 + F (n + 1) := by rw [hPascal]

/-- Scalar evaluation form of the falling-factorial Chu–Vandermonde identity over any commutative
ring `R`: `(a + b)_n = ∑_{k=0}^n \binom{n}{k} (a)_k (b)_{n - k}`. -/
theorem descPochhammer_eval_add {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    (descPochhammer R n).eval (a + b) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (descPochhammer R k).eval a *
          (descPochhammer R (n - k)).eval b := by
  have h := congrArg (Polynomial.evalRingHom a) (descPochhammer_comp_add n X (C b))
  simpa only [map_sum, map_mul, coe_evalRingHom, eval_comp, eval_add, eval_X, eval_C,
    eval_natCast] using h

/-- Reflected-index form of Roman's umbral binomial identity for falling-factorial polynomials:
`(p + q)_n = ∑_{l=0}^n \binom{n}{l} (p)_{n - l} (q)_l`. -/
theorem descPochhammer_comp_add_symm {R : Type*} [CommRing R] (n : ℕ) (p q : R[X]) :
    (descPochhammer R n).comp (p + q) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R[X]) * (descPochhammer R (n - l)).comp p *
          (descPochhammer R l).comp q := by
  rw [add_comm p q, descPochhammer_comp_add n q p]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Gamma-positivity of the ordered type-$B$ Bell polynomials -/

/-- Scaling identity relating classical falling factorials at `(X - 1) / 2` to type-$B$ falling
factorials: `(descPochhammer ℝ l).comp ((X - 1) / 2) = 2^{-l} * (X)^B_l`. -/
private lemma descPochhammer_comp_half_sub_one_eq (l : ℕ) :
    (descPochhammer ℝ l).comp (C (2 : ℝ)⁻¹ * (X - 1)) =
      C (((2 : ℝ) ^ l)⁻¹) * descPochhammerB ℝ l := by
  rw [← two_pow_mul_descPochhammer_half_sub_one (K := ℝ) l, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (pow_ne_zero l two_ne_zero), C_1, one_mul]

/-- Action of `orderedRotaFunctionalB u` on the scaled type-$B$ falling factorial
`2^{-l} * (X)^B_l`, yielding `l! * u^l`. -/
private lemma orderedRotaFunctionalB_two_pow_inv_mul_descPochhammerB (u : ℝ) (l : ℕ) :
    orderedRotaFunctionalB u (C (((2 : ℝ) ^ l)⁻¹) * descPochhammerB ℝ l) =
      (l.factorial : ℝ) * u ^ l := by
  rw [← smul_eq_C_mul, map_smul, orderedRotaFunctionalB_descPochhammerB, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero l two_ne_zero), one_mul]

/-- Factorial-binomial simplification `\binom{n}{l} (n - k)_{n - l} l! = n! \binom{n - k}{n - l}`
for `l ≤ n`. -/
private lemma choose_mul_descFactorial_mul_factorial {n k l : ℕ} (hl : l ≤ n) :
    n.choose l * (n - k).descFactorial (n - l) * l.factorial =
      n.factorial * (n - k).choose (n - l) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n - k) (n - l)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hl
  calc
    n.choose l * (n - k).descFactorial (n - l) * l.factorial
        = (n.choose l * l.factorial * (n - l).factorial) *
            (n - k).choose (n - l) := by
          rw [hdesc]
          ring
    _ = n.factorial * (n - k).choose (n - l) := by
          rw [hchoose]

/-- Binomial-sum identity `∑_{l=0}^n \binom{n - k}{n - l} u^l = u^k (1 + u)^{n - k}` for
`k ≤ n`. -/
private lemma sum_choose_sub_mul_pow_eq (u : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∑ l ∈ Finset.range (n + 1), ((n - k).choose (n - l) : ℝ) * u ^ l =
      u ^ k * (1 + u) ^ (n - k) := by
  have hrange : n + 1 = k + (n - k + 1) := by omega
  rw [hrange, Finset.sum_range_add]
  have hzero :
      ∑ l ∈ Finset.range k, ((n - k).choose (n - l) : ℝ) * u ^ l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hlk : l < k := Finset.mem_range.mp hl
    have hlt : n - k < n - l := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [hzero, zero_add]
  have htail :
      ∑ j ∈ Finset.range (n - k + 1), ((n - k).choose (n - (k + j)) : ℝ) * u ^ (k + j) =
        u ^ k * ∑ j ∈ Finset.range (n - k + 1), ((n - k).choose j : ℝ) * u ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - (k + j) = n - k - j := by omega
    rw [hsub, Nat.choose_symm hj_le, pow_add]
    ring
  rw [htail]
  congr 1
  rw [add_comm (1 : ℝ) u, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Gamma-positivity expansion of the ordered type-$B$ Bell polynomials:
`B_n^{B,o}(u) = ∑_{k=0}^n E^B_{n, k} u^k (1 + u)^{n - k}` for all `u : ℝ` and `n : ℕ`. -/
theorem orderedBellBPoly_gamma_expansion (u : ℝ) (n : ℕ) :
    orderedBellBPoly n u =
      ∑ k ∈ Finset.range (n + 1), (eulerianB n k : ℝ) * u ^ k * (1 + u) ^ (n - k) := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    orderedBellBPoly n u
        = orderedRotaFunctionalB u (X ^ n) :=
          orderedBellBPoly_eq_orderedRotaFunctionalB_X_pow u n
    _ = ∑ k ∈ Finset.range (n + 1),
          ((eulerianB n k : ℝ) / (n.factorial : ℝ)) *
            orderedRotaFunctionalB u
              ((descPochhammer ℝ n).comp
                (C ((n : ℝ) - (k : ℝ)) + C (2 : ℝ)⁻¹ * (X - 1))) := by
          rw [worpitzkyB_poly (K := ℝ) n, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          ((eulerianB n k : ℝ) / (n.factorial : ℝ)) *
            orderedRotaFunctionalB u
              (∑ l ∈ Finset.range (n + 1),
                (n.choose l : ℝ[X]) *
                  (descPochhammer ℝ (n - l)).comp (C ((n : ℝ) - (k : ℝ))) *
                  (descPochhammer ℝ l).comp (C (2 : ℝ)⁻¹ * (X - 1))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [descPochhammer_comp_add_symm]
    _ = ∑ k ∈ Finset.range (n + 1),
          ((eulerianB n k : ℝ) / (n.factorial : ℝ)) *
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) *
                (descPochhammer ℝ (n - l)).eval ((n : ℝ) - (k : ℝ)) *
                orderedRotaFunctionalB u (C (((2 : ℝ) ^ l)⁻¹) * descPochhammerB ℝ l) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [comp_C, descPochhammer_comp_half_sub_one_eq l, ← C_eq_natCast, ← C_mul,
            ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_assoc]
    _ = ∑ k ∈ Finset.range (n + 1),
          (eulerianB n k : ℝ) *
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) *
                ((descPochhammer ℝ (n - l)).eval ((n : ℝ) - (k : ℝ)) /
                  (n.factorial : ℝ)) *
                (l.factorial : ℝ) * u ^ l := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [orderedRotaFunctionalB_two_pow_inv_mul_descPochhammerB]
          ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (eulerianB n k : ℝ) *
            ∑ l ∈ Finset.range (n + 1), ((n - k).choose (n - l) : ℝ) * u ^ l := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          congr 1
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hsub_cast : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) :=
            (Nat.cast_sub hkn).symm
          rw [hsub_cast, descPochhammer_eval_eq_descFactorial]
          have hnat :
              (n.choose l : ℝ) * ((n - k).descFactorial (n - l) : ℝ) * (l.factorial : ℝ) =
                (n.factorial : ℝ) * ((n - k).choose (n - l) : ℝ) := by
            exact_mod_cast choose_mul_descFactorial_mul_factorial (k := k) hln
          have hdiv :
              (n.choose l : ℝ) * (((n - k).descFactorial (n - l) : ℝ) / (n.factorial : ℝ)) *
                  (l.factorial : ℝ) =
                ((n - k).choose (n - l) : ℝ) := by
            field_simp [hfac_ne]
            linarith [hnat]
          rw [hdiv]
    _ = ∑ k ∈ Finset.range (n + 1), (eulerianB n k : ℝ) * u ^ k * (1 + u) ^ (n - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [sum_choose_sub_mul_pow_eq u hkn, mul_assoc]

/-- Strict positivity of every gamma-expansion coefficient `E^B_{n, k}` of `orderedBellBPoly n`
for `0 ≤ k ≤ n`. -/
theorem orderedBellBPoly_gamma_coeff_pos {n k : ℕ} (hk : k ≤ n) :
    (0 : ℝ) < (eulerianB n k : ℝ) :=
  Nat.cast_pos.mpr (eulerianB_pos_of_le hk)

/-- Evaluating the gamma-positivity expansion at `u = 1` expresses the `n`-th ordered type-$B$
Bell number in terms of type-$B$ Eulerian numbers and powers of `2`:
`B_n^{B,o} = ∑_{k=0}^n E^B_{n, k} * 2 ^ (n - k)`. -/
theorem orderedBellB_eq_sum_eulerianB_mul_two_pow (n : ℕ) :
    orderedBellB n = ∑ k ∈ Finset.range (n + 1), eulerianB n k * 2 ^ (n - k) := by
  have h := orderedBellBPoly_gamma_expansion (1 : ℝ) n
  rw [orderedBellBPoly_one] at h
  have hrhs :
      (∑ k ∈ Finset.range (n + 1),
        (eulerianB n k : ℝ) * (1 : ℝ) ^ k * (1 + (1 : ℝ)) ^ (n - k)) =
      ((∑ k ∈ Finset.range (n + 1), eulerianB n k * 2 ^ (n - k) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    norm_num
  rw [hrhs] at h
  exact Nat.cast_injective h

/-! ### Concrete small-rank witnesses for $n = 2$ and $n = 3$ -/

/-- Concrete `n = 2` witness: `B_2^{B,o}(u) = 1 + 8u + 8u^2 = (1 + u)^2 + 6u(1 + u) + u^2`. -/
theorem orderedBellBPoly_two_gamma_witness (u : ℝ) :
    orderedBellBPoly 2 u = 1 + 8 * u + 8 * u ^ 2 ∧
      orderedBellBPoly 2 u = (1 + u) ^ 2 + 6 * u * (1 + u) + u ^ 2 := by
  have hdef : orderedBellBPoly 2 u = 1 + 8 * u + 8 * u ^ 2 := by
    simp only [orderedBellBPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      stirlingB_zero_right, stirlingB_two_one, stirlingB_self, Nat.factorial]
    norm_num
  refine ⟨hdef, ?_⟩
  rw [hdef]
  ring

/-- Concrete `n = 3` witness: `B_3^{B,o} = 147 = 1 * 8 + 23 * 4 + 23 * 2 + 1 * 1` and
`B_3^{B,o}(u) = (1 + u)^3 + 23u(1 + u)^2 + 23u^2(1 + u) + u^3`. -/
theorem orderedBellB_three_gamma_witness (u : ℝ) :
    orderedBellB 3 = 147 ∧
      ∑ k ∈ Finset.range 4, eulerianB 3 k * 2 ^ (3 - k) =
        1 * 8 + 23 * 4 + 23 * 2 + 1 * 1 ∧
      orderedBellB 3 = 1 * 8 + 23 * 4 + 23 * 2 + 1 * 1 ∧
      orderedBellBPoly 3 u =
        (1 + u) ^ 3 + 23 * u * (1 + u) ^ 2 + 23 * u ^ 2 * (1 + u) + u ^ 3 := by
  refine ⟨orderedBellB_three, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ, eulerianB_zero_right, eulerianB_three_one,
      eulerianB_three_two, eulerianB_self]
  · rw [orderedBellB_three]
  · rw [orderedBellBPoly_gamma_expansion]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      eulerianB_zero_right, eulerianB_three_one, eulerianB_three_two, eulerianB_self]
    norm_num

end Papers.arxiv_2406_16393
