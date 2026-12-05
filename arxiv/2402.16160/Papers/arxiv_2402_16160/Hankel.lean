module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghania Guettai, Diffalah Laissaoui, and
   Mourad Rahmani, "The Hankel determinants for the generalized derangement polynomials of
   order r", arXiv:2402.16160 (v1), https://arxiv.org/abs/2402.16160. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2402_16160.Identities
public import Papers.arxiv_2402_16160.RDerangements

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Hankel Determinants for Generalized, Order-$r$, and Cyclic Derangement Sequences

This module formalizes the differential representation and closed-form Hankel determinant formulas
from Ghania Guettai, Diffalah Laissaoui, and Mourad Rahmani, *The Hankel determinants for the
generalized derangement polynomials of order $r$* (`arXiv:2402.16160v1`), together with the
generating-function specialization connecting $r$-derangement polynomials and $r$-derangement
numbers:

1. **Specialization of $r$-derangement polynomials at $-1$**: Evaluating
   `Polynomial.rDerangementPoly` at $-1$ recovers `Nat.rDerangementNum`.
2. **Iterated derivative representation of $\mathbb{D}_n^{(r)}(1 / (1 - z))$**: For $z \neq 1$, the
   $n$-th real derivative of $w \mapsto e^w / (1 - w)^r$ at $z$ equals
   $\frac{e^z}{(1 - z)^r} \mathbb{D}_n^{(r)}\left(\frac{1}{1 - z}\right)$.
3. **Rising-factorial Hankel determinant and generalized derangement Hankel determinant**: Using
   monic Laguerre-type orthogonal polynomials over $\mathbb{Z}$ and Gram--Hankel congruence, we
   evaluate the Hankel determinant of $(r^{\overline{m}})_{m \ge 0}$ over any commutative ring $R$
   without dividing by $r$ or $z$, and deduce the Hankel determinant of
   $(\mathbb{D}_m^{(r)}(z))_{m \ge 0}$ over any commutative $\mathbb{Q}$-algebra $R$.
4. **Iterated-derivative, classical, order-$r$, and cyclic derangement Hankel determinants**: From
   the algebraic Hankel determinant of $\mathbb{D}_m^{(r)}(z)$ and the differential identity, we
   deduce the Wronskian/Hankel determinant of $\frac{d^{i+j}}{dz^{i+j}}(e^z / (1 - z)^r)$, the
   classical factorial and subfactorial Hankel determinants $(\prod_{k=1}^n k!)^2$, the
   $z$-invariant Hankel determinant of $(d_m^{(r)}(z))_{m \ge 0}$, the cyclic derangement Hankel
   determinant $r^{n(n+1)} (\prod_{k=1}^n k!)^2$, and concrete $3 \times 3$ benchmark evaluations.

## Main declarations

- `PowerSeries.rDerangementPolyEGF_neg_one`, `Polynomial.eval_rDerangementPoly_neg_one`:
  specialization $D_n^{(r)}(-1) = D_n^{(r)}$.
- `Real.iteratedDeriv_exp_div_one_sub_pow`, `Polynomial.eval_genDerangementPoly_one_div_one_sub`:
  iterated derivative representation of $\mathbb{D}_n^{(r)}(1 / (1 - z))$ for $z \neq 1$.
- `Matrix.det_seqHankelMatrix_ascFactorial`, `Matrix.det_seqHankelMatrix_genDerangementPoly`:
  closed-form Hankel determinants of $(r^{\overline{m}})_{m \ge 0}$ and
  $(\mathbb{D}_m^{(r)}(z))_{m \ge 0}$.
- `Matrix.det_exp_div_one_sub_pow_mul_genDerangementPoly`,
  `Matrix.det_iteratedDeriv_exp_div_one_sub_pow`: scalar factorization and Hankel determinant of
  iterated derivatives of $w \mapsto e^w / (1 - w)^r$.
- `Matrix.det_seqHankelMatrix_factorial`, `Matrix.det_seqHankelMatrix_numDerangements`,
  `Matrix.det_seqHankelMatrix_factorial_eq_numDerangements`: classical Hankel determinants of
  $(m!)_{m \ge 0}$ and $(D_m)_{m \ge 0}$.
- `Matrix.det_seqHankelMatrix_orderDerangementPoly`: closed-form Hankel determinant of
  $(d_m^{(r)}(z))_{m \ge 0}$.
- `Matrix.det_seqHankelMatrix_cyclicDerangementNum_int`,
  `Matrix.det_seqHankelMatrix_cyclicDerangementNum`: closed-form Hankel determinant of the cyclic
  derangement numbers $(d_{m, r})_{m \ge 0}$.
- `Matrix.det_seqHankelMatrix_genDerangementPoly_two_two_two`,
  `Matrix.det_seqHankelMatrix_orderDerangementPoly_two_two_three`,
  `Matrix.det_seqHankelMatrix_cyclicDerangementNum_two_two`,
  `Matrix.det_iteratedDeriv_exp_div_one_sub_pow_two_three_zero`: concrete $3 \times 3$ intended-
  domain evaluations.

## Source correspondence

- `main.tex`:
  - Section 1, bridge between Eqs. `\label{3}` and `\label{4}` (lines 63–76):
    `PowerSeries.rDerangementPolyEGF_neg_one`, `Polynomial.eval_rDerangementPoly_neg_one`.
  - Section 4, Lemma 4.1 (`\label{L11}`, `\label{deriv n D}`, lines 286–307):
    `Real.iteratedDeriv_exp_div_one_sub_pow`,
    `Polynomial.eval_genDerangementPoly_one_div_one_sub`.
  - Section 4, Theorem 4.2 (`\label{T12}`, lines 308–480):
    `Matrix.det_iteratedDeriv_exp_div_one_sub_pow`.
  - Section 4, Lemma 4.3 (`\label{L13}`, lines 481–490):
    `Matrix.det_exp_div_one_sub_pow_mul_genDerangementPoly`,
    `Matrix.det_iteratedDeriv_exp_div_one_sub_pow_succ_eq`.
  - Section 4, Theorem 4.4 (`\label{T14}`, lines 491–532):
    `Matrix.det_seqHankelMatrix_ascFactorial`,
    `Matrix.det_seqHankelMatrix_genDerangementPoly`.
  - Section 4, Remark 4.5 (lines 533–541):
    `Matrix.det_seqHankelMatrix_factorial`, `Matrix.det_seqHankelMatrix_numDerangements`,
    `Matrix.det_seqHankelMatrix_factorial_eq_numDerangements`.
  - Section 4, Theorem 4.6 (lines 542–589):
    `Matrix.det_seqHankelMatrix_orderDerangementPoly`.
  - Section 4, Corollary 4.7 (lines 590–603):
    `Matrix.det_seqHankelMatrix_cyclicDerangementNum_int`,
    `Matrix.det_seqHankelMatrix_cyclicDerangementNum`.
-/

@[expose] public section

open scoped PowerSeries Polynomial Matrix Topology fwdDiff

namespace Papers.arxiv_2402_16160

/-! ### 1. Specialization of $r$-derangement polynomials at $-1$ -/

namespace PowerSeries
open _root_.PowerSeries

/-- Evaluating `PowerSeries.rDerangementPolyEGF r (-1)` recovers
`PowerSeries.rDerangementNumEGF`. -/
@[simp] theorem rDerangementPolyEGF_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) :
    rDerangementPolyEGF r (-1 : R) = rDerangementNumEGF R r := by
  rw [rDerangementPolyEGF_def, rDerangementNumEGF_def]; rfl

end PowerSeries

namespace Polynomial
open _root_.Polynomial

/-- Evaluating the $r$-derangement polynomial $D_n^{(r)}(X)$ at $X = -1$ recovers the
$r$-derangement number $D_n^{(r)}$. -/
@[simp, grind =] theorem eval_rDerangementPoly_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) : (rDerangementPoly R r n).eval (-1) = (Nat.rDerangementNum r n : R) := by
  rw [← PowerSeries.factorial_mul_coeff_rDerangementPolyEGF r n (-1 : R),
    PowerSeries.rDerangementPolyEGF_neg_one, PowerSeries.factorial_mul_coeff_rDerangementNumEGF]

end Polynomial

/-! ### 2. Iterated derivative representation (Lemma 4.1) -/

namespace Real
open _root_.Real

private lemma hasDerivAt_exp_div_one_sub_pow (r : ℕ) {w : ℝ} (hw : w ≠ 1) :
    HasDerivAt (fun u : ℝ ↦ Real.exp u / (1 - u) ^ r)
      (Real.exp w / (1 - w) ^ r + (r : ℝ) * (Real.exp w / (1 - w) ^ (r + 1))) w := by
  have hw0 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rcases r with _ | d
  · have h := Real.hasDerivAt_exp w
    simpa using h
  · have hexp : HasDerivAt Real.exp (Real.exp w) w := Real.hasDerivAt_exp w
    have hsub : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - w) ^ d * (0 - 1)) w :=
      HasDerivAt.pow (HasDerivAt.sub (hasDerivAt_const w (1 : ℝ)) (hasDerivAt_id w)) (d + 1)
    have hdiv := HasDerivAt.div hexp hsub (pow_ne_zero (d + 1) hw0)
    refine hdiv.congr_deriv ?_
    have hpow1 : (1 - w) ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) hw0
    have hpow2 : (1 - w) ^ (d + 1 + 1) ≠ 0 := pow_ne_zero (d + 2) hw0
    field_simp [hpow1, hpow2]
    ring

private lemma contDiffAt_exp_div_one_sub_pow (r n : ℕ) {z : ℝ} (hz : z ≠ 1) :
    ContDiffAt ℝ n (fun u : ℝ ↦ Real.exp u / (1 - u) ^ r) z := by
  have hz0 : (1 - z) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hz.symm)
  exact ContDiffAt.div Real.contDiff_exp.contDiffAt
    ((contDiffAt_const.sub contDiffAt_id).pow r) hz0

/-- For every $r, n \in \mathbb{N}$ and $z \in \mathbb{R}$ with $z \neq 1$, the $n$-th derivative
of $w \mapsto \frac{e^w}{(1 - w)^r}$ at $z$ equals
$\frac{e^z}{(1 - z)^r} \mathbb{D}_n^{(r)}\left(\frac{1}{1 - z}\right)$. -/
theorem iteratedDeriv_exp_div_one_sub_pow (r n : ℕ) {z : ℝ} (hz : z ≠ 1) :
    iteratedDeriv n (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) z =
      Real.exp z / (1 - z) ^ r *
        (Polynomial.genDerangementPoly ℝ r n).eval (1 / (1 - z)) := by
  induction n generalizing r with
  | zero =>
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) =ᶠ[𝓝 z]
        ((fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) +
          fun w : ℝ ↦ (r : ℝ) * (Real.exp w / (1 - w) ^ (r + 1))) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (hasDerivAt_exp_div_one_sub_pow r hw).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev,
      iteratedDeriv_add (contDiffAt_exp_div_one_sub_pow r n hz)
        (contDiffAt_const.mul (contDiffAt_exp_div_one_sub_pow (r + 1) n hz)),
      iteratedDeriv_const_mul_field, ih r, ih (r + 1),
      Polynomial.eval_genDerangementPoly_succ]
    have hz0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have hpow1 : (1 - z) ^ r ≠ 0 := pow_ne_zero r hz0
    have hpow2 : (1 - z) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hz0
    field_simp [hz0, hpow1, hpow2]
    ring

end Real

namespace Polynomial
open _root_.Polynomial

/-- For every $r, n \in \mathbb{N}$ and $z \in \mathbb{R}$ with $z \neq 1$,
$\mathbb{D}_n^{(r)}\left(\frac{1}{1 - z}\right) = (1 - z)^r e^{-z} \frac{d^n}{dz^n}
\left(\frac{e^z}{(1 - z)^r}\right)$. -/
theorem eval_genDerangementPoly_one_div_one_sub (r n : ℕ) {z : ℝ} (hz : z ≠ 1) :
    (genDerangementPoly ℝ r n).eval (1 / (1 - z)) =
      (1 - z) ^ r * Real.exp (-z) *
        iteratedDeriv n (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) z := by
  rw [Real.iteratedDeriv_exp_div_one_sub_pow r n hz]
  have hpow : (1 - z) ^ r ≠ 0 := pow_ne_zero r (sub_ne_zero.mpr hz.symm)
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (genDerangementPoly ℝ r n).eval (1 / (1 - z))
        = ((1 - z) ^ r / (1 - z) ^ r) * (Real.exp (-z) * Real.exp z) *
            (genDerangementPoly ℝ r n).eval (1 / (1 - z)) := by
          rw [div_self hpow, hexp, one_mul, one_mul]
    _ = (1 - z) ^ r * Real.exp (-z) *
          (Real.exp z / (1 - z) ^ r * (genDerangementPoly ℝ r n).eval (1 / (1 - z))) := by
          ring

end Polynomial

/-! ### 3. Rising-factorial Hankel determinant and Theorem 4.4 -/

private noncomputable def momentFunctional {R : Type*} [CommRing R] (a : ℕ → R) :
    R[X] →ₗ[R] R where
  toFun p := ∑ k ∈ p.support, p.coeff k * a k
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := fun k hk ↦ by
      rw [Finset.mem_union, Polynomial.mem_support_iff, Polynomial.mem_support_iff]
      rw [Polynomial.mem_support_iff, Polynomial.coeff_add] at hk
      by_contra h
      push Not at h
      exact hk (by rw [h.1, h.2, add_zero])
    rw [Finset.sum_subset hpq (fun k _ hk ↦ by
          have : (p + q).coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
          rw [this, zero_mul]),
        Finset.sum_subset hp (fun k _ hk ↦ by
          have : p.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
          rw [this, zero_mul]),
        Finset.sum_subset hq (fun k _ hk ↦ by
          have : q.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
          rw [this, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_add, add_mul]
  map_smul' r p := by
    have hsub : (r • p).support ⊆ p.support := fun k hk ↦ by
      rw [Polynomial.mem_support_iff] at hk ⊢
      intro h0
      exact hk (by rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, h0, mul_zero])
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by
      have : (r • p).coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
      rw [this, zero_mul])]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_assoc]

private lemma momentFunctional_monomial {R : Type*} [CommRing R] (a : ℕ → R) (k : ℕ) (c : R) :
    momentFunctional a (Polynomial.monomial k c) = c * a k := by
  change ∑ j ∈ (Polynomial.monomial k c).support, (Polynomial.monomial k c).coeff j * a j = c * a k
  have hsub : (Polynomial.monomial k c).support ⊆ {k} := fun j hj ↦ by
    rw [Finset.mem_singleton]
    rw [Polynomial.mem_support_iff, Polynomial.coeff_monomial, Finsupp.single_apply] at hj
    by_contra hjk
    split_ifs at hj
    · omega
    · exact hj rfl
  rw [Finset.sum_subset hsub (fun j _ hj ↦ by
    have : (Polynomial.monomial k c).coeff j = 0 := by simpa [Polynomial.mem_support_iff] using hj
    rw [this, zero_mul]), Finset.sum_singleton, Polynomial.coeff_monomial, Finsupp.single_eq_same]

private lemma poly_eq_sum_fin {R : Type*} [CommRing R] {m : ℕ} {p : R[X]}
    (hp : ∀ k, m ≤ k → p.coeff k = 0) :
    p = ∑ i : Fin m, Polynomial.monomial (i : ℕ) (p.coeff (i : ℕ)) := by
  ext k
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
    · simp
    · intro i _ hik
      split_ifs
      · exact absurd (Fin.ext (by omega)) hik
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [hp k (not_lt.mp hk)]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs
    · have := i.2; omega
    · rfl

private lemma apply_mul_eq_zero_of_forall_lt_X_pow {R : Type*} [CommRing R]
    {L : R[X] →ₗ[R] R} {p q : R[X]} {k : ℕ}
    (hL : ∀ m < k, L (Polynomial.X ^ m * p) = 0) (hq : q.degree < k) :
    L (p * q) = 0 := by
  have hq0 : ∀ m, k ≤ m → q.coeff m = 0 := fun m hm ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq (by exact_mod_cast hm))
  rw [poly_eq_sum_fin hq0, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hterm : p * Polynomial.monomial (i : ℕ) (q.coeff (i : ℕ)) =
      q.coeff (i : ℕ) • (Polynomial.X ^ (i : ℕ) * p) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    ring
  rw [hterm, map_smul, hL i.1 i.2, smul_zero]

private noncomputable def coeffPrefixMatrix {R : Type*} [CommRing R] (Q : ℕ → R[X]) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ (Q (i : ℕ)).coeff (j : ℕ)

private lemma det_coeffPrefixMatrix {R : Type*} [CommRing R] {Q : ℕ → R[X]} {m : ℕ}
    (hdeg : ∀ i < m, (Q i).natDegree = i) :
    (coeffPrefixMatrix Q m).det = ∏ i : Fin m, (Q (i : ℕ)).leadingCoeff := by
  rw [← Matrix.det_transpose]
  have htri : (coeffPrefixMatrix Q m)ᵀ.BlockTriangular id := by
    intro i j hji
    change (Q (j : ℕ)).coeff (i : ℕ) = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg j.1 j.2]; exact hji)
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (Q (i : ℕ)).coeff (i : ℕ) = (Q (i : ℕ)).leadingCoeff
  rw [Polynomial.leadingCoeff, hdeg i.1 i.2]

private lemma coeffPrefixMatrix_mul_seqHankelMatrix_mul_transpose_apply
    {R : Type*} [CommRing R] (a : ℕ → R) {Q : ℕ → R[X]} {m : ℕ}
    (hdeg : ∀ i < m, (Q i).natDegree < m) (i j : Fin m) :
    (coeffPrefixMatrix Q m * Matrix.seqHankelMatrix a m * (coeffPrefixMatrix Q m)ᵀ) i j =
      momentFunctional a (Q (i : ℕ) * Q (j : ℕ)) := by
  have hQ : ∀ t : Fin m, Q (t : ℕ) =
      ∑ k : Fin m, Polynomial.monomial (k : ℕ) ((Q (t : ℕ)).coeff (k : ℕ)) := fun t ↦
    poly_eq_sum_fin fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg t.1 t.2) hk)
  conv_rhs => rw [hQ i, hQ j]
  rw [Finset.sum_mul, map_sum]
  simp_rw [Finset.mul_sum, map_sum, Polynomial.monomial_mul_monomial, momentFunctional_monomial]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  change (Q (i : ℕ)).coeff (k : ℕ) * a ((k : ℕ) + (l : ℕ)) * (Q (j : ℕ)).coeff (l : ℕ) =
    (Q (i : ℕ)).coeff (k : ℕ) * (Q (j : ℕ)).coeff (l : ℕ) * a ((k : ℕ) + (l : ℕ))
  ring

private lemma fwdDiff_iter_const_mul (c : ℤ) (g : ℤ → ℤ) :
    ∀ (k : ℕ) (x : ℤ), Δ_[(1 : ℤ)]^[k] (fun y ↦ c * g y) x = c * Δ_[(1 : ℤ)]^[k] g x
  | 0, _ => rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_const_mul c g k, fwdDiff_iter_const_mul c g k, mul_sub]

private lemma fwdDiff_iter_shift (h : ℤ) (g : ℤ → ℤ) :
    ∀ (k : ℕ) (x : ℤ), Δ_[(1 : ℤ)]^[k] (fun y ↦ g (y + h)) x = Δ_[(1 : ℤ)]^[k] g (x + h)
  | 0, _ => rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_shift h g k, fwdDiff_iter_shift h g k, add_right_comm]

private lemma fwdDiff_iter_zero : ∀ (k : ℕ) (x : ℤ), Δ_[(1 : ℤ)]^[k] (fun _ : ℤ ↦ (0 : ℤ)) x = 0
  | 0, _ => rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply']
      dsimp only [fwdDiff]
      rw [fwdDiff_iter_zero k, fwdDiff_iter_zero k, sub_self]

private lemma fwdDiff_ascPochhammer_succ (m : ℕ) :
    Δ_[(1 : ℤ)] (ascPochhammer ℤ (m + 1)).eval =
      fun y ↦ ((m + 1 : ℕ) : ℤ) * (ascPochhammer ℤ m).eval (y + 1) := by
  ext y
  dsimp only [fwdDiff]
  have h1 : (ascPochhammer ℤ (m + 1)).eval (y + 1) =
      (ascPochhammer ℤ m).eval (y + 1) * (y + 1 + (m : ℤ)) := by
    rw [ascPochhammer_succ_right]
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  have h2 : (ascPochhammer ℤ (m + 1)).eval y =
      y * (ascPochhammer ℤ m).eval (y + 1) := by
    rw [ascPochhammer_succ_left]
    simp [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
  rw [h1, h2]
  push_cast
  ring

private lemma fwdDiff_iter_ascPochhammer_eq_zero_of_lt :
    ∀ (k m : ℕ) (x : ℤ), m < k → Δ_[(1 : ℤ)]^[k] (ascPochhammer ℤ m).eval x = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, x, _ => by
      rw [Function.iterate_succ_apply]
      have h0 : Δ_[(1 : ℤ)] (ascPochhammer ℤ 0).eval = fun _ ↦ (0 : ℤ) := by
        ext y; simp [fwdDiff]
      rw [h0, fwdDiff_iter_zero]
  | k + 1, m + 1, x, h => by
      rw [Function.iterate_succ_apply, fwdDiff_ascPochhammer_succ, fwdDiff_iter_const_mul]
      have hshift :
          Δ_[(1 : ℤ)]^[k] (fun y ↦ (ascPochhammer ℤ m).eval (y + 1)) x =
            Δ_[(1 : ℤ)]^[k] (ascPochhammer ℤ m).eval (x + 1) :=
        fwdDiff_iter_shift 1 (ascPochhammer ℤ m).eval k x
      rw [hshift, fwdDiff_iter_ascPochhammer_eq_zero_of_lt k m (x + 1)
        (Nat.lt_of_succ_lt_succ h), mul_zero]

private lemma fwdDiff_iter_ascPochhammer_self :
    ∀ (k : ℕ) (x : ℤ), Δ_[(1 : ℤ)]^[k] (ascPochhammer ℤ k).eval x = (k.factorial : ℤ)
  | 0, _ => by simp
  | k + 1, x => by
      rw [Function.iterate_succ_apply, fwdDiff_ascPochhammer_succ, fwdDiff_iter_const_mul]
      have hshift :
          Δ_[(1 : ℤ)]^[k] (fun y ↦ (ascPochhammer ℤ k).eval (y + 1)) x =
            Δ_[(1 : ℤ)]^[k] (ascPochhammer ℤ k).eval (x + 1) :=
        fwdDiff_iter_shift 1 (ascPochhammer ℤ k).eval k x
      rw [hshift, fwdDiff_iter_ascPochhammer_self k (x + 1), Nat.factorial_succ, Nat.cast_mul]

private lemma ascFactorial_sub_mul_ascFactorial_add (r k j m : ℕ) (hjk : j ≤ k) :
    (r + j).ascFactorial (k - j) * r.ascFactorial (j + m) =
      r.ascFactorial k * (r + j).ascFactorial m := by
  rcases r with _ | d
  · rcases k with _ | k'
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
      subst hj0; simp
    · rw [Nat.zero_ascFactorial, zero_mul]
      rcases j with _ | j'
      · simp [Nat.zero_ascFactorial]
      · rw [Nat.succ_add, Nat.zero_ascFactorial, mul_zero]
  · apply Nat.mul_left_cancel (Nat.ascFactorial_pos d j)
    calc
      (d + 1).ascFactorial j * ((d + 1 + j).ascFactorial (k - j) * (d + 1).ascFactorial (j + m))
          = ((d + 1).ascFactorial j * (d + 1 + j).ascFactorial (k - j)) *
              (d + 1).ascFactorial (j + m) := by ring
      _ = (d + 1).ascFactorial k * ((d + 1).ascFactorial j * (d + 1 + j).ascFactorial m) := by
            rw [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hjk,
              Nat.ascFactorial_mul_ascFactorial]
      _ = (d + 1).ascFactorial j * ((d + 1).ascFactorial k * (d + 1 + j).ascFactorial m) := by
            ring

private noncomputable def laguerreRisingPoly (r k : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((r + j).ascFactorial (k - j) : ℤ)) *
      Polynomial.X ^ j

private lemma coeff_laguerreRisingPoly (r k m : ℕ) :
    (laguerreRisingPoly r k).coeff m =
      if m ≤ k then (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * ((r + m).ascFactorial (k - m) : ℤ)
      else 0 := by
  rw [laguerreRisingPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  split_ifs with hmk
  · rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro j _ hjm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hjm.symm, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range_succ_iff.mpr hmk) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma natDegree_laguerreRisingPoly (r k : ℕ) :
    (laguerreRisingPoly r k).natDegree = k := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_laguerreRisingPoly, ite_eq_right (not_le_of_gt hm)]
  · simp [coeff_laguerreRisingPoly]

private lemma monic_laguerreRisingPoly (r k : ℕ) :
    (laguerreRisingPoly r k).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_laguerreRisingPoly]
  simp [coeff_laguerreRisingPoly]

private lemma momentFunctional_ascFactorial_X_pow_mul_laguerreRisingPoly (r k m : ℕ) :
    momentFunctional (fun t ↦ (r.ascFactorial t : ℤ))
        (Polynomial.X ^ m * laguerreRisingPoly r k) =
      (r.ascFactorial k : ℤ) *
        Δ_[(1 : ℤ)]^[k] (ascPochhammer ℤ m).eval (r : ℤ) := by
  let L := momentFunctional (fun t ↦ (r.ascFactorial t : ℤ))
  change L (Polynomial.X ^ m * laguerreRisingPoly r k) = _
  rw [laguerreRisingPoly, Finset.mul_sum, map_sum, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
  have hmon : Polynomial.X ^ m *
      (Polynomial.C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
        ((r + j).ascFactorial (k - j) : ℤ)) * Polynomial.X ^ j) =
      Polynomial.monomial (j + m)
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((r + j).ascFactorial (k - j) : ℤ)) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add]; ring
  rw [hmon, momentFunctional_monomial]
  have heval : (ascPochhammer ℤ m).eval ((r : ℤ) + j • (1 : ℤ)) =
      ((r + j).ascFactorial m : ℤ) := by
    have hshift : (r : ℤ) + j • (1 : ℤ) = ((r + j : ℕ) : ℤ) := by simp
    rw [hshift, ascPochhammer_nat_eq_natCast_ascFactorial]
  have hasc : (((r + j).ascFactorial (k - j) : ℤ) * (r.ascFactorial (j + m) : ℤ)) =
      (r.ascFactorial k : ℤ) * ((r + j).ascFactorial m : ℤ) := by
    exact_mod_cast ascFactorial_sub_mul_ascFactorial_add r k j m hjk
  rw [heval, zsmul_eq_mul]
  calc
    (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * ((r + j).ascFactorial (k - j) : ℤ) *
        (r.ascFactorial (j + m) : ℤ)
        = (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
            (((r + j).ascFactorial (k - j) : ℤ) * (r.ascFactorial (j + m) : ℤ)) := by ring
    _ = (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) *
          ((r.ascFactorial k : ℤ) * ((r + j).ascFactorial m : ℤ)) := by rw [hasc]
    _ = (r.ascFactorial k : ℤ) *
          (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * ((r + j).ascFactorial m : ℤ)) := by ring

private lemma momentFunctional_ascFactorial_X_pow_mul_eq_zero_of_lt (r : ℕ) {m k : ℕ}
    (hmk : m < k) :
    momentFunctional (fun t ↦ (r.ascFactorial t : ℤ))
        (Polynomial.X ^ m * laguerreRisingPoly r k) = 0 := by
  rw [momentFunctional_ascFactorial_X_pow_mul_laguerreRisingPoly,
    fwdDiff_iter_ascPochhammer_eq_zero_of_lt k m (r : ℤ) hmk, mul_zero]

private lemma momentFunctional_ascFactorial_laguerreRisingPoly_sq (r k : ℕ) :
    momentFunctional (fun t ↦ (r.ascFactorial t : ℤ))
        (laguerreRisingPoly r k ^ 2) =
      (r.ascFactorial k : ℤ) * (k.factorial : ℤ) := by
  let L := momentFunctional (fun t ↦ (r.ascFactorial t : ℤ))
  change L (laguerreRisingPoly r k ^ 2) = _
  let q : ℤ[X] := laguerreRisingPoly r k - Polynomial.X ^ k
  have hq_deg : q.degree < k := by
    have hmon1 : (laguerreRisingPoly r k).Monic := monic_laguerreRisingPoly r k
    have hmon2 : (Polynomial.X ^ k : ℤ[X]).Monic := Polynomial.monic_X_pow k
    have hdeg1 : (laguerreRisingPoly r k).degree = k := by
      rw [Polynomial.degree_eq_natDegree hmon1.ne_zero, natDegree_laguerreRisingPoly]
    have hdeg2 : (Polynomial.X ^ k : ℤ[X]).degree = k := Polynomial.degree_X_pow k
    exact (Polynomial.degree_sub_lt_left (hdeg1.trans hdeg2.symm) hmon1.ne_zero
      (by rw [hmon1.leadingCoeff, hmon2.leadingCoeff])).trans_eq hdeg1
  have horth_q : L (laguerreRisingPoly r k * q) = 0 :=
    apply_mul_eq_zero_of_forall_lt_X_pow
      (fun m hm ↦ momentFunctional_ascFactorial_X_pow_mul_eq_zero_of_lt r hm) hq_deg
  have hdecomp : laguerreRisingPoly r k ^ 2 =
      laguerreRisingPoly r k * q + Polynomial.X ^ k * laguerreRisingPoly r k := by
    simp only [q]; ring
  rw [hdecomp, map_add, horth_q, zero_add,
    momentFunctional_ascFactorial_X_pow_mul_laguerreRisingPoly,
    fwdDiff_iter_ascPochhammer_self]

private lemma prod_ascFactorial_mul_factorial_fin {R : Type*} [CommSemiring R] (r n : ℕ) :
    (∏ i : Fin (n + 1), (r.ascFactorial (i : ℕ) : R) * ((i : ℕ).factorial : R)) =
      (r.ascFactorial n : R) *
        ∏ k ∈ Finset.Icc 1 n, (r.ascFactorial (k - 1) : R) * (k.factorial : R) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]
    ring

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma natDegree_X_add_C_pow {R : Type*} [CommRing R] [Nontrivial R] (c : R) (i : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ i).natDegree = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ((Polynomial.monic_X_add_C c).pow i).natDegree_mul (Polynomial.monic_X_add_C c),
      ih, Polynomial.natDegree_X_add_C]

namespace Matrix
open _root_.Matrix

private lemma det_seqHankelMatrix_ascFactorial_int (r n : ℕ) :
    (seqHankelMatrix (fun m ↦ (r.ascFactorial m : ℤ)) (n + 1)).det =
      (r.ascFactorial n : ℤ) *
        ∏ k ∈ Finset.Icc 1 n, (r.ascFactorial (k - 1) : ℤ) * (k.factorial : ℤ) := by
  let a : ℕ → ℤ := fun m ↦ (r.ascFactorial m : ℤ)
  let L := momentFunctional a
  let P := coeffPrefixMatrix (laguerreRisingPoly r) (n + 1)
  have hdeg : ∀ i < n + 1, (laguerreRisingPoly r i).natDegree = i :=
    fun i _ ↦ natDegree_laguerreRisingPoly r i
  have hdetP : P.det = 1 := by
    rw [det_coeffPrefixMatrix hdeg]
    exact Finset.prod_eq_one fun i _ ↦ (monic_laguerreRisingPoly r i).leadingCoeff
  have hdiag_mat : P * seqHankelMatrix a (n + 1) * Pᵀ =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ L (laguerreRisingPoly r i ^ 2)) := by
    ext i j
    rw [coeffPrefixMatrix_mul_seqHankelMatrix_mul_transpose_apply a
      (fun t ht ↦ by rw [hdeg t ht]; exact ht) i j, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [L, sq]
    · rw [ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [mul_comm]
        have hqdeg : (laguerreRisingPoly r i).degree < (j : ℕ) := by
          rw [Polynomial.degree_eq_natDegree (monic_laguerreRisingPoly r i).ne_zero,
            natDegree_laguerreRisingPoly]
          exact_mod_cast (show (i : ℕ) < (j : ℕ) from hlt)
        exact apply_mul_eq_zero_of_forall_lt_X_pow
          (fun m hm ↦ momentFunctional_ascFactorial_X_pow_mul_eq_zero_of_lt r hm) hqdeg
      · have hqdeg : (laguerreRisingPoly r j).degree < (i : ℕ) := by
          rw [Polynomial.degree_eq_natDegree (monic_laguerreRisingPoly r j).ne_zero,
            natDegree_laguerreRisingPoly]
          exact_mod_cast (show (j : ℕ) < (i : ℕ) from hgt)
        exact apply_mul_eq_zero_of_forall_lt_X_pow
          (fun m hm ↦ momentFunctional_ascFactorial_X_pow_mul_eq_zero_of_lt r hm) hqdeg
  have hdet := congrArg Matrix.det hdiag_mat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP, one_mul, mul_one,
    Matrix.det_diagonal] at hdet
  rw [hdet]
  have hdiag : (∏ i : Fin (n + 1), L (laguerreRisingPoly r i ^ 2)) =
      ∏ i : Fin (n + 1), (r.ascFactorial (i : ℕ) : ℤ) * ((i : ℕ).factorial : ℤ) :=
    Finset.prod_congr rfl fun i _ ↦ momentFunctional_ascFactorial_laguerreRisingPoly_sq r i
  rw [hdiag, prod_ascFactorial_mul_factorial_fin]

/-- Over any commutative ring $R$, the Hankel determinant of order $n + 1$ of the rising-factorial
sequence $(r^{\overline{m}})_{m \ge 0}$ equals
$r^{\overline{n}} \prod_{k=1}^n r^{\overline{k-1}} k!$. -/
theorem det_seqHankelMatrix_ascFactorial {R : Type*} [CommRing R] (r n : ℕ) :
    (seqHankelMatrix (fun m ↦ (r.ascFactorial m : R)) (n + 1)).det =
      (r.ascFactorial n : R) *
        ∏ k ∈ Finset.Icc 1 n, (r.ascFactorial (k - 1) : R) * (k.factorial : R) := by
  have hmap : seqHankelMatrix (fun m ↦ (r.ascFactorial m : R)) (n + 1) =
      (seqHankelMatrix (fun m ↦ (r.ascFactorial m : ℤ)) (n + 1)).map fun x ↦ (x : R) := by
    ext i j; simp
  rw [hmap, ← Int.cast_det, det_seqHankelMatrix_ascFactorial_int]
  push_cast; rfl

private lemma det_seqHankelMatrix_mul_geom_pow {R : Type*} [CommRing R] (a : ℕ → R) (z : R)
    (n : ℕ) :
    (seqHankelMatrix (fun m ↦ a m * z ^ m) (n + 1)).det =
      z ^ (n * (n + 1)) * (seqHankelMatrix a (n + 1)).det := by
  have hmat : seqHankelMatrix (fun m ↦ a m * z ^ m) (n + 1) =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ z ^ (i : ℕ)) *
        seqHankelMatrix a (n + 1) *
        Matrix.diagonal (fun j : Fin (n + 1) ↦ z ^ (j : ℕ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, seqHankelMatrix_apply, seqHankelMatrix_apply,
      pow_add]
    ring
  have hprod : (∏ i : Fin (n + 1), z ^ (i : ℕ)) * (∏ j : Fin (n + 1), z ^ (j : ℕ)) =
      z ^ (n * (n + 1)) := by
    rw [Fin.prod_univ_eq_prod_range, Finset.prod_pow_eq_pow_sum, ← sq, ← pow_mul',
      two_mul_sum_range_succ]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, hprod]

/-- Hankel determinant of order $n + 1$ of the generalized derangement polynomials
$\mathbb{D}_m^{(r)}(z)$ of order $r$ over any commutative $\mathbb{Q}$-algebra $R$:
$\det(\mathbb{D}_{i+j}^{(r)}(z))_{0 \le i, j \le n} =
z^{n(n+1)} r^{\overline{n}} \prod_{k=1}^n r^{\overline{k-1}} k!$. -/
theorem det_seqHankelMatrix_genDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (z : R) :
    (seqHankelMatrix (fun m ↦ (Polynomial.genDerangementPoly R r m).eval z) (n + 1)).det =
      z ^ (n * (n + 1)) * (r.ascFactorial n : R) *
        ∏ k ∈ Finset.Icc 1 n, (r.ascFactorial (k - 1) : R) * (k.factorial : R) := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    let μ : ℕ → R := fun k ↦ (r.ascFactorial k : R) * z ^ k
    let Q : ℕ → R[X] := fun i ↦ (Polynomial.X + Polynomial.C (1 : R)) ^ i
    have hdeg : ∀ i < n + 1, (Q i).natDegree = i := fun i _ ↦ natDegree_X_add_C_pow 1 i
    have hdetQ : (coeffPrefixMatrix Q (n + 1)).det = 1 := by
      rw [det_coeffPrefixMatrix hdeg]
      exact Finset.prod_eq_one fun i _ ↦ ((Polynomial.monic_X_add_C (1 : R)).pow i).leadingCoeff
    have hcong : coeffPrefixMatrix Q (n + 1) * seqHankelMatrix μ (n + 1) *
        (coeffPrefixMatrix Q (n + 1))ᵀ =
        seqHankelMatrix (fun m ↦ (Polynomial.genDerangementPoly R r m).eval z) (n + 1) := by
      ext i j
      rw [coeffPrefixMatrix_mul_seqHankelMatrix_mul_transpose_apply μ
        (fun t ht ↦ by rw [hdeg t ht]; exact ht) i j, seqHankelMatrix_apply]
      dsimp only [Q]
      rw [← pow_add, map_one, add_pow, map_sum, Polynomial.eval_genDerangementPoly_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : Polynomial.X ^ k * (1 : R[X]) ^ (((i : ℕ) + (j : ℕ)) - k) *
          ((((i : ℕ) + (j : ℕ)).choose k : ℕ) : R[X]) =
          Polynomial.monomial k ((((i : ℕ) + (j : ℕ)).choose k : ℕ) : R) := by
        rw [one_pow, mul_one, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_natCast,
          mul_comm]
      rw [hterm, momentFunctional_monomial]
      dsimp only [μ]
      ring
    have hdet := congrArg Matrix.det hcong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ, one_mul, mul_one] at hdet
    rw [← hdet, det_seqHankelMatrix_mul_geom_pow, det_seqHankelMatrix_ascFactorial, mul_assoc]

/-! ### 4. Scalar factorization (Lemma 4.3) and iterated-derivative Hankel determinant -/

/-- Factoring the scalar $\frac{e^z}{(1 - z)^r}$ from the $(n + 1) \times (n + 1)$ Hankel matrix of
$\mathbb{D}_{i+j}^{(r)}\left(\frac{1}{1 - z}\right)$ multiplies the determinant by
$\left(\frac{e^z}{(1 - z)^r}\right)^{n+1}$. -/
theorem det_exp_div_one_sub_pow_mul_genDerangementPoly (r n : ℕ) (z : ℝ) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Real.exp z / (1 - z) ^ r *
        (Polynomial.genDerangementPoly ℝ r ((i : ℕ) + (j : ℕ))).eval (1 / (1 - z))).det =
      (Real.exp z / (1 - z) ^ r) ^ (n + 1) *
        (seqHankelMatrix
          (fun m ↦ (Polynomial.genDerangementPoly ℝ r m).eval (1 / (1 - z))) (n + 1)).det := by
  have hmat : (Matrix.of fun i j : Fin (n + 1) ↦
      Real.exp z / (1 - z) ^ r *
        (Polynomial.genDerangementPoly ℝ r ((i : ℕ) + (j : ℕ))).eval (1 / (1 - z))) =
      (Real.exp z / (1 - z) ^ r) •
        seqHankelMatrix
          (fun m ↦ (Polynomial.genDerangementPoly ℝ r m).eval (1 / (1 - z))) (n + 1) := by
    ext i j; simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- For $z \neq 1$, the $(n + 1) \times (n + 1)$ Hankel determinant of iterated derivatives of
$w \mapsto \frac{e^w}{(1 - w)^r}$ at $z$ factors as $\left(\frac{e^z}{(1 - z)^r}\right)^{n+1}$
times the Hankel determinant of $\mathbb{D}_m^{(r)}\left(\frac{1}{1 - z}\right)$. -/
theorem det_iteratedDeriv_exp_div_one_sub_pow_succ_eq (r n : ℕ) {z : ℝ} (hz : z ≠ 1) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      iteratedDeriv ((i : ℕ) + (j : ℕ)) (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) z).det =
      (Real.exp z / (1 - z) ^ r) ^ (n + 1) *
        (seqHankelMatrix
          (fun m ↦ (Polynomial.genDerangementPoly ℝ r m).eval (1 / (1 - z))) (n + 1)).det := by
  have hcongr : (Matrix.of fun i j : Fin (n + 1) ↦
      iteratedDeriv ((i : ℕ) + (j : ℕ)) (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) z) =
      Matrix.of fun i j : Fin (n + 1) ↦
        Real.exp z / (1 - z) ^ r *
          (Polynomial.genDerangementPoly ℝ r ((i : ℕ) + (j : ℕ))).eval (1 / (1 - z)) := by
    ext i j
    simp [Real.iteratedDeriv_exp_div_one_sub_pow r ((i : ℕ) + (j : ℕ)) hz]
  rw [hcongr, det_exp_div_one_sub_pow_mul_genDerangementPoly]

/-- Closed-form $n \times n$ Hankel determinant of the iterated derivatives of
$w \mapsto \frac{e^w}{(1 - w)^r}$ at $z \neq 1$ for $n \ge 1$:
$\det\left(\frac{d^{i+j}}{dz^{i+j}}\left(\frac{e^z}{(1 - z)^r}\right)\right)_{0 \le i, j < n} =
\left(\frac{e^z}{(1 - z)^r}\right)^n
\frac{r^{\overline{n-1}} \prod_{k=1}^{n-1} r^{\overline{k-1}} k!}{(z - 1)^{(n - 1) n}}$. -/
theorem det_iteratedDeriv_exp_div_one_sub_pow (r : ℕ) {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ≠ 1) :
    (Matrix.of fun i j : Fin n ↦
      iteratedDeriv ((i : ℕ) + (j : ℕ)) (fun w : ℝ ↦ Real.exp w / (1 - w) ^ r) z).det =
      (Real.exp z / (1 - z) ^ r) ^ n *
        ((r.ascFactorial (n - 1) : ℝ) *
          ∏ k ∈ Finset.Icc 1 (n - 1), (r.ascFactorial (k - 1) : ℝ) * (k.factorial : ℝ)) /
        (z - 1) ^ ((n - 1) * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [det_iteratedDeriv_exp_div_one_sub_pow_succ_eq r m hz,
    det_seqHankelMatrix_genDerangementPoly r m (1 / (1 - z))]
  have heven : (z - 1) ^ (m * (m + 1)) = (1 - z) ^ (m * (m + 1)) := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    rw [ht, ← two_mul, pow_mul, pow_mul]
    congr 1; ring
  rw [heven, one_div_pow]
  ring

/-! ### 5. Classical, order-$r$, and cyclic derangement Hankel determinants -/

private lemma factorial_mul_prod_pred_factorial_mul_factorial {R : Type*} [CommSemiring R]
    (n : ℕ) :
    (n.factorial : R) * (∏ k ∈ Finset.Icc 1 n, ((k - 1).factorial : R) * (k.factorial : R)) =
      (∏ k ∈ Finset.Icc 1 n, (k.factorial : R)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel,
      show ((n + 1).factorial : R) *
          ((∏ k ∈ Finset.Icc 1 n, ((k - 1).factorial : R) * (k.factorial : R)) *
            ((n.factorial : R) * ((n + 1).factorial : R))) =
          ((n.factorial : R) *
            ∏ k ∈ Finset.Icc 1 n, ((k - 1).factorial : R) * (k.factorial : R)) *
            ((n + 1).factorial : R) ^ 2 by ring,
      ih, mul_pow]

/-- Over any commutative ring $R$, the Hankel determinant of order $n + 1$ of the factorial
sequence $(m!)_{m \ge 0}$ equals $\left(\prod_{k=1}^n k!\right)^2$. -/
theorem det_seqHankelMatrix_factorial {R : Type*} [CommRing R] (n : ℕ) :
    (seqHankelMatrix (fun m ↦ (m.factorial : R)) (n + 1)).det =
      (∏ k ∈ Finset.Icc 1 n, (k.factorial : R)) ^ 2 := by
  have hseq : (fun m : ℕ ↦ (m.factorial : R)) = fun m : ℕ ↦ ((1 : ℕ).ascFactorial m : R) := by
    ext m; simp [Nat.one_ascFactorial]
  rw [hseq, det_seqHankelMatrix_ascFactorial 1 n]
  simp only [Nat.one_ascFactorial]
  exact factorial_mul_prod_pred_factorial_mul_factorial n

/-- Over any commutative $\mathbb{Q}$-algebra $R$, the Hankel determinant of order $n + 1$ of the
derangement polynomials $d_m^{(r)}(z)$ of order $r$ is independent of $z$ and equals
$r^{\overline{n}} \prod_{k=1}^n r^{\overline{k-1}} k!$. -/
theorem det_seqHankelMatrix_orderDerangementPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (r n : ℕ) (z : R) :
    (seqHankelMatrix (fun m ↦ (Polynomial.orderDerangementPoly R r m).eval z) (n + 1)).det =
      (r.ascFactorial n : R) *
        ∏ k ∈ Finset.Icc 1 n, (r.ascFactorial (k - 1) : R) * (k.factorial : R) := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    let μ : ℕ → R := fun k ↦ (r.ascFactorial k : R)
    let Q : ℕ → R[X] := fun i ↦ (Polynomial.X + Polynomial.C z) ^ i
    have hdeg : ∀ i < n + 1, (Q i).natDegree = i := fun i _ ↦ natDegree_X_add_C_pow z i
    have hdetQ : (coeffPrefixMatrix Q (n + 1)).det = 1 := by
      rw [det_coeffPrefixMatrix hdeg]
      exact Finset.prod_eq_one fun i _ ↦ ((Polynomial.monic_X_add_C z).pow i).leadingCoeff
    have hcong : coeffPrefixMatrix Q (n + 1) * seqHankelMatrix μ (n + 1) *
        (coeffPrefixMatrix Q (n + 1))ᵀ =
        seqHankelMatrix (fun m ↦ (Polynomial.orderDerangementPoly R r m).eval z) (n + 1) := by
      ext i j
      rw [coeffPrefixMatrix_mul_seqHankelMatrix_mul_transpose_apply μ
        (fun t ht ↦ by rw [hdeg t ht]; exact ht) i j, seqHankelMatrix_apply]
      dsimp only [Q]
      rw [← pow_add, add_pow, map_sum, Polynomial.eval_orderDerangementPoly_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : Polynomial.X ^ k * (Polynomial.C z) ^ (((i : ℕ) + (j : ℕ)) - k) *
          ((((i : ℕ) + (j : ℕ)).choose k : ℕ) : R[X]) =
          Polynomial.monomial k
            (((((i : ℕ) + (j : ℕ)).choose k : ℕ) : R) * z ^ (((i : ℕ) + (j : ℕ)) - k)) := by
        rw [← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.C_eq_natCast]
        ring
      rw [hterm, momentFunctional_monomial]
      dsimp only [μ]
      ring
    have hdet := congrArg Matrix.det hcong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ, one_mul, mul_one] at hdet
    rw [← hdet, det_seqHankelMatrix_ascFactorial]

/-- In $\mathbb{Z}$, the Hankel determinant of order $n + 1$ of the cyclic derangement numbers
$(d_{m, r})_{m \ge 0}$ equals $r^{n(n+1)} \left(\prod_{k=1}^n k!\right)^2$. -/
theorem det_seqHankelMatrix_cyclicDerangementNum_int (r n : ℕ) :
    (seqHankelMatrix (fun m ↦ Nat.cyclicDerangementNum r m) (n + 1)).det =
      (r : ℤ) ^ (n * (n + 1)) * (∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ)) ^ 2 := by
  apply Int.cast_injective (α := ℚ)
  have hcast : ((seqHankelMatrix (fun m ↦ Nat.cyclicDerangementNum r m) (n + 1)).det : ℚ) =
      (seqHankelMatrix (fun m ↦ (Nat.cyclicDerangementNum r m : ℚ)) (n + 1)).det := by
    have hmap : seqHankelMatrix (fun m ↦ (Nat.cyclicDerangementNum r m : ℚ)) (n + 1) =
        (seqHankelMatrix (fun m ↦ Nat.cyclicDerangementNum r m) (n + 1)).map fun x ↦ (x : ℚ) := by
      ext i j; simp
    rw [hmap, ← Int.cast_det]
  rw [hcast]
  have hseq : (fun m : ℕ ↦ (Nat.cyclicDerangementNum r m : ℚ)) =
      fun m : ℕ ↦ (Polynomial.genDerangementPoly ℚ 1 m).eval (-(r : ℚ)) * (-1 : ℚ) ^ m := by
    ext m
    rw [← Polynomial.neg_one_pow_mul_eval_genDerangementPoly_one_neg_natCast, mul_comm]
  rw [hseq, det_seqHankelMatrix_mul_geom_pow, det_seqHankelMatrix_genDerangementPoly]
  have hneg1 : (-1 : ℚ) ^ (n * (n + 1)) = 1 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
    rw [ht, ← two_mul, pow_mul]; norm_num
  have hnegr : (-(r : ℚ)) ^ (n * (n + 1)) = (r : ℚ) ^ (n * (n + 1)) := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
    rw [ht, ← two_mul, pow_mul, pow_mul]; congr 1; ring
  simp only [Nat.one_ascFactorial]
  rw [hneg1, one_mul, hnegr, mul_assoc, factorial_mul_prod_pred_factorial_mul_factorial]
  push_cast
  rfl

/-- Over any commutative ring $R$, the Hankel determinant of order $n + 1$ of the cyclic
derangement numbers $(d_{m, r})_{m \ge 0}$ equals
$r^{n(n+1)} \left(\prod_{k=1}^n k!\right)^2$. -/
theorem det_seqHankelMatrix_cyclicDerangementNum {R : Type*} [CommRing R] (r n : ℕ) :
    (seqHankelMatrix (fun m ↦ (Nat.cyclicDerangementNum r m : R)) (n + 1)).det =
      (r : R) ^ (n * (n + 1)) * (∏ k ∈ Finset.Icc 1 n, (k.factorial : R)) ^ 2 := by
  have hmap : seqHankelMatrix (fun m ↦ (Nat.cyclicDerangementNum r m : R)) (n + 1) =
      (seqHankelMatrix (fun m ↦ Nat.cyclicDerangementNum r m) (n + 1)).map fun x ↦ (x : R) := by
    ext i j; simp
  rw [hmap, ← Int.cast_det, det_seqHankelMatrix_cyclicDerangementNum_int]
  push_cast; rfl

/-- Over any commutative ring $R$, the Hankel determinant of order $n + 1$ of the classical
derangement numbers $(D_m)_{m \ge 0}$ equals $\left(\prod_{k=1}^n k!\right)^2$. -/
theorem det_seqHankelMatrix_numDerangements {R : Type*} [CommRing R] (n : ℕ) :
    (seqHankelMatrix (fun m ↦ (numDerangements m : R)) (n + 1)).det =
      (∏ k ∈ Finset.Icc 1 n, (k.factorial : R)) ^ 2 := by
  have h := det_seqHankelMatrix_cyclicDerangementNum (R := R) 1 n
  simpa using h

/-- Equality of the integer Hankel determinants of the factorial and classical derangement
sequences: $\det((i + j)!)_{0 \le i, j \le n} = \det(D_{i+j})_{0 \le i, j \le n}$. -/
theorem det_seqHankelMatrix_factorial_eq_numDerangements (n : ℕ) :
    (seqHankelMatrix (fun m ↦ (m.factorial : ℤ)) (n + 1)).det =
      (seqHankelMatrix (fun m ↦ (numDerangements m : ℤ)) (n + 1)).det := by
  rw [det_seqHankelMatrix_factorial, det_seqHankelMatrix_numDerangements]

/-! ### 6. Concrete non-degenerate $3 \times 3$ benchmark evaluations ($r = 2, n = 2$) -/

/-- Concrete $3 \times 3$ evaluation of the Hankel determinant of $\mathbb{D}_m^{(2)}(2)$ at
$r = 2, n = 2, z = 2$: $\det(\mathbb{D}_{i+j}^{(2)}(2))_{0 \le i, j \le 2} = 1536$. -/
theorem det_seqHankelMatrix_genDerangementPoly_two_two_two :
    (seqHankelMatrix (fun m ↦ (Polynomial.genDerangementPoly ℝ 2 m).eval 2) 3).det = 1536 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, det_seqHankelMatrix_genDerangementPoly 2 2 (2 : ℝ),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [Nat.ascFactorial, Nat.factorial]

/-- Concrete $3 \times 3$ evaluation of the Hankel determinant of $d_m^{(2)}(3)$ at
$r = 2, n = 2, z = 3$: $\det(d_{i+j}^{(2)}(3))_{0 \le i, j \le 2} = 24$. -/
theorem det_seqHankelMatrix_orderDerangementPoly_two_two_three :
    (seqHankelMatrix (fun m ↦ (Polynomial.orderDerangementPoly ℝ 2 m).eval 3) 3).det = 24 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, det_seqHankelMatrix_orderDerangementPoly 2 2 (3 : ℝ),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [Nat.ascFactorial, Nat.factorial]

/-- Concrete $3 \times 3$ evaluation of the cyclic derangement Hankel determinant at
$r = 2, n = 2$: $\det(d_{i+j, 2})_{0 \le i, j \le 2} = 256$. -/
theorem det_seqHankelMatrix_cyclicDerangementNum_two_two :
    (seqHankelMatrix (fun m ↦ Nat.cyclicDerangementNum 2 m) 3).det = 256 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, det_seqHankelMatrix_cyclicDerangementNum_int 2 2,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [Nat.factorial]

/-- Concrete $3 \times 3$ evaluation of the iterated-derivative Hankel determinant of
$w \mapsto e^w / (1 - w)^2$ at $r = 2, n = 3, z = 0$: equals $24$. -/
theorem det_iteratedDeriv_exp_div_one_sub_pow_two_three_zero :
    (Matrix.of fun i j : Fin 3 ↦
      iteratedDeriv ((i : ℕ) + (j : ℕ)) (fun w : ℝ ↦ Real.exp w / (1 - w) ^ 2) 0).det = 24 := by
  rw [det_iteratedDeriv_exp_div_one_sub_pow 2 (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) ≠ 1),
    show 3 - 1 = 2 from rfl, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [Nat.ascFactorial, Nat.factorial]

end Matrix

end Papers.arxiv_2402_16160
