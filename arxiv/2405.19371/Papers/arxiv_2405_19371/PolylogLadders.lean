module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ducharme, "Unifying trigonometric
   and hyperbolic function derivatives via negative integer order polylogarithms",
   arXiv:2405.19371 (v1), https://arxiv.org/abs/2405.19371. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19371.PolylogStirling
public import Papers.arxiv_2405_19371.ChiTiEulerianB
public import Papers.arxiv_2405_19371.InverseDerivatives
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Polylogarithmic Ladder-Like Sums and Source Discrepancy Counterexamples

This module formalizes Section 6 (`\label{pseudoSum}`) of Andrew Ducharme's paper *Unifying
trigonometric and hyperbolic function derivatives via negative integer order polylogarithms*
(`arXiv:2405.19371v1`), together with Lean-verified counterexamples for source discrepancies:

1. General ladder-like sums connecting $\mathrm{Li}_{-n}(z) - \mathrm{Li}_{-n}(-z)$, $\chi_{-n}(z)$,
   $\mathrm{Ti}_{-n}(z)$, and $(d/dx)^n \csc x$ (repaired with $\mathrm{Li}_{-k}$) to linear
   combinations of $\mathrm{Li}_{-k}(\pm z^2)$ for $0 \le k \le n$ (Eqs. (6.2)–(6.4) and
   (6.11)–(6.13)).
2. Explicit low-order ladder identities for $n = 0, 1, 2, 3, 4, 6$ (Eqs. (6.1) and (6.6)–(6.10)).
3. Compiling counterexamples documenting the typographical discrepancies in Eq. (5.6), Eq. (6.2),
   and Eq. (4.2) at $n = 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2405_19371

public section

/-! ### 1. Section 6 ladder-like sums and `csc` derivative ladder -/

/-- Section 6, Eq. (6.12):
$z \chi_{-n}(z) = \sum_{k=0}^n \binom{n}{k} (-1)^{n-k} 2^k \mathrm{Li}_{-k}(z^2)$
for $z \ne \pm 1$. -/
theorem mul_legendreChi_neg_nat_eq_ladder (n : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    z * legendreChi (-(n : ℤ)) z =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
          TauCeti.Polylog.polylog (-(k : ℤ)) (z ^ 2) := by
  let S : ℕ → ℂ → ℂ := fun m w ↦
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℂ) * (-1 : ℂ) ^ (m - k) * (2 : ℂ) ^ k *
        TauCeti.Polylog.polylog (-(k : ℤ)) (w ^ 2)
  change z * legendreChi (-(n : ℤ)) z = S n z
  induction n generalizing z with
  | zero =>
    dsimp only [S]
    rw [show (-(0 : ℕ) : ℤ) = 0 by rfl, legendreChi_zero_weight hz1 hz2,
      zero_add, Finset.sum_range_one]
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul]
    rw [show (-(0 : ℕ) : ℤ) = 0 by rfl, TauCeti.Polylog.polylog_zero_weight]
    have h1 : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hz1.symm) fun h ↦ hz2 (by linear_combination h)
    field_simp [h1]
  | succ n ih =>
    let U : Set ℂ := {w : ℂ | w ≠ 1 ∧ w ≠ -1}
    have hU : IsOpen U := isOpen_ne.inter isOpen_ne
    have hsq1 : z ^ 2 ≠ 1 := by
      intro h
      rcases sq_eq_one_iff.mp h with h1 | h2
      · exact hz1 h1
      · exact hz2 h2
    have h_lhs : HasDerivAt (fun w : ℂ ↦ w * legendreChi (-(n : ℤ)) w)
        (1 * legendreChi (-(n : ℤ)) z + z * deriv (legendreChi (-(n : ℤ))) z) z :=
      (hasDerivAt_id z).mul (analyticAt_legendreChi_neg_nat n hz1 hz2).differentiableAt.hasDerivAt
    have h_rhs : HasDerivAt (S n)
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
            (deriv (TauCeti.Polylog.polylog (-(k : ℤ))) (z ^ 2) * (2 * z))) z := by
      dsimp only [S]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hpl : HasDerivAt (TauCeti.Polylog.polylog (-(k : ℤ)))
          (deriv (TauCeti.Polylog.polylog (-(k : ℤ))) (z ^ 2)) (z ^ 2) :=
        (TauCeti.Polylog.analyticAt_polylog_neg_nat k hsq1).differentiableAt.hasDerivAt
      have hcomp := HasDerivAt.comp (h₂ := TauCeti.Polylog.polylog (-(k : ℤ)))
        (h := fun w : ℂ ↦ w ^ 2) z hpl (hasDerivAt_pow 2 z)
      convert hcomp.const_mul
        ((Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k) using 1
      · rfl
      · push_cast
        ring
    have hev : (fun w : ℂ ↦ w * legendreChi (-(n : ℤ)) w) =ᶠ[nhds z] S n := by
      filter_upwards [hU.mem_nhds ⟨hz1, hz2⟩] with w hw
      exact ih hw.1 hw.2
    have hderiv_eq : deriv (fun w : ℂ ↦ w * legendreChi (-(n : ℤ)) w) z = deriv (S n) z :=
      hev.deriv_eq
    rw [h_lhs.deriv, h_rhs.deriv] at hderiv_eq
    have hz_mul : z * (1 * legendreChi (-(n : ℤ)) z + z * deriv (legendreChi (-(n : ℤ))) z) =
        z * legendreChi (-(n : ℤ)) z + z * legendreChi (-((n + 1 : ℕ) : ℤ)) z := by
      rw [legendreChi_neg_nat_succ n hz1 hz2]
      ring
    have hz_rhs : z * ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
            (deriv (TauCeti.Polylog.polylog (-(k : ℤ))) (z ^ 2) * (2 * z)) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ (k + 1) *
            TauCeti.Polylog.polylog (-((k + 1 : ℕ) : ℤ)) (z ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TauCeti.Polylog.polylog_neg_nat_succ k (z ^ 2), pow_succ]
      ring
    have hstep : z * legendreChi (-((n + 1 : ℕ) : ℤ)) z =
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ (k + 1) *
            TauCeti.Polylog.polylog (-((k + 1 : ℕ) : ℤ)) (z ^ 2)) - S n z := by
      have hm := congrArg (z * ·) hderiv_eq
      rw [hz_mul, hz_rhs, ih hz1 hz2] at hm
      exact eq_sub_of_add_eq' hm
    rw [hstep]
    let T : ℕ → ℂ := fun k ↦ (2 : ℂ) ^ k * TauCeti.Polylog.polylog (-(k : ℤ)) (z ^ 2)
    have hS_split : S n z =
        (-1 : ℂ) ^ n * T 0 + ∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℂ) * (-1 : ℂ) ^ (n - (k + 1)) * T (k + 1) := by
      dsimp [S, T]
      rw [Finset.sum_range_succ']
      simp [add_comm, mul_assoc]
    have hSn_ext : ∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℂ) * (-1 : ℂ) ^ (n - (k + 1)) * T (k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℂ) * (-1 : ℂ) ^ (n - (k + 1)) * T (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    have hS1_split : S (n + 1) z =
        (-1 : ℂ) ^ (n + 1) * T 0 + ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℂ) * (-1 : ℂ) ^ (n - k) * T (k + 1) := by
      dsimp [S, T]
      rw [Finset.sum_range_succ']
      simp [add_comm, mul_assoc]
    rw [hS_split, hSn_ext, hS1_split]
    have h1_rew : ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ (k + 1) *
            TauCeti.Polylog.polylog (-((k + 1 : ℕ) : ℤ)) (z ^ 2) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * T (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [T]
      ring
    rw [h1_rew]
    have hcomb : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) *
          T (k + 1)) -
        ((-1 : ℂ) ^ n * T 0 + ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℂ) * (-1 : ℂ) ^ (n - (k + 1)) * T (k + 1)) =
        (-1 : ℂ) ^ (n + 1) * T 0 + ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℂ) * (-1 : ℂ) ^ (n - k) * T (k + 1) := by
      rw [sub_add_eq_sub_sub, sub_right_comm, ← Finset.sum_sub_distrib]
      have hsum_comb : ∑ k ∈ Finset.range (n + 1),
            ((Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * T (k + 1) -
              (Nat.choose n (k + 1) : ℂ) * (-1 : ℂ) ^ (n - (k + 1)) * T (k + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose (n + 1) (k + 1) : ℂ) * (-1 : ℂ) ^ (n - k) * T (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · simp [Nat.choose_self]
        · have hsub : n - k = (n - (k + 1)) + 1 := by omega
          have hchoose : (Nat.choose (n + 1) (k + 1) : ℂ) =
              (Nat.choose n k : ℂ) + (Nat.choose n (k + 1) : ℂ) := by
            exact_mod_cast Nat.choose_succ_succ n k
          rw [hchoose, hsub, pow_succ]
          ring
      rw [hsum_comb, pow_succ]
      ring
    exact hcomb

/-- Section 6, Eq. (6.13):
$z \mathrm{Ti}_{-n}(z) = -\sum_{k=0}^n \binom{n}{k} (-1)^{n-k} 2^k \mathrm{Li}_{-k}(-z^2)$
for $z \ne \pm i$. -/
theorem mul_inverseTangentIntegral_neg_nat_eq_ladder (n : ℕ) {z : ℂ}
    (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    z * inverseTangentIntegral (-(n : ℤ)) z =
      -∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
          TauCeti.Polylog.polylog (-(k : ℤ)) (-z ^ 2) := by
  have hIz1 : Complex.I * z ≠ 1 := fun h ↦ hz2 (by
    have := congrArg (fun w ↦ -Complex.I * w) h
    simpa [← mul_assoc] using this)
  have hIz2 : Complex.I * z ≠ -1 := fun h ↦ hz1 (by
    have := congrArg (fun w ↦ -Complex.I * w) h
    simpa [← mul_assoc] using this)
  have hmul : z * inverseTangentIntegral (-(n : ℤ)) z =
      -(Complex.I * z * legendreChi (-(n : ℤ)) (Complex.I * z)) := by
    rw [inverseTangentIntegral_eq_neg_I_mul_legendreChi]
    ring
  rw [hmul, mul_legendreChi_neg_nat_eq_ladder n hIz1 hIz2]
  have hsq : (Complex.I * z) ^ 2 = -z ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hsq]

/-- Section 6, Eq. (6.4) (`\label{Pseudo}`):
$\mathrm{Li}_{-n}(z) - \mathrm{Li}_{-n}(-z) = \frac{2}{z} \sum_{k=0}^n \binom{n}{k} (-1)^{n-k}
2^k \mathrm{Li}_{-k}(z^2)$ for $z \ne 0, 1, -1$. -/
theorem polylog_neg_nat_sub_neg_eq_ladder (n : ℕ) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-(n : ℤ)) z - TauCeti.Polylog.polylog (-(n : ℤ)) (-z) =
      (2 / z) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
          TauCeti.Polylog.polylog (-(k : ℤ)) (z ^ 2) := by
  rw [← mul_legendreChi_neg_nat_eq_ladder n hz1 hz2, legendreChi_apply]
  field_simp [hz0]

private lemma exp_mul_I_ne_one_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.exp (Complex.I * x) ≠ 1 := by
  intro h
  apply hx
  have h1 : Complex.exp (x * Complex.I) = 1 := by simpa [mul_comm] using h
  have h2 : Complex.exp (-x * Complex.I) = 1 := by
    rw [show -x * Complex.I = -(x * Complex.I) by ring, Complex.exp_neg, h1, inv_one]
  rw [Complex.sin, h1, h2, sub_self, zero_mul, zero_div]

private lemma exp_mul_I_ne_neg_one_of_sin_ne_zero {x : ℂ} (hx : Complex.sin x ≠ 0) :
    Complex.exp (Complex.I * x) ≠ -1 := by
  intro h
  apply hx
  have h1 : Complex.exp (x * Complex.I) = -1 := by simpa [mul_comm] using h
  have h2 : Complex.exp (-x * Complex.I) = -1 := by
    rw [show -x * Complex.I = -(x * Complex.I) by ring, Complex.exp_neg, h1, inv_neg, inv_one]
  rw [Complex.sin, h1, h2, sub_self, zero_mul, zero_div]

/-- Section 6, Eq. (6.3) (`\label{pseudo}`):
$\mathrm{Li}_{-n}(e^{ix}) - \mathrm{Li}_{-n}(-e^{ix}) = 2 e^{-ix} \sum_{k=0}^n \binom{n}{k}
(-1)^{n-k} 2^k \mathrm{Li}_{-k}(e^{2ix})$ when $\sin x \ne 0$. -/
theorem polylog_neg_nat_sub_neg_exp_mul_I_eq_ladder (n : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
        TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      2 * Complex.exp (-Complex.I * x) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
          TauCeti.Polylog.polylog (-(k : ℤ)) (Complex.exp (2 * Complex.I * x)) := by
  have h := polylog_neg_nat_sub_neg_eq_ladder n (Complex.exp_ne_zero _)
    (exp_mul_I_ne_one_of_sin_ne_zero hx) (exp_mul_I_ne_neg_one_of_sin_ne_zero hx)
  rw [h, ← Complex.exp_nat_mul]
  have h1 : 2 / Complex.exp (Complex.I * x) = 2 * Complex.exp (-Complex.I * x) := by
    rw [div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
  have h2 : (2 : ℕ) * (Complex.I * x) = 2 * Complex.I * x := by
    push_cast
    ring
  rw [h1, h2]

/-- Section 6, Eq. (6.11):
$\mathrm{Li}_{-n}(ie^{ix}) - \mathrm{Li}_{-n}(-ie^{ix}) = -2i e^{-ix} \sum_{k=0}^n \binom{n}{k}
(-1)^{n-k} 2^k \mathrm{Li}_{-k}(-e^{2ix})$ when $\cos x \ne 0$. -/
theorem polylog_neg_nat_sub_neg_I_exp_mul_I_eq_ladder (n : ℕ) {x : ℂ} (hx : Complex.cos x ≠ 0) :
    TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.I * Complex.exp (Complex.I * x)) -
        TauCeti.Polylog.polylog (-(n : ℤ)) (-(Complex.I * Complex.exp (Complex.I * x))) =
      -2 * Complex.I * Complex.exp (-Complex.I * x) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
          TauCeti.Polylog.polylog (-(k : ℤ)) (-Complex.exp (2 * Complex.I * x)) := by
  have hz0 : Complex.I * Complex.exp (Complex.I * x) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hsin : Complex.sin (x + Real.pi / 2) ≠ 0 := by
    simpa [Complex.sin_add_pi_div_two] using hx
  have hIexp : Complex.I * Complex.exp (Complex.I * x) =
      Complex.exp (Complex.I * (x + Real.pi / 2)) := by
    rw [mul_add, Complex.exp_add, show Complex.I * (Real.pi / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I
      by ring, Complex.exp_pi_div_two_mul_I]
    ring
  have h1 : Complex.I * Complex.exp (Complex.I * x) ≠ 1 := by
    rw [hIexp]
    exact exp_mul_I_ne_one_of_sin_ne_zero hsin
  have h2 : Complex.I * Complex.exp (Complex.I * x) ≠ -1 := by
    rw [hIexp]
    exact exp_mul_I_ne_neg_one_of_sin_ne_zero hsin
  rw [polylog_neg_nat_sub_neg_eq_ladder n hz0 h1 h2]
  have hsq : (Complex.I * Complex.exp (Complex.I * x)) ^ 2 = -Complex.exp (2 * Complex.I * x) := by
    rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hpref : 2 / (Complex.I * Complex.exp (Complex.I * x)) =
      -2 * Complex.I * Complex.exp (-Complex.I * x) := by
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.exp_neg, neg_mul]
    ring
  rw [hsq, hpref]

/-- Section 6, Eq. (6.2) (repaired with `Li_{-k}` inside the sum):
$\left(\frac{d}{dx}\right)^n \csc x = 2 i^{n-1} e^{-ix} \sum_{k=0}^n \binom{n}{k} (-1)^{n-k}
2^k \mathrm{Li}_{-k}(e^{2ix})$ when $\sin x \ne 0$. -/
theorem iteratedDeriv_inv_sin_eq_ladder (n : ℕ) {x : ℂ} (hx : Complex.sin x ≠ 0) :
    iteratedDeriv n (fun t : ℂ ↦ (Complex.sin t)⁻¹) x =
      2 * Complex.I ^ ((n : ℤ) - 1) * Complex.exp (-Complex.I * x) *
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
            TauCeti.Polylog.polylog (-(k : ℤ)) (Complex.exp (2 * Complex.I * x)) := by
  let f₀ : ℂ → ℂ := fun w ↦ w / (1 - w)
  have h_pos : TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) =
      Complex.I⁻¹ ^ n * iteratedDeriv n (fun t ↦ f₀ (Complex.exp (Complex.I * t))) x := by
    have han : AnalyticAt ℂ f₀ (Complex.exp (Complex.I * x)) :=
      analyticAt_id.div (analyticAt_const.sub analyticAt_id)
        (sub_ne_zero.mpr (exp_mul_I_ne_one_of_sin_ne_zero hx).symm)
    rw [polylog_neg_nat_eq_iterate_eulerOp, iterate_eulerOp_comp_exp n Complex.I_ne_zero han]
  have h_neg : TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      Complex.I⁻¹ ^ n * iteratedDeriv n (fun t ↦ f₀ (-Complex.exp (Complex.I * t))) x := by
    have han : AnalyticAt ℂ f₀ ((-1 : ℂ) * Complex.exp (Complex.I * x)) :=
      analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by
        intro h
        apply exp_mul_I_ne_neg_one_of_sin_ne_zero hx
        linear_combination h)
    have han_neg : AnalyticAt ℂ (fun w ↦ f₀ ((-1 : ℂ) * w)) (Complex.exp (Complex.I * x)) := by
      simpa [Function.comp_def] using han.comp (analyticAt_const.mul analyticAt_id)
    rw [polylog_neg_nat_eq_iterate_eulerOp,
      show -Complex.exp (Complex.I * x) = (-1 : ℂ) * Complex.exp (Complex.I * x) by ring,
      iterate_eulerOp_mul n (-1) han]
    simpa [neg_one_mul] using iterate_eulerOp_comp_exp n Complex.I_ne_zero han_neg
  have hsub : TauCeti.Polylog.polylog (-(n : ℤ)) (Complex.exp (Complex.I * x)) -
        TauCeti.Polylog.polylog (-(n : ℤ)) (-Complex.exp (Complex.I * x)) =
      Complex.I ^ (1 - (n : ℤ)) * iteratedDeriv n (fun t : ℂ ↦ (Complex.sin t)⁻¹) x := by
    rw [h_pos, h_neg, ← mul_sub]
    have hlin : AnalyticAt ℂ (fun t : ℂ ↦ Complex.I * t) x :=
      analyticAt_const.mul analyticAt_id
    have hexp_an : AnalyticAt ℂ (fun t : ℂ ↦ Complex.exp (Complex.I * t)) x :=
      AnalyticAt.cexp' hlin
    have hcd1 : ContDiffAt ℂ n (fun t ↦ f₀ (Complex.exp (Complex.I * t))) x := by
      have h1 : AnalyticAt ℂ (fun t ↦ f₀ (Complex.exp (Complex.I * t))) x := by
        have hrat : AnalyticAt ℂ f₀ (Complex.exp (Complex.I * x)) :=
          analyticAt_id.div (analyticAt_const.sub analyticAt_id)
            (sub_ne_zero.mpr (exp_mul_I_ne_one_of_sin_ne_zero hx).symm)
        exact AnalyticAt.comp (g := f₀) (f := fun t ↦ Complex.exp (Complex.I * t)) hrat hexp_an
      exact h1.contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ n (fun t ↦ f₀ (-Complex.exp (Complex.I * t))) x := by
      have h1 : AnalyticAt ℂ (fun t ↦ f₀ (-Complex.exp (Complex.I * t))) x := by
        have hrat : AnalyticAt ℂ f₀ (-Complex.exp (Complex.I * x)) :=
          analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by
            intro h
            apply exp_mul_I_ne_neg_one_of_sin_ne_zero hx
            linear_combination h)
        exact AnalyticAt.comp (g := f₀) (f := fun t ↦ -Complex.exp (Complex.I * t))
          hrat hexp_an.neg
      exact h1.contDiffAt.of_le le_top
    rw [← iteratedDeriv_fun_sub hcd1 hcd2]
    have hopen : IsOpen {t : ℂ | Complex.sin t ≠ 0} := isOpen_ne.preimage Complex.continuous_sin
    have hev : (fun t ↦ f₀ (Complex.exp (Complex.I * t)) - f₀ (-Complex.exp (Complex.I * t)))
        =ᶠ[nhds x] (fun t ↦ Complex.I * (Complex.sin t)⁻¹) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      have h1t : 1 - Complex.exp (Complex.I * t) ≠ 0 :=
        sub_ne_zero.mpr (exp_mul_I_ne_one_of_sin_ne_zero ht).symm
      have h2t : 1 + Complex.exp (Complex.I * t) ≠ 0 := fun h ↦
        exp_mul_I_ne_neg_one_of_sin_ne_zero ht (eq_neg_of_add_eq_zero_right h)
      have hsin_eq : Complex.sin t =
          (Complex.exp (-(t * Complex.I)) - Complex.exp (t * Complex.I)) * Complex.I / 2 := by
        rw [Complex.sin, neg_mul]
      dsimp [f₀]
      rw [hsin_eq, show 1 - -Complex.exp (Complex.I * t) = 1 + Complex.exp (Complex.I * t) by ring]
      have hexp_mul : Complex.exp (Complex.I * t) * Complex.exp (-(t * Complex.I)) = 1 := by
        rw [← Complex.exp_add]
        simp [mul_comm]
      have hdiff_ne : Complex.exp (-(t * Complex.I)) - Complex.exp (t * Complex.I) ≠ 0 := by
        intro h
        apply ht
        rw [hsin_eq, h, zero_mul, zero_div]
      field_simp [h1t, h2t, hdiff_ne, Complex.I_ne_zero]
      have hexp_comm : Complex.exp (Complex.I * t) = Complex.exp (t * Complex.I) := by
        congr 1; ring
      have hexp_neg_comm : Complex.exp (-(Complex.I * t)) = Complex.exp (-(t * Complex.I)) := by
        congr 1; ring
      rw [hexp_comm] at hexp_mul
      rw [hexp_comm, hexp_neg_comm, eq_div_iff hdiff_ne]
      linear_combination 2 * hexp_mul
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
    have hIp : Complex.I ^ (1 - (n : ℤ)) = Complex.I⁻¹ ^ n * Complex.I := by
      rw [zpow_sub₀ Complex.I_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow, mul_comm]
    rw [hIp, mul_assoc]
  rw [polylog_neg_nat_sub_neg_exp_mul_I_eq_ladder n hx] at hsub
  have hcancel : Complex.I ^ ((n : ℤ) - 1) * Complex.I ^ (1 - (n : ℤ)) = 1 := by
    rw [← zpow_add₀ Complex.I_ne_zero]
    norm_num
  calc
    iteratedDeriv n (fun t : ℂ ↦ (Complex.sin t)⁻¹) x
      = Complex.I ^ ((n : ℤ) - 1) *
          (Complex.I ^ (1 - (n : ℤ)) * iteratedDeriv n (fun t : ℂ ↦ (Complex.sin t)⁻¹) x) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ = 2 * Complex.I ^ ((n : ℤ) - 1) * Complex.exp (-Complex.I * x) *
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k *
              TauCeti.Polylog.polylog (-(k : ℤ)) (Complex.exp (2 * Complex.I * x)) := by
        rw [← hsub]
        ring

/-! ### 2. Explicit low-order ladder identities (`n = 0..4, 6`) -/

/-- Section 6, Eq. (6.1): explicit `n = 6` ladder identity for $z \ne \pm 1$. -/
theorem polylog_neg_six_sub_neg_ladder {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    (z / 2) * (TauCeti.Polylog.polylog (-6) z - TauCeti.Polylog.polylog (-6) (-z)) =
      TauCeti.Polylog.polylog 0 (z ^ 2) - 12 * TauCeti.Polylog.polylog (-1) (z ^ 2) +
        60 * TauCeti.Polylog.polylog (-2) (z ^ 2) - 160 * TauCeti.Polylog.polylog (-3) (z ^ 2) +
        240 * TauCeti.Polylog.polylog (-4) (z ^ 2) - 192 * TauCeti.Polylog.polylog (-5) (z ^ 2) +
        64 * TauCeti.Polylog.polylog (-6) (z ^ 2) := by
  have h := mul_legendreChi_neg_nat_eq_ladder 6 hz1 hz2
  have hlhs : (z / 2) * (TauCeti.Polylog.polylog (-6) z - TauCeti.Polylog.polylog (-6) (-z)) =
      z * legendreChi (-(6 : ℕ) : ℤ) z := by
    rw [legendreChi_apply]
    push_cast
    ring
  rw [hlhs, h]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]
  norm_num
  ring

/-- Section 6, Eq. (6.6): explicit `n = 0` ladder identity for $z \ne 0, 1, -1$. -/
theorem polylog_zero_sub_neg_ladder {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog 0 z - TauCeti.Polylog.polylog 0 (-z) =
      (2 / z) * TauCeti.Polylog.polylog 0 (z ^ 2) := by
  simpa using polylog_neg_nat_sub_neg_eq_ladder 0 hz0 hz1 hz2

/-- Section 6, Eq. (6.7): explicit `n = 1` ladder identity for $z \ne 0, 1, -1$. -/
theorem polylog_neg_one_sub_neg_ladder {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-1) z - TauCeti.Polylog.polylog (-1) (-z) =
      (2 / z) *
        (-TauCeti.Polylog.polylog 0 (z ^ 2) + 2 * TauCeti.Polylog.polylog (-1) (z ^ 2)) := by
  have h := polylog_neg_nat_sub_neg_eq_ladder 1 hz0 hz1 hz2
  simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self] at h
  rw [h]
  congr 1
  norm_num

/-- Section 6, Eq. (6.8): explicit `n = 2` ladder identity for $z \ne 0, 1, -1$. -/
theorem polylog_neg_two_sub_neg_ladder {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-2) z - TauCeti.Polylog.polylog (-2) (-z) =
      (2 / z) * (TauCeti.Polylog.polylog 0 (z ^ 2) - 4 * TauCeti.Polylog.polylog (-1) (z ^ 2) +
        4 * TauCeti.Polylog.polylog (-2) (z ^ 2)) := by
  have h := polylog_neg_nat_sub_neg_eq_ladder 2 hz0 hz1 hz2
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self] at h
  rw [h]
  congr 1
  norm_num
  ring

/-- Section 6, Eq. (6.9): explicit `n = 3` ladder identity for $z \ne 0, 1, -1$. -/
theorem polylog_neg_three_sub_neg_ladder {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-3) z - TauCeti.Polylog.polylog (-3) (-z) =
      (2 / z) * (-TauCeti.Polylog.polylog 0 (z ^ 2) + 6 * TauCeti.Polylog.polylog (-1) (z ^ 2) -
        12 * TauCeti.Polylog.polylog (-2) (z ^ 2) + 8 * TauCeti.Polylog.polylog (-3) (z ^ 2)) := by
  have h := polylog_neg_nat_sub_neg_eq_ladder 3 hz0 hz1 hz2
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self] at h
  rw [h]
  congr 1
  norm_num
  ring

/-- Section 6, Eq. (6.10): explicit `n = 4` ladder identity for $z \ne 0, 1, -1$. -/
theorem polylog_neg_four_sub_neg_ladder {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    TauCeti.Polylog.polylog (-4) z - TauCeti.Polylog.polylog (-4) (-z) =
      (2 / z) * (TauCeti.Polylog.polylog 0 (z ^ 2) - 8 * TauCeti.Polylog.polylog (-1) (z ^ 2) +
        24 * TauCeti.Polylog.polylog (-2) (z ^ 2) - 32 * TauCeti.Polylog.polylog (-3) (z ^ 2) +
        16 * TauCeti.Polylog.polylog (-4) (z ^ 2)) := by
  have h := polylog_neg_nat_sub_neg_eq_ladder 4 hz0 hz1 hz2
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self] at h
  rw [h]
  congr 1
  norm_num
  ring

/-! ### 3. Source discrepancy counterexamples -/

/-- Counterexample to Eq. (5.6) as printed in `arXiv:2405.19371v1` (using `arcosh` instead of
`arcsech`) at `n = 0, x = 1/2`. -/
theorem erratum_eq_5_6_counterexample :
    legendreChi 0 ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) ≠
      (iteratedWeightedDeriv (fun t ↦ t - t⁻¹) 1 Real.arcosh (1 / 2) : ℂ) := by
  have hne : (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ) ≠ 1 ∧
      (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ) ≠ -1 := by
    have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    constructor
    · intro h
      rw [← Complex.ofReal_one, Complex.ofReal_inj] at h
      rw [h] at hsq
      norm_num at hsq
    · intro h
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_inj] at h
      rw [h] at hsq
      norm_num at hsq
  have hlhs_pos : 0 < (legendreChi 0 ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ)).re := by
    rw [legendreChi_zero_weight hne.1 hne.2]
    have hs : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hdiv : ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) /
          (1 - ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) ^ 2) =
        ((Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) / (1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2) : ℝ) :
          ℂ) := by
      push_cast; rfl
    rw [hdiv, Complex.ofReal_re, Real.sq_sqrt (by norm_num)]
    positivity
  have harcosh_log : Real.arcosh =ᶠ[nhds (1 / 2 : ℝ)] Real.log := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
      with t ht
    have hle : t ^ 2 - 1 ≤ 0 := by nlinarith [ht.1, ht.2]
    simp [Real.arcosh, Real.sqrt_eq_zero_of_nonpos hle]
  have hrhs_neg : ((iteratedWeightedDeriv (fun t ↦ t - t⁻¹) 1 Real.arcosh (1 / 2) : ℝ) : ℂ).re <
      0 := by
    rw [Complex.ofReal_re, iteratedWeightedDeriv_succ_apply, iteratedWeightedDeriv_zero,
      harcosh_log.deriv_eq, (Real.hasDerivAt_log (by norm_num)).deriv]
    norm_num
  intro h
  have := congrArg Complex.re h
  linarith

/-- Counterexample to Eq. (6.2) as printed in `arXiv:2405.19371v1` (with `Li_{-n}` instead of
`Li_{-k}` inside the sum) at `n = 1, x = π/4`. -/
theorem erratum_eq_6_2_counterexample :
    iteratedDeriv 1 (fun t : ℂ ↦ (Complex.sin t)⁻¹) (Real.pi / 4) ≠
      2 * Complex.I ^ ((1 : ℤ) - 1) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        ∑ k ∈ Finset.range 2,
          (Nat.choose 1 k : ℂ) * (-1 : ℂ) ^ (1 - k) * (2 : ℂ) ^ k *
            TauCeti.Polylog.polylog (-1) (Complex.exp (2 * Complex.I * (Real.pi / 4))) := by
  have hsin : Complex.sin (Real.pi / 4) ≠ 0 := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact Real.sin_pi_div_four.symm ▸ by positivity
  rw [iteratedDeriv_inv_sin_eq_ladder 1 hsin]
  have hexp_ne : 2 * Complex.I ^ ((1 : ℤ) - 1) * Complex.exp (-Complex.I * (Real.pi / 4)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (zpow_ne_zero _ Complex.I_ne_zero))
      (Complex.exp_ne_zero _)
  have hexp_val : Complex.exp (2 * Complex.I * (Real.pi / 4)) = Complex.I := by
    have harg : 2 * Complex.I * ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) / 2 * Complex.I := by
      ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  intro h
  have hsum := mul_left_cancel₀ hexp_ne h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hexp_val,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self] at hsum
  norm_num at hsum
  rw [TauCeti.Polylog.polylog_neg_one (by
    intro hI
    have := congrArg Complex.im hI
    simp at this)] at hsum
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  have hsq : Complex.I * (1 - Complex.I) ^ 2 = Complex.I * (1 - Complex.I) :=
    (div_eq_div_iff h1I (pow_ne_zero 2 h1I)).mp hsum
  have h1 : (1 - Complex.I) ^ 2 = 1 - Complex.I := mul_left_cancel₀ Complex.I_ne_zero hsq
  have hI0 : Complex.I = 0 := by
    have : Complex.I * (1 - Complex.I) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · exact False.elim (h1I h0)
  exact Complex.I_ne_zero hI0

/-- Counterexample to Eq. (4.2) at `n = 0, x = 0` demonstrating the omitted `1 ≤ n` condition. -/
theorem erratum_eq_4_2_zero_counterexample :
    TauCeti.Polylog.polylog 0 (-(Real.exp 0 : ℂ)) ≠
      -(1 / 2 : ℂ) * (iteratedDeriv 0 (fun t ↦ Real.tanh (t / 2)) 0 : ℂ) := by
  simp [TauCeti.Polylog.polylog_zero_weight]

/-- Counterexample to Section 1 (`neg_int_polylog_revision1.tex:119`) as printed
(`Li_{-n}(x) - Li_{-n}(x) = 2 (x d/dx)^{n+1} artanh x`) at `n = 0, x = 1/2`. -/
theorem erratum_line_119_counterexample :
    TauCeti.Polylog.polylog 0 ((1 / 2 : ℝ) : ℂ) -
        TauCeti.Polylog.polylog 0 ((1 / 2 : ℝ) : ℂ) ≠
      2 * (((fun (g : ℝ → ℝ) (t : ℝ) ↦ t * deriv g t)^[1]) Real.artanh (1 / 2 : ℝ) : ℂ) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [sub_self, Function.iterate_one, Real.deriv_artanh hmem]
  norm_num

end

end Papers.arxiv_2405_19371
