module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2401_02470.LogIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivative Identities and Pochhammer–Binomial Sums

This module formalizes Section 3 (`Lemma 3`, `Lemma 4`, differentiation under the integral sign,
and `Theorem 11`) of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals
involving odd harmonic numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* `Lemma 3` (`\label{temp_lem1}`, L444–449): iterated derivatives of $\frac{\ln a}{a}$;
* `Lemma 4` (`\label{temp_lem2}`, L456–484): iterated derivatives of $\frac{1}{x^2 + a^2}$ in
  terms of rising Pochhammer symbols via the polynomial recurrence $Q_n(a, x)$;
* parametric differentiation of $\int_0^\infty \frac{\ln x}{(a^2 + x^2)^{m+1}}\,dx$ (`L495–502`);
* `Theorem 11` (`\label{main_thm5}`, L485–509): combinatorial sum identities evaluating
  $\sum_{k=0}^{\lfloor (n+1)/2 \rfloor} (-1)^k \frac{\binom{2(n-k)}{n-k}}{\binom{n}{k}}
  \frac{(n+1-2k)_{2k}}{(k!)^2}$ and its $O_{n-k}$-weighted counterpart.

## Main declarations

* `Papers.arxiv_2401_02470.iteratedDeriv_log_div`
* `Papers.arxiv_2401_02470.iteratedDeriv_inv_sq_add_sq`
* `Papers.arxiv_2401_02470.hasDerivAt_integral_log_div_sq_add_sq_pow`
* `Papers.arxiv_2401_02470.iteratedDeriv_integral_log_div_sq_add_sq`
* `Papers.arxiv_2401_02470.sum_pochhammer_centralBinom_mul_oddHarmonic_div_choose`
* `Papers.arxiv_2401_02470.sum_pochhammer_centralBinom_div_choose`

## Source correspondence

* Section 3 of `arXiv:2401.02470v1`: `Lemma 3` (`\label{temp_lem1}`, L444), `Lemma 4`
  (`\label{temp_lem2}`, L456), parametric integral differentiation (`L495–506`), and `Theorem 11`
  (`\label{main_thm5}`, L485–509).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Iterated Derivatives of Elementary Functions (Lemmas 3 and 4) -/

/-- **Lemma 3** (`Section 3`, L447):
$\frac{d^n}{da^n} \frac{\ln a}{a} = (-1)^n n! \,\frac{\ln a - H_n}{a^{n+1}}$
for all $n \in \mathbb{N}$ and $a > 0$. -/
theorem iteratedDeriv_log_div (n : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv n (fun t : ℝ ↦ Real.log t / t) a =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log a - (harmonic n : ℝ)) / a ^ (n + 1) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq :
        iteratedDeriv n (fun t : ℝ ↦ Real.log t / t) =ᶠ[𝓝 a]
          fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log t - (harmonic n : ℝ)) /
            t ^ (n + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
      exact ih ht
    rw [heq.deriv_eq]
    have hnum : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log t - (harmonic n : ℝ)))
        ((-1 : ℝ) ^ n * (n.factorial : ℝ) * a⁻¹) a :=
      ((Real.hasDerivAt_log ha.ne').sub_const (harmonic n : ℝ)).const_mul _
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * a ^ n) a := by
      simpa using hasDerivAt_pow (n + 1) a
    have hdiv :
        HasDerivAt
          (fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log t - (harmonic n : ℝ)) /
            t ^ (n + 1))
          (((-1 : ℝ) ^ n * (n.factorial : ℝ) * a⁻¹ * a ^ (n + 1) -
              (-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log a - (harmonic n : ℝ)) *
                (((n + 1 : ℕ) : ℝ) * a ^ n)) /
            (a ^ (n + 1)) ^ 2) a :=
      hnum.div hden (by positivity : a ^ (n + 1) ≠ 0)
    rw [hdiv.deriv, harmonic_succ, Nat.factorial_succ]
    push_cast
    have ha_ne : a ≠ 0 := ha.ne'
    have hpow : a ^ (n + 1) = a ^ n * a := pow_succ a n
    have hpow2 : a ^ (n + 2) = a ^ n * a ^ 2 := by
      rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]; ring
    field_simp [ha_ne]
    rw [hpow, hpow2]
    field_simp [ha_ne]
    ring

private lemma ascPochhammer_eval_eq_zero_of_lt (n k : ℕ) (hk : n < 2 * k) :
    (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) = 0 := by
  rw [ascPochhammer_eval_eq_zero_iff]
  refine ⟨2 * k - (n + 1), by omega, ?_⟩
  have hle : n + 1 ≤ 2 * k := hk
  rw [Nat.cast_sub hle]
  push_cast
  ring

private noncomputable def invSqCoeff (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
    (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ))

private lemma invSqCoeff_eq_zero_of_lt {n k : ℕ} (hk : n < 2 * k) : invSqCoeff n k = 0 := by
  rw [invSqCoeff, ascPochhammer_eval_eq_zero_of_lt n k hk, mul_zero]

private lemma ascPochhammer_two_mul_succ_step (k : ℕ) (r : ℝ) :
    (ascPochhammer ℝ (2 * (k + 1))).eval r +
      2 * ((k : ℝ) + 1) * (r + 1) * (ascPochhammer ℝ (2 * k)).eval (r + 2) =
      (ascPochhammer ℝ (2 * (k + 1))).eval (r + 1) := by
  have h1 : (ascPochhammer ℝ (2 * (k + 1))).eval r =
      r * (ascPochhammer ℝ (2 * k + 1)).eval (r + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      show (Polynomial.X + 1 : Polynomial ℝ).eval r = r + 1 by simp]
  have h2 : (ascPochhammer ℝ (2 * k + 1)).eval (r + 1) =
      (r + 1) * (ascPochhammer ℝ (2 * k)).eval (r + 2) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      show (Polynomial.X + 1 : Polynomial ℝ).eval (r + 1) = r + 2 by simp; ring]
  have h3 : (ascPochhammer ℝ (2 * (k + 1))).eval (r + 1) =
      (ascPochhammer ℝ (2 * k + 1)).eval (r + 1) * (r + 1 + ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval]
  rw [h1, h3, h2]
  push_cast
  ring

private lemma invSqCoeff_step (n k : ℕ) (hk : 2 * (k + 1) ≤ n + 1) :
    invSqCoeff n k * 2 * ((n : ℝ) - 2 * (k : ℝ)) -
      invSqCoeff n (k + 1) * ((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) =
      invSqCoeff (n + 1) (k + 1) := by
  have hkn : k + 1 ≤ n := by omega
  have hkn' : k ≤ n := by omega
  have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
  have hsub2 : n + 1 - (k + 1) = n - k := by omega
  simp only [invSqCoeff]
  rw [hsub2]
  have hpow : (-1 : ℝ) ^ (n - (k + 1)) = -((-1 : ℝ) ^ (n - k)) := by
    rw [hsub1, pow_succ]; ring
  have hfac_n :
      ((n - (k + 1)).factorial : ℝ) * ((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) =
        ((n - k).factorial : ℝ) := by
    have hcast : ((n - (k + 1)).factorial : ℝ) * ((n - k : ℕ) : ℝ) = ((n - k).factorial : ℝ) := by
      exact_mod_cast (by rw [hsub1, Nat.factorial_succ, mul_comm] :
        (n - (k + 1)).factorial * (n - k) = (n - k).factorial)
    rw [Nat.cast_sub hkn'] at hcast
    push_cast
    linear_combination hcast
  have hfac_k : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpoch := ascPochhammer_two_mul_succ_step k ((n : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ))
  have hr1 : ((n : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) - 2 * (k : ℝ) := by
    push_cast; ring
  have hr2 : ((n : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) + 2 = (n : ℝ) + 1 - 2 * (k : ℝ) := by
    push_cast; ring
  have hr3 : ((n + 1 : ℕ) : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
    push_cast; ring
  rw [hr1, hr2] at hpoch
  rw [hr3]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hpow, hfac_k]
  field_simp [hk_ne]
  linear_combination
    (Polynomial.eval ((n : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) (ascPochhammer ℝ (2 * (k + 1)))) *
        hfac_n +
      ((n - k).factorial : ℝ) * hpoch

private lemma sum_pochhammer_step (n : ℕ) (a : ℝ) (V : ℕ → ℝ) :
    ∑ k ∈ range (n / 2 + 1),
      invSqCoeff n k *
        (2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * V (k + 1) -
          ((n : ℝ) + 1 - (k : ℝ)) * (2 * a) ^ (n + 1 - 2 * k) * V k) =
    ∑ j ∈ range ((n + 1) / 2 + 1),
      invSqCoeff (n + 1) j * (2 * a) ^ (n + 1 - 2 * j) * V j := by
  have hsplit :
      ∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k *
          (2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * V (k + 1) -
            ((n : ℝ) + 1 - (k : ℝ)) * (2 * a) ^ (n + 1 - 2 * k) * V k) =
      (∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k * 2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * V (k + 1)) -
      (∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k * ((n : ℝ) + 1 - (k : ℝ)) * (2 * a) ^ (n + 1 - 2 * k) * V k) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  have hS1 :
      ∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k * 2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * V (k + 1) =
      ∑ j ∈ range ((n + 1) / 2 + 1), if j = 0 then 0 else invSqCoeff n (j - 1) *
        2 * ((n : ℝ) - 2 * ((j - 1 : ℕ) : ℝ)) * (2 * a) ^ (n - 2 * (j - 1) - 1) * V j := by
    have htrim :
        ∑ k ∈ range (n / 2 + 1),
          invSqCoeff n k * 2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * V (k + 1) =
        ∑ k ∈ range ((n + 1) / 2), invSqCoeff n k * 2 * ((n : ℝ) - 2 * (k : ℝ)) *
          (2 * a) ^ (n - 2 * k - 1) * V (k + 1) := by
      refine (sum_subset (range_mono (by omega)) fun k hk hknot ↦ ?_).symm
      rw [Finset.mem_range] at hk hknot; rw [show n = 2 * k by omega]; simp
    rw [htrim, sum_range_succ']; simp
  have hS2 :
      ∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k * ((n : ℝ) + 1 - (k : ℝ)) * (2 * a) ^ (n + 1 - 2 * k) * V k =
      ∑ j ∈ range ((n + 1) / 2 + 1),
        invSqCoeff n j * ((n : ℝ) + 1 - (j : ℝ)) * (2 * a) ^ (n + 1 - 2 * j) * V j := by
    refine sum_subset (range_mono (by omega)) fun j hj hjnot ↦ ?_
    rw [Finset.mem_range] at hj hjnot; rw [invSqCoeff_eq_zero_of_lt (by omega : n < 2 * j)]; ring
  rw [hsplit, hS1, hS2, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rcases j with _ | k
  · simp only [↓reduceIte, zero_sub, Nat.cast_zero, sub_zero, invSqCoeff, Nat.sub_zero,
      mul_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_succ, Nat.factorial_succ]
    push_cast; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [show n - 2 * k - 1 = n + 1 - 2 * (k + 1) by omega]
    have hstep := invSqCoeff_step n k (by omega)
    linear_combination (2 * a) ^ (n + 1 - 2 * (k + 1)) * V (k + 1) * hstep

private noncomputable def invSqPoly (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    invSqCoeff n k * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) * (a ^ 2 + x ^ 2) ^ k

private lemma invSqPoly_eq_sum_half (n : ℕ) (a x : ℝ) :
    invSqPoly n a x =
      ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ (n - 2 * k) * (a ^ 2 + x ^ 2) ^ k := by
  rw [invSqPoly, ← sum_subset (range_mono (by omega : n / 2 + 1 ≤ n + 1)) fun k hk hknot ↦ by
    rw [Finset.mem_range] at hk hknot; rw [invSqCoeff_eq_zero_of_lt (by omega : n < 2 * k)]; ring]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show (n : ℤ) - 2 * (k : ℤ) = ((n - 2 * k : ℕ) : ℤ) by omega, zpow_natCast]

private lemma invSqPoly_eq_sum_half_succ (n : ℕ) (a x : ℝ) :
    invSqPoly n a x = ∑ k ∈ range ((n + 1) / 2 + 1),
      invSqCoeff n k * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) * (a ^ 2 + x ^ 2) ^ k := by
  rw [invSqPoly, ← sum_subset (range_mono (by omega : (n + 1) / 2 + 1 ≤ n + 1)) fun k hk hknot ↦ by
    rw [Finset.mem_range] at hk hknot; rw [invSqCoeff_eq_zero_of_lt (by omega : n < 2 * k)]; ring]

private lemma hasDerivAt_invSqPoly (n : ℕ) (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ invSqPoly n t x)
      (∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k *
          (2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * (a ^ 2 + x ^ 2) ^ k +
            (k : ℝ) * (2 * a) ^ (n + 1 - 2 * k) * (a ^ 2 + x ^ 2) ^ (k - 1))) a := by
  have heq : (fun t : ℝ ↦ invSqPoly n t x) = fun t : ℝ ↦ ∑ k ∈ range (n / 2 + 1),
      invSqCoeff n k * (2 * t) ^ (n - 2 * k) * (t ^ 2 + x ^ 2) ^ k := by
    ext t; exact invSqPoly_eq_sum_half n t x
  rw [heq]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ range (n / 2 + 1),
        invSqCoeff n k * (2 * t) ^ (n - 2 * k) * (t ^ 2 + x ^ 2) ^ k)
      (∑ k ∈ range (n / 2 + 1), invSqCoeff n k *
        (2 * ((n - 2 * k : ℕ) : ℝ) * (2 * a) ^ (n - 2 * k - 1) * (a ^ 2 + x ^ 2) ^ k +
          (2 * a) ^ (n - 2 * k) * ((k : ℝ) * (a ^ 2 + x ^ 2) ^ (k - 1) * (2 * a)))) a := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * t) ^ (n - 2 * k))
        (((n - 2 * k : ℕ) : ℝ) * (2 * a) ^ (n - 2 * k - 1) * 2) a :=
      ((by simpa using (hasDerivAt_id a).const_mul 2 :
        HasDerivAt (fun t : ℝ ↦ 2 * t) 2 a).pow (n - 2 * k))
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + x ^ 2) ^ k)
        ((k : ℝ) * (a ^ 2 + x ^ 2) ^ (k - 1) * (2 * a)) a :=
      ((by simpa using (hasDerivAt_pow 2 a).add_const (x ^ 2) :
        HasDerivAt (fun t : ℝ ↦ t ^ 2 + x ^ 2) (2 * a) a).pow k)
    refine ((h1.const_mul (invSqCoeff n k)).mul h2).congr_deriv ?_; ring
  refine hsum.congr_deriv (sum_congr rfl fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk
  rw [Nat.cast_sub (by omega : 2 * k ≤ n), show n + 1 - 2 * k = (n - 2 * k) + 1 by omega,
    pow_succ]
  push_cast; ring

private lemma invSqPoly_succ (n : ℕ) (a x : ℝ) :
    invSqPoly (n + 1) a x =
      deriv (fun t : ℝ ↦ invSqPoly n t x) a * (a ^ 2 + x ^ 2) -
        2 * ((n : ℝ) + 1) * a * invSqPoly n a x := by
  rw [(hasDerivAt_invSqPoly n a x).deriv, invSqPoly_eq_sum_half n a x, sum_mul, mul_sum,
    ← sum_sub_distrib, invSqPoly_eq_sum_half (n + 1) a x,
    ← sum_pochhammer_step n a (fun j ↦ (a ^ 2 + x ^ 2) ^ j)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hexp : (2 * a) ^ (n + 1 - 2 * k) = (2 * a) ^ (n - 2 * k) * (2 * a) := by
    rw [show n + 1 - 2 * k = (n - 2 * k) + 1 by omega, pow_succ]
  have hpowk : (k : ℝ) * (a ^ 2 + x ^ 2) ^ (k - 1) * (a ^ 2 + x ^ 2) =
      (k : ℝ) * (a ^ 2 + x ^ 2) ^ k := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_one_sub_one]; rw [mul_assoc, ← pow_succ]
  rw [pow_succ (a ^ 2 + x ^ 2) k]
  linear_combination -(invSqCoeff n k * ((n : ℝ) + 1) * (a ^ 2 + x ^ 2) ^ k * hexp) -
    invSqCoeff n k * (2 * a) ^ (n + 1 - 2 * k) * hpowk

private lemma iteratedDeriv_inv_sq_add_sq_eq_invSqPoly (x : ℝ) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / (x ^ 2 + t ^ 2)) a =
      invSqPoly n a x / (x ^ 2 + a ^ 2) ^ (n + 1) := by
  induction n generalizing a with
  | zero =>
    simp only [iteratedDeriv_zero, invSqPoly, invSqCoeff, zero_add, range_one, sum_singleton,
      Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_zero,
      Nat.cast_zero, sub_zero, ascPochhammer_zero, Polynomial.eval_one, zpow_zero, mul_one,
      pow_one]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq :
        iteratedDeriv n (fun t : ℝ ↦ 1 / (x ^ 2 + t ^ 2)) =ᶠ[𝓝 a]
          fun t : ℝ ↦ invSqPoly n t x / (x ^ 2 + t ^ 2) ^ (n + 1) := by
      filter_upwards [isOpen_ne.mem_nhds ha] with t ht using ih ht
    rw [heq.deriv_eq]
    have hnum : HasDerivAt (fun t : ℝ ↦ invSqPoly n t x)
        (deriv (fun t : ℝ ↦ invSqPoly n t x) a) a :=
      (hasDerivAt_invSqPoly n a x).differentiableAt.hasDerivAt
    have hden : HasDerivAt (fun t : ℝ ↦ (x ^ 2 + t ^ 2) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (x ^ 2 + a ^ 2) ^ n * (2 * a)) a :=
      ((by simpa using (hasDerivAt_pow 2 a).const_add (x ^ 2) :
        HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * a) a).pow (n + 1))
    have ha2 : 0 < x ^ 2 + a ^ 2 := by positivity
    have hdiv :
        HasDerivAt (fun t : ℝ ↦ invSqPoly n t x / (x ^ 2 + t ^ 2) ^ (n + 1))
          ((deriv (fun t : ℝ ↦ invSqPoly n t x) a * (x ^ 2 + a ^ 2) ^ (n + 1) -
              invSqPoly n a x * (((n + 1 : ℕ) : ℝ) * (x ^ 2 + a ^ 2) ^ n * (2 * a))) /
            ((x ^ 2 + a ^ 2) ^ (n + 1)) ^ 2) a :=
      hnum.div hden (by positivity : (x ^ 2 + a ^ 2) ^ (n + 1) ≠ 0)
    rw [hdiv.deriv, invSqPoly_succ n a x, pow_succ (x ^ 2 + a ^ 2) n,
      show (x ^ 2 + a ^ 2) ^ (n + 2) = (x ^ 2 + a ^ 2) ^ n * (x ^ 2 + a ^ 2) ^ 2 by
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ]; ring]
    push_cast
    field_simp [ha2.ne']
    ring

/-- **Lemma 4** (`Section 3`, L459–460):
$\frac{d^n}{da^n} \frac{1}{x^2 + a^2} =
\sum_{k=0}^{\lfloor (n+1)/2 \rfloor} (-1)^{n-k} (2a)^{n-2k} \frac{(n-k)!}{k!}
\frac{(n+1-2k)_{2k}}{(x^2 + a^2)^{n+1-k}}$
for all $x \in \mathbb{R}$, $a \neq 0$, and $n \in \mathbb{N}$. -/
theorem iteratedDeriv_inv_sq_add_sq (x : ℝ) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / (x ^ 2 + t ^ 2)) a =
      ∑ k ∈ range ((n + 1) / 2 + 1),
        (-1 : ℝ) ^ (n - k) * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
          ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) /
            (x ^ 2 + a ^ 2) ^ (n + 1 - k)) := by
  rw [iteratedDeriv_inv_sq_add_sq_eq_invSqPoly x ha n, invSqPoly_eq_sum_half_succ, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have ha2 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hpow : (a ^ 2 + x ^ 2) ^ k / (x ^ 2 + a ^ 2) ^ (n + 1) =
      1 / (x ^ 2 + a ^ 2) ^ (n + 1 - k) := by
    rw [div_eq_div_iff (pow_ne_zero (n + 1) ha2) (pow_ne_zero (n + 1 - k) ha2), one_mul,
      add_comm (a ^ 2) (x ^ 2), ← pow_add, show k + (n + 1 - k) = n + 1 by omega]
  simp only [invSqCoeff]
  rw [show (-1 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
        (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) *
        (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) * (a ^ 2 + x ^ 2) ^ k /
      (x ^ 2 + a ^ 2) ^ (n + 1) =
      (-1 : ℝ) ^ (n - k) * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
        ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
        ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) *
          ((a ^ 2 + x ^ 2) ^ k / (x ^ 2 + a ^ 2) ^ (n + 1))) by ring, hpow]
  ring

/-! ### Differentiation Under the Integral Sign (L495–502) -/

private lemma integrableOn_log_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Set.Ioi 0) := by
  have hcont_den : Continuous fun x : ℝ ↦ (a ^ 2 + x ^ 2) ^ (n + 1) :=
    (continuous_const.add (continuous_pow 2)).pow (n + 1)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1))
      (volume.restrict (Set.Ioi 0)) :=
    (Real.measurable_log.div hcont_den.measurable).aestronglyMeasurable
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Ioc 0 1) := by
    have hlog_ioc : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).1
    refine (Integrable.const_mul hlog_ioc.norm (1 / a ^ (2 * (n + 1)))).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + x ^ 2) ^ (n + 1)),
      Real.norm_eq_abs, div_eq_mul_inv, one_div, mul_comm (a ^ (2 * (n + 1)))⁻¹]
    have hden : a ^ (2 * (n + 1)) ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg x]) _
    gcongr
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)) (Set.Ioi 1) := by
    have hr : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-3 / 2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    refine hr.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hx.le) (by positivity))]
    have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_self (Real.rpow_nonneg hx0.le (1 / 2 : ℝ))
      rw [Real.log_rpow hx0] at h1; linarith
    have hden : x ^ 2 ≤ (a ^ 2 + x ^ 2) ^ (n + 1) := by
      calc x ^ 2 = (x ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (x ^ 2) ^ (n + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
        _ ≤ (a ^ 2 + x ^ 2) ^ (n + 1) :=
            pow_le_pow_left₀ (sq_nonneg x) (by linarith [sq_nonneg a]) _
    calc Real.log x / (a ^ 2 + x ^ 2) ^ (n + 1)
        ≤ (2 * x ^ (1 / 2 : ℝ)) / x ^ 2 :=
          div_le_div₀ (by positivity) hlog_le (by positivity) hden
      _ = 2 * x ^ (-3 / 2 : ℝ) := by
          rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by norm_cast, div_eq_mul_inv,
            ← Real.rpow_neg hx0.le, mul_assoc, ← Real.rpow_add hx0]; ring_nf
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

/-- Parametric differentiation under the integral sign on $(0, \infty)$:
$\frac{d}{da} \int_0^\infty \frac{\ln x}{(a^2 + x^2)^{m+1}}\,dx =
-2(m + 1)a \int_0^\infty \frac{\ln x}{(a^2 + x^2)^{m+2}}\,dx$
for all $m \in \mathbb{N}$ and $a > 0$. -/
theorem hasDerivAt_integral_log_div_sq_add_sq_pow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (t ^ 2 + x ^ 2) ^ (m + 1))
      (-2 * ((m : ℝ) + 1) * a *
        ∫ x in Set.Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ (m + 2)) a := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.log x / (t ^ 2 + x ^ 2) ^ (m + 1)
  let F' : ℝ → ℝ → ℝ := fun t x ↦ -2 * ((m : ℝ) + 1) * t * (Real.log x / (t ^ 2 + x ^ 2) ^ (m + 2))
  let bound : ℝ → ℝ := fun x ↦
    (3 * ((m : ℝ) + 1) * a) * |Real.log x / ((a / 2) ^ 2 + x ^ 2) ^ (m + 2)|
  have hs : Ioo (a / 2) (3 * a / 2) ∈ 𝓝 a := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ t in 𝓝 a, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦ (Real.measurable_log.div
      ((continuous_const.add (continuous_pow 2)).pow (m + 1)).measurable).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a) μ :=
    ((integrableOn_log_div_sq_add_sq_pow ha (m + 1)).const_mul _).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (a / 2) (3 * a / 2), ‖F' t x‖ ≤ bound x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hden_a : 0 < ((a / 2) ^ 2 + x ^ 2) ^ (m + 2) := by positivity
    have hden_t : 0 < (t ^ 2 + x ^ 2) ^ (m + 2) := by positivity
    have hden_le : ((a / 2) ^ 2 + x ^ 2) ^ (m + 2) ≤ (t ^ 2 + x ^ 2) ^ (m + 2) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [ht.1]) (m + 2)
    have hratio : |Real.log x / (t ^ 2 + x ^ 2) ^ (m + 2)| ≤
        |Real.log x / ((a / 2) ^ 2 + x ^ 2) ^ (m + 2)| := by
      rw [abs_div, abs_div, abs_of_pos hden_t, abs_of_pos hden_a]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hden_a hden_le
    have ht_le : |t| ≤ 3 * a / 2 := by rw [abs_of_pos ht0]; linarith [ht.2]
    dsimp [F', bound]
    rw [show |-2 * ((m : ℝ) + 1) * t * (Real.log x / (t ^ 2 + x ^ 2) ^ (m + 2))| =
        2 * ((m : ℝ) + 1) * |t| * |Real.log x / (t ^ 2 + x ^ 2) ^ (m + 2)| by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]]
    calc 2 * ((m : ℝ) + 1) * |t| * |Real.log x / (t ^ 2 + x ^ 2) ^ (m + 2)|
        ≤ (2 * ((m : ℝ) + 1) * (3 * a / 2)) *
            |Real.log x / ((a / 2) ^ 2 + x ^ 2) ^ (m + 2)| := by gcongr
      _ = 3 * ((m : ℝ) + 1) * a * |Real.log x / ((a / 2) ^ 2 + x ^ 2) ^ (m + 2)| := by ring
  have hbound_int : Integrable bound μ :=
    (integrableOn_log_div_sq_add_sq_pow (half_pos ha) (m + 1)).norm.const_mul _
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (a / 2) (3 * a / 2), HasDerivAt (F · x) (F' t x) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x _ t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hpow := ((by simpa using (hasDerivAt_pow 2 t).add_const (x ^ 2) :
      HasDerivAt (fun s : ℝ ↦ s ^ 2 + x ^ 2) (2 * t) t).pow (m + 1))
    have hden_ne : (t ^ 2 + x ^ 2) ^ (m + 1) ≠ 0 := by positivity
    have hden2_ne : t ^ 2 + x ^ 2 ≠ 0 := by positivity
    refine ((hasDerivAt_const t (Real.log x)).div hpow hden_ne).congr_deriv ?_
    dsimp [F']
    rw [show m + 2 = (m + 1) + 1 by omega]; push_cast
    field_simp [hden_ne, hden2_ne]
    rw [show (t ^ 2 + x ^ 2) ^ (m + 1 + 1) = (t ^ 2 + x ^ 2) ^ 2 * (t ^ 2 + x ^ 2) ^ m by
      rw [← pow_add, show 2 + m = m + 1 + 1 by omega]]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_log_div_sq_add_sq_pow ha m) hF'_meas h_bound hbound_int h_diff).2
  change HasDerivAt (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), F t x)
    (∫ x in Set.Ioi (0 : ℝ), F' a x) a at hres
  rwa [show ∫ x in Set.Ioi (0 : ℝ), F' a x = -2 * ((m : ℝ) + 1) * a *
      ∫ x in Set.Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ (m + 2) from
    integral_const_mul _ _] at hres

private lemma iteratedDeriv_integral_log_half (n : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv n (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (t ^ 2 + x ^ 2) ^ 1) a =
      ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ (n - 2 * k) *
        ∫ x in Set.Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ ((n - k) + 1) := by
  let I : ℕ → ℝ → ℝ := fun m t ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (t ^ 2 + x ^ 2) ^ (m + 1)
  change iteratedDeriv n (I 0) a =
    ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ (n - 2 * k) * I (n - k) a
  induction n generalizing a with
  | zero => simp [invSqCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (I 0) =ᶠ[𝓝 a] fun t : ℝ ↦
        ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * t) ^ (n - 2 * k) * I (n - k) t := by
      filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht using ih ht
    rw [heq.deriv_eq]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ range (n / 2 + 1),
          invSqCoeff n k * (2 * t) ^ (n - 2 * k) * I (n - k) t)
        (∑ k ∈ range (n / 2 + 1), invSqCoeff n k *
          (2 * ((n : ℝ) - 2 * (k : ℝ)) * (2 * a) ^ (n - 2 * k - 1) * I (n - k) a -
            ((n : ℝ) + 1 - (k : ℝ)) * (2 * a) ^ (n + 1 - 2 * k) * I (n + 1 - k) a)) a := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have h1 : HasDerivAt (fun t : ℝ ↦ invSqCoeff n k * (2 * t) ^ (n - 2 * k))
          (invSqCoeff n k * (2 * ((n - 2 * k : ℕ) : ℝ) * (2 * a) ^ (n - 2 * k - 1))) a := by
        refine (((by simpa using (hasDerivAt_id a).const_mul 2 :
          HasDerivAt (fun t : ℝ ↦ 2 * t) 2 a).pow (n - 2 * k)).const_mul _).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ I (n - k) t)
          (-2 * (((n - k : ℕ) : ℝ) + 1) * a * I (n + 1 - k) a) a := by
        rw [show n + 1 - k = (n - k) + 1 by omega]
        exact hasDerivAt_integral_log_div_sq_add_sq_pow (n - k) ha
      refine (h1.mul h2).congr_deriv ?_
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_sub (by omega : k ≤ n),
        show n + 1 - 2 * k = (n - 2 * k) + 1 by omega, pow_succ]
      push_cast; ring
    rw [hsum.deriv, ← sum_pochhammer_step n a (fun j ↦ I (n + 1 - j) a)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - (k + 1) = n - k by omega]

/-- Iterated differentiation under the integral sign (`L497–498`):
$\frac{d^n}{da^n} \int_0^\infty \frac{\ln x}{x^2 + a^2}\,dx =
\sum_{k=0}^{\lfloor (n+1)/2 \rfloor} (-1)^{n-k} (2a)^{n-2k} \frac{(n-k)!}{k!} (n+1-2k)_{2k}
\int_0^\infty \frac{\ln x}{(x^2 + a^2)^{n+1-k}}\,dx$
for all $n \in \mathbb{N}$ and $a > 0$. -/
theorem iteratedDeriv_integral_log_div_sq_add_sq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedDeriv n (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + t ^ 2)) a =
      ∑ k ∈ range ((n + 1) / 2 + 1),
        (-1 : ℝ) ^ (n - k) * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
          (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k) := by
  have hfun : (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + t ^ 2)) =
      fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (t ^ 2 + x ^ 2) ^ 1 := by
    ext t; simp only [add_comm (t ^ 2), pow_one]
  rw [hfun, iteratedDeriv_integral_log_half n ha]
  have hpow :
      ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ (n - 2 * k) *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ ((n - k) + 1) =
        ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show (n : ℤ) - 2 * (k : ℤ) = ((n - 2 * k : ℕ) : ℤ) by omega, zpow_natCast,
      show (n - k) + 1 = n + 1 - k by omega]
    simp only [add_comm (a ^ 2)]
  have hsub :
      ∑ k ∈ range (n / 2 + 1), invSqCoeff n k * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k) =
        ∑ k ∈ range ((n + 1) / 2 + 1), invSqCoeff n k * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k) := by
    refine sum_subset (range_mono (by omega)) fun k hk hknot ↦ ?_
    rw [Finset.mem_range] at hk hknot
    rw [invSqCoeff_eq_zero_of_lt (by omega : n < 2 * k)]; ring
  rw [hpow, hsub]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [invSqCoeff]; ring

/-! ### Pochhammer–Central Binomial Combinatorial Identities (Theorem 11) -/

private lemma sum_pochhammer_centralBinom_mul_log_sub_oddHarmonic_div_choose (n : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∑ k ∈ range ((n + 1) / 2 + 1),
      (-1 : ℝ) ^ k * ((Nat.centralBinom (n - k) : ℝ) / (n.choose k : ℝ)) *
        ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) / (k.factorial : ℝ) ^ 2) *
        (Real.log a - Harmonic.oddHarmonic (n - k) 1) =
      (2 : ℝ) ^ n * (Real.log a - (harmonic n : ℝ)) := by
  have heq : (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + t ^ 2)) =ᶠ[𝓝 a]
      fun t : ℝ ↦ π / 2 * (Real.log t / t) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht
    have h1 := integral_log_div_sq_add_sq_pow ht 0
    simp only [zero_add, pow_one, Nat.centralBinom_zero, Nat.cast_one, mul_one,
      Harmonic.oddHarmonic_zero_left, sub_zero] at h1
    rw [show (∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + t ^ 2)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.log x / (t ^ 2 + x ^ 2) by simp only [add_comm (t ^ 2)], h1]
    ring
  have hderiv_eq := heq.iteratedDeriv_eq n
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_log_div n ha,
    iteratedDeriv_integral_log_div_sq_add_sq n ha] at hderiv_eq
  have hlhs_eval : ∀ k ∈ range ((n + 1) / 2 + 1),
      ∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k) =
        π * (Nat.centralBinom (n - k) : ℝ) *
          (Real.log a - Harmonic.oddHarmonic (n - k) 1) / (2 * a) ^ (2 * (n - k) + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show (∫ x in Set.Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) ^ (n + 1 - k)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.log x / (a ^ 2 + x ^ 2) ^ ((n - k) + 1) by
      rw [show n + 1 - k = (n - k) + 1 by omega]; simp only [add_comm (a ^ 2)],
      integral_log_div_sq_add_sq_pow ha (n - k)]
  have hderiv_sub :
      ∑ k ∈ range ((n + 1) / 2 + 1),
          (-1 : ℝ) ^ (n - k) * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
            ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
            (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) *
            (π * (Nat.centralBinom (n - k) : ℝ) *
              (Real.log a - Harmonic.oddHarmonic (n - k) 1) / (2 * a) ^ (2 * (n - k) + 1)) =
        π / 2 * ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
          (Real.log a - (harmonic n : ℝ)) / a ^ (n + 1)) := by
    rw [← hderiv_eq]; refine sum_congr rfl fun k hk ↦ by rw [hlhs_eval k hk]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have ha_ne : a ≠ 0 := ha.ne'
  have h2a_ne : 2 * a ≠ 0 := by positivity
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hscale := congr_arg (fun z : ℝ ↦
    z * ((-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * a ^ (n + 1) / (π * (n.factorial : ℝ)))) hderiv_sub
  have hrhs :
      π / 2 * ((-1 : ℝ) ^ n * (n.factorial : ℝ) * (Real.log a - (harmonic n : ℝ)) / a ^ (n + 1)) *
          ((-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * a ^ (n + 1) / (π * (n.factorial : ℝ))) =
        (2 : ℝ) ^ n * (Real.log a - (harmonic n : ℝ)) := by
    rw [pow_succ (2 : ℝ) n]; field_simp [hpi, ha_ne, hn_ne]
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hrhs] at hscale
  rw [← hscale, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := by omega
  have hch_ne : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hkn))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow2a_ne : (2 * a) ^ (2 * (n - k) + 1) ≠ 0 := by positivity
  have hchoose : ((n - k).factorial : ℝ) / ((k.factorial : ℝ) * (n.factorial : ℝ)) =
      1 / ((n.choose k : ℝ) * (k.factorial : ℝ) ^ 2) := by
    have hcast : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    field_simp [hk_ne, hn_ne, hch_ne]; linear_combination hcast
  have hpow_neg : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k := by
    rw [show (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn], ← mul_assoc, ← mul_pow]; norm_num
  have hzpow : (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) / (2 * a) ^ (2 * (n - k) + 1) *
      ((2 : ℝ) ^ (n + 1) * a ^ (n + 1)) = 1 := by
    rw [← mul_pow, ← zpow_natCast (2 * a) (2 * (n - k) + 1), ← zpow_natCast (2 * a) (n + 1),
      ← zpow_sub₀ h2a_ne, ← zpow_add₀ h2a_ne, show ((n : ℤ) - 2 * (k : ℤ)) -
        ((2 * (n - k) + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
  set P := (ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ))
  set C := (Nat.centralBinom (n - k) : ℝ) * P * (Real.log a - Harmonic.oddHarmonic (n - k) 1)
  calc (-1 : ℝ) ^ k * ((Nat.centralBinom (n - k) : ℝ) / (n.choose k : ℝ)) *
        (P / (k.factorial : ℝ) ^ 2) * (Real.log a - Harmonic.oddHarmonic (n - k) 1)
      = (-1 : ℝ) ^ k * (1 / ((n.choose k : ℝ) * (k.factorial : ℝ) ^ 2)) * 1 * (π / π) * C := by
        field_simp [hpi, hk_ne, hch_ne]; ring
    _ = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ n) *
          (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * (n.factorial : ℝ))) *
          ((2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) / (2 * a) ^ (2 * (n - k) + 1) *
            ((2 : ℝ) ^ (n + 1) * a ^ (n + 1))) * (π / π) * C := by
        rw [hpow_neg, hchoose, hzpow]
    _ = (-1 : ℝ) ^ (n - k) * (2 * a) ^ ((n : ℤ) - 2 * (k : ℤ)) *
          ((n - k).factorial : ℝ) / (k.factorial : ℝ) * P *
          (π * (Nat.centralBinom (n - k) : ℝ) *
            (Real.log a - Harmonic.oddHarmonic (n - k) 1) / (2 * a) ^ (2 * (n - k) + 1)) *
          ((-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * a ^ (n + 1) / (π * (n.factorial : ℝ))) := by
        field_simp [hpi, hk_ne, hn_ne, hpow2a_ne]; ring

/-- **Theorem 11** (`Section 3`, L489):
$\sum_{k=0}^{\lfloor (n+1)/2 \rfloor} (-1)^k \frac{\binom{2(n-k)}{n-k}}{\binom{n}{k}}
\frac{(n+1-2k)_{2k}}{(k!)^2} O_{n-k} = 2^n H_n$
for all $n \in \mathbb{N}$. -/
theorem sum_pochhammer_centralBinom_mul_oddHarmonic_div_choose (n : ℕ) :
    ∑ k ∈ range ((n + 1) / 2 + 1),
      (-1 : ℝ) ^ k * ((Nat.centralBinom (n - k) : ℝ) / (n.choose k : ℝ)) *
        ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) / (k.factorial : ℝ) ^ 2) *
        Harmonic.oddHarmonic (n - k) 1 =
      (2 : ℝ) ^ n * (harmonic n : ℝ) := by
  have h := sum_pochhammer_centralBinom_mul_log_sub_oddHarmonic_div_choose n zero_lt_one
  simp only [Real.log_one, zero_sub, mul_neg, sum_neg_distrib] at h
  linarith

/-- **Theorem 11** (`Section 3`, L488):
$\sum_{k=0}^{\lfloor (n+1)/2 \rfloor} (-1)^k \frac{\binom{2(n-k)}{n-k}}{\binom{n}{k}}
\frac{(n+1-2k)_{2k}}{(k!)^2} = 2^n$
for all $n \in \mathbb{N}$. -/
theorem sum_pochhammer_centralBinom_div_choose (n : ℕ) :
    ∑ k ∈ range ((n + 1) / 2 + 1),
      (-1 : ℝ) ^ k * ((Nat.centralBinom (n - k) : ℝ) / (n.choose k : ℝ)) *
        ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) / (k.factorial : ℝ) ^ 2) =
      (2 : ℝ) ^ n := by
  let T : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((Nat.centralBinom (n - k) : ℝ) / (n.choose k : ℝ)) *
    ((ascPochhammer ℝ (2 * k)).eval ((n : ℝ) + 1 - 2 * (k : ℝ)) / (k.factorial : ℝ) ^ 2)
  have h2 := sum_pochhammer_centralBinom_mul_log_sub_oddHarmonic_div_choose n
    (by norm_num : (0 : ℝ) < 2)
  have hsplit : ∑ k ∈ range ((n + 1) / 2 + 1), T k * (Real.log 2 - Harmonic.oddHarmonic (n - k) 1) =
      (∑ k ∈ range ((n + 1) / 2 + 1), T k) * Real.log 2 -
        ∑ k ∈ range ((n + 1) / 2 + 1), T k * Harmonic.oddHarmonic (n - k) 1 := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ by ring
  change ∑ k ∈ range ((n + 1) / 2 + 1), T k * (Real.log 2 - Harmonic.oddHarmonic (n - k) 1) =
    (2 : ℝ) ^ n * (Real.log 2 - (harmonic n : ℝ)) at h2
  rw [hsplit, sum_pochhammer_centralBinom_mul_oddHarmonic_div_choose] at h2
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos one_lt_two)) (by linarith)

end Papers.arxiv_2401_02470
