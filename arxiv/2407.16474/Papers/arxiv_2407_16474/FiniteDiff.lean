module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.Binomial

/-!
# Finite-Difference Identities, Moment Reindexing, and Kummer Polynomial Continuation

Algebraic and special-function foundations for Szász–Mirakjan–Durrmeyer operators `S_{n,j}`,
covering finite-difference identities for descending Pochhammer polynomials, central-moment
polynomial simplifications, moment-coefficient reindexing, simultaneous-derivative binomial
identities, terminating `₂F₀` series via `Hypergeometric.terminatingGeneralized`, and the entire
polynomial continuation `kummerUPoly` (`ℂ`) and `kummerUPolyReal` (`ℝ`) of Tricomi's confluent
hypergeometric function `U(-m, b, z)` for nonpositive integer first parameter `-m`.

## Main declarations

* `Papers.arxiv_2407_16474.sum_neg_one_pow_choose_mul_descPochhammer`,
  `Papers.arxiv_2407_16474.sum_choose_mul_neg_one_pow_descPochhammer`: backward and forward
  finite-difference formulas for `Polynomial.descPochhammer`.
* `Papers.arxiv_2407_16474.centralMomentMain_poly_identity`: algebraic simplification of the main
  polynomial part of the `s`-th central moment.
* `Papers.arxiv_2407_16474.moment_coeff_reindexing_identity`,
  `Papers.arxiv_2407_16474.moment_coeff_inner_eq_choose_sum`,
  `Papers.arxiv_2407_16474.simultaneous_shift_coeff_identity`,
  `Papers.arxiv_2407_16474.simultaneous_diff_coeff_identity`: moment-coefficient reindexing with
  exact `k ≤ q` vs. `q < k` splitting and binomial-Pochhammer identities for simultaneous
  asymptotic expansions.
* `Papers.arxiv_2407_16474.terminating2F0`, `Papers.arxiv_2407_16474.terminating2F0_def`,
  `Papers.arxiv_2407_16474.terminating2F0_eq_sum`,
  `Papers.arxiv_2407_16474.terminating2F0_zero`,
  `Papers.arxiv_2407_16474.terminating2F0_zero_arg`,
  `Papers.arxiv_2407_16474.terminating2F0_comm`,
  `Papers.arxiv_2407_16474.map_terminating2F0`: terminating `₂F₀` hypergeometric polynomial.
* `Papers.arxiv_2407_16474.kummerUPoly`, `Papers.arxiv_2407_16474.kummerUPoly_def`,
  `Papers.arxiv_2407_16474.kummerUPoly_zero`, `Papers.arxiv_2407_16474.kummerUPoly_one`,
  `Papers.arxiv_2407_16474.kummerUPoly_eval_zero`,
  `Papers.arxiv_2407_16474.hasDerivAt_kummerUPoly`,
  `Papers.arxiv_2407_16474.deriv_kummerUPoly`, `Papers.arxiv_2407_16474.kummerUPoly_ode`,
  `Papers.arxiv_2407_16474.tendsto_zpow_mul_kummerUPoly`,
  `Papers.arxiv_2407_16474.terminating2F0_neg_nat_eq_kummerUPoly`: complex polynomial continuation
  of Tricomi's `U(-m, b, z)`, ODE, cobounded asymptotic, and A&S (13.1.10) identity.
* `Papers.arxiv_2407_16474.kummerUPolyReal`, `Papers.arxiv_2407_16474.kummerUPolyReal_def`,
  `Papers.arxiv_2407_16474.kummerUPolyReal_zero`, `Papers.arxiv_2407_16474.kummerUPolyReal_one`,
  `Papers.arxiv_2407_16474.kummerUPolyReal_eval_zero`,
  `Papers.arxiv_2407_16474.ofReal_kummerUPolyReal`,
  `Papers.arxiv_2407_16474.hasDerivAt_kummerUPolyReal`,
  `Papers.arxiv_2407_16474.deriv_kummerUPolyReal`,
  `Papers.arxiv_2407_16474.kummerUPolyReal_ode`,
  `Papers.arxiv_2407_16474.tendsto_zpow_mul_kummerUPolyReal`,
  `Papers.arxiv_2407_16474.tendsto_zpow_mul_kummerUPolyReal_atBot`,
  `Papers.arxiv_2407_16474.tendsto_zpow_mul_kummerUPolyReal_atTop`,
  `Papers.arxiv_2407_16474.terminating2F0_neg_nat_eq_kummerUPolyReal`: real counterpart covering
  negative real arguments.

## Source correspondence

* `main.tex` (`arXiv:2407.16474v1`):
  - `\label{prop-central-moments}` (proof): `centralMomentMain_poly_identity`,
    `sum_neg_one_pow_choose_mul_descPochhammer`.
  - Remark after `\label{prop-central-moments}`: `terminating2F0`, `kummerUPoly`,
    `kummerUPolyReal`, `kummerUPoly_ode`, `tendsto_zpow_mul_kummerUPoly`,
    `terminating2F0_neg_nat_eq_kummerUPoly`, `terminating2F0_neg_nat_eq_kummerUPolyReal`.
  - `\label{theorem-asymptotic expansion}` (proof): `moment_coeff_reindexing_identity`,
    `moment_coeff_inner_eq_choose_sum`.
  - Simultaneous asymptotic expansion theorem: `sum_choose_mul_neg_one_pow_descPochhammer`,
    `simultaneous_shift_coeff_identity`, `simultaneous_diff_coeff_identity`.

## Formalization Notes

* In `\label{theorem-asymptotic expansion}`, interchanging `s = 0..2q` and `k = ⌊(s+1)/2⌋..s`
  produces tail terms with `q < k ≤ 2q` and inner range `s = k..2q` that are absorbed into
  `o(n^{-q})`; `moment_coeff_reindexing_identity` states the exact split `k ≤ q` vs. `q < k`.
* In the third remark after `\label{prop-central-moments}`, `U(k - j + 1, k - j + 2 + s, -nx)` is
  evaluated at a nonpositive integer first parameter `-(j - 1 - k)` and negative real argument
  `-nx`, outside the right-half-plane Laplace integral domain; `kummerUPoly` / `kummerUPolyReal`
  provides the exact entire polynomial continuation satisfying Kummer's equation and A&S (13.1.10).
* In the simultaneous expansion proof around `\label{formula-for-d(k,j,m,i+m)}`, the source
  writes `q` for the summation index `μ` in the third Vandermonde expansion and omits the sign
  `(-1)^{k - i - p - μ}` in the subsequent display; `simultaneous_diff_coeff_identity` verifies
  the resulting coefficient formula directly.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open Bornology Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Finite Differences of Falling Factorials -/

section FiniteDiff

private lemma sum_neg_one_pow_choose_succ {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :
    ∑ p ∈ Finset.range (k + 2), (-1 : R) ^ p * ((k + 1).choose p : R) * f p =
      (∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) * f p) -
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) * f (p + 1) := by
  rw [Finset.sum_range_succ' (fun p ↦ (-1 : R) ^ p * ((k + 1).choose p : R) * f p) (k + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_succ_succ,
    Nat.cast_add]
  have hexp :
      ∑ p ∈ Finset.range (k + 1),
          (-1 : R) ^ (p + 1) * ((k.choose p : R) + (k.choose (p + 1) : R)) * f (p + 1) =
        (∑ p ∈ Finset.range (k + 1), (-1 : R) ^ (p + 1) * (k.choose (p + 1) : R) * f (p + 1)) -
          ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) * f (p + 1) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pow_succ]; ring
  have hshift :
      (∑ p ∈ Finset.range (k + 1), (-1 : R) ^ (p + 1) * (k.choose (p + 1) : R) * f (p + 1)) +
          f 0 =
        ∑ p ∈ Finset.range (k + 1), (-1 : R) ^ p * (k.choose p : R) * f p := by
    rw [Finset.sum_range_succ (fun p ↦ (-1 : R) ^ (p + 1) * (k.choose (p + 1) : R) * f (p + 1)) k,
      Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Finset.sum_range_succ' (fun p ↦ (-1 : R) ^ p * (k.choose p : R) * f p) k]
    simp
  rw [hexp]; linear_combination hshift

private lemma descPochhammer_succ_left_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer R (n + 1)).eval x = x * (descPochhammer R n).eval (x - 1) := by
  rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp]; simp

private lemma descPochhammer_eval_eq_smeval' {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (descPochhammer R k).eval x = (descPochhammer ℤ k).smeval x := by
  rw [← descPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def,
    aeval_eq_smeval]

private lemma descPochhammer_eval_add_ring {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (descPochhammer R n).eval (a + b) = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : R) * (descPochhammer R j).eval a * (descPochhammer R (n - j)).eval b := by
  simp_rw [descPochhammer_eval_eq_smeval']
  rw [Ring.descPochhammer_smeval_add n (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (n.choose i : R) * ((descPochhammer ℤ i).smeval a * (descPochhammer ℤ j).smeval b))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma descPochhammer_add_eval {R : Type*} [CommRing R] (a b : ℕ) (x : R) :
    (descPochhammer R (a + b)).eval x =
      (descPochhammer R a).eval x * (descPochhammer R b).eval (x - a) := by
  rw [← descPochhammer_mul R a b, eval_mul, eval_comp, eval_sub, eval_X, eval_natCast]

/-- **Backward finite difference of descending Pochhammer polynomials**: over any commutative ring
`R`, `∑ p ≤ k, (-1)^p * C(k, p) * (a - p)_{(d)} = d_{(k)} * (a - k)_{(d - k)}`. -/
theorem sum_neg_one_pow_choose_mul_descPochhammer {R : Type*} [CommRing R] (a : R) (k d : ℕ) :
    ∑ p ∈ Finset.range (k + 1),
        (-1 : R) ^ p * (k.choose p : R) * (descPochhammer R d).eval (a - p) =
      (descPochhammer R k).eval (d : R) * (descPochhammer R (d - k)).eval (a - k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [sum_neg_one_pow_choose_succ]
    have hshift :
        ∑ p ∈ Finset.range (k + 1),
            (-1 : R) ^ p * (k.choose p : R) * (descPochhammer R d).eval (a - ((p + 1 : ℕ) : R)) =
          ∑ p ∈ Finset.range (k + 1),
            (-1 : R) ^ p * (k.choose p : R) * (descPochhammer R d).eval ((a - 1) - p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show a - ((p + 1 : ℕ) : R) = (a - 1) - p by push_cast; ring]
    rw [hshift, ih a, ih (a - 1), ← mul_sub]
    by_cases hdk : d ≤ k
    · have h0 : d - k = 0 := Nat.sub_eq_zero_of_le hdk
      rw [h0, descPochhammer_zero, eval_one, eval_one, sub_self, mul_zero,
        descPochhammer_eval_natCast_of_lt (Nat.lt_succ_of_le hdk), zero_mul]
    · have hlt : k < d := Nat.lt_of_not_ge hdk
      have hsucc : d - k = (d - (k + 1)) + 1 := by omega
      have h1 : (descPochhammer R (d - k)).eval (a - k) =
          (a - k) * (descPochhammer R (d - (k + 1))).eval (a - ((k + 1 : ℕ) : R)) := by
        rw [hsucc, descPochhammer_succ_left_eval,
          show a - (k : R) - 1 = a - ((k + 1 : ℕ) : R) by push_cast; ring]
      have h2 : (descPochhammer R (d - k)).eval (a - 1 - k) =
          (descPochhammer R (d - (k + 1))).eval (a - ((k + 1 : ℕ) : R)) *
            (a - ((k + 1 : ℕ) : R) - ((d - (k + 1) : ℕ) : R)) := by
        rw [hsucc, descPochhammer_succ_eval,
          show a - 1 - (k : R) = a - ((k + 1 : ℕ) : R) by push_cast; ring]
      rw [h1, h2, descPochhammer_succ_eval]
      have hcast : ((d - (k + 1) : ℕ) : R) + 1 = (d : R) - k := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hlt)]; push_cast; ring
      push_cast at h1 h2 ⊢
      linear_combination
        (descPochhammer R k).eval (d : R) *
          (descPochhammer R (d - (k + 1))).eval (a - ((k : R) + 1)) * hcast

/-- **Forward finite difference of descending Pochhammer polynomials**: over any commutative ring
`R`, `∑ l ≤ m, (-1)^(m - l) * C(m, l) * (a + l)_{(d)} = d_{(m)} * a_{(d - m)}`. -/
theorem sum_choose_mul_neg_one_pow_descPochhammer {R : Type*} [CommRing R] (a : R) (m d : ℕ) :
    ∑ l ∈ Finset.range (m + 1),
        (-1 : R) ^ (m - l) * (m.choose l : R) * (descPochhammer R d).eval (a + l) =
      (descPochhammer R m).eval (d : R) * (descPochhammer R (d - m)).eval a := by
  rw [← Finset.sum_range_reflect _ (m + 1)]
  have hsum :
      ∑ p ∈ Finset.range (m + 1),
          (-1 : R) ^ (m - (m + 1 - 1 - p)) * (m.choose (m + 1 - 1 - p) : R) *
            (descPochhammer R d).eval (a + ((m + 1 - 1 - p : ℕ) : R)) =
        ∑ p ∈ Finset.range (m + 1),
          (-1 : R) ^ p * (m.choose p : R) * (descPochhammer R d).eval ((a + m) - p) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hpm, Nat.choose_symm hpm, Nat.cast_sub hpm,
      add_sub_assoc]
  rw [hsum, sum_neg_one_pow_choose_mul_descPochhammer (a + m) m d, add_sub_cancel_right]

end FiniteDiff

/-! ### 2. Central-Moment Polynomial Identity and Moment Reindexing -/

section MomentIdentities

private lemma choose_mul_descFactorial_eq_descFactorial_div {R : Type*} [Field R] [CharZero R]
    (s k : ℕ) :
    (s.choose k : R) * (descPochhammer R k).eval ((s - k : ℕ) : R) =
      (descPochhammer R (2 * k)).eval (s : R) / (k ! : R) := by
  have hk_ne : (k ! : R) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [eq_div_iff hk_ne, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]
  have hnat : s.choose k * (s - k).descFactorial k * k ! = s.descFactorial (2 * k) := by
    calc s.choose k * (s - k).descFactorial k * k !
        = (k ! * s.choose k) * (s - k).descFactorial k := by ring
      _ = s.descFactorial k * (s - k).descFactorial k := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ = (s - k).descFactorial (2 * k - k) * s.descFactorial k := by
          rw [show 2 * k - k = k by omega, mul_comm]
      _ = s.descFactorial (2 * k) := Nat.descFactorial_mul_descFactorial (by omega)
  exact_mod_cast hnat

/-- **Core central-moment polynomial identity**: over any characteristic-zero field `R`, expands the
binomial combination of raw moments into the central-moment finite sum over `k ≤ ⌊s / 2⌋`. -/
theorem centralMomentMain_poly_identity {R : Type*} [Field R] [CharZero R]
    (s : ℕ) (j x ninv : R) :
    ∑ r ∈ Finset.range (s + 1), (s.choose r : R) * (-x) ^ (s - r) *
        ∑ m ∈ Finset.range (r + 1),
          (r.choose m : R) * (descPochhammer R m).eval ((r : R) - j) *
            ninv ^ m * x ^ (r - m) =
      ∑ k ∈ Finset.range (s / 2 + 1),
        (x ^ k / (k ! : R)) * ninv ^ (s - k) *
          (descPochhammer R (2 * k)).eval (s : R) *
          (descPochhammer R (s - 2 * k)).eval ((s : R) - k - j) := by
  have hext (r : ℕ) (hr : r ∈ Finset.range (s + 1)) :
      (s.choose r : R) * (-x) ^ (s - r) *
          ∑ m ∈ Finset.range (r + 1),
            (r.choose m : R) * (descPochhammer R m).eval ((r : R) - j) * ninv ^ m * x ^ (r - m) =
        ∑ d ∈ Finset.range (s + 1),
          (s.choose r : R) * (-x) ^ (s - r) *
            ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
              ninv ^ d * x ^ (r - d)) := by
    rw [Finset.mul_sum]
    have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrs)) fun d _ hdr ↦ ?_
    have hlt : r < d :=
      Nat.lt_of_not_ge fun hle ↦ hdr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [Nat.choose_eq_zero_of_lt hlt]; simp
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  have hinner (d : ℕ) (hd : d ∈ Finset.range (s + 1)) :
      ∑ r ∈ Finset.range (s + 1),
          (s.choose r : R) * (-x) ^ (s - r) *
            ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
              ninv ^ d * x ^ (r - d)) =
        if s - d ≤ d then
          (x ^ (s - d) / ((s - d)! : R)) * ninv ^ d *
            (descPochhammer R (2 * (s - d))).eval (s : R) *
            (descPochhammer R (2 * d - s)).eval ((s : R) - ((s - d : ℕ) : R) - j)
        else 0 := by
    have hds : d ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hrestrict :
        ∑ r ∈ Finset.range (s + 1),
            (s.choose r : R) * (-x) ^ (s - r) *
              ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
                ninv ^ d * x ^ (r - d)) =
          ∑ r ∈ Finset.Ico d (s + 1),
            (s.choose r : R) * (-x) ^ (s - r) *
              ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
                ninv ^ d * x ^ (r - d)) := by
      refine (Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) ?_).symm
      intro r hr hnot
      have hrd : r < d := by
        have hr1 : r < s + 1 := Finset.mem_range.mp hr
        rw [Finset.mem_Ico] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hrd]; simp
    have hbij :
        ∑ r ∈ Finset.Ico d (s + 1),
            (s.choose r : R) * (-x) ^ (s - r) *
              ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
                ninv ^ d * x ^ (r - d)) =
          ((s.choose d : R) * x ^ (s - d) * ninv ^ d) *
            ∑ p ∈ Finset.range (s - d + 1),
              (-1 : R) ^ p * ((s - d).choose p : R) *
                (descPochhammer R d).eval (((s : R) - j) - p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun r ↦ s - r) (fun p ↦ s - p) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega)
      · intro p hp; rw [Finset.mem_range] at hp; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr; omega
      · intro p hp; rw [Finset.mem_range] at hp; omega
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have hch : s.choose r * r.choose d = s.choose d * (s - d).choose (s - r) := by
          have hm := Nat.choose_mul (n := s) (k := r) (s := d) hr.1
          have hsymm : (s - d).choose (r - d) = (s - d).choose (s - r) := by
            rw [← Nat.choose_symm (by omega : r - d ≤ s - d),
              show s - d - (r - d) = s - r by omega]
          rwa [hsymm] at hm
        have hchR : (s.choose r : R) * (r.choose d : R) =
            (s.choose d : R) * ((s - d).choose (s - r) : R) := by exact_mod_cast hch
        have hpow : (-x) ^ (s - r) * x ^ (r - d) = (-1 : R) ^ (s - r) * x ^ (s - d) := by
          rw [neg_eq_neg_one_mul x, mul_pow, mul_assoc, ← pow_add,
            show s - r + (r - d) = s - d by omega]
        have hr_sub : (r : R) = (s : R) - ((s - r : ℕ) : R) := by
          rw [← Nat.cast_sub (by omega : s - r ≤ s), show s - (s - r) = r by omega]
        have hr_eq : (r : R) - j = (s : R) - j - ((s - r : ℕ) : R) := by rw [hr_sub]; ring
        calc (s.choose r : R) * (-x) ^ (s - r) *
              ((r.choose d : R) * (descPochhammer R d).eval ((r : R) - j) *
                ninv ^ d * x ^ (r - d))
            = ((s.choose r : R) * (r.choose d : R)) * ((-x) ^ (s - r) * x ^ (r - d)) *
                ninv ^ d * (descPochhammer R d).eval ((r : R) - j) := by ring
          _ = ((s.choose d : R) * ((s - d).choose (s - r) : R)) *
                ((-1 : R) ^ (s - r) * x ^ (s - d)) * ninv ^ d *
                (descPochhammer R d).eval ((s : R) - j - ((s - r : ℕ) : R)) := by
              rw [hchR, hpow, hr_eq]
          _ = _ := by ring
    rw [hrestrict, hbij, sum_neg_one_pow_choose_mul_descPochhammer ((s : R) - j) (s - d) d]
    by_cases hsd : s - d ≤ d
    · rw [ite_eq_left hsd]
      have h2k : 2 * (s - d) ≤ s := by omega
      have hcast : ((s : R) - j) - ((s - d : ℕ) : R) = (s : R) - ((s - d : ℕ) : R) - j := by ring
      have hsub : d - (s - d) = 2 * d - s := by omega
      have hch_eq : (s.choose (s - d) : R) * (descPochhammer R (s - d)).eval (d : R) =
          (descPochhammer R (2 * (s - d))).eval (s : R) / ((s - d)! : R) := by
        have h0 := choose_mul_descFactorial_eq_descFactorial_div (R := R) s (s - d)
        rwa [show s - (s - d) = d by omega] at h0
      rw [hcast, hsub, show ((s.choose d : R) * x ^ (s - d) * ninv ^ d) *
          ((descPochhammer R (s - d)).eval (d : R) *
            (descPochhammer R (2 * d - s)).eval ((s : R) - ((s - d : ℕ) : R) - j)) =
          ((s.choose (s - d) : R) * (descPochhammer R (s - d)).eval (d : R)) *
            x ^ (s - d) * ninv ^ d *
            (descPochhammer R (2 * d - s)).eval ((s : R) - ((s - d : ℕ) : R) - j) by
          rw [Nat.choose_symm hds]; ring, hch_eq]
      ring
    · rw [ite_eq_right hsd]
      rw [descPochhammer_eval_natCast_of_lt (by omega : d < s - d), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d ↦ s - d) (fun k ↦ s - k) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hk
    exact ⟨by omega, by omega⟩
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    omega
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    rw [show s - (s - d) = d by omega, show s - 2 * (s - d) = 2 * d - s by omega]

private lemma descPochhammer_two_mul_div_factorial {R : Type*} [Field R] [CharZero R]
    {s m : ℕ} (hms : 2 * m ≤ s) :
    (descPochhammer R (2 * m)).eval (s : R) / (s ! : R) = ((s - 2 * m)! : R)⁻¹ := by
  have hs_ne : (s ! : R) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hsm_ne : ((s - 2 * m)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (s - 2 * m).factorial_ne_zero
  have hcast : (s.descFactorial (2 * m) : R) * ((s - 2 * m)! : R) = (s ! : R) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hms)
  rw [descPochhammer_eval_eq_descFactorial]
  field_simp [hs_ne, hsm_ne]
  exact hcast

private lemma sum_double_range_div_two_reindex {M : Type*} [AddCommMonoid M] (q : ℕ)
    (g : ℕ → ℕ → M) :
    ∑ s ∈ Finset.range (2 * q + 1), ∑ m ∈ Finset.range (s / 2 + 1), g s m =
      (∑ k ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (k + 1), g (k + i) i) +
        ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
          ∑ i ∈ Finset.range (2 * q - k + 1), g (k + i) i := by
  have hsplit :
      ∑ k ∈ Finset.range (2 * q + 1), ∑ i ∈ Finset.range (min k (2 * q - k) + 1), g (k + i) i =
        (∑ k ∈ Finset.range (q + 1), ∑ i ∈ Finset.range (k + 1), g (k + i) i) +
          ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
            ∑ i ∈ Finset.range (2 * q - k + 1), g (k + i) i := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun k ↦ ∑ i ∈ Finset.range (min k (2 * q - k) + 1), g (k + i) i)
      (by omega : q + 1 ≤ 2 * q + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [min_eq_left (by omega)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [min_eq_right (by omega)]
  rw [← hsplit, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun p ↦ ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hs : s ≤ 2 * q := Nat.lt_succ_iff.mp hp.1
    have hm2 : m * 2 ≤ s := (Nat.le_div_iff_mul_le zero_lt_two).mp (Nat.lt_succ_iff.mp hp.2)
    exact ⟨by omega, Nat.lt_succ_of_le (le_min (by omega) (by omega))⟩
  · rintro ⟨k, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hk : k ≤ 2 * q := Nat.lt_succ_iff.mp hp.1
    have hmin := Nat.lt_succ_iff.mp hp.2
    have hik : i ≤ k := hmin.trans (min_le_left _ _)
    have hiq : i ≤ 2 * q - k := hmin.trans (min_le_right _ _)
    have hdiv : i ≤ (k + i) / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
    exact ⟨by omega, Nat.lt_succ_of_le hdiv⟩
  · rintro ⟨s, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hm2 : m * 2 ≤ s := (Nat.le_div_iff_mul_le zero_lt_two).mp (Nat.lt_succ_iff.mp hp.2)
    refine Sigma.ext (by dsimp only; omega) (by simp)
  · rintro ⟨k, i⟩ _
    refine Sigma.ext (by dsimp only; omega) (by simp)
  · rintro ⟨s, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hm2 : m * 2 ≤ s := (Nat.le_div_iff_mul_le zero_lt_two).mp (Nat.lt_succ_iff.mp hp.2)
    dsimp only; rw [Nat.sub_add_cancel (by omega)]

/-- **Moment-coefficient reindexing identity**: reindexes the Taylor-weighted central-moment sum
over `s ≤ 2q` and `m ≤ ⌊s / 2⌋` via `k = s - m`, splitting into the asymptotic main part `k ≤ q`
and the higher-order remainder `q < k ≤ 2q`. -/
theorem moment_coeff_reindexing_identity {R : Type*} [Field R] [CharZero R]
    (q : ℕ) (fDeriv : ℕ → R) (j x ninv : R) :
    ∑ s ∈ Finset.range (2 * q + 1),
        (fDeriv s / (s ! : R)) *
          ∑ m ∈ Finset.range (s / 2 + 1),
            (x ^ m / (m ! : R)) * ninv ^ (s - m) *
              (descPochhammer R (2 * m)).eval (s : R) *
              (descPochhammer R (s - 2 * m)).eval ((s : R) - m - j) =
      (∑ k ∈ Finset.range (q + 1),
        ninv ^ k * ∑ i ∈ Finset.range (k + 1),
          (fDeriv (k + i) / (i ! : R)) *
            ((descPochhammer R (k - i)).eval ((k : R) - j) / ((k - i)! : R)) * x ^ i) +
      ∑ k ∈ Finset.Ico (q + 1) (2 * q + 1),
        ninv ^ k * ∑ i ∈ Finset.range (2 * q - k + 1),
          (fDeriv (k + i) / (i ! : R)) *
            ((descPochhammer R (k - i)).eval ((k : R) - j) / ((k - i)! : R)) * x ^ i := by
  have hpull :
      ∑ s ∈ Finset.range (2 * q + 1),
          (fDeriv s / (s ! : R)) *
            ∑ m ∈ Finset.range (s / 2 + 1),
              (x ^ m / (m ! : R)) * ninv ^ (s - m) *
                (descPochhammer R (2 * m)).eval (s : R) *
                (descPochhammer R (s - 2 * m)).eval ((s : R) - m - j) =
        ∑ s ∈ Finset.range (2 * q + 1), ∑ m ∈ Finset.range (s / 2 + 1),
          ninv ^ (s - m) * ((fDeriv s / (m ! : R)) *
            ((descPochhammer R (s - 2 * m)).eval ((s : R) - m - j) / ((s - 2 * m)! : R)) *
              x ^ m) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hms : 2 * m ≤ s := by have := Finset.mem_range.mp hm; omega
    have hfac := descPochhammer_two_mul_div_factorial (R := R) hms
    calc (fDeriv s / (s ! : R)) * ((x ^ m / (m ! : R)) * ninv ^ (s - m) *
            (descPochhammer R (2 * m)).eval (s : R) *
            (descPochhammer R (s - 2 * m)).eval ((s : R) - m - j))
        = ninv ^ (s - m) * ((fDeriv s / (m ! : R)) *
            (((descPochhammer R (2 * m)).eval (s : R) / (s ! : R)) *
              (descPochhammer R (s - 2 * m)).eval ((s : R) - m - j)) * x ^ m) := by ring
      _ = _ := by rw [hfac]; ring
  rw [hpull, sum_double_range_div_two_reindex q]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + i - i = k by omega, show k + i - 2 * i = k - i by omega,
      show ((k + i : ℕ) : R) - (i : R) - j = (k : R) - j by push_cast; ring]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hkq : q + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hik : i ≤ 2 * q - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + i - i = k by omega, show k + i - 2 * i = k - i by omega,
      show ((k + i : ℕ) : R) - (i : R) - j = (k : R) - j by push_cast; ring]

/-- Rewrites the inner sum in `moment_coeff_reindexing_identity` in binomial-coefficient form
`(k!)⁻¹ * ∑ i ≤ k, C(k, i) * (k - j)_{(k - i)} * x^i * fDeriv (k + i)`. -/
theorem moment_coeff_inner_eq_choose_sum {R : Type*} [Field R] [CharZero R]
    (k : ℕ) (fDeriv : ℕ → R) (j x : R) :
    ∑ i ∈ Finset.range (k + 1),
        (fDeriv (k + i) / (i ! : R)) *
          ((descPochhammer R (k - i)).eval ((k : R) - j) / ((k - i)! : R)) * x ^ i =
      (k ! : R)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : R) * (descPochhammer R (k - i)).eval ((k : R) - j) * x ^ i *
          fDeriv (k + i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk_ne : (k ! : R) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hi_ne : (i ! : R) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hki_ne : ((k - i)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hch : (k.choose i : R) * (i ! : R) * ((k - i)! : R) = (k ! : R) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  field_simp [hk_ne, hi_ne, hki_ne]
  linear_combination
    -((descPochhammer R (k - i)).eval ((k : R) - j) * x ^ i * fDeriv (k + i)) * hch

/-- **Simultaneous-expansion shift identity**: reduces the `m`-th alternating difference of the
Leibniz expansion of `x^{k - j + l} f^{(k)}(x)` to `k_{(m)}` times the `(k - m)`-th sum. -/
theorem simultaneous_shift_coeff_identity {R : Type*} [CommRing R]
    (k m : ℕ) (j x : R) (fDeriv : ℕ → R) :
    ∑ l ∈ Finset.range (m + 1), (-1 : R) ^ (m - l) * (m.choose l : R) *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : R) *
          (descPochhammer R (k - i)).eval ((k : R) - j + l) * x ^ i * fDeriv (k + i) =
      if k < m then 0
      else (k.descFactorial m : R) * ∑ i ∈ Finset.range (k - m + 1), ((k - m).choose i : R) *
        (descPochhammer R (k - m - i)).eval ((k : R) - j) * x ^ i * fDeriv (k + i) := by
  have hswap :
      ∑ l ∈ Finset.range (m + 1), (-1 : R) ^ (m - l) * (m.choose l : R) *
          ∑ i ∈ Finset.range (k + 1), (k.choose i : R) *
            (descPochhammer R (k - i)).eval ((k : R) - j + l) * x ^ i * fDeriv (k + i) =
        ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * x ^ i * fDeriv (k + i)) *
          ∑ l ∈ Finset.range (m + 1), (-1 : R) ^ (m - l) * (m.choose l : R) *
            (descPochhammer R (k - i)).eval ((k : R) - j + l) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hswap]
  simp_rw [sum_choose_mul_neg_one_pow_descPochhammer ((k : R) - j) m]
  by_cases hkm : k < m
  · rw [ite_eq_left hkm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [descPochhammer_eval_natCast_of_lt (by omega : k - i < m), zero_mul, mul_zero]
  · rw [ite_eq_right hkm]
    have hmk : m ≤ k := Nat.le_of_not_lt hkm
    have hsub : Finset.range (k - m + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have htrunc :
        ∑ i ∈ Finset.range (k + 1),
            (k.choose i : R) * x ^ i * fDeriv (k + i) *
              ((descPochhammer R m).eval ((k - i : ℕ) : R) *
                (descPochhammer R (k - i - m)).eval ((k : R) - j)) =
          ∑ i ∈ Finset.range (k - m + 1),
            (k.choose i : R) * x ^ i * fDeriv (k + i) *
              ((descPochhammer R m).eval ((k - i : ℕ) : R) *
                (descPochhammer R (k - i - m)).eval ((k : R) - j)) := by
      refine (Finset.sum_subset hsub fun i hi hnot ↦ ?_).symm
      have hlt : k - i < m := by rw [Finset.mem_range] at hi hnot; omega
      rw [descPochhammer_eval_natCast_of_lt hlt, zero_mul, mul_zero]
    rw [htrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hikm : i ≤ k - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : k.choose i * (k - i).descFactorial m = k.descFactorial m * (k - m).choose i := by
      apply Nat.mul_left_cancel i.factorial_pos
      apply Nat.mul_left_cancel (k - m - i).factorial_pos
      have h1 : k.choose i * i ! * (k - i)! = k ! :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have h2 : (k - m).choose i * i ! * (k - m - i)! = (k - m)! :=
        Nat.choose_mul_factorial_mul_factorial hikm
      have h3 : (k - m - i)! * (k - i).descFactorial m = (k - i)! := by
        simpa [show k - i - m = k - m - i by omega] using
          Nat.factorial_mul_descFactorial (show m ≤ k - i by omega)
      have h4 : (k - m)! * k.descFactorial m = k ! :=
        Nat.factorial_mul_descFactorial hmk
      calc (k - m - i)! * (i ! * (k.choose i * (k - i).descFactorial m))
          = (k.choose i * i !) * ((k - m - i)! * (k - i).descFactorial m) := by ring
        _ = (k.choose i * i !) * (k - i)! := by rw [h3]
        _ = k ! := by rw [← h1]
        _ = (k - m)! * k.descFactorial m := h4.symm
        _ = ((k - m).choose i * i ! * (k - m - i)!) * k.descFactorial m := by rw [h2]
        _ = (k - m - i)! * (i ! * (k.descFactorial m * (k - m).choose i)) := by ring
    have hchR : (k.choose i : R) * ((k - i).descFactorial m : R) =
        (k.descFactorial m : R) * ((k - m).choose i : R) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hch
    rw [descPochhammer_eval_eq_descFactorial, show k - i - m = k - m - i by omega]
    calc ((k.choose i : R) * x ^ i * fDeriv (k + i)) *
          (((k - i).descFactorial m : R) *
            (descPochhammer R (k - m - i)).eval ((k : R) - j))
        = ((k.choose i : R) * ((k - i).descFactorial m : R)) *
            (descPochhammer R (k - m - i)).eval ((k : R) - j) * x ^ i * fDeriv (k + i) := by
          ring
      _ = _ := by rw [hchR]; ring

private lemma descPochhammer_eval_neg_natCast {R : Type*} [CommRing R] (m k : ℕ) :
    (descPochhammer R k).eval (-(m : R)) = (-1 : R) ^ k * (m.ascFactorial k : R) := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer R (-(m : R)) k
  rw [neg_neg, ascPochhammer_nat_eq_natCast_ascFactorial] at h
  have hmul := congrArg (fun t : R ↦ (-1 : R) ^ k * t) h
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hmul
  exact hmul.symm

private lemma factorial_mul_choose_mul_descPochhammer_neg {R : Type*} [CommRing R]
    (m q r : ℕ) (hq : q ≤ r) (hr : 1 ≤ r) :
    (q ! : R) * (m.choose q : R) * (descPochhammer R (r - q)).eval (-(m : R)) =
      (-1 : R) ^ (r - q) * (m : R) *
        (descPochhammer R (r - 1)).eval ((m : R) + r - 1 - q) := by
  have hnat_q : q ! * m.choose q = m.descFactorial q :=
    (Nat.descFactorial_eq_factorial_mul_choose m q).symm
  have hcast_q : (q ! : R) * (m.choose q : R) = (m.descFactorial q : R) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hnat_q
  rw [descPochhammer_eval_neg_natCast]
  calc (q ! : R) * (m.choose q : R) * ((-1 : R) ^ (r - q) * (m.ascFactorial (r - q) : R))
      = (-1 : R) ^ (r - q) * ((m.descFactorial q : R) * (m.ascFactorial (r - q) : R)) := by
          rw [hcast_q]; ring
    _ = (-1 : R) ^ (r - q) * (m : R) *
          (descPochhammer R (r - 1)).eval ((m : R) + r - 1 - q) := by
      rw [mul_assoc ((-1 : R) ^ (r - q))]
      congr 1
      by_cases hqm : q ≤ m
      · have hcast : (m : R) + r - 1 - q = ((m + r - 1 - q : ℕ) : R) := by
          rw [Nat.cast_sub (by omega : q ≤ m + r - 1),
            Nat.cast_sub (by omega : 1 ≤ m + r), Nat.cast_add]; ring
        rw [hcast, descPochhammer_eval_eq_descFactorial]
        have hnat : m.descFactorial q * m.ascFactorial (r - q) =
            m * (m + r - 1 - q).descFactorial (r - 1) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · have hq0 : q = 0 := by omega
            subst hq0
            rw [Nat.descFactorial_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_mul,
              show r = (r - 1) + 1 by omega, Nat.zero_ascFactorial]
          · rcases eq_or_lt_of_le hq with rfl | hqr
            · rw [Nat.sub_self, Nat.ascFactorial_zero, Nat.mul_one,
                show m + q - 1 - q = m - 1 by omega]
              have hs := Nat.succ_descFactorial_succ (m - 1) (q - 1)
              rwa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hr] at hs
            · have hasc : m.ascFactorial (r - q) =
                  m * (m + r - 1 - q).descFactorial (r - q - 1) := by
                have h1 : m.ascFactorial (r - q) = m * (m + 1).ascFactorial (r - q - 1) := by
                  rw [show r - q = (r - q - 1) + 1 by omega, Nat.ascFactorial_succ,
                    ← Nat.succ_ascFactorial]
                  simp [Nat.add_comm]
                have h2 : (m + 1).ascFactorial (r - q - 1) =
                    (m + r - 1 - q).descFactorial (r - q - 1) := by
                  rw [← Nat.add_descFactorial_eq_ascFactorial']
                  congr 1; omega
                rw [h1, h2]
              have hmul := Nat.descFactorial_mul_descFactorial (k := r - q - 1) (m := r - 1)
                (n := m + r - 1 - q) (by omega)
              have hsub : (m + r - 1 - q) - (r - q - 1) = m := by omega
              have hrem : (r - 1) - (r - q - 1) = q := by omega
              rw [hsub, hrem] at hmul
              rw [hasc, ← Nat.mul_assoc, Nat.mul_comm (m.descFactorial q) m, Nat.mul_assoc, hmul]
        simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hnat
      · have hmq : m < q := Nat.lt_of_not_ge hqm
        rw [Nat.descFactorial_of_lt hmq, Nat.cast_zero, zero_mul]
        rcases eq_or_lt_of_le hq with rfl | hqr
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · have hcast : (m : R) + q - 1 - q = ((m - 1 : ℕ) : R) := by
              rw [Nat.cast_sub hm]; push_cast; ring
            rw [hcast, descPochhammer_eval_natCast_of_lt (by omega : m - 1 < q - 1), mul_zero]
        · have hcast : (m : R) + r - 1 - q = ((m + r - 1 - q : ℕ) : R) := by
            rw [Nat.cast_sub (by omega : q ≤ m + r - 1),
              Nat.cast_sub (by omega : 1 ≤ m + r), Nat.cast_add]; ring
          rw [hcast, descPochhammer_eval_natCast_of_lt (by omega : m + r - 1 - q < r - 1),
            mul_zero]

private lemma choose_mul_descFactorial_split (k i₀ q : ℕ) (hik : q + i₀ ≤ k) :
    k.choose (q + i₀) * (q + i₀).descFactorial q = k.choose i₀ * (k - i₀).choose q * q ! := by
  apply Nat.mul_left_cancel i₀.factorial_pos
  apply Nat.mul_left_cancel (k - (q + i₀)).factorial_pos
  have h1 : k.choose (q + i₀) * (q + i₀)! * (k - (q + i₀))! = k ! :=
    Nat.choose_mul_factorial_mul_factorial hik
  have h2 : i₀ ! * (q + i₀).descFactorial q = (q + i₀)! := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right q i₀)
    rwa [Nat.add_sub_cancel_left] at h
  have h3 : (k - i₀).choose q * q ! * (k - i₀ - q)! = (k - i₀)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : k.choose i₀ * i₀ ! * (k - i₀)! = k ! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc (k - (q + i₀))! * (i₀ ! * (k.choose (q + i₀) * (q + i₀).descFactorial q))
      = k.choose (q + i₀) * (i₀ ! * (q + i₀).descFactorial q) * (k - (q + i₀))! := by ring
    _ = k.choose (q + i₀) * (q + i₀)! * (k - (q + i₀))! := by rw [h2]
    _ = k ! := h1
    _ = k.choose i₀ * i₀ ! * (k - i₀)! := h4.symm
    _ = k.choose i₀ * i₀ ! * ((k - i₀).choose q * q ! * (k - i₀ - q)!) := by rw [h3]
    _ = (k - (q + i₀))! * (i₀ ! * (k.choose i₀ * (k - i₀).choose q * q !)) := by
        rw [show k - i₀ - q = k - (q + i₀) by omega]; ring

private lemma simultaneous_diff_coeff_vandermonde {R : Type*} [CommRing R]
    (k m i : ℕ) (j : R) :
    ∑ l ∈ Finset.range (m + 1),
        (m.choose l : R) * ((k + l).choose i : R) *
          (descPochhammer R (m - l)).eval j *
          (descPochhammer R (k + l - i)).eval ((k : R) - j) =
      ∑ p ∈ Finset.range (i + 1),
        (k.choose p : R) * (m.choose (i - p) : R) *
          (descPochhammer R (k - p)).eval ((k : R) - j) *
          (descPochhammer R (m - (i - p))).eval (p : R) := by
  have hexp (l : ℕ) :
      (m.choose l : R) * ((k + l).choose i : R) *
          (descPochhammer R (m - l)).eval j *
          (descPochhammer R (k + l - i)).eval ((k : R) - j) =
        ∑ p ∈ Finset.range (i + 1),
          (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
            (descPochhammer R (m - l)).eval j *
            (descPochhammer R (k + l - i)).eval ((k : R) - j) := by
    have hadd : (k + l).choose i = ∑ p ∈ Finset.range (i + 1), l.choose p * k.choose (i - p) := by
      rw [Nat.add_comm k l, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦ l.choose p * k.choose q) i]
    have haddR : ((k + l).choose i : R) =
        ∑ p ∈ Finset.range (i + 1), (l.choose p : R) * (k.choose (i - p) : R) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hadd
    rw [haddR, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner (p : ℕ) :
      ∑ l ∈ Finset.range (m + 1),
          (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
            (descPochhammer R (m - l)).eval j *
            (descPochhammer R (k + l - i)).eval ((k : R) - j) =
        (k.choose (i - p) : R) * (m.choose p : R) *
          (descPochhammer R (k + p - i)).eval ((k : R) - j) *
          (descPochhammer R (m - p)).eval ((i : R) - p) := by
    by_cases hpm : m < p
    · rw [Nat.choose_eq_zero_of_lt hpm, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlp : l < p := by have := Finset.mem_range.mp hl; omega
      rw [Nat.choose_eq_zero_of_lt hlp, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul]
    · have hpm' : p ≤ m := Nat.le_of_not_lt hpm
      by_cases hik : k < i - p
      · have h0 : k.choose (i - p) = 0 := Nat.choose_eq_zero_of_lt hik
        rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
        exact Finset.sum_eq_zero fun l _ ↦ by simp only [mul_zero, zero_mul]
      · have hik' : i - p ≤ k := Nat.le_of_not_lt hik
        have hsub :
            ∑ l ∈ Finset.range (m + 1),
                (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
                  (descPochhammer R (m - l)).eval j *
                  (descPochhammer R (k + l - i)).eval ((k : R) - j) =
              ∑ l ∈ Finset.Ico p (m + 1),
                (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
                  (descPochhammer R (m - l)).eval j *
                  (descPochhammer R (k + l - i)).eval ((k : R) - j) := by
          refine (Finset.sum_subset (fun l hl ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2) ?_).symm
          intro l hl hnot
          have hlp : l < p := by
            have := Finset.mem_range.mp hl; rw [Finset.mem_Ico] at hnot; omega
          rw [Nat.choose_eq_zero_of_lt hlp, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul]
        have hbij :
            ∑ l ∈ Finset.Ico p (m + 1),
                (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
                  (descPochhammer R (m - l)).eval j *
                  (descPochhammer R (k + l - i)).eval ((k : R) - j) =
              ((k.choose (i - p) : R) * (m.choose p : R) *
                (descPochhammer R (k + p - i)).eval ((k : R) - j)) *
                ∑ u ∈ Finset.range (m - p + 1),
                  ((m - p).choose u : R) * (descPochhammer R (m - p - u)).eval j *
                    (descPochhammer R u).eval ((i : R) - p - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun l ↦ l - p) (fun u ↦ u + p) ?_ ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_Ico] at hl; exact Finset.mem_range.mpr (by omega)
          · intro u hu; rw [Finset.mem_range] at hu; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro l hl; rw [Finset.mem_Ico] at hl; omega
          · intro u _; omega
          · intro l hl
            rw [Finset.mem_Ico] at hl
            have hch : m.choose l * l.choose p = m.choose p * (m - p).choose (l - p) :=
              Nat.choose_mul hl.1
            have hchR : (m.choose l : R) * (l.choose p : R) =
                (m.choose p : R) * ((m - p).choose (l - p) : R) := by
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hch
            have hksub : k + l - i = (k + p - i) + (l - p) := by omega
            have hksub_cast : (k : R) - j - ((k + p - i : ℕ) : R) = (i : R) - p - j := by
              rw [Nat.cast_sub (by omega : i ≤ k + p)]; push_cast; ring
            rw [hksub, descPochhammer_add_eval, hksub_cast, show m - l = m - p - (l - p) by omega]
            calc (m.choose l : R) * (l.choose p : R) * (k.choose (i - p) : R) *
                  (descPochhammer R (m - p - (l - p))).eval j *
                  ((descPochhammer R (k + p - i)).eval ((k : R) - j) *
                    (descPochhammer R (l - p)).eval ((i : R) - p - j))
                = ((m.choose l : R) * (l.choose p : R)) * (k.choose (i - p) : R) *
                    (descPochhammer R (k + p - i)).eval ((k : R) - j) *
                    (descPochhammer R (m - p - (l - p))).eval j *
                    (descPochhammer R (l - p)).eval ((i : R) - p - j) := by ring
              _ = _ := by rw [hchR]; ring
        rw [hsub, hbij, ← Finset.sum_range_reflect _ (m - p + 1)]
        have hadd :
            ∑ u ∈ Finset.range (m - p + 1),
                ((m - p).choose (m - p + 1 - 1 - u) : R) *
                  (descPochhammer R (m - p - (m - p + 1 - 1 - u))).eval j *
                  (descPochhammer R (m - p + 1 - 1 - u)).eval ((i : R) - p - j) =
              ∑ u ∈ Finset.range (m - p + 1),
                ((m - p).choose u : R) * (descPochhammer R u).eval j *
                  (descPochhammer R (m - p - u)).eval ((i : R) - p - j) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hum : u ≤ m - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          rw [Nat.add_sub_cancel, Nat.sub_sub_self hum, Nat.choose_symm hum]
        rw [hadd, ← descPochhammer_eval_add_ring j ((i : R) - p - j) (m - p),
          show j + ((i : R) - p - j) = (i : R) - p by ring]
  simp_rw [hinner]
  rw [← Finset.sum_range_reflect _ (i + 1)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hpi, Nat.cast_sub hpi,
    show k + (i - p) - i = k - p by omega, show (i : R) - ((i : R) - p) = p by ring]

private lemma simultaneous_diff_coeff_reduce_q {R : Type*} [CommRing R]
    (k m i : ℕ) (j : R) (hmi : m ≤ i) (hi₀k : i - m ≤ k) :
    ∑ p ∈ Finset.range (i + 1),
        (k.choose p : R) * (m.choose (i - p) : R) *
          (descPochhammer R (k - p)).eval ((k : R) - j) *
          (descPochhammer R (m - (i - p))).eval (p : R) =
      (k.choose (i - m) : R) * ∑ q ∈ Finset.range (k - (i - m) + 1),
        ((k - (i - m)).choose q : R) * (q ! : R) * (m.choose q : R) *
          (descPochhammer R (k - (i - m) - q)).eval ((k : R) - j) := by
  set i₀ : ℕ := i - m
  have hsub1 :
      ∑ p ∈ Finset.range (i + 1),
          (k.choose p : R) * (m.choose (i - p) : R) *
            (descPochhammer R (k - p)).eval ((k : R) - j) *
            (descPochhammer R (m - (i - p))).eval (p : R) =
        ∑ p ∈ Finset.Ico i₀ (min (i + 1) (k + 1)),
          (k.choose p : R) * (m.choose (i - p) : R) *
            (descPochhammer R (k - p)).eval ((k : R) - j) *
            (descPochhammer R (m - (i - p))).eval (p : R) := by
    refine (Finset.sum_subset (fun p hp ↦ Finset.mem_range.mpr (lt_of_lt_of_le
      (Finset.mem_Ico.mp hp).2 (min_le_left _ _))) ?_).symm
    intro p hp hnot
    have hp_lt : p < i + 1 := Finset.mem_range.mp hp
    rw [Finset.mem_Ico] at hnot
    rcases lt_or_ge p i₀ with hpi₀ | hi₀p
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < i - p), Nat.cast_zero, mul_zero,
        zero_mul, zero_mul]
    · have hkp : k < p := by omega
      rw [Nat.choose_eq_zero_of_lt hkp, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
  have hbij_q :
      ∑ p ∈ Finset.Ico i₀ (min (i + 1) (k + 1)),
          (k.choose p : R) * (m.choose (i - p) : R) *
            (descPochhammer R (k - p)).eval ((k : R) - j) *
            (descPochhammer R (m - (i - p))).eval (p : R) =
        ∑ q ∈ Finset.range (min m (k - i₀) + 1),
          (k.choose i₀ : R) * ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
            (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) := by
    refine Finset.sum_nbij' (fun p ↦ p - i₀) (fun q ↦ q + i₀) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_Ico] at hp; exact Finset.mem_range.mpr (by omega)
    · intro q hq; rw [Finset.mem_range] at hq; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro p hp; rw [Finset.mem_Ico] at hp; omega
    · intro q _; omega
    · intro p hp
      rw [Finset.mem_Ico] at hp
      set q := p - i₀
      have hqm : q ≤ m := by omega
      have hqk : q + i₀ ≤ k := by omega
      have hp_eq : p = q + i₀ := (Nat.sub_add_cancel hp.1).symm
      have hm_sub : i - p = m - q := by omega
      have hsub_m : m - (i - p) = q := by omega
      have hpoch_q : (descPochhammer R (m - (i - p))).eval (p : R) =
          ((q + i₀).descFactorial q : R) := by
        rw [hsub_m, hp_eq, descPochhammer_eval_eq_descFactorial]
      have hch_split : (k.choose p : R) * ((q + i₀).descFactorial q : R) =
          (k.choose i₀ : R) * ((k - i₀).choose q : R) * (q ! : R) := by
        rw [hp_eq]
        simpa only [Nat.cast_mul] using
          congrArg (Nat.cast : ℕ → R) (choose_mul_descFactorial_split k i₀ q hqk)
      rw [hpoch_q, hm_sub, Nat.choose_symm hqm, show k - p = k - i₀ - q by omega]
      calc (k.choose p : R) * (m.choose q : R) *
            (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) *
            ((q + i₀).descFactorial q : R)
          = ((k.choose p : R) * ((q + i₀).descFactorial q : R)) * (m.choose q : R) *
              (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) := by ring
        _ = _ := by rw [hch_split]
  have hext_q :
      ∑ q ∈ Finset.range (min m (k - i₀) + 1),
          (k.choose i₀ : R) * ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
            (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) =
        (k.choose i₀ : R) * ∑ q ∈ Finset.range (k - i₀ + 1),
          ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
            (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right m (k - i₀))))
      fun q hq hnot ↦ ?_
    have hqm : m < q := by rw [Finset.mem_range] at hq hnot; omega
    rw [Nat.choose_eq_zero_of_lt hqm, Nat.cast_zero, mul_zero, zero_mul]
  rw [hsub1, hbij_q, hext_q]

/-- **Simultaneous-expansion coefficient identity**: proves the exact closed form for the
mixed binomial-Pochhammer sum `d(k, j, m, i)` arising when differentiating `c_{k, j}(f, x)`
`m` times, vanishing for `i < m` and equaling `C(k, i - m) * (k + m - j)_{(k + m - i)}`
for `m ≤ i`. -/
theorem simultaneous_diff_coeff_identity {R : Type*} [CommRing R] (k m i : ℕ) (j : R) :
    ∑ l ∈ Finset.range (m + 1),
        (m.choose l : R) * ((k + l).choose i : R) *
          (descPochhammer R (m - l)).eval j *
          (descPochhammer R (k + l - i)).eval ((k : R) - j) =
      if i < m then 0
      else (k.choose (i - m) : R) *
        (descPochhammer R (k + m - i)).eval ((k : R) + m - j) := by
  rw [simultaneous_diff_coeff_vandermonde]
  by_cases him : i < m
  · rw [ite_eq_left him]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [descPochhammer_eval_natCast_of_lt (by omega : p < m - (i - p)), mul_zero]
  · rw [ite_eq_right him]
    have hmi : m ≤ i := Nat.le_of_not_lt him
    set i₀ : ℕ := i - m
    by_cases hi₀k : k < i₀
    · rw [Nat.choose_eq_zero_of_lt hi₀k, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases lt_or_ge p i₀ with hpi₀ | hi₀p
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < i - p), Nat.cast_zero, mul_zero, zero_mul,
          zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < p), Nat.cast_zero, zero_mul, zero_mul,
          zero_mul]
    · have hi₀k' : i₀ ≤ k := Nat.le_of_not_lt hi₀k
      rw [simultaneous_diff_coeff_reduce_q k m i j hmi hi₀k', show k + m - i = k - i₀ by omega]
      congr 1
      have hexp_mu :
          ∑ q ∈ Finset.range (k - i₀ + 1),
              ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
                (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) =
            ∑ μ ∈ Finset.range (k - i₀ + 1),
              ((descPochhammer R μ).eval ((k : R) + m - j) * ((k - i₀).choose μ : R)) *
                ∑ q ∈ Finset.range (k - i₀ - μ + 1),
                  ((k - i₀ - μ).choose q : R) * (q ! : R) * (m.choose q : R) *
                    (descPochhammer R (k - i₀ - μ - q)).eval (-(m : R)) := by
        have hstep (q : ℕ) (hq : q ∈ Finset.range (k - i₀ + 1)) :
            ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
                (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) =
              ∑ μ ∈ Finset.range (k - i₀ + 1),
                ((descPochhammer R μ).eval ((k : R) + m - j) * ((k - i₀).choose μ : R)) *
                  (((k - i₀ - μ).choose q : R) * (q ! : R) * (m.choose q : R) *
                    (descPochhammer R (k - i₀ - μ - q)).eval (-(m : R))) := by
          have hqle : q ≤ k - i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hvan_mu :
              (descPochhammer R (k - i₀ - q)).eval ((k : R) - j) =
                ∑ μ ∈ Finset.range (k - i₀ + 1),
                  ((k - i₀ - q).choose μ : R) * (descPochhammer R μ).eval ((k : R) + m - j) *
                    (descPochhammer R (k - i₀ - q - μ)).eval (-(m : R)) := by
            rw [show (k : R) - j = ((k : R) + m - j) + (-(m : R)) by ring,
              descPochhammer_eval_add_ring]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun μ _ hnot ↦ ?_
            have hlt : k - i₀ - q < μ := by rw [Finset.mem_range] at hnot; omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
          rw [hvan_mu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          have hμle : μ ≤ k - i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
          by_cases hqμ : q + μ ≤ k - i₀
          · have hch : (k - i₀).choose q * (k - i₀ - q).choose μ =
                (k - i₀).choose μ * (k - i₀ - μ).choose q := by
              have hA := Nat.choose_mul (n := k - i₀) (k := q + μ) (s := q) (by omega)
              have hB := Nat.choose_mul (n := k - i₀) (k := q + μ) (s := μ) (by omega)
              rw [Nat.add_sub_cancel_left] at hA
              rw [Nat.add_sub_cancel_right] at hB
              rw [Nat.choose_symm_add (a := q) (b := μ)] at hA
              rw [hA] at hB
              exact hB
            have hchR : ((k - i₀).choose q : R) * ((k - i₀ - q).choose μ : R) =
                ((k - i₀).choose μ : R) * ((k - i₀ - μ).choose q : R) := by
              simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hch
            rw [show k - i₀ - q - μ = k - i₀ - μ - q by omega]
            calc ((k - i₀).choose q : R) * (q ! : R) * (m.choose q : R) *
                  (((k - i₀ - q).choose μ : R) * (descPochhammer R μ).eval ((k : R) + m - j) *
                    (descPochhammer R (k - i₀ - μ - q)).eval (-(m : R)))
                = (((k - i₀).choose q : R) * ((k - i₀ - q).choose μ : R)) *
                    (descPochhammer R μ).eval ((k : R) + m - j) * (q ! : R) * (m.choose q : R) *
                    (descPochhammer R (k - i₀ - μ - q)).eval (-(m : R)) := by ring
              _ = _ := by rw [hchR]; ring
          · have h1 : (k - i₀ - q).choose μ = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h2 : (k - i₀ - μ).choose q = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [h1, h2]; simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hμle : μ ≤ k - i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun q _ hnot ↦ ?_).symm
        have hlt : k - i₀ - μ < q := by rw [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
      rw [hexp_mu, Finset.sum_eq_single (k - i₀)]
      · simp
      · intro μ hμ hne
        have hμlt : μ < k - i₀ := by
          have := Finset.mem_range.mp hμ; exact lt_of_le_of_ne (Nat.lt_succ_iff.mp this) hne
        set r := k - i₀ - μ
        have hr1 : 1 ≤ r := by omega
        have hqsum :
            ∑ q ∈ Finset.range (r + 1),
                (r.choose q : R) * (q ! : R) * (m.choose q : R) *
                  (descPochhammer R (r - q)).eval (-(m : R)) =
              ((-1 : R) ^ r * (m : R)) *
                ∑ q ∈ Finset.range (r + 1),
                  (-1 : R) ^ q * (r.choose q : R) *
                    (descPochhammer R (r - 1)).eval (((m : R) + r - 1) - q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hfac := factorial_mul_choose_mul_descPochhammer_neg (R := R) m q r hqr hr1
          have hsign : (-1 : R) ^ r * (-1 : R) ^ q = (-1 : R) ^ (r - q) := by
            have hpow : (-1 : R) ^ (r - q) * (-1 : R) ^ q = (-1 : R) ^ r := by
              rw [← pow_add, Nat.sub_add_cancel hqr]
            have hsq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by rw [← mul_pow]; norm_num
            calc (-1 : R) ^ r * (-1 : R) ^ q
                = ((-1 : R) ^ (r - q) * (-1 : R) ^ q) * (-1 : R) ^ q := by rw [hpow]
              _ = (-1 : R) ^ (r - q) * ((-1 : R) ^ q * (-1 : R) ^ q) := by ring
              _ = (-1 : R) ^ (r - q) := by rw [hsq, mul_one]
          calc (r.choose q : R) * (q ! : R) * (m.choose q : R) *
                (descPochhammer R (r - q)).eval (-(m : R))
              = (r.choose q : R) * ((q ! : R) * (m.choose q : R) *
                  (descPochhammer R (r - q)).eval (-(m : R))) := by ring
            _ = (r.choose q : R) * ((-1 : R) ^ (r - q) * (m : R) *
                  (descPochhammer R (r - 1)).eval ((m : R) + r - 1 - q)) := by rw [hfac]
            _ = ((-1 : R) ^ r * (m : R)) * ((-1 : R) ^ q * (r.choose q : R) *
                  (descPochhammer R (r - 1)).eval (((m : R) + r - 1) - q)) := by
                rw [← hsign]; ring
        rw [hqsum, sum_neg_one_pow_choose_mul_descPochhammer ((m : R) + r - 1) r (r - 1),
          descPochhammer_eval_natCast_of_lt (by omega : r - 1 < r), zero_mul, mul_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

end MomentIdentities

/-! ### 3. Terminating `₂F₀` and Kummer / Tricomi Polynomial Continuation -/

section KummerUPoly

/-- The terminating generalized hypergeometric polynomial `₂F₀(a₁, a₂; ; z)` truncated at
degree `m`, defined via `Hypergeometric.terminatingGeneralized`. -/
noncomputable def terminating2F0 {K : Type*} [Field K] (m : ℕ) (a₁ a₂ z : K) : K :=
  Hypergeometric.terminatingGeneralized m ![a₁, a₂] Fin.elim0 z

/-- Definitional expansion of `terminating2F0`. -/
theorem terminating2F0_def {K : Type*} [Field K] (m : ℕ) (a₁ a₂ z : K) :
    terminating2F0 m a₁ a₂ z = Hypergeometric.terminatingGeneralized m ![a₁, a₂] Fin.elim0 z :=
  rfl

/-- Explicit finite-sum formula for `terminating2F0`. -/
theorem terminating2F0_eq_sum {K : Type*} [Field K] (m : ℕ) (a₁ a₂ z : K) :
    terminating2F0 m a₁ a₂ z =
      ∑ r ∈ Finset.range (m + 1),
        ((ascPochhammer K r).eval a₁ * (ascPochhammer K r).eval a₂ * z ^ r) / (r ! : K) := by
  rw [terminating2F0_def, Hypergeometric.terminatingGeneralized_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Degree-`0` evaluation `terminating2F0 0 a₁ a₂ z = 1`. -/
@[simp, grind =]
theorem terminating2F0_zero {K : Type*} [Field K] (a₁ a₂ z : K) :
    terminating2F0 0 a₁ a₂ z = 1 :=
  Hypergeometric.terminatingGeneralized_zero _ _ _

/-- Origin evaluation `terminating2F0 m a₁ a₂ 0 = 1`. -/
@[simp, grind =]
theorem terminating2F0_zero_arg {K : Type*} [Field K] (m : ℕ) (a₁ a₂ : K) :
    terminating2F0 m a₁ a₂ 0 = 1 :=
  Hypergeometric.terminatingGeneralized_zero_arg _ _ _

/-- Upper-parameter symmetry `terminating2F0 m a₁ a₂ z = terminating2F0 m a₂ a₁ z`. -/
theorem terminating2F0_comm {K : Type*} [Field K] (m : ℕ) (a₁ a₂ z : K) :
    terminating2F0 m a₁ a₂ z = terminating2F0 m a₂ a₁ z := by
  rw [terminating2F0_def, terminating2F0_def]
  have hswap : (![a₂, a₁] : Fin 2 → K) = ![a₁, a₂] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, Hypergeometric.terminatingGeneralized_comp_perm_upper]

/-- Field homomorphisms commute with `terminating2F0`. -/
theorem map_terminating2F0 {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (a₁ a₂ z : K) :
    f (terminating2F0 m a₁ a₂ z) = terminating2F0 m (f a₁) (f a₂) (f z) := by
  rw [terminating2F0_def, terminating2F0_def, Hypergeometric.map_terminatingGeneralized]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; exact Fin.elim0 j

/-- Polynomial continuation of Tricomi's confluent hypergeometric function `U(-m, b, z)` at
nonpositive integer first parameter `a = -m`, defined on all `b, z : ℂ` by
`∑ r ≤ m, C(m, r) * (1 - m - b)_r * z^(m - r)`. -/
noncomputable def kummerUPoly (m : ℕ) (b z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (m + 1),
    (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - b) * z ^ (m - r)

/-- Definitional expansion of `kummerUPoly`. -/
theorem kummerUPoly_def (m : ℕ) (b z : ℂ) :
    kummerUPoly m b z =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - b) * z ^ (m - r) :=
  rfl

/-- Initial value `kummerUPoly 0 b z = 1`. -/
@[simp, grind =]
theorem kummerUPoly_zero (b z : ℂ) : kummerUPoly 0 b z = 1 := by
  simp [kummerUPoly_def]

/-- Degree-`1` value `kummerUPoly 1 b z = z - b`. -/
theorem kummerUPoly_one (b z : ℂ) : kummerUPoly 1 b z = z - b := by
  rw [kummerUPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp; ring

/-- Origin evaluation `kummerUPoly m b 0 = (-1)^m * (b)_m`. -/
theorem kummerUPoly_eval_zero (m : ℕ) (b : ℂ) :
    kummerUPoly m b 0 = (-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval b := by
  rw [kummerUPoly_def, Finset.sum_eq_single m]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    have heq : 1 - (m : ℂ) - b = -(b + m - 1) := by ring
    rw [heq, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
      show b + (m : ℂ) - 1 - m + 1 = b by ring]
  · intro r hr hrm
    have hm : m - r ≠ 0 := by have := Finset.mem_range.mp hr; omega
    rw [zero_pow hm, mul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

private lemma kummerUPoly_hasDerivAt_succ (m : ℕ) (b z : ℂ) :
    HasDerivAt (kummerUPoly (m + 1) b) (((m + 1 : ℕ) : ℂ) * kummerUPoly m (b + 1) z) z := by
  have hfun : kummerUPoly (m + 1) b = fun w ↦ ∑ r ∈ Finset.range (m + 2),
      ((m + 1).choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - ((m + 1 : ℕ) : ℂ) - b) *
        w ^ (m + 1 - r) :=
    funext fun w ↦ kummerUPoly_def (m + 1) b w
  rw [hfun]
  have hsum : HasDerivAt (fun w ↦ ∑ r ∈ Finset.range (m + 2),
      ((m + 1).choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - ((m + 1 : ℕ) : ℂ) - b) *
        w ^ (m + 1 - r))
      (∑ r ∈ Finset.range (m + 2),
        ((m + 1).choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - ((m + 1 : ℕ) : ℂ) - b) *
          (((m + 1 - r : ℕ) : ℂ) * z ^ (m + 1 - r - 1))) z :=
    HasDerivAt.fun_sum fun r _ ↦ ((hasDerivAt_pow (m + 1 - r) z).const_mul _)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    kummerUPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hch_nat : (m + 1).choose r * (m + 1 - r) = (m + 1) * m.choose r := by
    rw [← Nat.choose_mul_succ_eq m r, mul_comm]
  have hch : ((m + 1).choose r : ℂ) * ((m + 1 - r : ℕ) : ℂ) =
      ((m + 1 : ℕ) : ℂ) * (m.choose r : ℂ) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℂ) hch_nat
  rw [show m + 1 - r - 1 = m - r by omega,
    show 1 - ((m + 1 : ℕ) : ℂ) - b = 1 - (m : ℂ) - (b + 1) by push_cast; ring]
  calc ((m + 1).choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) *
        (((m + 1 - r : ℕ) : ℂ) * z ^ (m - r))
      = (((m + 1).choose r : ℂ) * ((m + 1 - r : ℕ) : ℂ)) *
          (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) * z ^ (m - r) := by ring
    _ = _ := by rw [hch]; ring

/-- Analytic derivative of `kummerUPoly m b` in `HasDerivAt` form:
`d/dz kummerUPoly m b z = m * kummerUPoly (m - 1) (b + 1) z`. -/
theorem hasDerivAt_kummerUPoly (m : ℕ) (b z : ℂ) :
    HasDerivAt (kummerUPoly m b) ((m : ℂ) * kummerUPoly (m - 1) (b + 1) z) z := by
  cases m with
  | zero =>
    have hfun : kummerUPoly 0 b = fun _ ↦ (1 : ℂ) := funext fun w ↦ kummerUPoly_zero b w
    rw [hfun]; simp [hasDerivAt_const]
  | succ m =>
    simpa [Nat.add_sub_cancel] using kummerUPoly_hasDerivAt_succ m b z

/-- Derivative formula `deriv (kummerUPoly m b) z = m * kummerUPoly (m - 1) (b + 1) z`. -/
theorem deriv_kummerUPoly (m : ℕ) (b z : ℂ) :
    deriv (kummerUPoly m b) z = (m : ℂ) * kummerUPoly (m - 1) (b + 1) z :=
  (hasDerivAt_kummerUPoly m b z).deriv

private lemma hasDerivAt_kummerUPoly_termwise (m : ℕ) (b z : ℂ) :
    deriv (kummerUPoly m b) z =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - b) *
          (((m - r : ℕ) : ℂ) * z ^ (m - r - 1)) := by
  have hfun : kummerUPoly m b = fun w ↦ ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - b) * w ^ (m - r) :=
    funext fun w ↦ kummerUPoly_def m b w
  rw [hfun]
  exact (HasDerivAt.fun_sum fun r _ ↦ ((hasDerivAt_pow (m - r) z).const_mul _)).deriv

private lemma kummerUPoly_ladder_eq_zero (m : ℕ) (b z : ℂ) :
    z * deriv (kummerUPoly m (b + 1)) z + (b - z) * kummerUPoly m (b + 1) z +
      kummerUPoly (m + 1) b z = 0 := by
  rw [hasDerivAt_kummerUPoly_termwise m (b + 1) z, kummerUPoly_def m (b + 1) z,
    kummerUPoly_def (m + 1) b z]
  have h1 :
      z * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) *
            (((m - r : ℕ) : ℂ) * z ^ (m - r - 1)) +
        b * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) * z ^ (m - r) =
        -∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) * z ^ (m - r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hzpow : z * ((m - r : ℕ) : ℂ) * z ^ (m - r - 1) = ((m - r : ℕ) : ℂ) * z ^ (m - r) := by
      rcases eq_or_lt_of_le hrm with rfl | hlt
      · simp
      · have hpow_eq : z * z ^ (m - r - 1) = z ^ (m - r) := by
          rw [← pow_succ', show (m - r - 1) + 1 = m - r by omega]
        rw [← hpow_eq]; ring
    have hcoeff : 1 - (m : ℂ) - (b + 1) = -(m : ℂ) - b := by ring
    have hstep : (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) =
        (ascPochhammer ℂ r).eval (-(m : ℂ) - b) * (-(m : ℂ) - b + r) :=
      ascPochhammer_succ_eval r _
    have hcast : ((m - r : ℕ) : ℂ) + b = -(-(m : ℂ) - b + r) := by
      rw [Nat.cast_sub hrm]; ring
    rw [hcoeff]
    calc z * ((m.choose r : ℂ) * (ascPochhammer ℂ r).eval (-(m : ℂ) - b) *
            (((m - r : ℕ) : ℂ) * z ^ (m - r - 1))) +
          b * ((m.choose r : ℂ) * (ascPochhammer ℂ r).eval (-(m : ℂ) - b) * z ^ (m - r))
        = (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (-(m : ℂ) - b) *
            (z * ((m - r : ℕ) : ℂ) * z ^ (m - r - 1) + b * z ^ (m - r)) := by ring
      _ = (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (-(m : ℂ) - b) *
            (((m - r : ℕ) : ℂ) + b) * z ^ (m - r) := by rw [hzpow]; ring
      _ = -((m.choose r : ℂ) * (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) * z ^ (m - r)) := by
          rw [hcast, hstep]; ring
  have h2 :
      z * ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) * z ^ (m - r) =
        z ^ (m + 1) + ∑ r ∈ Finset.range (m + 1),
          (m.choose (r + 1) : ℂ) * (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) *
            z ^ (m - r) := by
    rw [Finset.sum_range_succ (fun r ↦ (m.choose (r + 1) : ℂ) *
        (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) * z ^ (m - r)) m,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero,
      Finset.mul_sum, Finset.sum_range_succ' (fun r ↦ z * ((m.choose r : ℂ) *
        (ascPochhammer ℂ r).eval (1 - (m : ℂ) - (b + 1)) * z ^ (m - r))) m]
    simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, one_mul,
      Nat.sub_zero, ← pow_succ', add_comm (z ^ (m + 1))]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    rw [show m - r = (m - (r + 1)) + 1 by omega, pow_succ,
      show 1 - (m : ℂ) - (b + 1) = -(m : ℂ) - b by ring]
    ring
  have h3 :
      ∑ r ∈ Finset.range (m + 2),
          ((m + 1).choose r : ℂ) * (ascPochhammer ℂ r).eval (1 - ((m + 1 : ℕ) : ℂ) - b) *
            z ^ (m + 1 - r) =
        (z ^ (m + 1) + ∑ r ∈ Finset.range (m + 1),
          (m.choose (r + 1) : ℂ) * (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) *
            z ^ (m - r)) +
          ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℂ) * (ascPochhammer ℂ (r + 1)).eval (-(m : ℂ) - b) * z ^ (m - r) := by
    have hcast_m : 1 - ((m + 1 : ℕ) : ℂ) - b = -(m : ℂ) - b := by push_cast; ring
    simp_rw [hcast_m]
    rw [Finset.sum_range_succ' (fun r ↦ ((m + 1).choose r : ℂ) *
        (ascPochhammer ℂ r).eval (-(m : ℂ) - b) * z ^ (m + 1 - r)) (m + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, ascPochhammer_zero, eval_one, one_mul,
      Nat.sub_zero, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [sub_mul]
  linear_combination h1 - h2 + h3

/-- **Kummer's confluent differential equation for `kummerUPoly`**: for every `m : ℕ` and
`b, z : ℂ`, `z * U''(z) + (b - z) * U'(z) + m * U(z) = 0`. -/
theorem kummerUPoly_ode (m : ℕ) (b z : ℂ) :
    z * deriv (deriv (kummerUPoly m b)) z + (b - z) * deriv (kummerUPoly m b) z +
      (m : ℂ) * kummerUPoly m b z = 0 := by
  cases m with
  | zero =>
    have hfun : kummerUPoly 0 b = fun _ ↦ (1 : ℂ) := funext fun w ↦ kummerUPoly_zero b w
    rw [hfun]; simp
  | succ m =>
    have hd1 : deriv (kummerUPoly (m + 1) b) =
        fun w ↦ ((m + 1 : ℕ) : ℂ) * kummerUPoly m (b + 1) w :=
      funext fun w ↦ deriv_kummerUPoly (m + 1) b w
    have hd2 : deriv (deriv (kummerUPoly (m + 1) b)) z =
        ((m + 1 : ℕ) : ℂ) * deriv (kummerUPoly m (b + 1)) z := by
      rw [hd1, deriv_const_mul _ (hasDerivAt_kummerUPoly m (b + 1) z).differentiableAt]
    rw [hd2, deriv_kummerUPoly (m + 1) b z]
    push_cast
    linear_combination ((m : ℂ) + 1) * kummerUPoly_ladder_eq_zero m b z

/-- **A&S (13.1.10) transformation for terminating `₂F₀` and `kummerUPoly`**: for `m : ℕ`,
`c : ℂ`, and `z ≠ 0`,
`terminating2F0 m (-m) c (z⁻¹) = (-z)^(-m) * kummerUPoly m (1 - m - c) (-z)`. -/
theorem terminating2F0_neg_nat_eq_kummerUPoly (m : ℕ) (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    terminating2F0 m (-(m : ℂ)) c (z⁻¹) =
      (-z) ^ (-(m : ℤ)) * kummerUPoly m (1 - (m : ℂ) - c) (-z) := by
  rw [terminating2F0_eq_sum, kummerUPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hneg : (-z) ^ (-(m : ℤ)) * (-z) ^ (m - r) = (-1 : ℂ) ^ r * (z⁻¹) ^ r := by
    have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [← zpow_natCast (-z) (m - r), ← zpow_add₀ hnz,
      show -(m : ℤ) + ((m - r : ℕ) : ℤ) = -(r : ℤ) by omega,
      zpow_neg, zpow_natCast, ← inv_pow, inv_neg, neg_eq_neg_one_mul (z⁻¹), mul_pow]
  have hch : (ascPochhammer ℂ r).eval (-(m : ℂ)) / (r ! : ℂ) =
      (-1 : ℂ) ^ r * (m.choose r : ℂ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, mul_div_assoc,
      ← Nat.cast_choose_eq_descPochhammer_div ℂ m r]
  have h1 : 1 - (m : ℂ) - (1 - (m : ℂ) - c) = c := by ring
  rw [h1, mul_div_right_comm _ (z⁻¹ ^ r), mul_div_right_comm _ ((ascPochhammer ℂ r).eval c), hch]
  calc (-1 : ℂ) ^ r * (m.choose r : ℂ) * (ascPochhammer ℂ r).eval c * (z⁻¹) ^ r
      = (m.choose r : ℂ) * (ascPochhammer ℂ r).eval c * ((-1 : ℂ) ^ r * (z⁻¹) ^ r) := by ring
    _ = (m.choose r : ℂ) * (ascPochhammer ℂ r).eval c *
          ((-z) ^ (-(m : ℤ)) * (-z) ^ (m - r)) := by rw [← hneg]
    _ = (-z) ^ (-(m : ℤ)) *
          ((m.choose r : ℂ) * (ascPochhammer ℂ r).eval c * (-z) ^ (m - r)) := by ring

/-- **Cobounded large-argument asymptotic of `kummerUPoly`**:
`z ^ (-m) * kummerUPoly m b z → 1` along `Bornology.cobounded ℂ`. -/
theorem tendsto_zpow_mul_kummerUPoly (m : ℕ) (b : ℂ) :
    Tendsto (fun z : ℂ ↦ z ^ (-(m : ℤ)) * kummerUPoly m b z) (cobounded ℂ) (𝓝 1) := by
  have hev : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.mp hz
  have heq : (fun z : ℂ ↦ z ^ (-(m : ℤ)) * kummerUPoly m b z) =ᶠ[cobounded ℂ]
      fun z : ℂ ↦ terminating2F0 m (-(m : ℂ)) (1 - (m : ℂ) - b) ((-z)⁻¹) := by
    filter_upwards [hev] with z hz
    have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    have h := terminating2F0_neg_nat_eq_kummerUPoly m (1 - (m : ℂ) - b) hnz
    simpa [neg_neg, show 1 - (m : ℂ) - (1 - (m : ℂ) - b) = b by ring] using h.symm
  refine Tendsto.congr' heq.symm ?_
  have hinv : Tendsto (fun z : ℂ ↦ (-z)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp tendsto_neg_cobounded
  have hcont : Continuous (fun w : ℂ ↦ terminating2F0 m (-(m : ℂ)) (1 - (m : ℂ) - b) w) := by
    simp_rw [terminating2F0_eq_sum]
    fun_prop
  simpa [Function.comp_def, terminating2F0_zero_arg] using (hcont.tendsto 0).comp hinv

/-- Real polynomial continuation of Tricomi's confluent hypergeometric function `U(-m, b, x)` at
nonpositive integer first parameter `a = -m`, covering negative real arguments `x = -n * t`. -/
noncomputable def kummerUPolyReal (m : ℕ) (b x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    (m.choose r : ℝ) * (ascPochhammer ℝ r).eval (1 - (m : ℝ) - b) * x ^ (m - r)

/-- Definitional expansion of `kummerUPolyReal`. -/
theorem kummerUPolyReal_def (m : ℕ) (b x : ℝ) :
    kummerUPolyReal m b x =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) * (ascPochhammer ℝ r).eval (1 - (m : ℝ) - b) * x ^ (m - r) :=
  rfl

/-- Initial value `kummerUPolyReal 0 b x = 1`. -/
@[simp, grind =]
theorem kummerUPolyReal_zero (b x : ℝ) : kummerUPolyReal 0 b x = 1 := by
  simp [kummerUPolyReal_def]

/-- Degree-`1` value `kummerUPolyReal 1 b x = x - b`. -/
theorem kummerUPolyReal_one (b x : ℝ) : kummerUPolyReal 1 b x = x - b := by
  rw [kummerUPolyReal_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp; ring

private lemma ofReal_ascPochhammer_eval (r : ℕ) (a : ℝ) :
    (((ascPochhammer ℝ r).eval a : ℝ) : ℂ) = (ascPochhammer ℂ r).eval (a : ℂ) := by
  induction r with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Complexification of `kummerUPolyReal`: `(kummerUPolyReal m b x : ℂ) = kummerUPoly m b x`. -/
@[norm_cast]
theorem ofReal_kummerUPolyReal (m : ℕ) (b x : ℝ) :
    (kummerUPolyReal m b x : ℂ) = kummerUPoly m (b : ℂ) (x : ℂ) := by
  rw [kummerUPolyReal_def, kummerUPoly_def]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ofReal_ascPochhammer_eval, Complex.ofReal_sub, Complex.ofReal_one]

/-- Origin evaluation `kummerUPolyReal m b 0 = (-1)^m * (b)_m`. -/
theorem kummerUPolyReal_eval_zero (m : ℕ) (b : ℝ) :
    kummerUPolyReal m b 0 = (-1 : ℝ) ^ m * (ascPochhammer ℝ m).eval b := by
  apply Complex.ofReal_injective
  rw [ofReal_kummerUPolyReal, Complex.ofReal_zero, kummerUPoly_eval_zero]
  push_cast
  rw [ofReal_ascPochhammer_eval]

/-- Analytic derivative of `kummerUPolyReal m b` in `HasDerivAt` form:
`d/dx kummerUPolyReal m b x = m * kummerUPolyReal (m - 1) (b + 1) x`. -/
theorem hasDerivAt_kummerUPolyReal (m : ℕ) (b x : ℝ) :
    HasDerivAt (kummerUPolyReal m b) ((m : ℝ) * kummerUPolyReal (m - 1) (b + 1) x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ kummerUPoly m (b : ℂ) (t : ℂ))
      ((m : ℂ) * kummerUPoly (m - 1) ((b : ℂ) + 1) (x : ℂ)) x := by
    simpa [mul_one] using (hasDerivAt_kummerUPoly m (b : ℂ) (x : ℂ)).comp_ofReal
  have hre : HasDerivAt (fun t : ℝ ↦ (kummerUPoly m (b : ℂ) (t : ℂ)).re)
      (((m : ℂ) * kummerUPoly (m - 1) ((b : ℂ) + 1) (x : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  have hfun : (fun t : ℝ ↦ (kummerUPoly m (b : ℂ) (t : ℂ)).re) = kummerUPolyReal m b := by
    ext t; rw [← ofReal_kummerUPolyReal, Complex.ofReal_re]
  rw [hfun] at hre
  refine hre.congr_deriv ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← ofReal_kummerUPolyReal,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Derivative formula `deriv (kummerUPolyReal m b) x = m * kummerUPolyReal (m - 1) (b + 1) x`. -/
theorem deriv_kummerUPolyReal (m : ℕ) (b x : ℝ) :
    deriv (kummerUPolyReal m b) x = (m : ℝ) * kummerUPolyReal (m - 1) (b + 1) x :=
  (hasDerivAt_kummerUPolyReal m b x).deriv

/-- **Kummer's confluent differential equation on `ℝ`** for `kummerUPolyReal`: for every
`m : ℕ` and `b, x : ℝ`, `x * U''(x) + (b - x) * U'(x) + m * U(x) = 0`. -/
theorem kummerUPolyReal_ode (m : ℕ) (b x : ℝ) :
    x * deriv (deriv (kummerUPolyReal m b)) x + (b - x) * deriv (kummerUPolyReal m b) x +
      (m : ℝ) * kummerUPolyReal m b x = 0 := by
  have hd1 : deriv (kummerUPolyReal m b) =
      fun w ↦ (m : ℝ) * kummerUPolyReal (m - 1) (b + 1) w :=
    funext fun w ↦ deriv_kummerUPolyReal m b w
  have hd2 : deriv (deriv (kummerUPolyReal m b)) x =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * kummerUPolyReal (m - 1 - 1) (b + 1 + 1) x := by
    rw [hd1, deriv_const_mul _ (hasDerivAt_kummerUPolyReal (m - 1) (b + 1) x).differentiableAt,
      deriv_kummerUPolyReal]
    ring
  have hd1C : deriv (kummerUPoly m (b : ℂ)) (x : ℂ) =
      (m : ℂ) * kummerUPoly (m - 1) ((b : ℂ) + 1) (x : ℂ) :=
    deriv_kummerUPoly m (b : ℂ) (x : ℂ)
  have hd2C : deriv (deriv (kummerUPoly m (b : ℂ))) (x : ℂ) =
      (m : ℂ) * ((m - 1 : ℕ) : ℂ) * kummerUPoly (m - 1 - 1) ((b : ℂ) + 1 + 1) (x : ℂ) := by
    rw [funext (deriv_kummerUPoly m (b : ℂ)),
      deriv_const_mul _ (hasDerivAt_kummerUPoly (m - 1) ((b : ℂ) + 1) (x : ℂ)).differentiableAt,
      deriv_kummerUPoly]
    ring
  have hodeC := kummerUPoly_ode m (b : ℂ) (x : ℂ)
  rw [hd2C, hd1C] at hodeC
  rw [hd2, deriv_kummerUPolyReal]
  apply Complex.ofReal_injective
  push_cast
  exact hodeC

/-- **Cobounded large-argument asymptotic of `kummerUPolyReal`**:
`x ^ (-m) * kummerUPolyReal m b x → 1` along `Bornology.cobounded ℝ`. -/
theorem tendsto_zpow_mul_kummerUPolyReal (m : ℕ) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(m : ℤ)) * kummerUPolyReal m b x) (cobounded ℝ) (𝓝 1) := by
  have hofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (cobounded ℝ) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp <| by
      simpa only [Complex.norm_real] using tendsto_norm_cobounded_atTop (E := ℝ)
  have hcomp := (tendsto_zpow_mul_kummerUPoly m (b : ℂ)).comp hofReal
  have heq : (fun x : ℝ ↦ ((x ^ (-(m : ℤ)) * kummerUPolyReal m b x : ℝ) : ℂ)) =
      (fun x : ℝ ↦ (x : ℂ) ^ (-(m : ℤ)) * kummerUPoly m (b : ℂ) (x : ℂ)) := by
    ext x
    rw [Complex.ofReal_mul, Complex.ofReal_zpow, ofReal_kummerUPolyReal]
  have hre := (Complex.continuous_re.tendsto 1).comp hcomp
  simpa only [Function.comp_def, Complex.one_re, ← heq, Complex.ofReal_re] using hre

/-- Negative real-axis large-argument asymptotic of `kummerUPolyReal`:
`x ^ (-m) * kummerUPolyReal m b x → 1` as `x → -∞` (covering `x = -n * t`). -/
theorem tendsto_zpow_mul_kummerUPolyReal_atBot (m : ℕ) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(m : ℤ)) * kummerUPolyReal m b x) atBot (𝓝 1) :=
  (tendsto_zpow_mul_kummerUPolyReal m b).mono_left IsOrderBornology.atBot_le_cobounded

/-- Positive real-axis large-argument asymptotic of `kummerUPolyReal`:
`x ^ (-m) * kummerUPolyReal m b x → 1` as `x → +∞`. -/
theorem tendsto_zpow_mul_kummerUPolyReal_atTop (m : ℕ) (b : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(m : ℤ)) * kummerUPolyReal m b x) atTop (𝓝 1) :=
  (tendsto_zpow_mul_kummerUPolyReal m b).mono_left IsOrderBornology.atTop_le_cobounded

/-- **A&S (13.1.10) transformation on `ℝ`** (valid for all `x ≠ 0`, including negative real
arguments): `terminating2F0 m (-m) c (x⁻¹) = (-x)^(-m) * kummerUPolyReal m (1 - m - c) (-x)`. -/
theorem terminating2F0_neg_nat_eq_kummerUPolyReal (m : ℕ) (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    terminating2F0 m (-(m : ℝ)) c (x⁻¹) =
      (-x) ^ (-(m : ℤ)) * kummerUPolyReal m (1 - (m : ℝ) - c) (-x) := by
  apply Complex.ofReal_injective
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hmap := map_terminating2F0 Complex.ofRealHom m (-(m : ℝ)) c (x⁻¹)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.ofReal_inv] at hmap
  rw [hmap, terminating2F0_neg_nat_eq_kummerUPoly m (c : ℂ) hxC]
  push_cast; rfl

end KummerUPoly

end Papers.arxiv_2407_16474
