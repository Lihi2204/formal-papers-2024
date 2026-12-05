module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Modified Chebyshev Polynomials and Riordan–Hypergeometric Identities

This module develops the algebraic, generating-function, and hypergeometric theory of the
modified odd-index Chebyshev polynomials $to_n(x)$ satisfying
$x^{1/2}\,to_n(x) = T_{2n+1}(x^{1/2})$, together with their shifted Riordan power series
expansions, parameter specializations at $a = -2$ and $a = 2$, Moriarty's binomial identity,
and its pole-free Wilf–Zeilberger telescoping certificate.

## Main declarations

* `modifiedChebyshev`: the degree-$n$ polynomial $to_n(x)$ over a commutative ring $R$
  whose $k$-th coefficient equals $[X^{2k+1}]\,T_{2n+1}(X)$.
* `X_mul_modifiedChebyshev_comp_sq`: the universal polynomial identity
  $X \cdot to_n(X^2) = T_{2n+1}(X)$.
* `modifiedChebyshev_eval_of_nonneg` and
  `modifiedChebyshev_eval_eq_div_sqrt`: real square-root evaluations of $to_n(x)$.
* `modifiedChebyshev_add_two`: three-term recurrence
  $to_{n+2}(X) = (4X - 2)\,to_{n+1}(X) - to_n(X)$.
* `two_mul_chebyshev_T_eval_add_inv_div_two` and
  `add_inv_mul_modifiedChebyshev_eval_sq_div_four`: complex Laurent evaluations of
  $T_k((\zeta + \zeta^{-1})/2)$ and $to_n((\zeta + \zeta^{-1})^2 / 4)$.
* `mul_powerSeries_modifiedChebyshev_shift` and
  `coeff_modifiedChebyshev_shift_eq_riordan`: bivariate rational generating function
  and Riordan power-series coefficient formula for $[x^t]\,to_n((x + a + 2)/4)$.
* `modifiedChebyshev_eq_sum`, `modifiedChebyshev_eval_eq_sum`,
  `modifiedChebyshev_comp_add_three_div_four`, and
  `coeff_modifiedChebyshev_shift`: explicit hypergeometric expansions of $to_n(x)$,
  $to_n((x + 3)/4)$, and $[x^t]\,to_n((x + a + 2)/4)$.
* `coeff_modifiedChebyshev_div_four` and
  `coeff_modifiedChebyshev_add_four_div_four`: closed-form evaluations at $a = -2$
  and $a = 2$.
* `moriarty_identity`, `moriartyWZTerm`, `moriartyWZCert`,
  `moriartyWZCert_eq_mul_moriartyWZTerm`, `moriartyWZTerm_succ_sub`, and
  `sum_moriartyWZTerm_eq_one`: Moriarty's identity ($a = 2$), its pole-free WZ pair,
  and finite-sum WZ telescoping.

## Source correspondence

From `main.tex` (`arXiv:2409.20400v1`):

* `\label{ChebyAlt}` (`main.tex` line 144): `modifiedChebyshev`,
  `X_mul_modifiedChebyshev_comp_sq`, `modifiedChebyshev_eval_of_nonneg`,
  `modifiedChebyshev_eval_eq_div_sqrt`.
* `\label{ChebyAR}` & Section 8 Laurent specialization (`main.tex` lines 135, 648):
  `two_mul_chebyshev_T_eval_add_inv_div_two`,
  `add_inv_mul_modifiedChebyshev_eval_sq_div_four`.
* `\label{Chebysum}` (`main.tex` line 211): `modifiedChebyshev_eq_sum`,
  `modifiedChebyshev_eval_eq_sum`.
* `\label{StandardTn}` (`main.tex` lines 221–223):
  `modifiedChebyshev_comp_add_three_div_four`,
  `modifiedChebyshev_comp_add_three_div_four_expanded`.
* `\label{coeffCheby}` & Appendix 2 Riordan formulas (`main.tex` lines 372–373, 744–759):
  `mul_powerSeries_modifiedChebyshev_shift`,
  `coeff_modifiedChebyshev_shift_eq_riordan`,
  `coeff_modifiedChebyshev_shift_eq_riordan_zpow`,
  `coeff_modifiedChebyshev_shift`,
  `coeff_modifiedChebyshev_shift_eq_sum_Icc`,
  `coeff_modifiedChebyshev_shift_intCast_eq_sum_Icc`,
  `coeff_modifiedChebyshev_shift_alt`,
  `coeff_modifiedChebyshev_div_four_eq_add_choose`,
  `coeff_modifiedChebyshev_div_four`,
  `coeff_modifiedChebyshev_add_four_div_four`.
* `\label{WZ1}` (`main.tex` lines 383, 705–719, 754): `moriarty_identity`,
  `moriarty_identity_Icc_int`, `moriartyWZTerm`,
  `moriartyWZCert`, `moriartyWZCert_eq_mul_moriartyWZTerm`,
  `moriartyWZTerm_succ_sub`, `sum_moriartyWZTerm_eq_one`.
-/

public section

namespace Papers.arxiv_2409_20400

open Polynomial

section ModifiedChebyshev

/-- The $n$-th modified Chebyshev polynomial $to_n(X)$ over a commutative ring $R$, defined by
extracting the odd-degree coefficients of the Chebyshev polynomial $T_{2n+1}(X)$ so that
$X \cdot to_n(X^2) = T_{2n+1}(X)$. -/
noncomputable def modifiedChebyshev (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Chebyshev.T R (2 * n + 1)).coeff (2 * k + 1)) * X ^ k

/-- Explicit definition of `modifiedChebyshev`. -/
theorem modifiedChebyshev_def (R : Type*) [CommRing R] (n : ℕ) :
    modifiedChebyshev R n =
      ∑ k ∈ Finset.range (n + 1), C ((Chebyshev.T R (2 * n + 1)).coeff (2 * k + 1)) * X ^ k := by
  rfl

private lemma chebyshev_T_coeff_eq_zero_of_lt (R : Type*) [CommRing R] :
    ∀ (m j : ℕ), m < j → (Chebyshev.T R m).coeff j = 0
  | 0, j, hj => by
    rw [Nat.cast_zero, Chebyshev.T_zero, coeff_one]
    exact ite_eq_right hj.ne'
  | 1, j, hj => by
    rw [Nat.cast_one, Chebyshev.T_one, coeff_X]
    exact ite_eq_right hj.ne
  | m + 2, j + 1, hj => by
    have hT : Chebyshev.T R ((m + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T R ((m + 1 : ℕ) : ℤ) - Chebyshev.T R m := by
      simp [Nat.cast_add]
    rw [hT, coeff_sub, mul_assoc, ← C_ofNat, coeff_C_mul, coeff_X_mul,
      chebyshev_T_coeff_eq_zero_of_lt R (m + 1) j (by omega),
      chebyshev_T_coeff_eq_zero_of_lt R m (j + 1) (by omega), mul_zero, sub_zero]

private lemma chebyshev_T_coeff_eq_zero_of_mod_ne (R : Type*) [CommRing R] :
    ∀ (m j : ℕ), m % 2 ≠ j % 2 → (Chebyshev.T R m).coeff j = 0
  | 0, j, hj => by
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd rfl hj
    · rw [Nat.cast_zero, Chebyshev.T_zero, coeff_one, ite_eq_right hj0]
  | 1, j, hj => by
    rcases eq_or_ne j 1 with rfl | hj1
    · exact absurd rfl hj
    · rw [Nat.cast_one, Chebyshev.T_one, coeff_X, ite_eq_right hj1.symm]
  | m + 2, 0, hj => by
    have hT : Chebyshev.T R ((m + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T R ((m + 1 : ℕ) : ℤ) - Chebyshev.T R m := by
      simp [Nat.cast_add]
    rw [hT, coeff_sub, mul_assoc, ← C_ofNat, coeff_C_mul, coeff_X_mul_zero, mul_zero,
      chebyshev_T_coeff_eq_zero_of_mod_ne R m 0 (by omega), sub_zero]
  | m + 2, j + 1, hj => by
    have hT : Chebyshev.T R ((m + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T R ((m + 1 : ℕ) : ℤ) - Chebyshev.T R m := by
      simp [Nat.cast_add]
    rw [hT, coeff_sub, mul_assoc, ← C_ofNat, coeff_C_mul, coeff_X_mul,
      chebyshev_T_coeff_eq_zero_of_mod_ne R (m + 1) j (by omega),
      chebyshev_T_coeff_eq_zero_of_mod_ne R m (j + 1) (by omega), mul_zero, sub_zero]

/-- The $k$-th coefficient of $to_n(X)$ equals $[X^{2k+1}]\,T_{2n+1}(X)$ for all
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_modifiedChebyshev (R : Type*) [CommRing R] (n k : ℕ) :
    (modifiedChebyshev R n).coeff k = (Chebyshev.T R (2 * n + 1)).coeff (2 * k + 1) := by
  rw [modifiedChebyshev_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · exact fun h ↦ absurd hk h
  · rw [Finset.sum_eq_zero]
    · symm
      have hcast : (2 * (n : ℤ) + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast]
      have hlt : 2 * n + 1 < 2 * k + 1 := by
        simp only [Finset.mem_range, not_lt] at hk; omega
      exact chebyshev_T_coeff_eq_zero_of_lt R (2 * n + 1) (2 * k + 1) hlt
    · intro b hb
      have hbk : k ≠ b := fun h ↦ hk (h ▸ hb)
      simp [hbk]

/-- Vanishing of coefficients of $to_n(X)$ above degree $n$. -/
theorem coeff_modifiedChebyshev_of_lt (R : Type*) [CommRing R] {n k : ℕ} (hk : n < k) :
    (modifiedChebyshev R n).coeff k = 0 := by
  rw [coeff_modifiedChebyshev]
  have hcast : (2 * (n : ℤ) + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  exact chebyshev_T_coeff_eq_zero_of_lt R (2 * n + 1) (2 * k + 1) (by omega)

/-- The degree of $to_n(X)$ is at most $n$. -/
theorem natDegree_modifiedChebyshev_le (R : Type*) [CommRing R] (n : ℕ) :
    (modifiedChebyshev R n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_modifiedChebyshev_of_lt R hk

private lemma coeff_X_mul_comp_X_sq {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (X * p.comp (X ^ 2)).coeff (2 * k + 1) = p.coeff k := by
  rw [coeff_X_mul, comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
  simp only [← pow_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      exact ite_eq_right (by omega)
    · exact fun h ↦ absurd hk h
  · rw [Finset.sum_eq_zero]
    · exact (notMem_support_iff.mp hk).symm
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      exact ite_eq_right (by omega)

private lemma coeff_even_X_mul_comp_X_sq {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (X * p.comp (X ^ 2)).coeff (2 * k) = 0 := by
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, coeff_X_mul, comp_eq_sum_left,
      Polynomial.sum, finsetSum_coeff]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← pow_mul, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma X_mul_comp_X_sq_injective (R : Type*) [CommRing R] :
    Function.Injective (fun p : R[X] ↦ X * p.comp (X ^ 2)) := by
  intro p q hpq
  ext k
  have hp : (X * p.comp (X ^ 2)).coeff (2 * k + 1) = p.coeff k := coeff_X_mul_comp_X_sq p k
  have hq : (X * q.comp (X ^ 2)).coeff (2 * k + 1) = q.coeff k := coeff_X_mul_comp_X_sq q k
  rw [← hp, ← hq]
  exact congr_arg (fun r : R[X] ↦ r.coeff (2 * k + 1)) hpq

/-- Universal polynomial identity relating the modified Chebyshev polynomial $to_n$ to the odd
Chebyshev polynomial of the first kind: $X \cdot to_n(X^2) = T_{2n+1}(X)$. -/
theorem X_mul_modifiedChebyshev_comp_sq (R : Type*) [CommRing R] (n : ℕ) :
    X * (modifiedChebyshev R n).comp (X ^ 2) = Chebyshev.T R (2 * n + 1) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [coeff_even_X_mul_comp_X_sq]
    have hcast : (2 * (n : ℤ) + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    exact (chebyshev_T_coeff_eq_zero_of_mod_ne R (2 * n + 1) (2 * k) (by omega)).symm
  · rw [coeff_X_mul_comp_X_sq, coeff_modifiedChebyshev]

/-- Base evaluation $to_0(X) = 1$. -/
@[simp, grind =]
theorem modifiedChebyshev_zero (R : Type*) [CommRing R] :
    modifiedChebyshev R 0 = 1 := by
  apply X_mul_comp_X_sq_injective R
  simp [X_mul_modifiedChebyshev_comp_sq]

/-- First modified Chebyshev polynomial $to_1(X) = 4X - 3$. -/
@[simp, grind =]
theorem modifiedChebyshev_one (R : Type*) [CommRing R] :
    modifiedChebyshev R 1 = 4 * X - 3 := by
  apply X_mul_comp_X_sq_injective R
  dsimp only
  rw [X_mul_modifiedChebyshev_comp_sq]
  have h3 : Chebyshev.T R ((2 * (1 : ℕ) + 1 : ℕ) : ℤ) =
      2 * X * Chebyshev.T R 2 - Chebyshev.T R 1 := by
    simpa using Chebyshev.T_add_two R 1
  have hcast : (2 * ((1 : ℕ) : ℤ) + 1 : ℤ) = ((2 * 1 + 1 : ℕ) : ℤ) := by norm_num
  rw [hcast, h3, Chebyshev.T_two, Chebyshev.T_one]
  simp only [sub_comp, mul_comp, ofNat_comp, X_comp]
  ring

/-- Ring homomorphisms commute with `modifiedChebyshev`. -/
@[simp, grind =]
theorem map_modifiedChebyshev {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (modifiedChebyshev R n).map f = modifiedChebyshev S n := by
  ext k
  rw [coeff_map, coeff_modifiedChebyshev, coeff_modifiedChebyshev, ← Chebyshev.map_T f, coeff_map]

/-- Algebra evaluation of `modifiedChebyshev` over a commutative $R$-algebra $S$. -/
@[simp, grind =]
theorem aeval_modifiedChebyshev {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (n : ℕ) : aeval x (modifiedChebyshev R n) = (modifiedChebyshev S n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_modifiedChebyshev]

/-- Three-term recurrence for the modified Chebyshev polynomials:
$to_{n+2}(X) = (4X - 2)\,to_{n+1}(X) - to_n(X)$. -/
theorem modifiedChebyshev_add_two (R : Type*) [CommRing R] (n : ℕ) :
    modifiedChebyshev R (n + 2) =
      (4 * X - 2) * modifiedChebyshev R (n + 1) - modifiedChebyshev R n := by
  apply X_mul_comp_X_sq_injective R
  dsimp only
  simp only [sub_comp, mul_comp, ofNat_comp, X_comp]
  have lhs_eq := X_mul_modifiedChebyshev_comp_sq R (n + 2)
  have mid_eq := X_mul_modifiedChebyshev_comp_sq R (n + 1)
  have rhs_eq := X_mul_modifiedChebyshev_comp_sq R n
  push_cast at lhs_eq mid_eq rhs_eq
  set m : ℤ := 2 * (n : ℤ) + 1
  have h1 : Chebyshev.T R (m + 4) = 2 * X * Chebyshev.T R (m + 3) - Chebyshev.T R (m + 2) := by
    simpa [add_assoc] using Chebyshev.T_add_two R (m + 2)
  have h2 : Chebyshev.T R (m + 3) = 2 * X * Chebyshev.T R (m + 2) - Chebyshev.T R (m + 1) := by
    simpa [add_assoc] using Chebyshev.T_add_two R (m + 1)
  have h3 : Chebyshev.T R (m + 2) = 2 * X * Chebyshev.T R (m + 1) - Chebyshev.T R m :=
    Chebyshev.T_add_two R m
  have hlhs : X * (modifiedChebyshev R (n + 2)).comp (X ^ 2) = Chebyshev.T R (m + 4) := by
    convert lhs_eq using 2; ring
  have hmid : X * (modifiedChebyshev R (n + 1)).comp (X ^ 2) = Chebyshev.T R (m + 2) := by
    convert mid_eq using 2; ring
  linear_combination hlhs - (4 * X ^ 2 - 2) * hmid + rhs_eq + h1 + 2 * X * h2 + h3

/-- Real square-root identity for modified Chebyshev polynomials on $[0, \infty)$:
$\sqrt{x}\,to_n(x) = T_{2n+1}(\sqrt{x})$. -/
theorem modifiedChebyshev_eval_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    √x * (modifiedChebyshev ℝ n).eval x = (Chebyshev.T ℝ (2 * n + 1)).eval (√x) := by
  have h := congr_arg (eval (√x)) (X_mul_modifiedChebyshev_comp_sq ℝ n)
  simpa [eval_mul, eval_comp, eval_pow, eval_X, Real.sq_sqrt hx] using h

/-- Real quotient evaluation of modified Chebyshev polynomials on $(0, \infty)$:
$to_n(x) = T_{2n+1}(\sqrt{x}) / \sqrt{x}$. -/
theorem modifiedChebyshev_eval_eq_div_sqrt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (modifiedChebyshev ℝ n).eval x = (Chebyshev.T ℝ (2 * n + 1)).eval (√x) / √x := by
  have hsqrt : √x ≠ 0 := Real.sqrt_ne_zero'.mpr hx
  rw [eq_div_iff hsqrt, mul_comm]
  exact modifiedChebyshev_eval_of_nonneg n hx.le

/-- Complex Laurent evaluation of Chebyshev polynomials of the first kind: for $\zeta \ne 0$,
$2\,T_k((\zeta + \zeta^{-1}) / 2) = \zeta^k + (\zeta^{-1})^k$. -/
theorem two_mul_chebyshev_T_eval_add_inv_div_two {ζ : ℂ} (hζ : ζ ≠ 0) (k : ℕ) :
    2 * (Chebyshev.T ℂ k).eval ((ζ + ζ⁻¹) / 2) = ζ ^ k + (ζ⁻¹) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; ring
  | more k ih0 ih1 =>
    have hT : Chebyshev.T ℂ ((k + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T ℂ ((k + 1 : ℕ) : ℤ) - Chebyshev.T ℂ k := by
      simp [Nat.cast_add]
    rw [hT]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    have hmul : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
    calc
      2 * (2 * ((ζ + ζ⁻¹) / 2) * (Chebyshev.T ℂ ↑(k + 1)).eval ((ζ + ζ⁻¹) / 2) -
            (Chebyshev.T ℂ ↑k).eval ((ζ + ζ⁻¹) / 2))
          = (ζ + ζ⁻¹) * (2 * (Chebyshev.T ℂ ↑(k + 1)).eval ((ζ + ζ⁻¹) / 2)) -
              2 * (Chebyshev.T ℂ ↑k).eval ((ζ + ζ⁻¹) / 2) := by ring
      _ = (ζ + ζ⁻¹) * (ζ ^ (k + 1) + (ζ⁻¹) ^ (k + 1)) - (ζ ^ k + (ζ⁻¹) ^ k) := by rw [ih1, ih0]
      _ = ζ ^ (k + 2) + (ζ * ζ⁻¹) * (ζ⁻¹) ^ k + (ζ * ζ⁻¹) * ζ ^ k + (ζ⁻¹) ^ (k + 2) -
            (ζ ^ k + (ζ⁻¹) ^ k) := by ring
      _ = ζ ^ (k + 2) + (ζ⁻¹) ^ (k + 2) := by rw [hmul]; ring

/-- Complex Laurent evaluation of modified Chebyshev polynomials: for $\zeta \ne 0$,
$(\zeta + \zeta^{-1})\,to_n((\zeta + \zeta^{-1})^2 / 4) = \zeta^{2n+1} + (\zeta^{-1})^{2n+1}$. -/
theorem add_inv_mul_modifiedChebyshev_eval_sq_div_four {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) :
    (ζ + ζ⁻¹) * (modifiedChebyshev ℂ n).eval ((ζ + ζ⁻¹) ^ 2 / 4) =
      ζ ^ (2 * n + 1) + (ζ⁻¹) ^ (2 * n + 1) := by
  have h := congr_arg (fun p ↦ 2 * p.eval ((ζ + ζ⁻¹) / 2)) (X_mul_modifiedChebyshev_comp_sq ℂ n)
  simp only [eval_mul, eval_X, eval_comp, eval_pow] at h
  have hcast : (2 * (n : ℤ) + 1 : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, two_mul_chebyshev_T_eval_add_inv_div_two hζ (2 * n + 1)] at h
  have hsq : ((ζ + ζ⁻¹) / 2) ^ 2 = (ζ + ζ⁻¹) ^ 2 / 4 := by ring
  rw [hsq] at h
  linear_combination h

end ModifiedChebyshev

section RiordanAndHypergeometric

private lemma coeff_quad_mul_powerSeries {S : Type*} [CommRing S] (c : S) (F : PowerSeries S)
    (n : ℕ) :
    PowerSeries.coeff (n + 2) ((1 + PowerSeries.C c * PowerSeries.X + PowerSeries.X ^ 2) * F) =
      PowerSeries.coeff (n + 2) F + c * PowerSeries.coeff (n + 1) F + PowerSeries.coeff n F := by
  rw [add_mul, add_mul, one_mul, mul_assoc, PowerSeries.X_mul,
    show PowerSeries.X ^ 2 * F = PowerSeries.X * (PowerSeries.X * F) by ring]
  simp [add_assoc]

private lemma coeff_one_quad_mul_powerSeries {S : Type*} [CommRing S] (c : S) (F : PowerSeries S) :
    PowerSeries.coeff 1 ((1 + PowerSeries.C c * PowerSeries.X + PowerSeries.X ^ 2) * F) =
      PowerSeries.coeff 1 F + c * PowerSeries.coeff 0 F := by
  rw [add_mul, add_mul, one_mul, mul_assoc, PowerSeries.X_mul,
    show PowerSeries.X ^ 2 * F = PowerSeries.X * (PowerSeries.X * F) by ring]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma mul_powerSeries_modifiedChebyshev_shift_field {K : Type*} [Field K] [CharZero K]
    (a : K) :
    (1 + PowerSeries.C (X + C a) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (-1) ^ n *
          (modifiedChebyshev K n).comp ((X + C a + 2) * C (1 / 4 : K))) =
      1 + PowerSeries.X := by
  have h4 : (4 : K) * (1 / 4 : K) = 1 := by norm_num
  have hu : (4 * X - 2 : K[X]).comp ((X + C a + 2) * C (1 / 4 : K)) = X + C a := by
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp]
    calc
      4 * ((X + C a + 2) * C (1 / 4 : K)) - 2
          = (X + C a + 2) * C (4 * (1 / 4 : K)) - 2 := by
            rw [C_mul, show (4 : K[X]) = C 4 by rfl]; ring
      _ = X + C a := by rw [h4, map_one]; ring
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · simp
  · rw [coeff_one_quad_mul_powerSeries]
    simp only [PowerSeries.coeff_mk, pow_one, neg_mul, modifiedChebyshev_one, sub_comp, mul_comp,
      ofNat_comp, X_comp, pow_zero, one_mul, modifiedChebyshev_zero, one_comp, mul_one,
      map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, PowerSeries.coeff_X, zero_add]
    calc
      -(4 * ((X + C a + 2) * C (1 / 4 : K)) - 3) + (X + C a)
          = -((X + C a + 2) * C (4 * (1 / 4 : K)) - 3) + (X + C a) := by
            rw [C_mul, show (4 : K[X]) = C 4 by rfl]; ring
      _ = 1 := by rw [h4, map_one]; ring
  · rw [coeff_quad_mul_powerSeries]
    simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      ite_eq_right (show n + 2 ≠ 0 by omega), PowerSeries.coeff_X,
      ite_eq_right (show n + 2 ≠ 1 by omega)]
    have hrec := congr_arg (fun p : K[X] ↦ p.comp ((X + C a + 2) * C (1 / 4 : K)))
      (modifiedChebyshev_add_two K n)
    simp only [sub_comp, mul_comp, hu] at hrec
    rw [hrec, pow_succ (-1 : K[X]) (n + 1), pow_succ (-1 : K[X]) n]
    ring

/-- Rational formal power series generating identity for the shifted modified Chebyshev polynomials
$(-1)^n\,to_n((X + a + 2) / 4)$. -/
theorem mul_powerSeries_modifiedChebyshev_shift (a : ℚ) :
    (1 + PowerSeries.C (X + C a) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n ↦ (-1) ^ n *
          (modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))) =
      1 + PowerSeries.X :=
  mul_powerSeries_modifiedChebyshev_shift_field a

private lemma riordan_powerSeries_eq_field {K : Type*} [Field K] [CharZero K] (a : K) (t : ℕ) :
    PowerSeries.mk (fun n ↦ ((-1 : K[X]) ^ n *
        (modifiedChebyshev K n).comp ((X + C a + 2) * C (1 / 4 : K))).coeff t) =
      PowerSeries.C ((-1 : K) ^ t) * (PowerSeries.X ^ t * (1 + PowerSeries.X) *
        PowerSeries.invOfUnit (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.X ^ 2) 1 ^
          (t + 1)) := by
  set G : PowerSeries K[X] := PowerSeries.mk fun n ↦
    (-1 : K[X]) ^ n * (modifiedChebyshev K n).comp ((X + C a + 2) * C (1 / 4 : K))
  set Q : PowerSeries K := 1 + PowerSeries.C a * PowerSeries.X + PowerSeries.X ^ 2
  set R : PowerSeries K := PowerSeries.invOfUnit Q 1
  have hRQ : R * Q = 1 := PowerSeries.invOfUnit_mul Q 1 (by simp [Q, sq])
  set Φ : ℕ → PowerSeries K := fun m ↦ PowerSeries.mk fun n ↦ (PowerSeries.coeff n G).coeff m
  have hgen : (1 + PowerSeries.C (X + C a) * PowerSeries.X + PowerSeries.X ^ 2) * G =
      1 + PowerSeries.X :=
    mul_powerSeries_modifiedChebyshev_shift_field a
  have hQ0 : Q * Φ 0 = 1 + PowerSeries.X := by
    refine PowerSeries.ext fun n ↦ ?_
    have hn := congr_arg (fun F : PowerSeries K[X] ↦ (PowerSeries.coeff n F).coeff 0) hgen
    rcases n with _ | _ | n
    · simp [Q, Φ, G, sq, PowerSeries.coeff_mul]
    · rw [coeff_one_quad_mul_powerSeries] at hn ⊢
      simp only [PowerSeries.coeff_mk, Φ, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul,
        zero_add] at hn ⊢
      rw [(PowerSeries.coeff 1).map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
        PowerSeries.coeff_X, ite_eq_left rfl, zero_add, AddMonoidAlgebra.coeff_one_zero] at hn
      rw [(PowerSeries.coeff 1).map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
        PowerSeries.coeff_X, ite_eq_left rfl, zero_add]
      exact hn
    · rw [coeff_quad_mul_powerSeries] at hn ⊢
      simp only [PowerSeries.coeff_mk, Φ, coeff_add, add_mul, coeff_X_mul_zero, coeff_C_mul,
        zero_add] at hn ⊢
      rw [(PowerSeries.coeff (n + 2)).map_add, PowerSeries.coeff_one,
        ite_eq_right (show n + 2 ≠ 0 by omega), PowerSeries.coeff_X,
        ite_eq_right (show n + 2 ≠ 1 by omega), add_zero, coeff_zero] at hn
      rw [(PowerSeries.coeff (n + 2)).map_add, PowerSeries.coeff_one,
        ite_eq_right (show n + 2 ≠ 0 by omega), PowerSeries.coeff_X,
        ite_eq_right (show n + 2 ≠ 1 by omega), add_zero]
      exact hn
  have hQt : ∀ m, Q * Φ (m + 1) = -PowerSeries.X * Φ m := by
    intro m
    refine PowerSeries.ext fun n ↦ ?_
    have hn := congr_arg (fun F : PowerSeries K[X] ↦ (PowerSeries.coeff n F).coeff (m + 1)) hgen
    rcases n with _ | _ | n
    · simp [Q, Φ, G, sq, PowerSeries.coeff_mul, coeff_one]
    · rw [coeff_one_quad_mul_powerSeries] at hn ⊢
      simp only [PowerSeries.coeff_mk, Φ, add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
        neg_mul, map_neg, PowerSeries.coeff_succ_X_mul] at hn ⊢
      rw [(PowerSeries.coeff 1).map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
        PowerSeries.coeff_X, ite_eq_left rfl, zero_add, coeff_one,
        ite_eq_right (Nat.succ_ne_zero m)] at hn
      linear_combination hn
    · rw [coeff_quad_mul_powerSeries] at hn ⊢
      simp only [PowerSeries.coeff_mk, Φ, coeff_add, add_mul, coeff_X_mul, coeff_C_mul,
        neg_mul, map_neg, PowerSeries.coeff_succ_X_mul] at hn ⊢
      rw [(PowerSeries.coeff (n + 2)).map_add, PowerSeries.coeff_one,
        ite_eq_right (show n + 2 ≠ 0 by omega), PowerSeries.coeff_X,
        ite_eq_right (show n + 2 ≠ 1 by omega), add_zero, coeff_zero] at hn
      linear_combination hn
  have hΦ : ∀ m, Φ m =
      PowerSeries.C ((-1 : K) ^ m) * (PowerSeries.X ^ m * (1 + PowerSeries.X) * R ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
      calc
        Φ 0 = R * (Q * Φ 0) := by rw [← mul_assoc, hRQ, one_mul]
        _ = R * (1 + PowerSeries.X) := by rw [hQ0]
        _ = PowerSeries.C ((-1 : K) ^ 0) * (PowerSeries.X ^ 0 * (1 + PowerSeries.X) * R ^ 1) := by
          rw [pow_zero, map_one, pow_zero, one_mul, one_mul, pow_one, mul_comm]
    | succ m ih =>
      calc
        Φ (m + 1) = R * (Q * Φ (m + 1)) := by rw [← mul_assoc, hRQ, one_mul]
        _ = R * (-PowerSeries.X * Φ m) := by rw [hQt m]
        _ = R * (-PowerSeries.X *
              (PowerSeries.C ((-1 : K) ^ m) *
                (PowerSeries.X ^ m * (1 + PowerSeries.X) * R ^ (m + 1)))) := by
          rw [ih]
        _ = PowerSeries.C ((-1 : K) ^ (m + 1)) *
              (PowerSeries.X ^ (m + 1) * (1 + PowerSeries.X) * R ^ (m + 2)) := by
          rw [pow_succ (-1 : K) m, map_mul, map_neg, map_one]; ring
  refine PowerSeries.ext fun n ↦ ?_
  simpa [Φ, G] using congr_arg (PowerSeries.coeff n) (hΦ t)

/-- Riordan formal power series identity for the $t$-th coefficient of $to_n((X + a + 2)/4)$:
$[X^t]\,to_n((X + a + 2)/4) = (-1)^{n+t}\,[z^n]\,z^t(1+z)/(1 + az + z^2)^{t+1}$. -/
theorem coeff_modifiedChebyshev_shift_eq_riordan (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ (n + t) *
        PowerSeries.coeff n (PowerSeries.X ^ t * (1 + PowerSeries.X) *
          PowerSeries.invOfUnit (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.X ^ 2) 1 ^
            (t + 1)) := by
  have h := congr_arg (PowerSeries.coeff n) (riordan_powerSeries_eq_field a t)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at h
  have hpow : ((-1 : ℚ[X]) ^ n *
      (modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ n * ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t := by
    rw [← map_one C, ← map_neg C, ← map_pow C, coeff_C_mul]
  rw [hpow] at h
  have hmul : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t
        = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n *
            ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t) := by
          rw [← mul_assoc, hmul, one_mul]
    _ = (-1 : ℚ) ^ (n + t) *
          PowerSeries.coeff n (PowerSeries.X ^ t * (1 + PowerSeries.X) *
            PowerSeries.invOfUnit (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.X ^ 2) 1 ^
              (t + 1)) := by
          rw [h, pow_add]; ring

private lemma neg_one_zpow_sub_eq_pow_add {K : Type*} [DivisionRing K] (n t : ℕ) :
    (-1 : K) ^ ((n : ℤ) - t) = (-1 : K) ^ (n + t) := by
  have h2t : (-1 : K) ^ (2 * (t : ℤ)) = 1 := by
    rw [zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  calc
    (-1 : K) ^ ((n : ℤ) - t) = (-1 : K) ^ ((n : ℤ) - t) * (-1 : K) ^ (2 * (t : ℤ)) := by
      rw [h2t, mul_one]
    _ = (-1 : K) ^ ((n : ℤ) - t + 2 * (t : ℤ)) := (zpow_add₀ (by norm_num) _ _).symm
    _ = (-1 : K) ^ ((n + t : ℕ) : ℤ) := by congr 1; push_cast; ring
    _ = (-1 : K) ^ (n + t) := zpow_natCast (-1 : K) (n + t)

/-- Riordan formal power series identity for $[X^t]\,to_n((X + a + 2)/4)$ stated with the integer
exponent $(-1)^{n - t}$. -/
theorem coeff_modifiedChebyshev_shift_eq_riordan_zpow (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ ((n : ℤ) - t) *
        PowerSeries.coeff n (PowerSeries.X ^ t * (1 + PowerSeries.X) *
          PowerSeries.invOfUnit (1 + PowerSeries.C a * PowerSeries.X + PowerSeries.X ^ 2) 1 ^
            (t + 1)) := by
  rw [neg_one_zpow_sub_eq_pow_add, coeff_modifiedChebyshev_shift_eq_riordan]

private lemma coeff_invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] (m d : ℕ) :
    PowerSeries.coeff d (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ (m + 1) : PowerSeries R) =
      ((d + m).choose m : R) := by
  set I : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  have hI : (1 - PowerSeries.X) * I = 1 := PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 (by simp)
  induction m generalizing d with
  | zero =>
    rw [zero_add, pow_one, add_zero, Nat.choose_zero_right, Nat.cast_one]
    induction d with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
      simp
    | succ d ih =>
      have hd := congr_arg (PowerSeries.coeff (d + 1)) hI
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero d), sub_eq_zero] at hd
      exact hd.trans ih
  | succ m ihm =>
    induction d with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        PowerSeries.constantCoeff_invOfUnit]
      simp
    | succ d ihd =>
      have hstep : (1 - PowerSeries.X) * I ^ (m + 2) = I ^ (m + 1) := by
        calc
          (1 - PowerSeries.X) * I ^ (m + 2) = ((1 - PowerSeries.X) * I) * I ^ (m + 1) := by ring
          _ = I ^ (m + 1) := by rw [hI, one_mul]
      have hd := congr_arg (PowerSeries.coeff (d + 1)) hstep
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, sub_eq_iff_eq_add] at hd
      rw [hd, ihm (d + 1), ihd, ← Nat.cast_add, show d + 1 + m = d + m + 1 by omega,
        show d + 1 + (m + 1) = d + m + 2 by omega, show d + (m + 1) = d + m + 1 by omega]
      rfl

/-- Power-series coefficient evaluation $[X^n]\,((1 + X)(1 - X)^{-(2k+2)}) =
\binom{n+k+1}{2k+1} + \binom{n+k}{2k+1}$, valid over every commutative ring $R$. -/
theorem coeff_one_add_X_mul_invOfUnit_one_sub_X_pow (R : Type*) [CommRing R] (k m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.X) *
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ (2 * k + 2) : PowerSeries R) =
      (((m + 2 * k + 1).choose (2 * k + 1) + (m + 2 * k).choose (2 * k + 1) : ℕ) : R) := by
  rcases m with _ | m
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      coeff_invOfUnit_one_sub_X_pow R (2 * k + 1) 0, zero_add, zero_add, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * k + 1), add_zero, Nat.cast_one]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_invOfUnit_one_sub_X_pow R (2 * k + 1) (m + 1),
      coeff_invOfUnit_one_sub_X_pow R (2 * k + 1) m, ← Nat.cast_add,
      show m + 1 + (2 * k + 1) = m + 1 + 2 * k + 1 by omega,
      show m + (2 * k + 1) = m + 1 + 2 * k by omega]

/-- Shifted power-series coefficient evaluation $[X^n]\,(X^k(1 + X)(1 - X)^{-(2k+2)}) =
\binom{n+k+1}{2k+1} + \binom{n+k}{2k+1}$, valid for all $n, k \in \mathbb{N}$. -/
theorem coeff_X_pow_mul_one_add_X_mul_invOfUnit_pow (R : Type*) [CommRing R] (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * (1 + PowerSeries.X) *
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ (2 * k + 2) : PowerSeries R) =
      (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : R) := by
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [coeff_one_add_X_mul_invOfUnit_one_sub_X_pow]
    congr 1
    have h1 : n - k + 2 * k + 1 = n + k + 1 := by omega
    have h2 : n - k + 2 * k = n + k := by omega
    rw [h1, h2]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma choose_add_choose_mul_two_mul_add_one (n k : ℕ) :
    ((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1)) * (2 * k + 1) =
      (2 * n + 1) * (n + k).choose (2 * k) := by
  by_cases hkn : k ≤ n
  · have h1 : (n + k + 1).choose (2 * k + 1) * (2 * k + 1) =
        (n + k + 1) * (n + k).choose (2 * k) :=
      Nat.add_one_mul_choose_eq (n + k) (2 * k) |>.symm
    have h2 : (n + k).choose (2 * k + 1) * (2 * k + 1) =
        (n - k) * (n + k).choose (2 * k) := by
      have hc := Nat.choose_succ_right_eq (n + k) (2 * k)
      rwa [show n + k - 2 * k = n - k by omega, mul_comm ((n + k).choose (2 * k))] at hc
    calc
      ((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1)) * (2 * k + 1)
          = (n + k + 1).choose (2 * k + 1) * (2 * k + 1) +
              (n + k).choose (2 * k + 1) * (2 * k + 1) := add_mul _ _ _
      _ = ((n + k + 1) + (n - k)) * (n + k).choose (2 * k) := by rw [h1, h2, ← add_mul]
      _ = (2 * n + 1) * (n + k).choose (2 * k) := by congr 1; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma two_mul_add_one_mul_choose_eq_add_choose_mul (n k : ℕ) :
    (2 * n + 1) * (n + k + 1).choose (2 * k + 1) =
      ((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1)) * (n + k + 1) := by
  by_cases hkn : k ≤ n
  · have hsub : (n - k) * (n + k + 1).choose (2 * k + 1) =
        (n + k + 1) * (n + k).choose (2 * k + 1) := by
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · rw [Nat.sub_self, zero_mul, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      · have hsym1 : (n + k + 1).choose (2 * k + 1) = (n + k + 1).choose (n - k) := by
          rw [← Nat.choose_symm (by omega : 2 * k + 1 ≤ n + k + 1)]
          congr 1; omega
        have hsym2 : (n + k).choose (2 * k + 1) = (n + k).choose (n - k - 1) := by
          rw [← Nat.choose_symm (by omega : 2 * k + 1 ≤ n + k)]
          congr 1; omega
        rw [hsym1, hsym2]
        have hm := Nat.add_one_mul_choose_eq (n + k) (n - k - 1)
        rw [show n - k - 1 + 1 = n - k by omega] at hm
        linarith
    calc
      (2 * n + 1) * (n + k + 1).choose (2 * k + 1)
          = ((n + k + 1) + (n - k)) * (n + k + 1).choose (2 * k + 1) := by congr 1; omega
      _ = (n + k + 1) * (n + k + 1).choose (2 * k + 1) +
            (n + k + 1) * (n + k).choose (2 * k + 1) := by rw [add_mul, hsub]
      _ = ((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1)) * (n + k + 1) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Rational binomial identity $\binom{n+k+1}{2k+1} + \binom{n+k}{2k+1} =
\frac{2n+1}{2k+1}\binom{n+k}{2k}$. -/
theorem choose_add_choose_eq_mul_div (n k : ℕ) :
    (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℚ) =
      (2 * n + 1 : ℚ) * ((n + k).choose (2 * k) : ℚ) / (2 * k + 1 : ℚ) := by
  have hk0 : (2 * k + 1 : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hk0]
  exact_mod_cast choose_add_choose_mul_two_mul_add_one n k

/-- Rational binomial identity $\frac{2n+1}{n+k+1}\binom{n+k+1}{2k+1} =
\binom{n+k+1}{2k+1} + \binom{n+k}{2k+1}$. -/
theorem mul_choose_div_eq_choose_add_choose (n k : ℕ) :
    (2 * n + 1 : ℚ) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1 : ℚ) =
      (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℚ) := by
  have hn0 : (n + k + 1 : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hn0]
  exact_mod_cast two_mul_add_one_mul_choose_eq_add_choose_mul n k

/-- Evaluation of $[X^t]\,to_n(X / 4)$ (the $a = -2$ Riordan specialization) as
$(-1)^{n+t}(\binom{n+t+1}{2t+1} + \binom{n+t}{2t+1})$. -/
theorem coeff_modifiedChebyshev_div_four_eq_add_choose (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp (X * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ (n + t) *
        (((n + t + 1).choose (2 * t + 1) + (n + t).choose (2 * t + 1) : ℕ) : ℚ) := by
  have harg : (X + C (-2 : ℚ) + 2) * C (1 / 4 : ℚ) = X * C (1 / 4 : ℚ) := by
    rw [map_neg, map_ofNat]; ring
  rw [← harg, coeff_modifiedChebyshev_shift_eq_riordan (-2) n t]
  congr 1
  have hsq : (1 + PowerSeries.C (-2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (1 - PowerSeries.X) ^ 2 := by
    rw [map_neg, map_ofNat]; ring
  have hinv : PowerSeries.invOfUnit
      (1 + PowerSeries.C (-2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) 1 =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ 2 := by
    set U := PowerSeries.invOfUnit
      (1 + PowerSeries.C (-2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) 1
    have hU : (1 - PowerSeries.X) ^ 2 * U = 1 := by
      rw [← hsq]; exact PowerSeries.mul_invOfUnit _ 1 (by simp [sq])
    have hI : (1 - PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    calc
      U = (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ 2 * (1 - PowerSeries.X) ^ 2) * U := by
        rw [← mul_pow, mul_comm _ (1 - PowerSeries.X), hI, one_pow, one_mul]
      _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ 2 := by rw [mul_assoc, hU, mul_one]
  rw [hinv, ← pow_mul, show 2 * (t + 1) = 2 * t + 2 by ring]
  exact coeff_X_pow_mul_one_add_X_mul_invOfUnit_pow ℚ n t

/-- Closed form for $[X^t]\,to_n(X / 4)$ (Andrews–Rose $a = -2$ specialization):
$[X^t]\,to_n(X / 4) = (-1)^{n+t}\frac{2n+1}{2t+1}\binom{n+t}{2t}$. -/
theorem coeff_modifiedChebyshev_div_four (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp (X * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ (n + t) * (2 * n + 1 : ℚ) / (2 * t + 1 : ℚ) * ((n + t).choose (2 * t) : ℚ) := by
  rw [coeff_modifiedChebyshev_div_four_eq_add_choose, choose_add_choose_eq_mul_div]
  ring

/-- Universal coefficient formula for $to_n(X)$ over any commutative ring $R$:
$[X^k]\,to_n(X) = (-1)^{n+k}(\binom{n+k+1}{2k+1} + \binom{n+k}{2k+1})\,4^k$. -/
theorem coeff_modifiedChebyshev_eq_choose (R : Type*) [CommRing R] (n k : ℕ) :
    (modifiedChebyshev R n).coeff k =
      (-1 : R) ^ (n + k) *
        (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : R) * 4 ^ k := by
  suffices hZ : (modifiedChebyshev ℤ n).coeff k =
      (-1 : ℤ) ^ (n + k) *
        (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) * 4 ^ k by
    rw [← map_modifiedChebyshev (Int.castRingHom R) n, coeff_map, hZ]
    simp
  apply Int.cast_injective (α := ℚ)
  have hcomp : ((modifiedChebyshev ℚ n).comp (X * C (1 / 4 : ℚ))).coeff k =
      (modifiedChebyshev ℚ n).coeff k * (1 / 4 : ℚ) ^ k := by
    rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
    simp only [mul_pow, ← C_pow, mul_comm (X ^ _), ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    by_cases hk : k ∈ (modifiedChebyshev ℚ n).support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · exact fun h ↦ absurd hk h
    · rw [Finset.sum_eq_zero, notMem_support_iff.mp hk, zero_mul]
      intro b hb
      have hbk : k ≠ b := fun h ↦ hk (h ▸ hb)
      simp [hbk]
  have h4 : (1 / 4 : ℚ) ^ k * (4 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hQ : (modifiedChebyshev ℚ n).coeff k =
      (-1 : ℚ) ^ (n + k) *
        (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℚ) * 4 ^ k := by
    calc
      (modifiedChebyshev ℚ n).coeff k
          = ((modifiedChebyshev ℚ n).coeff k * (1 / 4 : ℚ) ^ k) * 4 ^ k := by
            rw [mul_assoc, h4, mul_one]
      _ = (-1 : ℚ) ^ (n + k) *
            (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℚ) * 4 ^ k := by
            rw [← hcomp, coeff_modifiedChebyshev_div_four_eq_add_choose]
  rw [← map_modifiedChebyshev (Int.castRingHom ℚ) n, coeff_map] at hQ
  simpa using hQ

/-- Explicit hypergeometric polynomial expansion of $to_n(X)$ over $\mathbb{Q}$:
$to_n(X) = \sum_{k=0}^n (-1)^{n+k} \frac{2n+1}{n+k+1}\binom{n+k+1}{2k+1} 4^k X^k$. -/
theorem modifiedChebyshev_eq_sum (n : ℕ) :
    modifiedChebyshev ℚ n =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
          (n + k + 1) * 4 ^ k) * X ^ k := by
  refine (as_sum_range' (modifiedChebyshev ℚ n) (n + 1) ?_).trans ?_
  · exact Nat.lt_succ_of_le (natDegree_modifiedChebyshev_le ℚ n)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [C_mul_X_pow_eq_monomial]
    congr 1
    rw [coeff_modifiedChebyshev_eq_choose ℚ n k, ← mul_choose_div_eq_choose_add_choose]
    ring

/-- Pointwise evaluation of the hypergeometric expansion of $to_n(x)$ over any characteristic-zero
field $K$ (including $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$). -/
theorem modifiedChebyshev_eval_eq_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (modifiedChebyshev K n).eval x =
      (2 * n + 1 : K) * ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : K) / (n + k + 1 : K) *
          (4 * x) ^ k := by
  rw [← map_modifiedChebyshev (Rat.castHom K) n, modifiedChebyshev_eq_sum, Polynomial.map_sum,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eval_mul, eval_C, eval_pow,
    eval_X, mul_pow]
  have hr : Rat.castHom K
      ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
        (n + k + 1) * 4 ^ k) =
      (-1 : K) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : K) /
        (n + k + 1) * 4 ^ k := by
    simp
  rw [hr]
  ring

private lemma modifiedChebyshev_comp_shift_eq_sum (a : ℚ) (n : ℕ) :
    (modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
          (n + k + 1)) * (X + C (a + 2)) ^ k := by
  nth_rw 1 [modifiedChebyshev_eq_sum n]
  rw [sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  have hbase : (X + C a + 2) * C (1 / 4 : ℚ) = (X + C (a + 2)) * C (1 / 4 : ℚ) := by
    rw [map_add, C_ofNat]; ring
  have h4 : C ((4 : ℚ) ^ k) * C ((1 / 4 : ℚ) ^ k) = (1 : ℚ[X]) := by
    rw [← C_mul, ← mul_pow]; norm_num
  rw [hbase, mul_pow, ← C_pow]
  calc
    C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ↑((n + k + 1).choose (2 * k + 1)) / (↑n + ↑k + 1) *
          4 ^ k) * ((X + C (a + 2)) ^ k * C ((1 / 4 : ℚ) ^ k))
        = C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ↑((n + k + 1).choose (2 * k + 1)) /
            (↑n + ↑k + 1)) * (C ((4 : ℚ) ^ k) * C ((1 / 4 : ℚ) ^ k)) * (X + C (a + 2)) ^ k := by
          rw [C_mul]; ring
    _ = C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ↑((n + k + 1).choose (2 * k + 1)) /
          (↑n + ↑k + 1)) * (X + C (a + 2)) ^ k := by rw [h4, mul_one]

/-- Shifted hypergeometric expansion of $to_n((X + 3) / 4)$ in powers of $X + 3$. -/
theorem modifiedChebyshev_comp_add_three_div_four (n : ℕ) :
    (modifiedChebyshev ℚ n).comp ((X + 3) * C (1 / 4 : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
          (n + k + 1)) * (X + 3) ^ k := by
  have h1 := modifiedChebyshev_comp_shift_eq_sum 1 n
  have hX3 : (X + C (1 : ℚ) + 2 : ℚ[X]) = X + 3 := by rw [map_one]; ring
  have hC3 : (X + C ((1 : ℚ) + 2) : ℚ[X]) = X + 3 := by norm_num; rfl
  rwa [hX3, hC3] at h1

/-- Double-sum binomial expansion of $to_n((X + 3) / 4)$ in powers of $X$. -/
theorem modifiedChebyshev_comp_add_three_div_four_expanded (n : ℕ) :
    (modifiedChebyshev ℚ n).comp ((X + 3) * C (1 / 4 : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
          (n + k + 1)) *
          ∑ i ∈ Finset.range (k + 1), C ((k.choose i : ℚ) * 3 ^ (k - i)) * X ^ i := by
  rw [modifiedChebyshev_comp_add_three_div_four]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [(Commute.all X (3 : ℚ[X])).add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (3 : ℚ[X]) = C 3 by rfl, ← C_pow, C_mul, ← C_eq_natCast]
  ring

private lemma coeff_X_add_C_pow_ite {R : Type*} [CommRing R] (c : R) (k t : ℕ) :
    ((X + C c) ^ k).coeff t = if t ≤ k then c ^ (k - t) * (k.choose t : R) else 0 := by
  rw [coeff_X_add_C_pow]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, mul_zero]

/-- Hypergeometric sum for $[X^t]\,to_n((X + a + 2) / 4)$ over $k \in [t, n]$ with natural-number
powers $(a + 2)^{k - t}$, valid for every $a \in \mathbb{Q}$ (including $a = -2$). -/
theorem coeff_modifiedChebyshev_shift_eq_sum_Icc (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (2 * n + 1 : ℚ) * ∑ k ∈ Finset.Icc t n,
        (-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1) *
          (k.choose t : ℚ) * (a + 2) ^ (k - t) := by
  rw [modifiedChebyshev_comp_shift_eq_sum, finsetSum_coeff, Finset.mul_sum]
  simp only [coeff_C_mul, coeff_X_add_C_pow_ite]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + k) * (2 * n + 1) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1) *
          (if t ≤ k then (a + 2) ^ (k - t) * (k.choose t : ℚ) else 0)
        = ∑ k ∈ Finset.range (n + 1), if t ≤ k then
            (2 * n + 1 : ℚ) * ((-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
              (n + k + 1) * (k.choose t : ℚ) * (a + 2) ^ (k - t)) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ k ∈ Finset.Icc t n,
          (2 * n + 1 : ℚ) * ((-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) /
            (n + k + 1) * (k.choose t : ℚ) * (a + 2) ^ (k - t)) := by
          rw [← Finset.sum_filter (p := fun k ↦ t ≤ k)]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega

/-- Hypergeometric sum for $[X^t]\,to_n((X + a + 2) / 4)$ over $0 \le k \le n$ with integer powers
$(a + 2)^{k - t}$, valid unconditionally for every $a \in \mathbb{Q}$ (at $a = -2$, terms with
$k < t$ vanish via $\binom{k}{t} = 0$ and the $k = t$ term evaluates $0^0 = 1$). -/
theorem coeff_modifiedChebyshev_shift (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (2 * n + 1 : ℚ) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1) *
          (k.choose t : ℚ) * (a + 2) ^ ((k : ℤ) - t) := by
  rw [coeff_modifiedChebyshev_shift_eq_sum_Icc]
  congr 1
  have hsub : (∑ k ∈ Finset.Icc t n,
        (-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1) *
          (k.choose t : ℚ) * (a + 2) ^ ((k : ℤ) - t)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1) *
          (k.choose t : ℚ) * (a + 2) ^ ((k : ℤ) - t) := by
    refine Finset.sum_subset
      (fun k hk ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hk).2]))
      fun k hk hnot ↦ ?_
    have hkt : k < t := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hk hnot; omega
    rw [Nat.choose_eq_zero_of_lt hkt, Nat.cast_zero, mul_zero, zero_mul]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have htk : t ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show ((k : ℤ) - t) = ((k - t : ℕ) : ℤ) by omega, zpow_natCast]

/-- Integer-valued binomial formula for $[X^t]\,to_n((X + a + 2) / 4)$ whenever $a \in \mathbb{Z}$,
showing that every coefficient of $to_n((X + a + 2)/4)$ is an integer. -/
theorem coeff_modifiedChebyshev_shift_intCast_eq_sum_Icc (a : ℤ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C (a : ℚ) + 2) * C (1 / 4 : ℚ))).coeff t =
      ((∑ k ∈ Finset.Icc t n,
        (-1 : ℤ) ^ (n + k) *
          (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) *
          (k.choose t : ℤ) * (a + 2) ^ (k - t) : ℤ) : ℚ) := by
  rw [coeff_modifiedChebyshev_shift_eq_sum_Icc, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := mul_choose_div_eq_choose_add_choose n k
  calc
    (2 * n + 1 : ℚ) * ((-1 : ℚ) ^ (n + k) * ↑((n + k + 1).choose (2 * k + 1)) / (↑n + ↑k + 1) *
          ↑(k.choose t) * (↑a + 2) ^ (k - t))
        = (-1 : ℚ) ^ (n + k) *
            ((2 * n + 1 : ℚ) * ↑((n + k + 1).choose (2 * k + 1)) / (↑n + ↑k + 1)) *
            ↑(k.choose t) * (↑a + 2) ^ (k - t) := by ring
    _ = ↑((-1 : ℤ) ^ (n + k) *
          (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) *
          (k.choose t : ℤ) * (a + 2) ^ (k - t)) := by
          rw [hc]; push_cast; ring

/-- Alternative hypergeometric form of $[X^t]\,to_n((X + a + 2) / 4)$ in powers of $-a - 2$:
$(-1)^{n-t}\sum_{k=0}^n \frac{2n+1}{2k+1}\binom{n+k}{2k}\binom{k}{t}(-a-2)^{k-t}$. -/
theorem coeff_modifiedChebyshev_shift_alt (a : ℚ) (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C a + 2) * C (1 / 4 : ℚ))).coeff t =
      (-1 : ℚ) ^ ((n : ℤ) - t) * ∑ k ∈ Finset.range (n + 1),
        (2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ((n + k).choose (2 * k) : ℚ) *
          (k.choose t : ℚ) * (-a - 2) ^ ((k : ℤ) - t) := by
  rw [neg_one_zpow_sub_eq_pow_add, coeff_modifiedChebyshev_shift_eq_sum_Icc, Finset.mul_sum,
    Finset.mul_sum]
  have hsub : (∑ k ∈ Finset.Icc t n,
        (-1 : ℚ) ^ (n + t) * ((2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ((n + k).choose (2 * k) : ℚ) *
          (k.choose t : ℚ) * (-a - 2) ^ ((k : ℤ) - t))) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + t) * ((2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ((n + k).choose (2 * k) : ℚ) *
          (k.choose t : ℚ) * (-a - 2) ^ ((k : ℤ) - t)) := by
    refine Finset.sum_subset
      (fun k hk ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hk).2]))
      fun k hk hnot ↦ ?_
    have hkt : k < t := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hk hnot; omega
    rw [Nat.choose_eq_zero_of_lt hkt, Nat.cast_zero, mul_zero, zero_mul, mul_zero]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have htk : t ≤ k := (Finset.mem_Icc.mp hk).1
  rw [show ((k : ℤ) - t) = ((k - t : ℕ) : ℤ) by omega, zpow_natCast]
  have hneg : (-a - 2 : ℚ) ^ (k - t) = (-1 : ℚ) ^ (k - t) * (a + 2) ^ (k - t) := by
    rw [← mul_pow]; congr 1; ring
  have hsign : (-1 : ℚ) ^ (n + t) * (-1 : ℚ) ^ (k - t) = (-1 : ℚ) ^ (n + k) := by
    rw [← pow_add, show n + t + (k - t) = n + k by omega]
  have hbin : (2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ((n + k).choose (2 * k) : ℚ) =
      (2 * n + 1 : ℚ) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1 : ℚ) := by
    rw [div_mul_eq_mul_div, ← choose_add_choose_eq_mul_div, ← mul_choose_div_eq_choose_add_choose]
  rw [hneg]
  symm
  calc
    (-1 : ℚ) ^ (n + t) * ((2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ↑((n + k).choose (2 * k)) *
          ↑(k.choose t) * ((-1 : ℚ) ^ (k - t) * (a + 2) ^ (k - t)))
        = ((-1 : ℚ) ^ (n + t) * (-1 : ℚ) ^ (k - t)) *
            ((2 * n + 1 : ℚ) / (2 * k + 1 : ℚ) * ↑((n + k).choose (2 * k))) *
            ↑(k.choose t) * (a + 2) ^ (k - t) := by ring
    _ = (-1 : ℚ) ^ (n + k) *
          ((2 * n + 1 : ℚ) * ↑((n + k + 1).choose (2 * k + 1)) / (n + k + 1 : ℚ)) *
          ↑(k.choose t) * (a + 2) ^ (k - t) := by rw [hsign, hbin]
    _ = (2 * n + 1 : ℚ) * ((-1 : ℚ) ^ (n + k) * ↑((n + k + 1).choose (2 * k + 1)) /
          (↑n + ↑k + 1) * ↑(k.choose t) * (a + 2) ^ (k - t)) := by ring

end RiordanAndHypergeometric

section SpecializationsAndWZ

private lemma coeff_invOfUnit_one_add_X_pow (R : Type*) [CommRing R] (m d : ℕ) :
    PowerSeries.coeff d (PowerSeries.invOfUnit (1 + PowerSeries.X) 1 ^ (m + 1) : PowerSeries R) =
      (-1 : R) ^ d * ((d + m).choose m : R) := by
  set I : PowerSeries R := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  have hI : (1 + PowerSeries.X) * I = 1 := PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp)
  induction m generalizing d with
  | zero =>
    rw [zero_add, pow_one, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    induction d with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
      simp
    | succ d ih =>
      have hd := congr_arg (PowerSeries.coeff (d + 1)) hI
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero d), add_eq_zero_iff_eq_neg] at hd
      rw [hd, ih, pow_succ]; ring
  | succ m ihm =>
    induction d with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        PowerSeries.constantCoeff_invOfUnit]
      simp
    | succ d ihd =>
      have hstep : (1 + PowerSeries.X) * I ^ (m + 2) = I ^ (m + 1) := by
        calc
          (1 + PowerSeries.X) * I ^ (m + 2) = ((1 + PowerSeries.X) * I) * I ^ (m + 1) := by ring
          _ = I ^ (m + 1) := by rw [hI, one_mul]
      have hd := congr_arg (PowerSeries.coeff (d + 1)) hstep
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul] at hd
      rw [eq_sub_iff_add_eq.mpr hd, ihm (d + 1), ihd, pow_succ,
        show d + 1 + m = d + m + 1 by omega,
        show d + (m + 1) = d + m + 1 by omega, show d + 1 + (m + 1) = d + m + 2 by omega]
      have hch : (((d + m + 2).choose (m + 1) : ℕ) : R) =
          ((d + m + 1).choose m : R) + ((d + m + 1).choose (m + 1) : R) := by
        rw [← Nat.cast_add]; rfl
      rw [hch]
      ring

/-- Closed form for $[X^t]\,to_n((X + 4) / 4)$ (the $a = 2$ specialization):
$[X^t]\,to_n((X + 4) / 4) = \binom{n + t}{2t}$. -/
theorem coeff_modifiedChebyshev_add_four_div_four (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + 4) * C (1 / 4 : ℚ))).coeff t =
      ((n + t).choose (2 * t) : ℚ) := by
  have harg : (X + C (2 : ℚ) + 2 : ℚ[X]) = X + 4 := by
    rw [map_ofNat]; ring
  rw [← harg, coeff_modifiedChebyshev_shift_eq_riordan 2 n t]
  have hsq : (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (1 + PowerSeries.X) ^ 2 := by
    rw [map_ofNat]; ring
  set I : PowerSeries ℚ := PowerSeries.invOfUnit (1 + PowerSeries.X) 1
  have hI : (1 + PowerSeries.X : PowerSeries ℚ) * I = 1 :=
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 (by simp)
  have hinv : PowerSeries.invOfUnit
      (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) 1 =
      I ^ 2 := by
    set U := PowerSeries.invOfUnit
      (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) 1
    have hU : (1 + PowerSeries.X) ^ 2 * U = 1 := by
      rw [← hsq]; exact PowerSeries.mul_invOfUnit _ 1 (by simp [sq])
    calc
      U = (I ^ 2 * (1 + PowerSeries.X) ^ 2) * U := by
        rw [← mul_pow, mul_comm _ (1 + PowerSeries.X), hI, one_pow, one_mul]
      _ = I ^ 2 := by rw [mul_assoc, hU, mul_one]
  have hpow : PowerSeries.X ^ t * (1 + PowerSeries.X) *
      (I ^ 2) ^ (t + 1) = PowerSeries.X ^ t * I ^ (2 * t + 1) := by
    calc
      PowerSeries.X ^ t * (1 + PowerSeries.X) * (I ^ 2) ^ (t + 1)
          = PowerSeries.X ^ t * ((1 + PowerSeries.X) * I) * I ^ (2 * t + 1) := by ring
      _ = PowerSeries.X ^ t * I ^ (2 * t + 1) := by rw [hI, mul_one]
  rw [hinv, hpow, PowerSeries.coeff_X_pow_mul']
  split_ifs with htn
  · rw [coeff_invOfUnit_one_add_X_pow ℚ (2 * t) (n - t), show n - t + 2 * t = n + t by omega]
    have hsign : (-1 : ℚ) ^ (n + t) * (-1 : ℚ) ^ (n - t) = 1 := by
      rw [← pow_add, show n + t + (n - t) = 2 * n by omega, pow_mul]
      norm_num
    rw [← mul_assoc, hsign, one_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Moriarty's binomial identity over $\mathbb{Q}$:
$(2n+1)\sum_{k=0}^n (-1)^{n+k}\frac{\binom{n+k+1}{2k+1}}{n+k+1}\binom{k}{t} 4^{k-t} =
\binom{n+t}{2t}$. -/
theorem moriarty_identity (n t : ℕ) :
    (2 * n + 1 : ℚ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n + k) * ((n + k + 1).choose (2 * k + 1) : ℚ) / (n + k + 1 : ℚ) *
        (k.choose t : ℚ) * (4 : ℚ) ^ ((k : ℤ) - t) = ((n + t).choose (2 * t) : ℚ) := by
  have h := coeff_modifiedChebyshev_shift 2 n t
  have harg : (X + C (2 : ℚ) + 2 : ℚ[X]) = X + 4 := by
    rw [map_ofNat]; ring
  rw [harg, coeff_modifiedChebyshev_add_four_div_four] at h
  norm_num at h
  exact h.symm

/-- Integer-cleared natural-power form of Moriarty's identity over $k \in [t, n]$. -/
theorem moriarty_identity_Icc_int (n t : ℕ) :
    ∑ k ∈ Finset.Icc t n,
      (-1 : ℤ) ^ (n + k) *
        (((n + k + 1).choose (2 * k + 1) + (n + k).choose (2 * k + 1) : ℕ) : ℤ) *
        (k.choose t : ℤ) * 4 ^ (k - t) = ((n + t).choose (2 * t) : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have h := coeff_modifiedChebyshev_shift_intCast_eq_sum_Icc 2 n t
  have harg : (X + C ((2 : ℤ) : ℚ) + 2 : ℚ[X]) = X + 4 := by
    rw [Int.cast_ofNat, map_ofNat]; ring
  rw [harg, coeff_modifiedChebyshev_add_four_div_four] at h
  norm_cast at h ⊢
  exact h.symm

/-- Normalized Wilf–Zeilberger summand $F_1(t, n, k)$ for Moriarty's identity at fixed $t$:
$$F_1(t, n, k) = (-1)^{n+k} \frac{2n+1}{n+k+1}
  \frac{\binom{n+k+1}{2k+1}\binom{k}{t}}{\binom{n+t}{2t}} 4^{k-t}.$$ -/
noncomputable def moriartyWZTerm (t n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + k) * (2 * n + 1 : ℚ) / (n + k + 1 : ℚ) *
    (((n + k + 1).choose (2 * k + 1) : ℚ) * (k.choose t : ℚ) /
      ((n + t).choose (2 * t) : ℚ)) *
    (4 : ℚ) ^ ((k : ℤ) - t)

/-- Explicit definition of `moriartyWZTerm`. -/
theorem moriartyWZTerm_def (t n k : ℕ) :
    moriartyWZTerm t n k =
      (-1 : ℚ) ^ (n + k) * (2 * n + 1 : ℚ) / (n + k + 1 : ℚ) *
        (((n + k + 1).choose (2 * k + 1) : ℚ) * (k.choose t : ℚ) /
          ((n + t).choose (2 * t) : ℚ)) *
        (4 : ℚ) ^ ((k : ℤ) - t) := by
  rfl

/-- Pole-free companion Wilf–Zeilberger certificate $G_1(t, n, k)$ for Moriarty's identity,
obtained after cancelling $(n - k + 1) / (2k + 1)$ against
$\binom{n+k+1}{2k+1} = \frac{n-k+1}{2k+1}\binom{n+k+1}{2k}$:
$$G_1(t, n, k) = (-1)^{n+k} \frac{2(n+1)(k-t)}{(n+k+1)(n+t+1)}
  \frac{\binom{n+k+1}{2k}\binom{k}{t}}{\binom{n+t}{2t}} 4^{k-t}.$$ -/
noncomputable def moriartyWZCert (t n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + k) * (2 * (n + 1 : ℚ) * ((k : ℚ) - t)) /
    ((n + k + 1 : ℚ) * (n + t + 1 : ℚ)) *
    (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
      ((n + t).choose (2 * t) : ℚ)) *
    (4 : ℚ) ^ ((k : ℤ) - t)

/-- Explicit definition of `moriartyWZCert`. -/
theorem moriartyWZCert_def (t n k : ℕ) :
    moriartyWZCert t n k =
      (-1 : ℚ) ^ (n + k) * (2 * (n + 1 : ℚ) * ((k : ℚ) - t)) /
        ((n + k + 1 : ℚ) * (n + t + 1 : ℚ)) *
        (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
          ((n + t).choose (2 * t) : ℚ)) *
        (4 : ℚ) ^ ((k : ℤ) - t) := by
  rfl

private lemma choose_two_mul_add_one_eq {n k : ℕ} (hkn : k ≤ n + 1) :
    ((n + k + 1).choose (2 * k + 1) : ℚ) * (2 * k + 1 : ℚ) =
      ((n : ℚ) - k + 1) * ((n + k + 1).choose (2 * k) : ℚ) := by
  have hnat := Nat.choose_succ_right_eq (n + k + 1) (2 * k)
  rw [mul_comm ((n + k + 1).choose (2 * k))] at hnat
  have hq : ((n + k + 1).choose (2 * k + 1) : ℚ) * (2 * k + 1 : ℚ) =
      ((n + k + 1 - 2 * k : ℕ) : ℚ) * ((n + k + 1).choose (2 * k) : ℚ) := by
    exact_mod_cast hnat
  have hle : 2 * k ≤ n + k + 1 := by omega
  rwa [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, show (n : ℚ) + k + 1 - 2 * k = (n : ℚ) - k + 1 by ring] at hq

/-- For $t \le n$ and $k \le n$ (so $\binom{n+t}{2t} \ne 0$, away from the removable singularity at
$k = n + 1$), the pole-free certificate `moriartyWZCert` coincides with Zeilberger's rational
multiple of `moriartyWZTerm`. -/
theorem moriartyWZCert_eq_mul_moriartyWZTerm {t n k : ℕ} (htn : t ≤ n) (hkn : k ≤ n) :
    moriartyWZCert t n k =
      moriartyWZTerm t n k *
        (2 * (n + 1 : ℚ) * ((k : ℚ) - t) * (2 * k + 1 : ℚ) /
          ((2 * n + 1 : ℚ) * (n + t + 1 : ℚ) * ((n : ℚ) - k + 1))) := by
  rw [moriartyWZCert_def, moriartyWZTerm_def]
  have hD0 : ((n + t).choose (2 * t) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 * t ≤ n + t)).ne'
  have h2k1 : (2 * k + 1 : ℚ) ≠ 0 := by positivity
  have h2n1 : (2 * n + 1 : ℚ) ≠ 0 := by positivity
  have hnt1 : (n + t + 1 : ℚ) ≠ 0 := by positivity
  have hnk1 : (n + k + 1 : ℚ) ≠ 0 := by positivity
  have hsub : ((n : ℚ) - k + 1) ≠ 0 := by
    have : (k : ℚ) ≤ n := by exact_mod_cast hkn
    linarith
  have hc : ((n + k + 1).choose (2 * k + 1) : ℚ) =
      ((n : ℚ) - k + 1) * ((n + k + 1).choose (2 * k) : ℚ) / (2 * k + 1 : ℚ) :=
    eq_div_of_mul_eq h2k1 (choose_two_mul_add_one_eq (Nat.le_succ_of_le hkn))
  rw [hc]
  field_simp [h2k1, h2n1, hnt1, hnk1, hsub, hD0]

private lemma choose_succ_two_mul_eq {n t : ℕ} (htn : t ≤ n) :
    ((n + 1 + t).choose (2 * t) : ℚ) =
      (n + t + 1 : ℚ) * ((n + t).choose (2 * t) : ℚ) / ((n : ℚ) - t + 1) := by
  have hnt0 : ((n : ℚ) - t + 1) ≠ 0 := by
    have : (t : ℚ) ≤ n := by exact_mod_cast htn
    linarith
  refine eq_div_of_mul_eq hnt0 ?_
  have hsym1 : (n + 1 + t).choose (2 * t) = (n + t + 1).choose (n - t + 1) := by
    rw [show n + 1 + t = n + t + 1 by omega, ← Nat.choose_symm (by omega : 2 * t ≤ n + t + 1)]
    congr 1; omega
  have hsym2 : (n + t).choose (2 * t) = (n + t).choose (n - t) := by
    rw [← Nat.choose_symm (by omega : 2 * t ≤ n + t)]; congr 1; omega
  rw [hsym1, hsym2]
  have hq : ((n + t + 1).choose (n - t + 1) : ℚ) * ((n - t + 1 : ℕ) : ℚ) =
      (n + t + 1 : ℚ) * ((n + t).choose (n - t) : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (n + t) (n - t)).symm
  rwa [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one] at hq

private lemma sub_mul_choose_succ_eq {t k : ℕ} (htk : t ≤ k) :
    (((k + 1 : ℕ) : ℚ) - t) * ((k + 1).choose t : ℚ) = (k + 1 : ℚ) * (k.choose t : ℚ) := by
  have hsym1 : (k + 1).choose t = (k + 1).choose (k - t + 1) := by
    rw [← Nat.choose_symm (by omega : t ≤ k + 1)]; congr 1; omega
  rw [hsym1, (Nat.choose_symm htk).symm]
  have hq : ((k + 1).choose (k - t + 1) : ℚ) * ((k - t + 1 : ℕ) : ℚ) =
      (k + 1 : ℚ) * (k.choose (k - t) : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq k (k - t)).symm
  rw [Nat.cast_add, Nat.cast_sub htk, Nat.cast_one] at hq
  rw [Nat.cast_add, Nat.cast_one]; linear_combination hq

/-- Exact Wilf–Zeilberger telescoping identity for Moriarty's identity ($t \le n$):
$F_1(t, n + 1, k) - F_1(t, n, k) = G_1(t, n, k + 1) - G_1(t, n, k)$ for every $k \in \mathbb{N}$. -/
theorem moriartyWZTerm_succ_sub {t n : ℕ} (htn : t ≤ n) (k : ℕ) :
    moriartyWZTerm t (n + 1) k - moriartyWZTerm t n k =
      moriartyWZCert t n (k + 1) - moriartyWZCert t n k := by
  by_cases htk : t ≤ k
  · by_cases hkn : k ≤ n + 1
    · rw [moriartyWZTerm_def, moriartyWZTerm_def, moriartyWZCert_def, moriartyWZCert_def]
      have hD0 : ((n + t).choose (2 * t) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : 2 * t ≤ n + t)).ne'
      have h2k1 : (2 * k + 1 : ℚ) ≠ 0 := by positivity
      have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
      have hnk1 : (n + k + 1 : ℚ) ≠ 0 := by positivity
      have hnt1 : (n + t + 1 : ℚ) ≠ 0 := by positivity
      have hnk2 : ((n + 1 : ℕ) + (k : ℚ) + 1) ≠ 0 := by positivity
      have hnk2' : ((n : ℚ) + ((k + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      have hnt0 : ((n : ℚ) - t + 1) ≠ 0 := by
        have : (t : ℚ) ≤ n := by exact_mod_cast htn
        linarith
      have hB1_eq : ((n + 1 + k + 1).choose (2 * k + 1) : ℚ) =
          (n + 1 + k + 1 : ℚ) * ((n + k + 1).choose (2 * k) : ℚ) / (2 * k + 1 : ℚ) := by
        refine eq_div_of_mul_eq h2k1 ?_
        have hm := Nat.add_one_mul_choose_eq (n + k + 1) (2 * k)
        rw [show n + k + 1 + 1 = n + 1 + k + 1 by omega] at hm
        have hq : ((n + 1 + k + 1 : ℕ) : ℚ) * ((n + k + 1).choose (2 * k) : ℚ) =
            ((n + 1 + k + 1).choose (2 * k + 1) : ℚ) * (2 * k + 1 : ℚ) := by exact_mod_cast hm
        simpa [Nat.cast_add] using hq.symm
      have hB2_eq : ((n + k + 1).choose (2 * k + 1) : ℚ) =
          ((n : ℚ) - k + 1) * ((n + k + 1).choose (2 * k) : ℚ) / (2 * k + 1 : ℚ) :=
        eq_div_of_mul_eq h2k1 (choose_two_mul_add_one_eq hkn)
      have hB3_eq : ((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) =
          (n + (k + 1) + 1 : ℚ) * ((n : ℚ) - k + 1) * ((n + k + 1).choose (2 * k) : ℚ) /
            ((2 * (k + 1 : ℚ)) * (2 * k + 1 : ℚ)) := by
        refine eq_div_of_mul_eq (by positivity) ?_
        have hm := Nat.add_one_mul_choose_eq (n + k + 1) (2 * k + 1)
        rw [show n + k + 1 + 1 = n + (k + 1) + 1 by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hm
        have ha : ((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) * (2 * (k + 1 : ℚ)) =
            (n + (k + 1) + 1 : ℚ) * ((n + k + 1).choose (2 * k + 1) : ℚ) := by
          have hq : ((n + (k + 1) + 1 : ℕ) : ℚ) * ((n + k + 1).choose (2 * k + 1) : ℚ) =
              ((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) * ((2 * (k + 1) : ℕ) : ℚ) := by
            exact_mod_cast hm
          simpa [Nat.cast_add, Nat.cast_mul] using hq.symm
        linear_combination (2 * k + 1 : ℚ) * ha +
          (n + (k + 1) + 1 : ℚ) * choose_two_mul_add_one_eq hkn
      rw [show (4 : ℚ) ^ (((k + 1 : ℕ) : ℤ) - t) = 4 * (4 : ℚ) ^ ((k : ℤ) - t) by
          rw [show ((k + 1 : ℕ) : ℤ) - t = ((k : ℤ) - t) + 1 by push_cast; ring,
            zpow_add_one₀ (by norm_num), mul_comm],
        show (-1 : ℚ) ^ (n + 1 + k) = -((-1 : ℚ) ^ (n + k)) by
          rw [show n + 1 + k = n + k + 1 by omega, pow_succ]; ring,
        show (-1 : ℚ) ^ (n + (k + 1)) = -((-1 : ℚ) ^ (n + k)) by rw [← add_assoc, pow_succ]; ring]
      set S : ℚ := (-1 : ℚ) ^ (n + k)
      set P : ℚ := (4 : ℚ) ^ ((k : ℤ) - t)
      have h1_eq : (-S) * (2 * ((n + 1 : ℕ) : ℚ) + 1) / (((n + 1 : ℕ) : ℚ) + k + 1) *
          (((n + 1 + k + 1).choose (2 * k + 1) : ℚ) * (k.choose t : ℚ) /
            ((n + 1 + t).choose (2 * t) : ℚ)) * P =
          S * (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P *
            (-((2 * (n : ℚ) + 3) * ((n : ℚ) - t + 1) / ((2 * k + 1 : ℚ) * (n + t + 1 : ℚ)))) := by
        rw [hB1_eq, choose_succ_two_mul_eq htn]
        push_cast at hnk2 ⊢; field_simp [hD0, hnt0, h2k1, hnt1, hnk2]; ring
      have h2_eq : S * (2 * n + 1 : ℚ) / (n + k + 1 : ℚ) *
          (((n + k + 1).choose (2 * k + 1) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P =
          S * (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P *
            ((2 * n + 1 : ℚ) * ((n : ℚ) - k + 1) / ((n + k + 1 : ℚ) * (2 * k + 1 : ℚ))) := by
        rw [hB2_eq]; field_simp [hD0, h2k1, hnk1]
      have h3_eq : (-S) * (2 * (n + 1 : ℚ) * (((k + 1 : ℕ) : ℚ) - t)) /
          (((n : ℚ) + ((k + 1 : ℕ) : ℚ) + 1) * (n + t + 1 : ℚ)) *
          (((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) * ((k + 1).choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * (4 * P) =
          S * (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P *
            (-(4 * (n + 1 : ℚ) * ((n : ℚ) - k + 1) / ((2 * k + 1 : ℚ) * (n + t + 1 : ℚ)))) := by
        have hmulK : (-S) * (2 * (n + 1 : ℚ) * (((k + 1 : ℕ) : ℚ) - t)) /
            (((n : ℚ) + ((k + 1 : ℕ) : ℚ) + 1) * (n + t + 1 : ℚ)) *
            (((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) * ((k + 1).choose t : ℚ) /
              ((n + t).choose (2 * t) : ℚ)) =
            (-S) * (2 * (n + 1 : ℚ)) * ((((k + 1 : ℕ) : ℚ) - t) * ((k + 1).choose t : ℚ)) *
              ((n + (k + 1) + 1).choose (2 * (k + 1)) : ℚ) /
              ((((n : ℚ) + ((k + 1 : ℕ) : ℚ) + 1) * (n + t + 1 : ℚ)) *
                ((n + t).choose (2 * t) : ℚ)) := by field_simp [hD0, hnt1, hnk2']
        rw [hmulK, sub_mul_choose_succ_eq htk, hB3_eq]
        push_cast at hnk2' ⊢; field_simp [hD0, h2k1, hk1, hnt1, hnk2']
      have h4_eq : S * (2 * (n + 1 : ℚ) * ((k : ℚ) - t)) /
          ((n + k + 1 : ℚ) * (n + t + 1 : ℚ)) *
          (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P =
          S * (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
            ((n + t).choose (2 * t) : ℚ)) * P *
            (2 * (n + 1 : ℚ) * ((k : ℚ) - t) / ((n + k + 1 : ℚ) * (n + t + 1 : ℚ))) := by ring
      rw [h1_eq, h2_eq, h3_eq, h4_eq]
      set M : ℚ := S * (((n + k + 1).choose (2 * k) : ℚ) * (k.choose t : ℚ) /
        ((n + t).choose (2 * t) : ℚ)) * P
      rw [← mul_sub M, ← mul_sub M]
      congr 1; field_simp [h2k1, hnk1, hnt1]; ring
    · rw [moriartyWZTerm_def, moriartyWZTerm_def, moriartyWZCert_def, moriartyWZCert_def,
        Nat.choose_eq_zero_of_lt (by omega : n + 1 + k + 1 < 2 * k + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + k + 1 < 2 * k + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + (k + 1) + 1 < 2 * (k + 1)),
        Nat.choose_eq_zero_of_lt (by omega : n + k + 1 < 2 * k)]
      simp
  · have hkt : k < t := not_le.mp htk
    rw [moriartyWZTerm_def, moriartyWZTerm_def, moriartyWZCert_def, moriartyWZCert_def,
      Nat.choose_eq_zero_of_lt hkt, Nat.cast_zero]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hkt) with hk1t | hkeq
    · rw [Nat.choose_eq_zero_of_lt hk1t, Nat.cast_zero]; ring
    · obtain rfl : t = k + 1 := hkeq.symm
      simp

/-- Finite-sum Wilf–Zeilberger telescoping proof that $\sum_{k=0}^n F_1(t, n, k) = 1$ for every
$t \le n$. -/
theorem sum_moriartyWZTerm_eq_one {t n : ℕ} (htn : t ≤ n) :
    ∑ k ∈ Finset.range (n + 1), moriartyWZTerm t n k = 1 := by
  induction n, htn using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_single t]
    · rw [moriartyWZTerm_def, sub_self, zpow_zero, mul_one]
      simp only [show t + t = 2 * t by omega, pow_mul, neg_one_sq, one_pow, Nat.choose_self,
        Nat.cast_one, mul_one, div_one]
      exact (div_eq_one_iff_eq (by positivity)).mpr (by ring)
    · intro k hk hkt
      have hlt : k < t := by
        have := Finset.mem_range.mp hk
        omega
      rw [moriartyWZTerm_def, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_div,
        mul_zero, zero_mul]
    · intro ht
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) ht
  | succ m htm ih =>
    have hvan : moriartyWZTerm t m (m + 1) = 0 := by
      rw [moriartyWZTerm_def,
        Nat.choose_eq_zero_of_lt (by omega : m + (m + 1) + 1 < 2 * (m + 1) + 1)]
      simp
    have hsum_m : ∑ k ∈ Finset.range (m + 2), moriartyWZTerm t m k = 1 := by
      rw [Finset.sum_range_succ, ih, hvan, add_zero]
    have hcert0 : moriartyWZCert t m 0 = 0 := by
      rw [moriartyWZCert_def]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ht0)]; simp
    have hcert_top : moriartyWZCert t m (m + 2) = 0 := by
      rw [moriartyWZCert_def,
        Nat.choose_eq_zero_of_lt (by omega : m + (m + 2) + 1 < 2 * (m + 2))]
      simp
    have hdiff : (∑ k ∈ Finset.range (m + 2), moriartyWZTerm t (m + 1) k) -
        ∑ k ∈ Finset.range (m + 2), moriartyWZTerm t m k = 0 := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun k _ ↦ moriartyWZTerm_succ_sub htm k,
        Finset.sum_range_sub (fun k ↦ moriartyWZCert t m k) (m + 2), hcert_top, hcert0, sub_self]
    linarith

end SpecializationsAndWZ

end Papers.arxiv_2409_20400
