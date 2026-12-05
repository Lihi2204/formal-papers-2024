module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2409_13212.Defs

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Nonsingularity of Superspecial Genus-Two Rosenhain Parameters

This module formalizes the nonsingularity criterion for superspecial genus-two curves in Rosenhain
form from Harashita and Yamamoto (`arXiv:2409.13212`):

- The Legendre Hasse polynomial $H_p(t) = \sum_{i=0}^{(p-1)/2} \binom{(p-1)/2}{i}^2 t^i$, its
  values at $0$ and $1$, its differential equation in characteristic $p > 2$, and Igusa's
  separability theorem.
- The Legendre cubic $g(x) = x(x - 1)(x - t)$, Ryo Ohashi's relation $\delta_{p-2} = t \delta_p$,
  the derivative relation for $\delta_p$, and nonvanishing of $\delta_p$ and $\delta_{p-2}$ when
  $\delta_{p-1} = 0$.
- Invariance of the vanishing Cartier–Manin matrix under affine changes $x \mapsto u x + v$.
- Nonsingularity of superspecial genus-two Rosenhain tuples $(\lambda_1, \lambda_2, \lambda_3)$.

All results are proved under standard Lean axioms.

## Source correspondence

- `PDE-GenusOne` (`Proof_ver.tex:178-192`): `hassePoly`, `hassePoly_eval_zero`,
  `hassePoly_eval_one`, `hassePoly_ode`, `hassePoly_separable`.
- Cubic expansion and Ryo Ohashi's relation (`Proof_ver.tex:1002-1012`): `legendreCubic`,
  `coeff_legendreCubic_pow_pred_p`, `coeff_legendreCubic_pow_p_sub_two_eq`,
  `coeff_legendreCubic_pow_p_eq`, `coeff_legendreCubic_pow_p_ne_zero`.
- Linear coordinate-change invariance (`Proof_ver.tex:990-991`):
  `cartierManin_vanish_comp_linear`.
- `prop:SspImpliesNonsing` (`Proof_ver.tex:977-1013`): `mem_zeroLocus_cartierManinIdeal_iff`,
  `superspecial_implies_nonsingular`, `superspecial_implies_nonsingular_of_mem_zeroLocus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open Polynomial

section HassePoly

private lemma two_mul_half_pred_eq {p : ℕ} (hp : Odd p) : 2 * ((p - 1) / 2) = p - 1 := by
  rcases hp with ⟨k, rfl⟩; omega

private lemma three_le_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le; omega

private lemma two_ne_zero_in_charP {K : Type*} [CommRing K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) : (2 : K) ≠ 0 := fun h ↦ by
  have hle := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h))
  have := (Fact.out : p.Prime).two_le; omega

private lemma two_mul_half_pred_cast {K : Type*} [CommRing K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) : (2 : K) * (((p - 1) / 2 : ℕ) : K) = -1 := by
  have h3 := three_le_of_prime_ne_two hp2
  have h2e := two_mul_half_pred_eq ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have hcast : ((2 * ((p - 1) / 2) + 1 : ℕ) : K) = (p : K) := congrArg Nat.cast (by omega)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharP.cast_eq_zero K p] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

private lemma choose_succ_cast {K : Type*} [CommRing K] {e n : ℕ} (hn : n ≤ e) :
    ((n : K) + 1) * (Nat.choose e (n + 1) : K) = ((e : K) - (n : K)) * (Nat.choose e n : K) := by
  simpa [Nat.cast_sub hn] using congrArg (Nat.cast : ℕ → K)
    (show (n + 1) * Nat.choose e (n + 1) = (e - n) * Nat.choose e n by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm])

/-- The Legendre Hasse polynomial
$H_p(t) = \sum_{i=0}^{(p-1)/2} \binom{(p-1)/2}{i}^2 t^i$. -/
noncomputable def hassePoly (K : Type*) [CommRing K] (p : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C ((Nat.choose ((p - 1) / 2) i : K) ^ 2) * Polynomial.X ^ i

@[simp]
theorem coeff_hassePoly (K : Type*) [CommRing K] (p i : ℕ) :
    (hassePoly K p).coeff i = (Nat.choose ((p - 1) / 2) i : K) ^ 2 := by
  unfold hassePoly; rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_pow (by decide)]

/-- The degree of the Legendre Hasse polynomial $H_p(t)$ is at most $(p - 1)/2$. -/
theorem natDegree_hassePoly_le (K : Type*) [CommRing K] (p : ℕ) :
    (hassePoly K p).natDegree ≤ (p - 1) / 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_hassePoly, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_pow (by decide)]

private lemma eval_hassePoly_eq_sum (K : Type*) [CommRing K] (p : ℕ) (t : K) :
    (hassePoly K p).eval t =
      ∑ i ∈ Finset.range ((p - 1) / 2 + 1), (Nat.choose ((p - 1) / 2) i : K) ^ 2 * t ^ i := by
  change evalRingHom t (hassePoly K p) = _; unfold hassePoly; rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- The Legendre Hasse polynomial satisfies $H_p(0) = 1$. -/
theorem hassePoly_eval_zero (K : Type*) [CommRing K] (p : ℕ) : (hassePoly K p).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_hassePoly, Nat.choose_zero_right, Nat.cast_one, one_pow]

/-- Over a field of odd prime characteristic $p$, the Legendre Hasse polynomial satisfies
$H_p(1) \ne 0$. -/
theorem hassePoly_eval_one (K : Type*) [Field K] (p : ℕ)
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) : (hassePoly K p).eval 1 ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  set e := (p - 1) / 2
  have h2e := two_mul_half_pred_eq (hp_prime.odd_of_ne_two hp2)
  have h3 := three_le_of_prime_ne_two hp2
  have heval : (hassePoly K p).eval 1 = ((Nat.choose (2 * e) e : ℕ) : K) := by
    rw [eval_hassePoly_eq_sum]
    simp only [one_pow, mul_one, ← Nat.cast_pow, ← Nat.cast_sum, Nat.sum_range_choose_sq]; rfl
  rw [heval, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hdvd
  have hle : p ≤ 2 * e := hp_prime.dvd_factorial.mp <| by
    rw [← Nat.choose_mul_factorial_mul_factorial (n := 2 * e) (k := e) (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  omega

private lemma coeff_X_mul_deriv {K : Type*} [CommRing K] (f : Polynomial K) (n : ℕ) :
    (X * derivative f).coeff n = (n : K) * f.coeff n := by
  cases n with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma coeff_X_sq_mul_deriv2 {K : Type*} [CommRing K] (f : Polynomial K) (n : ℕ) :
    (X ^ 2 * derivative (derivative f)).coeff n = (n : K) * ((n : K) - 1) * f.coeff n := by
  rcases n with _ | _ | m
  · simp
  · rw [coeff_X_pow_mul']; simp
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]; push_cast; ring

/-- The Legendre Hasse polynomial $H_p(t)$ satisfies the Gauss hypergeometric differential
equation $t(1 - t) H_p''(t) + (1 - 2t) H_p'(t) - \frac{1}{4} H_p(t) = 0$ in characteristic
$p > 2$. -/
theorem hassePoly_ode (K : Type*) [Field K] (p : ℕ)
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) :
    Polynomial.X * (1 - Polynomial.X) *
        Polynomial.derivative (Polynomial.derivative (hassePoly K p)) +
      (1 - 2 * Polynomial.X) * Polynomial.derivative (hassePoly K p) -
      Polynomial.C ((4 : K)⁻¹) * hassePoly K p = 0 := by
  set H := hassePoly K p
  set e := (p - 1) / 2
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero (two_ne_zero_in_charP hp2) (two_ne_zero_in_charP hp2)
  have he2 : (2 : K) * (e : K) = -1 := two_mul_half_pred_cast hp2
  rw [show X * (1 - X) * derivative (derivative H) + (1 - 2 * X) * derivative H -
        C (4 : K)⁻¹ * H =
      X * derivative (derivative H) - X ^ 2 * derivative (derivative H) + derivative H -
        C (2 : K) * (X * derivative H) - C (4 : K)⁻¹ * H by rw [C_ofNat]; ring]
  ext n
  simp only [coeff_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_X_sq_mul_deriv2,
    coeff_derivative, coeff_X_mul_deriv, H, coeff_hassePoly]
  have hsq : ((e : K) - (n : K)) ^ 2 = (n : K) ^ 2 + (n : K) + (4 : K)⁻¹ := by
    have h4 : (4 : K) * (4 : K)⁻¹ = 1 := mul_inv_cancel₀ h4ne
    have h0 : (4 : K) * (((e : K) - (n : K)) ^ 2 - ((n : K) ^ 2 + (n : K) + (4 : K)⁻¹)) = 0 := by
      linear_combination (2 * (e : K) - 4 * (n : K) - 1) * he2 - h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4ne)
  have hterm : (((n : K) + 1) * (Nat.choose e (n + 1) : K)) ^ 2 =
      (((e : K) - (n : K)) * (Nat.choose e n : K)) ^ 2 := by
    by_cases hn : n ≤ e
    · rw [choose_succ_cast hn]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  linear_combination hterm + (Nat.choose e n : K) ^ 2 * hsq

private lemma derivative_taylor {K : Type*} [CommRing K] (t : K) (f : Polynomial K) :
    derivative (taylor t f) = taylor t (derivative f) := by
  rw [taylor_apply, taylor_apply, derivative_comp]; simp

/-- Igusa's separability theorem: every root $t$ of the Legendre Hasse polynomial $H_p$ in a field
of characteristic $p > 2$ satisfies $t \neq 0$, $t \neq 1$, and $H_p'(t) \neq 0$. -/
theorem hassePoly_separable {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) {t : K} (ht : (hassePoly K p).eval t = 0) :
    t ≠ 0 ∧ t ≠ 1 ∧ (Polynomial.derivative (hassePoly K p)).eval t ≠ 0 := by
  have ht0 : t ≠ 0 := by
    rintro rfl; have h1 := hassePoly_eval_zero K p; rw [ht] at h1; exact zero_ne_one h1
  have ht1 : t ≠ 1 := by rintro rfl; exact hassePoly_eval_one K p hp2 ht
  refine ⟨ht0, ht1, fun hdt ↦ ?_⟩
  set Q : Polynomial K := taylor t (hassePoly K p)
  have hQode :
      C (t * (1 - t)) * derivative (derivative Q) +
        C (1 - 2 * t) * (X * derivative (derivative Q)) - X ^ 2 * derivative (derivative Q) +
        C (1 - 2 * t) * derivative Q - C (2 : K) * (X * derivative Q) - C (4 : K)⁻¹ * Q = 0 := by
    have h0 := congrArg (taylorAlgHom t) (hassePoly_ode K p hp2)
    simp only [map_zero, map_sub, map_add, map_mul, map_one, map_ofNat, taylorAlgHom_apply,
      taylor_X, taylor_C, ← derivative_taylor] at h0
    rw [← h0]; simp only [map_mul, map_sub, map_one, map_ofNat]; ring
  have hne_nat : ∀ j : ℕ, 0 < j → j < p → (j : K) ≠ 0 := fun j hj0 hjp ↦ by
    rw [ne_eq, CharP.cast_eq_zero_iff K p]; exact Nat.not_dvd_of_pos_of_lt hj0 hjp
  have hQcoeff : ∀ k : ℕ, k ≤ (p - 1) / 2 → Q.coeff k = 0 := fun k ↦ by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases k with _ | _ | n
      · rw [taylor_coeff_zero, ht]
      · rw [taylor_coeff_one, hdt]
      · have hcn := congrArg (fun f : Polynomial K ↦ f.coeff n) hQode
        simp only [coeff_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_X_sq_mul_deriv2,
          coeff_derivative, coeff_X_mul_deriv, ih n (by omega) (by omega),
          ih (n + 1) (by omega) (by omega), mul_zero, zero_mul, add_zero, sub_zero] at hcn
        have hne_c : t * (1 - t) * (((n + 2 : ℕ) : K) * ((n + 1 : ℕ) : K)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr ht1.symm))
            (mul_ne_zero (hne_nat (n + 2) (by omega) (by omega))
              (hne_nat (n + 1) (by omega) (by omega)))
        exact (mul_eq_zero.mp (show _ * Q.coeff (n + 2) = 0 by
          convert hcn using 1; push_cast; ring)).resolve_left hne_c
  have hQdeg : Q.natDegree ≤ (p - 1) / 2 := by
    rw [natDegree_taylor]; exact natDegree_hassePoly_le K p
  have hQzero : Q = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k ≤ (p - 1) / 2
    · exact hQcoeff k hk
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (by omega))
  have h1 := hassePoly_eval_zero K p
  rw [(taylor_eq_zero t (hassePoly K p)).mp hQzero, eval_zero] at h1
  exact zero_ne_one h1

end HassePoly

section LegendreCubic

/-- The Legendre cubic polynomial $g(x) = x(x - 1)(x - t)$. -/
noncomputable def legendreCubic {K : Type*} [CommRing K] (t : K) : Polynomial K :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C t)

private lemma coeff_X_sub_C_pow {K : Type*} [CommRing K] (a : K) (e j : ℕ) :
    ((X - C a) ^ e).coeff j = (-a) ^ (e - j) * (Nat.choose e j : K) := by
  rw [show X - C a = X + C (-a) by rw [map_neg, sub_eq_add_neg], coeff_X_add_C_pow]

private lemma coeff_legendreCubic_pow_add {K : Type*} [CommRing K] (t : K) (e m : ℕ) :
    ((legendreCubic t) ^ e).coeff (m + e) =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ (e - i) * (Nat.choose e i : K) *
          ((-t) ^ (e - (m - i)) * (Nat.choose e (m - i) : K)) := by
  have hpow : (legendreCubic t) ^ e = X ^ e * ((X - 1) ^ e * (X - C t) ^ e) := by
    unfold legendreCubic; rw [mul_pow, mul_pow, mul_assoc]
  rw [hpow, coeff_X_pow_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (X - 1 : Polynomial K) = X - C 1 by simp, coeff_X_sub_C_pow, coeff_X_sub_C_pow]

/-- For odd $p$, the $x^{p-1}$-coefficient of $(x(x - 1)(x - t))^{(p-1)/2}$ equals
$(-1)^{(p-1)/2} H_p(t)$. -/
theorem coeff_legendreCubic_pow_pred_p {K : Type*} [CommRing K] {p : ℕ}
    (hp : Odd p) (t : K) :
    ((legendreCubic t) ^ ((p - 1) / 2)).coeff (p - 1) =
      (-1 : K) ^ ((p - 1) / 2) * (hassePoly K p).eval t := by
  set e := (p - 1) / 2
  have h2e : p - 1 = e + e := by have := two_mul_half_pred_eq hp; omega
  rw [h2e, coeff_legendreCubic_pow_add, eval_hassePoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hie : i ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.sub_sub_self hie, Nat.choose_symm hie, neg_eq_neg_one_mul t, mul_pow]
  have hpow : (-1 : K) ^ (e - i) * (-1 : K) ^ i = (-1 : K) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hie]
  linear_combination (Nat.choose e i : K) ^ 2 * t ^ i * hpow

private lemma coeff_legendreCubic_pow_p_sum {K : Type*} [CommRing K] {p : ℕ}
    (hp : Odd p) (hp3 : 3 ≤ p) (t : K) :
    ((legendreCubic t) ^ ((p - 1) / 2)).coeff p =
      (-1 : K) ^ ((p - 1) / 2 + 1) *
        ∑ i ∈ Finset.range ((p - 1) / 2),
          (Nat.choose ((p - 1) / 2) i : K) * (Nat.choose ((p - 1) / 2) (i + 1) : K) * t ^ i := by
  set e := (p - 1) / 2
  have hp_eq : p = (e + 1) + e := by have := two_mul_half_pred_eq hp; omega
  rw [hp_eq, coeff_legendreCubic_pow_add, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : Nat.choose e (e + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self e)
  simp only [hlast, Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt : i < e := Finset.mem_range.mp hi
  rw [show e + 1 - (i + 1) = e - i by omega, show e - (e - i) = i by omega,
    Nat.choose_symm (by omega), neg_eq_neg_one_mul t, mul_pow]
  have hsign : (-1 : K) ^ (e - (i + 1)) * (-1 : K) ^ i = (-1 : K) ^ (e + 1) := by
    calc (-1 : K) ^ (e - (i + 1)) * (-1 : K) ^ i
        = (-1 : K) ^ (e - (i + 1) + i) * (-1 : K) ^ 2 := by rw [← pow_add]; norm_num
      _ = (-1 : K) ^ (e + 1) := by rw [← pow_add]; congr 1; omega
  linear_combination (Nat.choose e i : K) * (Nat.choose e (i + 1) : K) * t ^ i * hsign

/-- Ryo Ohashi's relation $\delta_{p-2} = t \delta_p$ between the $x^{p-2}$- and
$x^p$-coefficients of $(x(x - 1)(x - t))^{(p-1)/2}$. -/
theorem coeff_legendreCubic_pow_p_sub_two_eq {K : Type*} [CommRing K] {p : ℕ}
    (hp : Odd p) (hp3 : 3 ≤ p) (t : K) :
    ((legendreCubic t) ^ ((p - 1) / 2)).coeff (p - 2) =
      t * ((legendreCubic t) ^ ((p - 1) / 2)).coeff p := by
  set e := (p - 1) / 2
  have hpm2 : p - 2 = (e - 1) + e := by have := two_mul_half_pred_eq hp; omega
  rw [coeff_legendreCubic_pow_p_sum hp hp3 t, hpm2, coeff_legendreCubic_pow_add,
    show e - 1 + 1 = e by omega, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt : i < e := Finset.mem_range.mp hi
  have hch : Nat.choose e (e - 1 - i) = Nat.choose e (i + 1) := by
    rw [show e - 1 - i = e - (i + 1) by omega, Nat.choose_symm (by omega)]
  rw [show e - (e - 1 - i) = i + 1 by omega, hch, neg_eq_neg_one_mul t, mul_pow, pow_succ]
  have hsign : (-1 : K) ^ (e - i) * ((-1 : K) ^ i * (-1 : K)) = (-1 : K) ^ (e + 1) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), pow_succ]
  linear_combination (Nat.choose e i : K) * (Nat.choose e (i + 1) : K) * (t ^ i * t) * hsign

/-- Over a field of odd prime characteristic $p$, the $x^p$-coefficient $\delta_p$ of
$(x(x - 1)(x - t))^{(p-1)/2}$ satisfies
$(-1)^{(p-1)/2 + 1} \delta_p = 2(1 - t) H_p'(t) - H_p(t)$. -/
theorem coeff_legendreCubic_pow_p_eq {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) (t : K) :
    (-1 : K) ^ ((p - 1) / 2 + 1) * ((legendreCubic t) ^ ((p - 1) / 2)).coeff p =
      2 * (1 - t) * (Polynomial.derivative (hassePoly K p)).eval t - (hassePoly K p).eval t := by
  set e := (p - 1) / 2
  have he2 : (2 : K) * (e : K) = -1 := two_mul_half_pred_cast hp2
  rw [coeff_legendreCubic_pow_p_sum ((Fact.out : p.Prime).odd_of_ne_two hp2)
      (three_le_of_prime_ne_two hp2) t, ← mul_assoc, ← pow_add,
    show (-1 : K) ^ (e + 1 + (e + 1)) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
  have hlhs :
      ∑ i ∈ Finset.range e, (Nat.choose e i : K) * (Nat.choose e (i + 1) : K) * t ^ i =
        ∑ i ∈ Finset.range (e + 1),
          (Nat.choose e i : K) * (Nat.choose e (i + 1) : K) * t ^ i := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self e)]; simp
  have hH' : (derivative (hassePoly K p)).eval t =
      ∑ i ∈ Finset.range (e + 1), ((i : K) + 1) * (Nat.choose e (i + 1) : K) ^ 2 * t ^ i := by
    have hdeg : (derivative (hassePoly K p)).natDegree < e + 1 :=
      lt_of_le_of_lt (natDegree_derivative_le (hassePoly K p))
        (lt_of_le_of_lt (Nat.sub_le _ 1)
          (lt_of_le_of_lt (natDegree_hassePoly_le K p) (Nat.lt_succ_self e)))
    rw [eval_eq_sum_range' hdeg]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_derivative, coeff_hassePoly]; ring
  have htH' : t * (derivative (hassePoly K p)).eval t =
      ∑ i ∈ Finset.range (e + 1), (i : K) * (Nat.choose e i : K) ^ 2 * t ^ i := by
    rw [hH', Finset.mul_sum, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self e),
      Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    simp only [mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rw [pow_succ]; ring
  rw [hlhs, show 2 * (1 - t) * (derivative (hassePoly K p)).eval t - (hassePoly K p).eval t =
      2 * (derivative (hassePoly K p)).eval t - 2 * (t * (derivative (hassePoly K p)).eval t) -
        (hassePoly K p).eval t by ring,
    htH', hH', eval_hassePoly_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hbin := choose_succ_cast (K := K) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  linear_combination
    t ^ i * ((Nat.choose e i : K) ^ 2 * he2 -
      (Nat.choose e i : K) * (Nat.choose e (i + 1) : K) * he2 -
      2 * (Nat.choose e (i + 1) : K) * hbin + 2 * (Nat.choose e i : K) * hbin)

/-- If the $x^{p-1}$-coefficient of $(x(x - 1)(x - t))^{(p-1)/2}$ vanishes over a field of odd
prime characteristic $p$, then $t \ne 0$, $t \ne 1$, and both the $x^p$- and
$x^{p-2}$-coefficients are nonzero. -/
theorem coeff_legendreCubic_pow_p_ne_zero {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) {t : K}
    (ht : ((legendreCubic t) ^ ((p - 1) / 2)).coeff (p - 1) = 0) :
    t ≠ 0 ∧ t ≠ 1 ∧
      ((legendreCubic t) ^ ((p - 1) / 2)).coeff p ≠ 0 ∧
      ((legendreCubic t) ^ ((p - 1) / 2)).coeff (p - 2) ≠ 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hH0 : (hassePoly K p).eval t = 0 := by
    rw [coeff_legendreCubic_pow_pred_p hp_odd t] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨ht0, ht1, hdt⟩ := hassePoly_separable hp2 hH0
  have hdp : ((legendreCubic t) ^ ((p - 1) / 2)).coeff p ≠ 0 := by
    intro h0
    have heq := coeff_legendreCubic_pow_p_eq hp2 t
    rw [h0, hH0, mul_zero, sub_zero] at heq
    exact mul_ne_zero (mul_ne_zero (two_ne_zero_in_charP hp2) (sub_ne_zero.mpr ht1.symm)) hdt
      heq.symm
  exact ⟨ht0, ht1, hdp, by
    rw [coeff_legendreCubic_pow_p_sub_two_eq hp_odd (three_le_of_prime_ne_two hp2) t]
    exact mul_ne_zero ht0 hdp⟩

end LegendreCubic

section CoordinateChange

private lemma coeff_comp_C_mul_X {K : Type*} [CommRing K] (g : Polynomial K) (u : K) (k : ℕ) :
    (g.comp (C u * X)).coeff k = u ^ k * g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]

private lemma coeff_taylor_eq_sum {K : Type*} [CommRing K] (g : Polynomial K) (v : K) (k : ℕ) :
    (taylor v g).coeff k =
      ∑ m ∈ Finset.range (g.natDegree + 1), g.coeff m * (v ^ (m - k) * (Nat.choose m k : K)) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  rw [map_sum, finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow]

/-- Invariance of the vanishing of the genus-two Cartier–Manin matrix under affine coordinate
changes $x \mapsto u x + v$ in characteristic $p > 2$. -/
theorem cartierManin_vanish_comp_linear {K : Type*} [CommRing K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) {f : Polynomial K} (hf : f.natDegree ≤ 5)
    (u v : K)
    (hM : ∀ i j : Fin 2,
      (f ^ ((p - 1) / 2)).coeff ((i.val + 1) * p - (j.val + 1)) = 0) :
    ∀ i j : Fin 2,
      ((f.comp (Polynomial.C u * Polynomial.X + Polynomial.C v)) ^ ((p - 1) / 2)).coeff
        ((i.val + 1) * p - (j.val + 1)) = 0 := by
  set e := (p - 1) / 2
  have h2e := two_mul_half_pred_eq ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have h3 := three_le_of_prime_ne_two hp2
  intro i j
  rw [show (f.comp (C u * X + C v)) ^ e = (taylor v (f ^ e)).comp (C u * X) by
      rw [taylor_pow, taylor_apply, pow_comp, comp_assoc, add_comp, X_comp, C_comp],
    coeff_comp_C_mul_X]
  suffices htrans : (taylor v (f ^ e)).coeff ((i.val + 1) * p - (j.val + 1)) = 0 by
    rw [htrans, mul_zero]
  set k := (i.val + 1) * p - (j.val + 1)
  rw [coeff_taylor_eq_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ≤ 5 * e := by
    have hdeg := natDegree_pow_le (p := f) (n := e)
    have hmlt := Finset.mem_range.mp hm; nlinarith
  have hlucas : (Nat.choose m k : K) =
      (Nat.choose (m % p) (k % p) : K) * (Nat.choose (m / p) (k / p) : K) := by
    rw [← Nat.cast_mul]
    exact (CharP.cast_eq_iff_mod_eq K p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p))
  by_cases hlt : m % p < k % p
  · rw [hlucas, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, mul_zero, mul_zero]
  · have hkp : k % p = p - (j.val + 1) := by
      have hk_eq : k = (p - (j.val + 1)) + p * i.val := by
        dsimp only [k]; rw [add_mul, one_mul, mul_comm i.val p]; omega
      rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hmp_lt : m % p < p := Nat.mod_lt m (by omega)
    have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
    have hdiv_lt : m / p < 2 := by
      by_contra hge
      have h2p : p * 2 ≤ p * (m / p) := Nat.mul_le_mul_left p (by omega)
      omega
    have hm_eq : m = (⟨m / p, hdiv_lt⟩ : Fin 2).val.succ * p -
        (⟨p - 1 - m % p, by omega⟩ : Fin 2).val.succ := by
      change m = (m / p + 1) * p - (p - 1 - m % p + 1)
      rw [add_mul, one_mul, mul_comm (m / p) p]; omega
    rw [hm_eq, hM ⟨m / p, hdiv_lt⟩ ⟨p - 1 - m % p, by omega⟩, zero_mul]

end CoordinateChange

section Nonsingularity

private lemma not_cartierManin_zero_of_double_root_zero {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) (a b : K)
    (hM : ∀ i j : Fin 2,
      ((X ^ 2 * (X - 1) * (X - C a) * (X - C b)) ^ ((p - 1) / 2)).coeff
        ((i.val + 1) * p - (j.val + 1)) = 0) :
    False := by
  set e := (p - 1) / 2
  have h2e := two_mul_half_pred_eq ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have h3 := three_le_of_prime_ne_two hp2
  set f : Polynomial K := X ^ 2 * (X - 1) * (X - C a) * (X - C b)
  have hab : a = 0 ∨ b = 0 := by
    have hpow : f ^ e = X ^ (p - 1) * ((X - 1) ^ e * ((X - C a) ^ e * (X - C b) ^ e)) := by
      rw [show f ^ e = (X ^ 2) ^ e * ((X - 1) ^ e * ((X - C a) ^ e * (X - C b) ^ e)) by
        dsimp only [f]; rw [mul_pow, mul_pow, mul_pow, mul_assoc, mul_assoc], ← pow_mul, h2e]
    have hc_pm1 : (f ^ e).coeff (p - 1) = 0 := by simpa using hM 0 0
    have hcoeff0 := coeff_X_pow_mul ((X - 1) ^ e * ((X - C a) ^ e * (X - C b) ^ e)) (p - 1) 0
    rw [zero_add] at hcoeff0; rw [hpow, hcoeff0, coeff_zero_eq_eval_zero] at hc_pm1
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, zero_sub] at hc_pm1
    have h0 := (mul_eq_zero.mp hc_pm1).resolve_left (pow_ne_zero e (by norm_num))
    exact (mul_eq_zero.mp h0).imp (fun h ↦ neg_eq_zero.mp (eq_zero_of_pow_eq_zero h))
      (fun h ↦ neg_eq_zero.mp (eq_zero_of_pow_eq_zero h))
  obtain ⟨t, hft⟩ : ∃ t : K, f = X ^ 2 * legendreCubic t := by
    rcases hab with rfl | rfl
    · exact ⟨b, by dsimp only [f, legendreCubic]; simp only [map_zero, sub_zero]; ring⟩
    · exact ⟨a, by dsimp only [f, legendreCubic]; simp only [map_zero, sub_zero]; ring⟩
  have hshift (d : ℕ) : (f ^ e).coeff (d + (p - 1)) = ((legendreCubic t) ^ e).coeff d := by
    rw [hft, mul_pow, ← pow_mul, h2e, coeff_X_pow_mul]
  have hdelta_pm1 : ((legendreCubic t) ^ e).coeff (p - 1) = 0 := by
    rw [← hshift, show p - 1 + (p - 1) = 2 * p - 2 by omega]; simpa using hM 1 1
  have hdelta_p : ((legendreCubic t) ^ e).coeff p = 0 := by
    rw [← hshift, show p + (p - 1) = 2 * p - 1 by omega]; simpa using hM 1 0
  exact (coeff_legendreCubic_pow_p_ne_zero hp2 hdelta_pm1).2.2.1 hdelta_p

private lemma not_cartierManin_zero_of_repeated_factor {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) {f : Polynomial K} (α γ β₁ β₂ : K) (hαγ : α ≠ γ)
    (hf : f = (X - C α) ^ 2 * (X - C γ) * (X - C β₁) * (X - C β₂))
    (hM : ∀ i j : Fin 2,
      (f ^ ((p - 1) / 2)).coeff ((i.val + 1) * p - (j.val + 1)) = 0) :
    False := by
  set u : K := γ - α
  have hu : u ≠ 0 := sub_ne_zero.mpr hαγ.symm
  have hfdeg : f.natDegree ≤ 5 := by
    have hdeg1 : ∀ r : K, (X - C r).natDegree ≤ 1 := fun r ↦
      le_trans (natDegree_sub_le X (C r)) (max_le natDegree_X_le (by simp))
    have hmul : ∀ (q : Polynomial K) (r : K) (d : ℕ),
        q.natDegree ≤ d → (q * (X - C r)).natDegree ≤ d + 1 := fun q r d hq ↦
      le_trans natDegree_mul_le (by have := hdeg1 r; omega)
    rw [hf]
    exact hmul _ β₂ 4 (hmul _ β₁ 3 (hmul _ γ 2
      (le_trans natDegree_pow_le (by have := hdeg1 α; omega))))
  have hcomp := cartierManin_vanish_comp_linear hp2 hfdeg u α hM
  have hlin : ∀ r : K,
      (X - C r).comp (C u * X + C α) = C u * (X - C ((r - α) / u)) := fun r ↦ by
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hu, sub_eq_add_neg,
      add_assoc, ← map_neg, ← map_add,
      show C (α + -r) = -C (r - α) by rw [← map_neg]; congr 1; ring, ← sub_eq_add_neg]
  set g : Polynomial K := X ^ 2 * (X - 1) * (X - C ((β₁ - α) / u)) * (X - C ((β₂ - α) / u))
  have hfg : f.comp (C u * X + C α) = C (u ^ 5) * g := by
    rw [hf, mul_comp, mul_comp, mul_comp, pow_comp, hlin α, hlin γ, hlin β₁, hlin β₂,
      show (α - α) / u = 0 by simp, show (γ - α) / u = 1 by exact div_self hu,
      map_zero, sub_zero, map_one, map_pow]
    dsimp only [g]; ring
  refine not_cartierManin_zero_of_double_root_zero hp2 ((β₁ - α) / u) ((β₂ - α) / u) fun i j ↦ ?_
  have hij := hcomp i j
  rw [hfg, mul_pow, ← map_pow, coeff_C_mul] at hij
  exact (mul_eq_zero.mp hij).resolve_left (pow_ne_zero _ (pow_ne_zero 5 hu))

/-- A point $\lambda \in K^3$ lies in the zero locus of the genus-two Cartier–Manin ideal
$I = (c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$ if and only if its evaluated Cartier–Manin matrix
vanishes. -/
theorem mem_zeroLocus_cartierManinIdeal_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) (lam : Fin 3 → K) :
    lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal k p) ↔
      cartierManinMatrixEval p 2 lam = 0 := by
  have haeval : ∀ m : ℕ,
      MvPolynomial.aeval lam (cartierManinCoeff k p 2 m) =
        ((rosenhainPolyEval (g := 2) lam) ^ ((p - 1) / 2)).coeff m := fun m ↦ by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (congrArg (MvPolynomial.eval lam) (map_cartierManinCoeff (algebraMap k K) p 2 m)).trans
      (eval_cartierManinCoeff p 2 m lam)
  have hMij (i j : Fin 2) : cartierManinMatrixEval p 2 lam i j =
      ((rosenhainPolyEval (g := 2) lam) ^ ((p - 1) / 2)).coeff ((i.val + 1) * p - (j.val + 1)) :=
    rfl
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h; ext i j; rw [hMij, Matrix.zero_apply]
    fin_cases i <;> fin_cases j
    · simpa [haeval] using h (cartierManinTuple k p 0) (Ideal.subset_span ⟨0, rfl⟩)
    · simpa [haeval] using h (cartierManinTuple k p 2) (Ideal.subset_span ⟨2, rfl⟩)
    · simpa [haeval] using h (cartierManinTuple k p 1) (Ideal.subset_span ⟨1, rfl⟩)
    · simpa [haeval] using h (cartierManinTuple k p 3) (Ideal.subset_span ⟨3, rfl⟩)
  · intro h q hq
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
    rintro _ ⟨s, rfl⟩
    fin_cases s
    · simpa [haeval, hMij] using congrFun (congrFun h 0) 0
    · simpa [haeval, hMij] using congrFun (congrFun h 1) 0
    · simpa [haeval, hMij] using congrFun (congrFun h 0) 1
    · simpa [haeval, hMij] using congrFun (congrFun h 1) 1

/-- If the Cartier–Manin matrix of the genus-two Rosenhain curve
$y^2 = x(x - 1)(x - \lambda_1)(x - \lambda_2)(x - \lambda_3)$ vanishes over a field of
characteristic $p > 2$, then $\lambda_1, \lambda_2, \lambda_3$ are distinct from $0, 1$ and
pairwise distinct. -/
theorem superspecial_implies_nonsingular {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2) {lam : Fin 3 → K}
    (hM : cartierManinMatrixEval p 2 lam = 0) :
    (∀ k : Fin 3, lam k ≠ 0) ∧
      (∀ k : Fin 3, lam k ≠ 1) ∧
      (∀ k l : Fin 3, k ≠ l → lam k ≠ lam l) := by
  have hM' : ∀ i j : Fin 2,
      ((rosenhainPolyEval (g := 2) lam) ^ ((p - 1) / 2)).coeff
        ((i.val + 1) * p - (j.val + 1)) = 0 := fun i j ↦ congrFun (congrFun hM i) j
  have hros : rosenhainPolyEval (g := 2) lam =
      X * (X - 1) * (X - C (lam 0)) * (X - C (lam 1)) * (X - C (lam 2)) := by
    change X * (X - 1) * ∏ k : Fin 3, (X - C (lam k)) = _; rw [Fin.prod_univ_three]; ring
  have hrep : ∀ α γ β₁ β₂ : K, α ≠ γ →
      rosenhainPolyEval (g := 2) lam = (X - C α) ^ 2 * (X - C γ) * (X - C β₁) * (X - C β₂) →
      False := fun α γ β₁ β₂ h hf ↦
    not_cartierManin_zero_of_repeated_factor hp2 α γ β₁ β₂ h hf hM'
  have hne0 : ∀ k : Fin 3, lam k ≠ 0 := fun k hk ↦ match k, hk with
    | 0, hk => hrep 0 1 (lam 1) (lam 2) zero_ne_one (by rw [hros, hk, map_zero, map_one]; ring)
    | 1, hk => hrep 0 1 (lam 0) (lam 2) zero_ne_one (by rw [hros, hk, map_zero, map_one]; ring)
    | 2, hk => hrep 0 1 (lam 0) (lam 1) zero_ne_one (by rw [hros, hk, map_zero, map_one]; ring)
  have hne1 : ∀ k : Fin 3, lam k ≠ 1 := fun k hk ↦ match k, hk with
    | 0, hk => hrep 1 0 (lam 1) (lam 2) one_ne_zero (by rw [hros, hk, map_zero, map_one]; ring)
    | 1, hk => hrep 1 0 (lam 0) (lam 2) one_ne_zero (by rw [hros, hk, map_zero, map_one]; ring)
    | 2, hk => hrep 1 0 (lam 0) (lam 1) one_ne_zero (by rw [hros, hk, map_zero, map_one]; ring)
  have hpair : ∀ k l : Fin 3, k ≠ l → lam k ≠ lam l := fun k l hkl heq ↦
    match k, l, hkl, heq with
    | 0, 0, h, _ | 1, 1, h, _ | 2, 2, h, _ => h rfl
    | 0, 1, _, h => hrep (lam 0) 0 1 (lam 2) (hne0 0) (by rw [hros, ← h, map_zero, map_one]; ring)
    | 0, 2, _, h => hrep (lam 0) 0 1 (lam 1) (hne0 0) (by rw [hros, ← h, map_zero, map_one]; ring)
    | 1, 0, _, h => hrep (lam 1) 0 1 (lam 2) (hne0 1) (by rw [hros, ← h, map_zero, map_one]; ring)
    | 1, 2, _, h => hrep (lam 1) 0 1 (lam 0) (hne0 1) (by rw [hros, ← h, map_zero, map_one]; ring)
    | 2, 0, _, h => hrep (lam 2) 0 1 (lam 1) (hne0 2) (by rw [hros, ← h, map_zero, map_one]; ring)
    | 2, 1, _, h => hrep (lam 2) 0 1 (lam 0) (hne0 2) (by rw [hros, ← h, map_zero, map_one]; ring)
  exact ⟨hne0, hne1, hpair⟩

/-- Zero-locus formulation of `superspecial_implies_nonsingular`: every point in the zero locus of
the genus-two Cartier–Manin ideal in characteristic $p > 2$ gives a nonsingular Rosenhain
curve. -/
theorem superspecial_implies_nonsingular_of_mem_zeroLocus {k K : Type*}
    [Field k] [Field K] [Algebra k K] {p : ℕ} [CharP K p] [Fact p.Prime] (hp2 : p ≠ 2)
    {lam : Fin 3 → K} (h : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal k p)) :
    (∀ k : Fin 3, lam k ≠ 0) ∧
      (∀ k : Fin 3, lam k ≠ 1) ∧
      (∀ k l : Fin 3, k ≠ l → lam k ≠ lam l) :=
  superspecial_implies_nonsingular hp2 ((mem_zeroLocus_cartierManinIdeal_iff p lam).mp h)

end Nonsingularity

end Papers.arxiv_2409_13212
