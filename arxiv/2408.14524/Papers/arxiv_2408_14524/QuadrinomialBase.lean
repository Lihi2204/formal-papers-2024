module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Quadrinomials, Bézout Identities, Separability, and Irreducibility Criteria

This module develops the polynomial algebra, divisibility lemmas, separability criteria, and
irreducibility tests for monic integer quadrinomials $f(X) = X^n + a X^{n-1} + b X + c \in
\mathbb{Z}[X]$:

1. The canonical quadrinomial carrier `quadrinomial` together with `@[simp]` lemmas for evaluation,
   base change, monicity, degree, formal derivative, and constant term, as well as the basic
   degree/monicity/derivative/Bézout identities over arbitrary commutative rings.
2. The universal quadratic Bézout identity combining $f$ and $X(X + a)f'$, together with coprimality
   of $n X + a(n - 1)$ and $f'$ over any field in which $b \neq 0$.
3. Arithmetic divisibility (`prime_sq_dvd_of_sq_eq_mul_of_coprime`) and prime-power trinomial
   composition (`exists_poly_trinomial_comp_X_pow_prime_pow`).
4. Separability of reductions modulo primes $p$ and resulting non-divisibility criteria
   $p \nmid \mathrm{discr}(f)$.
5. Eisenstein, Dumas-type, and Rabin-type modular irreducibility criteria for `quadrinomial`.

## Main declarations

* `Papers.arxiv_2408_14524.quadrinomial`, `Papers.arxiv_2408_14524.quadrinomial_def`,
  `Papers.arxiv_2408_14524.eval_quadrinomial`, `Papers.arxiv_2408_14524.aeval_quadrinomial`,
  `Papers.arxiv_2408_14524.map_quadrinomial`, `Papers.arxiv_2408_14524.monic_quadrinomial`,
  `Papers.arxiv_2408_14524.natDegree_quadrinomial`,
  `Papers.arxiv_2408_14524.derivative_quadrinomial`,
  `Papers.arxiv_2408_14524.coeff_quadrinomial_zero`: `quadrinomial` and `@[simp]` API.
* `Papers.arxiv_2408_14524.monic_X_pow_add_C_mul_quadrinomial`,
  `Papers.arxiv_2408_14524.natDegree_X_pow_add_C_mul_quadrinomial`,
  `Papers.arxiv_2408_14524.derivative_X_pow_add_C_mul_quadrinomial`,
  `Papers.arxiv_2408_14524.bezout_X_pow_add_C_mul_quadrinomial`: ring-level quadrinomial
  identities.
* `Papers.arxiv_2408_14524.bezout_quadrinomial`,
  `Papers.arxiv_2408_14524.isCoprime_linear_derivative_quadrinomial`: Bézout identity and
  derivative coprimality.
* `Papers.arxiv_2408_14524.prime_sq_dvd_of_sq_eq_mul_of_coprime`,
  `Papers.arxiv_2408_14524.int_prime_sq_dvd_of_sq_eq_mul_of_gcd_eq_one`: prime-square
  divisibility under $n^2 = a k$ with $\gcd(a, k) = 1$.
* `Papers.arxiv_2408_14524.exists_poly_trinomial_comp_X_pow_prime_pow`: prime-power composition
  expansion for $X^{l'} + a X^l + b$.
* `Papers.arxiv_2408_14524.not_dvd_discr_quadrinomial_of_dvd_of_not_dvd`,
  `Papers.arxiv_2408_14524.not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n`,
  `Papers.arxiv_2408_14524.not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_two`,
  `Papers.arxiv_2408_14524.not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_one`:
  sufficient conditions for $p \nmid \mathrm{discr}(X^n + a X^{n-1} + b X + c)$.
* `Papers.arxiv_2408_14524.irreducible_quadrinomial_of_eisenstein`,
  `Papers.arxiv_2408_14524.irreducible_quadrinomial_of_dvd_of_eval_ne_zero`,
  `Papers.arxiv_2408_14524.irreducible_of_isCoprime_X_pow_sub_X`,
  `Papers.arxiv_2408_14524.isCoprime_of_dvd_sub`,
  `Papers.arxiv_2408_14524.dvd_pow_sub_pow_of_dvd_sub`,
  `Papers.arxiv_2408_14524.irreducible_quadrinomial_of_irreducible_map`: irreducibility tests.

## Source correspondence

* Proposition 1.4 and Theorem 1.2(4)(i):
  `not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_one`.
* Proposition 1.5:
  `not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n`,
  `not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_two`.
* Lemma 2.1: `prime_sq_dvd_of_sq_eq_mul_of_coprime`,
  `int_prime_sq_dvd_of_sq_eq_mul_of_gcd_eq_one`.
* Lemma 2.3: `exists_poly_trinomial_comp_X_pow_prime_pow`.
* Lemma 2.6: `not_dvd_discr_quadrinomial_of_dvd_of_not_dvd`.

## Formalization Notes

Under the hypotheses $p \nmid a$, $p \nmid b$, $p \mid c$, and $p \mid (n - 1)$ of Proposition
1.4, the reduction of $f$ modulo $p$ is always separable and $p \nmid \mathrm{discr}(f)$
unconditionally (`not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_one`), because the
displayed discriminant formula `\label{E1}` has two sign/bracket errors.
-/

public section

open Polynomial

namespace Papers.arxiv_2408_14524

/-! ### 1. Ring-level quadrinomial identities and `@[simp]` API -/

/-- Degree of `X ^ n + C a * X ^ (n - 1) + C b * X + C c` over a nontrivial commutative ring for
`2 ≤ n`. -/
theorem natDegree_X_pow_add_C_mul_quadrinomial {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) (a b c : R) :
    (X ^ n + C a * X ^ (n - 1) + C b * X + C c).natDegree = n := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp
  · refine le_natDegree_of_ne_zero ?_
    have hcoeff : (X ^ n + C a * X ^ (n - 1) + C b * X + C c).coeff n = 1 := by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    rw [hcoeff]
    exact one_ne_zero

/-- Monicity of `X ^ n + C a * X ^ (n - 1) + C b * X + C c` over any commutative ring for
`2 ≤ n`. -/
theorem monic_X_pow_add_C_mul_quadrinomial {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (a b c : R) : (X ^ n + C a * X ^ (n - 1) + C b * X + C c).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_X_pow_add_C_mul_quadrinomial hn]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, ↓reduceIte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- Formal derivative of `X ^ n + C a * X ^ (n - 1) + C b * X + C c` over any commutative ring for
`2 ≤ n`. -/
theorem derivative_X_pow_add_C_mul_quadrinomial {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (a b c : R) :
    derivative (X ^ n + C a * X ^ (n - 1) + C b * X + C c) =
      C (n : R) * X ^ (n - 1) + C (a * ((n : R) - 1)) * X ^ (n - 2) + C b := by
  have hn1 : 1 ≤ n := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X, mul_one, add_zero, hsub, ← mul_assoc, ← C_mul]
  congr 3
  rw [Nat.cast_sub hn1, Nat.cast_one]

/-- The monic integer quadrinomial $X^n + a X^{n-1} + b X + c \in \mathbb{Z}[X]$ (for $n \ge 2$). -/
noncomputable def quadrinomial (n : ℕ) (a b c : ℤ) : ℤ[X] :=
  X ^ n + C a * X ^ (n - 1) + C b * X + C c

/-- Unfolding equation for `quadrinomial`. -/
theorem quadrinomial_def (n : ℕ) (a b c : ℤ) :
    quadrinomial n a b c = X ^ n + C a * X ^ (n - 1) + C b * X + C c := by
  rw [quadrinomial]

@[simp]
theorem eval_quadrinomial (n : ℕ) (a b c x : ℤ) :
    (quadrinomial n a b c).eval x = x ^ n + a * x ^ (n - 1) + b * x + c := by
  simp [quadrinomial_def]

@[simp]
theorem aeval_quadrinomial {R : Type*} [CommRing R] (n : ℕ) (a b c : ℤ) (x : R) :
    aeval x (quadrinomial n a b c) =
      x ^ n + (a : R) * x ^ (n - 1) + (b : R) * x + (c : R) := by
  simp [quadrinomial_def]

@[simp]
theorem map_quadrinomial {R : Type*} [CommRing R] (φ : ℤ →+* R) (n : ℕ) (a b c : ℤ) :
    (quadrinomial n a b c).map φ =
      X ^ n + C (a : R) * X ^ (n - 1) + C (b : R) * X + C (c : R) := by
  simp [quadrinomial_def]

@[simp]
theorem monic_quadrinomial {n : ℕ} (hn : 2 ≤ n) (a b c : ℤ) :
    (quadrinomial n a b c).Monic := by
  rw [quadrinomial_def]
  exact monic_X_pow_add_C_mul_quadrinomial hn a b c

@[simp]
theorem natDegree_quadrinomial {n : ℕ} (hn : 2 ≤ n) (a b c : ℤ) :
    (quadrinomial n a b c).natDegree = n := by
  rw [quadrinomial_def]
  exact natDegree_X_pow_add_C_mul_quadrinomial hn a b c

@[simp]
theorem derivative_quadrinomial {n : ℕ} (hn : 2 ≤ n) (a b c : ℤ) :
    derivative (quadrinomial n a b c) =
      C (n : ℤ) * X ^ (n - 1) + C (a * ((n : ℤ) - 1)) * X ^ (n - 2) + C b := by
  rw [quadrinomial_def]
  exact derivative_X_pow_add_C_mul_quadrinomial hn a b c

@[simp]
theorem coeff_quadrinomial_zero {n : ℕ} (hn : 2 ≤ n) (a b c : ℤ) :
    (quadrinomial n a b c).coeff 0 = c := by
  have hn0 : 0 ≠ n := by omega
  have hn1 : 0 ≠ n - 1 := by omega
  simp [quadrinomial_def, hn0, hn1]

/-! ### 2. Quadratic Bézout identity and coprimality -/

/-- Ring-level quadratic Bézout identity for `X ^ n + C a * X ^ (n - 1) + C b * X + C c`. -/
theorem bezout_X_pow_add_C_mul_quadrinomial {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (a b c : R) :
    (C (n : R) * X + C (a * ((n : R) - 1))) *
        (X ^ n + C a * X ^ (n - 1) + C b * X + C c) -
      X * (X + C a) * derivative (X ^ n + C a * X ^ (n - 1) + C b * X + C c) =
      C (((n : R) - 1) * b) * X ^ 2 +
        C (((n : R) - 2) * a * b + c * (n : R)) * X +
        C (((n : R) - 1) * a * c) := by
  rw [derivative_X_pow_add_C_mul_quadrinomial hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  rw [hm1, hm2]
  simp only [C_add, C_sub, C_mul, C_1, C_ofNat, C_eq_natCast]
  ring

/-- Over any commutative ring `R`, for `2 ≤ n`, the linear combination
`(n X + a(n - 1)) f - X(X + a) f'` of the mapped quadrinomial `f = X^n + a X^{n-1} + b X + c` and
its formal derivative `f'` cancels all high-degree terms and leaves the quadratic
`(n - 1) b X^2 + ((n - 2) a b + c n) X + (n - 1) a c`. -/
theorem bezout_quadrinomial {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (a b c : ℤ) :
    let fR := (quadrinomial n a b c).map (Int.castRingHom R)
    (C (n : R) * X + C ((a : R) * ((n : R) - 1))) * fR - X * (X + C (a : R)) * derivative fR =
      C (((n : R) - 1) * (b : R)) * X ^ 2 +
        C (((n : R) - 2) * (a : R) * (b : R) + (c : R) * (n : R)) * X +
        C (((n : R) - 1) * (a : R) * (c : R)) := by
  dsimp only
  rw [map_quadrinomial]
  exact bezout_X_pow_add_C_mul_quadrinomial hn (a : R) (b : R) (c : R)

/-- Over any field `F` in which `(b : F) ≠ 0`, for `2 ≤ n`, the linear polynomial
`n X + a(n - 1)` is coprime to the derivative of the mapped quadrinomial. -/
theorem isCoprime_linear_derivative_quadrinomial {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {a b c : ℤ} (hb : (b : F) ≠ 0) :
    IsCoprime (C (n : F) * X + C ((a : F) * ((n : F) - 1)))
      (derivative ((quadrinomial n a b c).map (Int.castRingHom F))) := by
  rw [map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial hn]
  refine ⟨-C (b : F)⁻¹ * X ^ (n - 2), C (b : F)⁻¹, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : m + 2 - 2 = m := by omega
  rw [hm1, hm2]
  have hcancel :
      (-C (b : F)⁻¹ * X ^ m) * (C ((m + 2 : ℕ) : F) * X + C ((a : F) * (((m + 2 : ℕ) : F) - 1))) +
        C (b : F)⁻¹ *
          (C ((m + 2 : ℕ) : F) * X ^ (m + 1) + C ((a : F) * (((m + 2 : ℕ) : F) - 1)) * X ^ m +
            C (b : F)) =
        C (b : F)⁻¹ * C (b : F) := by
    ring
  rw [hcancel, ← C_mul, inv_mul_cancel₀ hb, C_1]

/-! ### 3. Prime-square divisibility under $n^2 = a k$ -/

/-- If `n ^ 2 = a * k` in `ℕ` with `a` and `k` coprime, then every prime dividing `a` has its
square dividing `a`. -/
theorem prime_sq_dvd_of_sq_eq_mul_of_coprime {n a k p : ℕ} (hp : p.Prime) (hsq : n ^ 2 = a * k)
    (hcop : a.Coprime k) (hdvd : p ∣ a) : p ^ 2 ∣ a := by
  have hpn : p ∣ n := hp.dvd_of_dvd_pow (hsq.symm ▸ dvd_mul_of_dvd_left hdvd k)
  have hp2 : p ^ 2 ∣ a * k := hsq ▸ pow_dvd_pow_of_dvd hpn 2
  exact ((hcop.coprime_dvd_left hdvd).pow_left 2).dvd_of_dvd_mul_right hp2

/-- Integer form of `prime_sq_dvd_of_sq_eq_mul_of_coprime`: if `(n : ℤ) ^ 2 = a * (k : ℤ)` with
`0 < n` and `Int.gcd a k = 1`, then `(p : ℤ) ∣ a` implies `(p : ℤ) ^ 2 ∣ a` for any prime `p`. -/
theorem int_prime_sq_dvd_of_sq_eq_mul_of_gcd_eq_one {n k : ℕ} {a : ℤ} {p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ)) (hcop : Int.gcd a k = 1)
    (hdvd : (p : ℤ) ∣ a) : (p : ℤ) ^ 2 ∣ a := by
  have hpos : 0 < a * (k : ℤ) := by
    rw [← hsq]
    positivity
  have hk_pos : (0 : ℤ) < (k : ℤ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hpos
    · exact_mod_cast hk
  have ha_nonneg : 0 ≤ a := le_of_lt (pos_of_mul_pos_left hpos hk_pos.le)
  have ha_eq : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha_nonneg).symm
  have hsq_nat : n ^ 2 = a.natAbs * k := by
    have h1 : ((n ^ 2 : ℕ) : ℤ) = ((a.natAbs * k : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_mul, ← ha_eq, hsq]
    exact Int.ofNat.inj h1
  have hcop_nat : Nat.Coprime a.natAbs k := hcop
  have hdvd_nat : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hp2_nat : p ^ 2 ∣ a.natAbs :=
    prime_sq_dvd_of_sq_eq_mul_of_coprime hp hsq_nat hcop_nat hdvd_nat
  rw [ha_eq, ← Nat.cast_pow]
  exact Int.ofNat_dvd.mpr hp2_nat

/-! ### 4. Prime-power trinomial composition -/

/-- For any trinomial $A(X) = X^{l'} + a X^l + b \in \mathbb{Z}[X]$, prime $p$, and
$k \in \mathbb{N}$, there exists $U \in \mathbb{Z}[X]$ such that
$A(X^{p^k}) = A(X)^{p^k} + p A(X) U(X) + a X^{l p^k} + b + (-a X^l - b)^{p^k}$. -/
theorem exists_poly_trinomial_comp_X_pow_prime_pow (l' l k : ℕ) (a b : ℤ) {p : ℕ}
    (hp : p.Prime) :
    ∃ U : ℤ[X],
      (X ^ l' + C a * X ^ l + C b).comp (X ^ (p ^ k)) =
        (X ^ l' + C a * X ^ l + C b) ^ (p ^ k) +
          C (p : ℤ) * (X ^ l' + C a * X ^ l + C b) * U +
          C a * X ^ (l * p ^ k) + C b + (-C a * X ^ l - C b) ^ (p ^ k) := by
  let A : ℤ[X] := X ^ l' + C a * X ^ l + C b
  let B : ℤ[X] := -C a * X ^ l - C b
  let m : ℕ := p ^ k
  have hm_pos : 1 ≤ m := Nat.one_le_pow k p hp.pos
  have hAB : A + B = X ^ l' := by
    dsimp [A, B]
    ring
  have hcomp : A.comp (X ^ m) = (A + B) ^ m + C a * X ^ (l * m) + C b := by
    dsimp [A]
    rw [hAB, add_comp, add_comp, X_pow_comp, mul_comp, C_comp, X_pow_comp, C_comp,
      ← pow_mul, ← pow_mul, mul_comm m l', mul_comm m l, pow_mul]
  refine ⟨∑ j ∈ Finset.Ico 1 m,
      C ((m.choose j / p : ℕ) : ℤ) * A ^ (j - 1) * B ^ (m - j), ?_⟩
  change A.comp (X ^ m) = A ^ m + C (p : ℤ) * A * _ + C a * X ^ (l * m) + C b + B ^ m
  rw [hcomp, add_pow A B m]
  have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_notMem : 0 ∉ insert m (Finset.Ico 1 m) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hm_notMem : m ∉ Finset.Ico 1 m := by simp
  rw [hsplit, Finset.sum_insert h0_notMem, Finset.sum_insert hm_notMem]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_self, one_mul, Nat.choose_self]
  have hmid :
      ∑ j ∈ Finset.Ico 1 m, A ^ j * B ^ (m - j) * (m.choose j : ℤ[X]) =
        C (p : ℤ) * A *
          ∑ j ∈ Finset.Ico 1 m, C ((m.choose j / p : ℕ) : ℤ) * A ^ (j - 1) * B ^ (m - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    have hdvd : p ∣ m.choose j := hp.dvd_choose_pow hj0 hj.2.ne
    have hchoose : (m.choose j : ℤ[X]) = C (p : ℤ) * C ((m.choose j / p : ℕ) : ℤ) := by
      rw [← C_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, C_eq_natCast]
    have hpow : A ^ j = A * A ^ (j - 1) := by
      have hexp : j = 1 + (j - 1) := by omega
      nth_rw 1 [hexp]
      rw [pow_add, pow_one]
    rw [hchoose, hpow]
    ring
  rw [hmid]
  ring

/-! ### 5. Separability over `ZMod p` and discriminant non-divisibility -/

private theorem separable_iff_forall_aeval_derivative_ne_zero {F : Type*} [Field F] (P : F[X]) :
    P.Separable ↔
      ∀ ζ : AlgebraicClosure F, aeval ζ P = 0 → aeval ζ (derivative P) ≠ 0 := by
  classical
  constructor
  · intro hsep ζ hP hP'
    obtain ⟨u, v, huv⟩ := hsep
    have h1 := congrArg (aeval ζ) huv
    simp only [map_add, map_mul, hP, hP', mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  · intro hall
    rw [Separable]
    by_contra hnot
    have hP0 : P ≠ 0 := by
      rintro rfl
      exact hall 0 (by simp) (by simp)
    let d := EuclideanDomain.gcd P (derivative P)
    have hdP : d ∣ P := EuclideanDomain.gcd_dvd_left P (derivative P)
    have hdP' : d ∣ derivative P := EuclideanDomain.gcd_dvd_right P (derivative P)
    have hd_nonunit : ¬ IsUnit d := by
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hnot
      refine ⟨w * EuclideanDomain.gcdA P (derivative P),
        w * EuclideanDomain.gcdB P (derivative P), ?_⟩
      have hbez : d = P * EuclideanDomain.gcdA P (derivative P) +
          derivative P * EuclideanDomain.gcdB P (derivative P) :=
        EuclideanDomain.gcd_eq_gcd_ab P (derivative P)
      linear_combination -w * hbez + hw
    have hdeg_ne : d.degree ≠ 0 := fun hdeg0 ↦
      hd_nonunit (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0)
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) d hdeg_ne
    obtain ⟨q₁, hq₁⟩ := hdP
    obtain ⟨q₂, hq₂⟩ := hdP'
    exact hall ζ (by rw [hq₁, map_mul, hζ, zero_mul]) (by rw [hq₂, map_mul, hζ, zero_mul])

private theorem intCast_algClosure_zmod_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ) :
    (x : AlgebraicClosure (ZMod p)) = 0 ↔ (p : ℤ) ∣ x := by
  rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) x,
    map_eq_zero_iff _ (RingHom.injective _), ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem natCast_algClosure_zmod_eq_zero_iff {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (m : AlgebraicClosure (ZMod p)) = 0 ↔ p ∣ m := by
  rw [← Int.cast_natCast m, intCast_algClosure_zmod_eq_zero_iff, Int.ofNat_dvd]

private theorem not_dvd_discr_quadrinomial_of_forall_aeval {n : ℕ} {a b c : ℤ} {p : ℕ}
    [Fact p.Prime] (hn : 2 ≤ n)
    (hroot : ∀ ζ : AlgebraicClosure (ZMod p),
      ζ ^ n + (a : AlgebraicClosure (ZMod p)) * ζ ^ (n - 1) +
          (b : AlgebraicClosure (ZMod p)) * ζ + (c : AlgebraicClosure (ZMod p)) = 0 →
        (n : AlgebraicClosure (ZMod p)) * ζ ^ (n - 1) +
            (a : AlgebraicClosure (ZMod p)) * ((n : AlgebraicClosure (ZMod p)) - 1) *
              ζ ^ (n - 2) + (b : AlgebraicClosure (ZMod p)) ≠ 0) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  have hp : p.Prime := Fact.out
  have hlc : ¬ (p : ℤ) ∣ (quadrinomial n a b c).leadingCoeff := by
    rw [(monic_quadrinomial hn a b c).leadingCoeff]
    exact fun hdvd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
  rw [← Polynomial.separable_map_zmod_iff_not_dvd_discr _ p hlc,
    separable_iff_forall_aeval_derivative_ne_zero]
  intro ζ hP
  rw [map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial hn, C_mul]
  rw [map_quadrinomial] at hP
  have hcast : ∀ z : ℤ,
      aeval ζ (C (z : ZMod p)) = (z : AlgebraicClosure (ZMod p)) := fun z ↦ by
    rw [aeval_C, map_intCast]
  have hcastN : aeval ζ (C (n : ZMod p)) = (n : AlgebraicClosure (ZMod p)) := by
    rw [aeval_C, map_natCast]
  have hcastN1 :
      aeval ζ (C ((n : ZMod p) - 1)) = (n : AlgebraicClosure (ZMod p)) - 1 := by
    rw [aeval_C, map_sub, map_natCast, map_one]
  simp only [map_add, map_mul, map_pow, aeval_X, hcast, hcastN, hcastN1] at hP ⊢
  exact hroot ζ hP

/-- If `n ^ 2 = a * k` with `2 ≤ n`, `p` prime, `p ∣ a`, and `p ∤ b`, then `p` does not divide the
discriminant of `X^n + a X^{n-1} + b X + c`. -/
theorem not_dvd_discr_quadrinomial_of_dvd_of_not_dvd {n k : ℕ} {a b c : ℤ} {p : ℕ}
    (hn : 2 ≤ n) (hp : p.Prime) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    (hpa : (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpn2 : (p : ℤ) ∣ ((n ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, hsq]
    exact dvd_mul_of_dvd_left hpa (k : ℤ)
  have hpn : p ∣ n := hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hpn2)
  have ha0 : (a : AlgebraicClosure (ZMod p)) = 0 :=
    (intCast_algClosure_zmod_eq_zero_iff a).mpr hpa
  have hn0 : (n : AlgebraicClosure (ZMod p)) = 0 :=
    (natCast_algClosure_zmod_eq_zero_iff n).mpr hpn
  have hb0 : (b : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff b).mp hpb
  refine not_dvd_discr_quadrinomial_of_forall_aeval hn fun ζ _ ↦ ?_
  simp [ha0, hn0, hb0]

/-- If `2 ≤ n`, `p` is prime, `p ∤ a`, `p ∤ c`, `p ∣ b`, and `p ∣ n`, then `p` does not divide the
discriminant of `X^n + a X^{n-1} + b X + c`. -/
theorem not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_b_of_dvd_n {n : ℕ} {a b c : ℤ} {p : ℕ}
    (hn : 2 ≤ n) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a) (hpc : ¬ (p : ℤ) ∣ c)
    (hpb : (p : ℤ) ∣ b) (hpn : p ∣ n) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff a).mp hpa
  have hc0 : (c : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff c).mp hpc
  have hb0 : (b : AlgebraicClosure (ZMod p)) = 0 :=
    (intCast_algClosure_zmod_eq_zero_iff b).mpr hpb
  have hn0 : (n : AlgebraicClosure (ZMod p)) = 0 :=
    (natCast_algClosure_zmod_eq_zero_iff n).mpr hpn
  refine not_dvd_discr_quadrinomial_of_forall_aeval hn fun ζ hP hP' ↦ ?_
  have hζ_pow : ζ ^ (n - 2) = 0 := by
    have h1 : -(a : AlgebraicClosure (ZMod p)) * ζ ^ (n - 2) = 0 := by
      simpa [hn0, hb0] using hP'
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr ha0)
  have hζ0 : ζ = 0 := by
    by_contra hζ
    exact pow_ne_zero (n - 2) hζ hζ_pow
  have hn_ne : n ≠ 0 := by omega
  have hn1_ne : n - 1 ≠ 0 := by omega
  rw [hζ0, hb0, zero_pow hn_ne, zero_pow hn1_ne, mul_zero, zero_mul, add_zero, add_zero,
    zero_add] at hP
  exact hc0 hP

/-- If `3 ≤ n`, `p` is prime, `p ∤ b`, `p ∣ c`, and `p ∣ (n - 2)`, then `p` does not divide the
discriminant of `X^n + a X^{n-1} + b X + c`. -/
theorem not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_two {n : ℕ} {a b c : ℤ} {p : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hpb : ¬ (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c)
    (hpn : (p : ℤ) ∣ ((n : ℤ) - 2)) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn2 : 2 ≤ n := by omega
  have hb0 : (b : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff b).mp hpb
  have hc0 : (c : AlgebraicClosure (ZMod p)) = 0 :=
    (intCast_algClosure_zmod_eq_zero_iff c).mpr hpc
  have hn_sub : ((n : AlgebraicClosure (ZMod p)) - 2) = 0 := by
    simpa using (intCast_algClosure_zmod_eq_zero_iff ((n : ℤ) - 2)).mpr hpn
  have hn_eq : (n : AlgebraicClosure (ZMod p)) = 2 := sub_eq_zero.mp hn_sub
  refine not_dvd_discr_quadrinomial_of_forall_aeval hn2 fun ζ hP hP' ↦ ?_
  have hbez := congrArg (eval ζ)
    (bezout_quadrinomial (R := AlgebraicClosure (ZMod p)) hn2 a b c)
  have hf_eval : eval ζ ((quadrinomial n a b c).map
      (Int.castRingHom (AlgebraicClosure (ZMod p)))) = 0 := by
    simpa [map_quadrinomial] using hP
  have hdf_eval : eval ζ (derivative ((quadrinomial n a b c).map
      (Int.castRingHom (AlgebraicClosure (ZMod p))))) = 0 := by
    rw [map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial hn2]
    simpa using hP'
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, hf_eval, hdf_eval,
    mul_zero, sub_zero] at hbez
  rw [hn_sub, hn_eq, hc0] at hbez
  have hζ2 : (b : AlgebraicClosure (ZMod p)) * ζ ^ 2 = 0 := by
    linear_combination -hbez
  have hζ0 : ζ = 0 := by
    by_contra hζ
    exact pow_ne_zero 2 hζ ((mul_eq_zero.mp hζ2).resolve_left hb0)
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hn2_ne : n - 2 ≠ 0 := by omega
  rw [hζ0, zero_pow hn1_ne, zero_pow hn2_ne, mul_zero, mul_zero, add_zero, zero_add] at hP'
  exact hb0 hP'

/-- If `3 ≤ n`, `p` is prime, `p ∤ a`, `p ∤ b`, `p ∣ c`, and `p ∣ (n - 1)`, then `p` does not
divide the discriminant of `X^n + a X^{n-1} + b X + c`. -/
theorem not_dvd_discr_quadrinomial_of_not_dvd_of_dvd_c_of_dvd_sub_one {n : ℕ} {a b c : ℤ} {p : ℕ}
    (hn : 3 ≤ n) (hp : p.Prime) (hpa : ¬ (p : ℤ) ∣ a) (hpb : ¬ (p : ℤ) ∣ b)
    (hpc : (p : ℤ) ∣ c) (hpn : (p : ℤ) ∣ ((n : ℤ) - 1)) :
    ¬ (p : ℤ) ∣ (quadrinomial n a b c).discr := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn2 : 2 ≤ n := by omega
  have ha0 : (a : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff a).mp hpa
  have hb0 : (b : AlgebraicClosure (ZMod p)) ≠ 0 :=
    mt (intCast_algClosure_zmod_eq_zero_iff b).mp hpb
  have hc0 : (c : AlgebraicClosure (ZMod p)) = 0 :=
    (intCast_algClosure_zmod_eq_zero_iff c).mpr hpc
  have hn_sub : ((n : AlgebraicClosure (ZMod p)) - 1) = 0 := by
    simpa using (intCast_algClosure_zmod_eq_zero_iff ((n : ℤ) - 1)).mpr hpn
  have hn_eq : (n : AlgebraicClosure (ZMod p)) = 1 := sub_eq_zero.mp hn_sub
  refine not_dvd_discr_quadrinomial_of_forall_aeval hn2 fun ζ hP hP' ↦ ?_
  have hbez := congrArg (eval ζ)
    (bezout_quadrinomial (R := AlgebraicClosure (ZMod p)) hn2 a b c)
  have hf_eval : eval ζ ((quadrinomial n a b c).map
      (Int.castRingHom (AlgebraicClosure (ZMod p)))) = 0 := by
    simpa [map_quadrinomial] using hP
  have hdf_eval : eval ζ (derivative ((quadrinomial n a b c).map
      (Int.castRingHom (AlgebraicClosure (ZMod p))))) = 0 := by
    rw [map_quadrinomial, derivative_X_pow_add_C_mul_quadrinomial hn2]
    simpa using hP'
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, hf_eval, hdf_eval,
    mul_zero, sub_zero] at hbez
  rw [hn_sub, hn_eq, hc0] at hbez
  have habζ : ((a : AlgebraicClosure (ZMod p)) * (b : AlgebraicClosure (ZMod p))) * ζ = 0 := by
    linear_combination hbez
  have hζ0 : ζ = 0 := (mul_eq_zero.mp habζ).resolve_left (mul_ne_zero ha0 hb0)
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hn2_ne : n - 2 ≠ 0 := by omega
  rw [hζ0, zero_pow hn1_ne, zero_pow hn2_ne, mul_zero, mul_zero, add_zero, zero_add] at hP'
  exact hb0 hP'

/-! ### 6. Irreducibility criteria for quadrinomials -/

/-- Eisenstein irreducibility criterion for `quadrinomial n a b c`: if `2 ≤ n` and `q` is a prime
dividing `a`, `b`, and `c` with `q ^ 2 ∤ c`, then `X^n + a X^{n-1} + b X + c` is irreducible in
`ℤ[X]`. -/
theorem irreducible_quadrinomial_of_eisenstein {n : ℕ} {a b c : ℤ} {q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqa : (q : ℤ) ∣ a) (hqb : (q : ℤ) ∣ b)
    (hqc : (q : ℤ) ∣ c) (hq2c : ¬ (q : ℤ) ^ 2 ∣ c) :
    Irreducible (quadrinomial n a b c) := by
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hq_nz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime hq_nz).mpr (Int.prime_iff_natAbs_prime.mpr (by simpa using hq))
  have hmonic : (quadrinomial n a b c).Monic := monic_quadrinomial hn a b c
  have heis : (quadrinomial n a b c).IsEisensteinAt P :=
    { leading := by
        rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
        exact fun hdvd ↦ hq.not_dvd_one (Int.ofNat_dvd.mp hdvd)
      mem := fun {i} hi ↦ by
        rw [natDegree_quadrinomial hn] at hi
        rw [quadrinomial_def]
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, mul_ite, mul_one,
          mul_zero]
        rw [ite_eq_right (by omega : ¬ i = n), zero_add]
        refine P.add_mem (P.add_mem ?_ ?_) ?_
        · split_ifs
          · exact Ideal.mem_span_singleton.mpr hqa
          · exact P.zero_mem
        · split_ifs
          · exact Ideal.mem_span_singleton.mpr hqb
          · exact P.zero_mem
        · split_ifs
          · exact Ideal.mem_span_singleton.mpr hqc
          · exact P.zero_mem
      notMem := by
        rw [coeff_quadrinomial_zero hn, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact hq2c }
  have hdeg : 0 < (quadrinomial n a b c).natDegree := by
    rw [natDegree_quadrinomial hn]; omega
  exact heis.irreducible hP_prime hmonic.isPrimitive hdeg

/-- Dumas-type irreducibility criterion for `quadrinomial n a b c` when `q ∣ b`, `q ∣ c`, and
`q ^ 2 ∤ c`: since `f mod q = X ^ (n - 1) * (X + a)` and `q ^ 2 ∤ c`, any proper factorization in
`ℤ[X]` must contain a linear factor, so `f` is irreducible whenever it has no integer root dividing
`c`. -/
theorem irreducible_quadrinomial_of_dvd_of_eval_ne_zero {n : ℕ} {a b c : ℤ} {q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqb : (q : ℤ) ∣ b) (hqc : (q : ℤ) ∣ c)
    (hq2c : ¬ (q : ℤ) ^ 2 ∣ c)
    (hroot : ∀ r : ℤ, r ∣ c → (quadrinomial n a b c).eval r ≠ 0) :
    Irreducible (quadrinomial n a b c) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hmonic : (quadrinomial n a b c).Monic := monic_quadrinomial hn a b c
  have hnot_unit : ¬ IsUnit (quadrinomial n a b c) := fun hu ↦ by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_quadrinomial hn] at hdeg0; omega
  refine ⟨hnot_unit, fun g h hgh ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hg_nu, hh_nu⟩ := hboth
  have hlc_prod : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hgh, hmonic.leadingCoeff]
  have hglc_sq : g.leadingCoeff ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc_prod with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  let g₁ : ℤ[X] := C g.leadingCoeff * g
  let h₁ : ℤ[X] := C g.leadingCoeff * h
  have hg₁_monic : g₁.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (left_ne_zero_of_mul (hlc_prod ▸ one_ne_zero)),
      coeff_C_mul, ← leadingCoeff, ← sq, hglc_sq]
  have hh₁_monic : h₁.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (left_ne_zero_of_mul (hlc_prod ▸ one_ne_zero)),
      coeff_C_mul, ← leadingCoeff, hlc_prod]
  have hf_prod : quadrinomial n a b c = g₁ * h₁ := by
    dsimp [g₁, h₁]
    calc
      quadrinomial n a b c = C (1 : ℤ) * (g * h) := by rw [C_1, one_mul, hgh]
      _ = C (g.leadingCoeff ^ 2) * (g * h) := by rw [hglc_sq]
      _ = (C g.leadingCoeff * g) * (C g.leadingCoeff * h) := by rw [sq, C_mul]; ring
  have hg₁_deg_pos : 1 ≤ g₁.natDegree := by
    by_contra h0
    have hg₁_eq1 : C g.leadingCoeff * g = 1 :=
      eq_one_of_monic_natDegree_zero hg₁_monic (Nat.eq_zero_of_not_pos h0)
    exact hg_nu ⟨⟨g, C g.leadingCoeff, by rw [mul_comm, hg₁_eq1], hg₁_eq1⟩, rfl⟩
  have hh₁_deg_pos : 1 ≤ h₁.natDegree := by
    by_contra h0
    have hh₁_eq1 : C g.leadingCoeff * h = 1 :=
      eq_one_of_monic_natDegree_zero hh₁_monic (Nat.eq_zero_of_not_pos h0)
    exact hh_nu ⟨⟨h, C g.leadingCoeff, by rw [mul_comm, hh₁_eq1], hh₁_eq1⟩, rfl⟩
  let φ := Int.castRingHom (ZMod q)
  have hf_map : (quadrinomial n a b c).map φ = X ^ (n - 1) * (X + C (a : ZMod q)) := by
    rw [map_quadrinomial, (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mpr hqb,
      (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mpr hqc]
    simp only [C_0, zero_mul, add_zero]
    have hexp : n = (n - 1) + 1 := by omega
    nth_rw 1 [hexp]; rw [pow_add, pow_one]; ring
  have hprod_map : g₁.map φ * h₁.map φ = X ^ (n - 1) * (X + C (a : ZMod q)) := by
    rw [← Polynomial.map_mul, ← hf_prod, hf_map]
  have hnot_both_X : ¬ (X ∣ g₁.map φ ∧ X ∣ h₁.map φ) := by
    rintro ⟨hdg, hdh⟩
    rw [X_dvd_iff, coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hdg hdh
    apply hq2c
    have hc_prod : c = g₁.coeff 0 * h₁.coeff 0 := by
      rw [← coeff_quadrinomial_zero hn a b c, hf_prod, mul_coeff_zero]
    rw [hc_prod, sq]
    exact mul_dvd_mul hdg hdh
  have hlin_contradiction : ∀ u v : ℤ[X], u.Monic → 1 ≤ u.natDegree →
      quadrinomial n a b c = u * v →
      u.map φ * v.map φ = X ^ (n - 1) * (X + C (a : ZMod q)) →
      ¬ X ∣ u.map φ → False := by
    intro u v hu_monic hu_pos huv huv_map hXu
    have hcop : IsCoprime (X ^ (n - 1)) (u.map φ) :=
      (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hXu).pow_left
    have hdvd_lin : u.map φ ∣ X + C (a : ZMod q) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨v.map φ, huv_map.symm⟩
    have hdeg_le : (u.map φ).natDegree ≤ (X + C (a : ZMod q)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_lin (monic_X_add_C (a : ZMod q)).ne_zero
    rw [hu_monic.natDegree_map φ, natDegree_X_add_C] at hdeg_le
    have hu_deg1 : u.natDegree = 1 := by omega
    let r : ℤ := -u.coeff 0
    have hu_eq : u = X - C r := by
      ext k
      rw [coeff_sub, coeff_X, coeff_C]
      rcases k with _ | _ | k
      · dsimp [r]; omega
      · have h1 : u.coeff 1 = 1 := by rw [← hu_deg1, coeff_natDegree, hu_monic.leadingCoeff]
        simp [h1]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2),
          ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
    have hr_dvd : r ∣ c := by
      have hc0 : c = u.coeff 0 * v.coeff 0 := by
        rw [← coeff_quadrinomial_zero hn a b c, huv, mul_coeff_zero]
      exact ⟨-v.coeff 0, by dsimp [r]; linear_combination hc0⟩
    exact hroot r hr_dvd (by rw [huv, hu_eq]; simp)
  by_cases hXg : X ∣ g₁.map φ
  · exact hlin_contradiction h₁ g₁ hh₁_monic hh₁_deg_pos (by rw [hf_prod, mul_comm])
      (by rw [mul_comm, hprod_map]) (fun hXh ↦ hnot_both_X ⟨hXg, hXh⟩)
  · exact hlin_contradiction g₁ h₁ hg₁_monic hg₁_deg_pos hf_prod hprod_map hXg

/-- Congruence transfer for coprimality in a commutative ring: if `P ∣ (A - B)` and `IsCoprime P B`,
then `IsCoprime P A`. -/
theorem isCoprime_of_dvd_sub {R : Type*} [CommRing R] {P A B : R} (hdvd : P ∣ (A - B))
    (hcop : IsCoprime P B) : IsCoprime P A := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨u - v * q, v, ?_⟩
  linear_combination huv + v * hq

/-- Power congruence transfer in a commutative ring: if `P ∣ (A - B)`, then `P ∣ (A ^ m - B ^ m)`
for all `m : ℕ`. -/
theorem dvd_pow_sub_pow_of_dvd_sub {R : Type*} [CommRing R] {P A B : R} (hdvd : P ∣ (A - B))
    (m : ℕ) : P ∣ (A ^ m - B ^ m) :=
  hdvd.trans (sub_dvd_pow_sub_pow A B m)

/-- Rabin's irreducibility criterion over `ZMod p`: a polynomial `P : (ZMod p)[X]` of degree
`d ≥ 1` is irreducible if `IsCoprime P (X ^ (p ^ k) - X)` for all `1 ≤ k ≤ d / 2`. -/
theorem irreducible_of_isCoprime_X_pow_sub_X {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X])
    (hd : 1 ≤ P.natDegree)
    (hcop : ∀ k ∈ Finset.Icc 1 (P.natDegree / 2), IsCoprime P (X ^ (p ^ k) - X)) :
    Irreducible P := by
  classical
  have hP_nz : P ≠ 0 := fun h ↦ by simp [h] at hd
  have hP_nu : ¬ IsUnit P := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hno_small_div : ∀ C : (ZMod p)[X], C ∣ P → 1 ≤ C.natDegree →
      C.natDegree ≤ P.natDegree / 2 → False := by
    intro C hCP hC_deg hC_le
    have hC_nz : C ≠ 0 := fun h ↦ by simp [h] at hC_deg
    have hC_nu : ¬ IsUnit C := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨Q, hQ_irr, hQC⟩ := WfDvdMonoid.exists_irreducible_factor hC_nu hC_nz
    have hQP : Q ∣ P := hQC.trans hCP
    have hQ_nz : Q ≠ 0 := hQ_irr.ne_zero
    have hQ_deg_pos : 1 ≤ Q.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hQ_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hQ_nz, h0]; rfl))
    have hQ_deg_le : Q.natDegree ≤ P.natDegree / 2 :=
      (Polynomial.natDegree_le_of_dvd hQC hC_nz).trans hC_le
    set k := Q.natDegree
    have hk_mem : k ∈ Finset.Icc 1 (P.natDegree / 2) := Finset.mem_Icc.mpr ⟨hQ_deg_pos, hQ_deg_le⟩
    let _ : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let pb := AdjoinRoot.powerBasis hQ_nz
    have hcard_E : Nat.card (AdjoinRoot Q) = p ^ k := by
      rw [Nat.card_congr pb.basis.equivFun.toEquiv]
      simp [pb, k]
    let _ : Fintype (AdjoinRoot Q) :=
      Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm
    have hfintype_card : Fintype.card (AdjoinRoot Q) = p ^ k := by
      rw [← Nat.card_eq_fintype_card, hcard_E]
    have hroot_pow : (AdjoinRoot.root Q) ^ (p ^ k) = AdjoinRoot.root Q := by
      simpa [hfintype_card] using FiniteField.pow_card (AdjoinRoot.root Q)
    have hdvd_X : Q ∣ (X ^ (p ^ k) - X) := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hroot_pow, sub_self]
    obtain ⟨u, v, huv⟩ := hcop k hk_mem
    have hdvd1 : Q ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hQP u) (dvd_mul_of_dvd_right hdvd_X v)
    exact hQ_irr.not_isUnit (isUnit_of_dvd_one hdvd1)
  refine ⟨hP_nu, fun A B hAB ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hA_nu, hB_nu⟩ := hboth
  have hA_nz : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hP_nz)
  have hB_nz : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hP_nz)
  have hA_deg : 1 ≤ A.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    hA_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hA_nz, h0]; rfl))
  have hB_deg : 1 ≤ B.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    hB_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hB_nz, h0]; rfl))
  have hdeg_sum : A.natDegree + B.natDegree = P.natDegree := by
    rw [← natDegree_mul hA_nz hB_nz, hAB]
  by_cases hle : A.natDegree ≤ P.natDegree / 2
  · exact hno_small_div A ⟨B, hAB⟩ hA_deg hle
  · exact hno_small_div B ⟨A, by rw [mul_comm, hAB]⟩ hB_deg (by omega)

/-- Irreducibility of `quadrinomial n a b c` over `ℤ[X]` from irreducibility of its reduction
modulo a prime `q`. -/
theorem irreducible_quadrinomial_of_irreducible_map {n : ℕ} {a b c : ℤ} {q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime)
    (hirr : Irreducible ((quadrinomial n a b c).map (Int.castRingHom (ZMod q)))) :
    Irreducible (quadrinomial n a b c) := by
  let _ : Fact q.Prime := ⟨hq⟩
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod q))
    (quadrinomial n a b c) (monic_quadrinomial hn a b c) hirr

end Papers.arxiv_2408_14524
