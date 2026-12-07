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

public import Papers.arxiv_2408_14524.SpecialCases
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Finite.Basic

/-!
# Condition Predicates and Modular Helpers for Theorem 1.2

This module defines the arithmetic and modular conditions appearing in Cases (1)–(6) of
Theorem 1.2 of Chatterjee and Kumar (`arXiv:2408.14524v2`), together with the
shared finite-field and algebraic-closure helper lemmas used in proving each regime.

## Main declarations

* `Papers.arxiv_2408_14524.thm12Case1`, `Papers.arxiv_2408_14524.thm12Case2`,
  `Papers.arxiv_2408_14524.thm12Case3`, `Papers.arxiv_2408_14524.thm12Case4`,
  `Papers.arxiv_2408_14524.thm12Case5`, `Papers.arxiv_2408_14524.thm12Case6OddSub1`,
  `Papers.arxiv_2408_14524.thm12Case6OddSub2`, `Papers.arxiv_2408_14524.thm12Case6OddSub3`,
  `Papers.arxiv_2408_14524.thm12Case6`, `Papers.arxiv_2408_14524.thm12Condition`:
  canonical predicates for Cases (1)–(6) of Theorem 1.2.
* `Papers.arxiv_2408_14524.algClosure_zmod_pow_prime_pow`,
  `Papers.arxiv_2408_14524.int_dvd_add_neg_pow_prime_pow`,
  `Papers.arxiv_2408_14524.separable_X_pow_add_C`,
  `Papers.arxiv_2408_14524.not_dvd_X_sub_C_iff_aeval_ne_zero`,
  `Papers.arxiv_2408_14524.intCast_algClosure_eq_zero_iff`,
  `Papers.arxiv_2408_14524.zmod2_eq_zero_or_one`: shared finite-field helpers.

## Source correspondence

* Theorem 1.2 (`\label{th1}`, lines 160–206): `thm12Case1` through `thm12Condition`.

## Formalization Notes

* `thm12Case3` omits the extraneous condition $p^2 \nmid (ab - c)$ from `arXiv:2408.14524v2`
  line 169.
* `thm12Case6OddSub1` uses $p^{r_0}$ ($p^{r_0} \parallel n - 1$) in $v_0 = (c + a(-b)^{p^{r_0}})/p$
  and tests $(-v_0)^{n-1} + b v_1^{n-1}$ rather than the degree-$n$ product containing the
  multiplicity-$1$ factor $(-v_0 + a v_1)$.
* `thm12Case6OddSub2` and `thm12Case6OddSub3` quantify over roots
  $\zeta \in \overline{\mathbb{F}}_p$ satisfying both the quadratic relation and the derivative
  relation so that quadratic non-residue discriminants and non-repeated roots are handled
  accurately.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-! ### 1. Finite-field and modular helper lemmas -/

/-- Frobenius power invariance `x ^ (p ^ r) = x` for elements of `ZMod p` embedded in
`AlgebraicClosure (ZMod p)`. -/
theorem algClosure_zmod_pow_prime_pow {p : ℕ} [Fact p.Prime] (x : ZMod p) (r : ℕ) :
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x) ^ (p ^ r) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) x := by
  rw [← map_pow, ZMod.pow_card_pow]

/-- For every integer `c`, prime `p`, and `r : ℕ`, `p` divides `c + (-c) ^ (p ^ r)`. -/
theorem int_dvd_add_neg_pow_prime_pow (c : ℤ) {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (p : ℤ) ∣ (c + (-c) ^ (p ^ r)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [ZMod.pow_card_pow, add_neg_cancel]
  · rw [(hodd.pow (n := r)).neg_pow, ZMod.pow_card_pow, add_neg_cancel]

/-- Over `ZMod p`, `X ^ m + C c` is separable whenever `p ∤ m` and `c ≠ 0`. -/
theorem separable_X_pow_add_C {p m : ℕ} [Fact p.Prime] {c : ZMod p}
    (hm : ¬ p ∣ m) (hc : c ≠ 0) : (X ^ m + C c).Separable := by
  have hm_nz : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hm (dvd_zero p))
  refine ⟨C (c⁻¹), C (-((m : ZMod p)⁻¹ * c⁻¹)) * X, ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_C, add_zero]
  have hpow : (X : (ZMod p)[X]) * X ^ (m - 1) = X ^ m := by
    have hexp : m = 1 + (m - 1) := by omega
    nth_rw 2 [hexp]
    rw [pow_add, pow_one]
  have hc1 : C (c⁻¹) * C c = (1 : (ZMod p)[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have hcoeff : C (c⁻¹) + C (-((m : ZMod p)⁻¹ * c⁻¹)) * C (m : ZMod p) = (0 : (ZMod p)[X]) := by
    rw [← C_mul, ← C_add]
    have h0 : c⁻¹ + -((m : ZMod p)⁻¹ * c⁻¹) * (m : ZMod p) = 0 := by
      rw [neg_mul, mul_right_comm, inv_mul_cancel₀ hm_nz, one_mul, add_neg_cancel]
    rw [h0, C_0]
  calc
    C (c⁻¹) * (X ^ m + C c) + C (-((m : ZMod p)⁻¹ * c⁻¹)) * X * (C (m : ZMod p) * X ^ (m - 1))
      = (C (c⁻¹) + C (-((m : ZMod p)⁻¹ * c⁻¹)) * C (m : ZMod p)) * X ^ m + C (c⁻¹) * C c := by
        rw [← hpow]; ring
    _ = 1 := by rw [hcoeff, zero_mul, zero_add, hc1]

/-- Non-divisibility `(X - C r) ∤ P` in `(ZMod p)[X]` is equivalent to non-vanishing of `P` at
`r` in `AlgebraicClosure (ZMod p)`. -/
theorem not_dvd_X_sub_C_iff_aeval_ne_zero {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) (r : ZMod p) :
    ¬ (X - C r ∣ P) ↔
      aeval (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) r) P ≠ 0 := by
  rw [Polynomial.dvd_iff_isRoot, IsRoot.def, Polynomial.aeval_algebraMap_apply]
  simp

/-- An integer vanishes in `AlgebraicClosure (ZMod p)` if and only if it is divisible by `p`. -/
theorem intCast_algClosure_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ) :
    (x : AlgebraicClosure (ZMod p)) = 0 ↔ (p : ℤ) ∣ x := by
  rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) x,
    map_eq_zero_iff _ (RingHom.injective _), ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### 2. Condition predicates for Cases (1)–(6) of Theorem 1.2 -/

/-- Case (1) condition of Theorem 1.2: when `p ∣ a`, `p ∣ b`, and `p ∣ c`,
`p ∤ [𝓞 K : ℤ[θ]]` iff `p^2 ∤ c`. -/
@[expose] def thm12Case1 (c : ℤ) (p : ℕ) : Prop :=
  ¬ (p : ℤ) ^ 2 ∣ c

/-- Case (2) condition of Theorem 1.2: when `p ∣ a`, `p ∣ b`, and `p ∤ c`, with
`p^r ∥ n`, `b₁ = b / p`, and `c₁ = (c + (-c)^(p^r)) / p`, either `(p^2 ∣ b ∧ p ∤ c₁)` or
`p ∤ b₁ * ((-c₁)^n + c * b₁^n)`. -/
@[expose] def thm12Case2 (n : ℕ) (b c : ℤ) (p : ℕ) : Prop :=
  let r := n.factorization p
  let b₁ := b / (p : ℤ)
  let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
  ((p : ℤ) ^ 2 ∣ b ∧ ¬ (p : ℤ) ∣ c₁) ∨ ¬ (p : ℤ) ∣ (b₁ * ((-c₁) ^ n + c * b₁ ^ n))

/-- Repaired Case (3) condition of Theorem 1.2: when `p ∤ a`, `p ∣ b`, and
`p ∣ c`, `p ∤ [𝓞 K : ℤ[θ]]` iff `p^2 ∤ c`. -/
@[expose] def thm12Case3 (c : ℤ) (p : ℕ) : Prop :=
  ¬ (p : ℤ) ^ 2 ∣ c

/-- Case (4) condition of Theorem 1.2: when `p ∤ ab` and `p ∣ c`, either
`p ∣ (n - 1)`, `p ∤ (a(-a(n-2))^(n-2) + b(n-1)^(n-1))`, or `(X - n₁) ∤ M_bar` where
`n₁ = -(n - 1)⁻¹ a (n - 2) ∈ ZMod p`. -/
@[expose] def thm12Case4 (n : ℕ) (a b : ℤ) (p : ℕ) (M_bar : (ZMod p)[X]) : Prop :=
  let n₁ : ZMod p := -(((n : ZMod p) - 1)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 2))
  (p : ℤ) ∣ ((n : ℤ) - 1) ∨
    ¬ (p : ℤ) ∣ (a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1)) ∨
    ¬ (X - C n₁ ∣ M_bar)

/-- Case (5) condition of Theorem 1.2: when `p ∤ ac` and `p ∣ b`, either
`p ∣ n`, `p ∤ (c n^n + a(-a(n-1))^(n-1))`, or `(X - n₂) ∤ M_bar` where
`n₂ = -n⁻¹ a (n - 1) ∈ ZMod p`. -/
@[expose] def thm12Case5 (n : ℕ) (a c : ℤ) (p : ℕ) (M_bar : (ZMod p)[X]) : Prop :=
  let n₂ : ZMod p := -((n : ZMod p)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 1))
  (p : ℤ) ∣ (n : ℤ) ∨
    ¬ (p : ℤ) ∣ (c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1)) ∨
    ¬ (X - C n₂ ∣ M_bar)

/-- Repaired Case (6)(I)(i) condition of Theorem 1.2: when `p` is odd, `p ∤ abc`,
and `p ∣ (n - 1)` with `p^{r₀} ∥ (n - 1)`, `v₁ = (b + (-b)^(p^{r₀})) / p`, and
`v₀ = (c + a(-b)^(p^{r₀})) / p`, either `p ∤ (ab - c)`, `(p ∣ v₁ ∧ p ∤ v₀)`, or
`p ∤ v₁ * ((-v₀)^(n - 1) + b * v₁^(n - 1))`. -/
@[expose] def thm12Case6OddSub1 (n : ℕ) (a b c : ℤ) (p : ℕ) : Prop :=
  let r₀ := (n - 1).factorization p
  let v₁ := (b + (-b) ^ (p ^ r₀)) / (p : ℤ)
  let v₀ := (c + a * (-b) ^ (p ^ r₀)) / (p : ℤ)
  ¬ (p : ℤ) ∣ (a * b - c) ∨
    ((p : ℤ) ∣ v₁ ∧ ¬ (p : ℤ) ∣ v₀) ∨
    ¬ (p : ℤ) ∣ (v₁ * ((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1)))

/-- Repaired Case (6)(I)(ii) condition of Theorem 1.2: when `p` is odd, `p ∤ abc`,
and `p ∣ n`, every root `ζ : AlgebraicClosure (ZMod p)` of `ζ^2 + 2 a ζ + a c b⁻¹ = 0` that also
satisfies `a ζ^(n - 2) = b` has `aeval ζ M_bar ≠ 0`. -/
@[expose] def thm12Case6OddSub2 (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) : Prop :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  ∀ ζ : AlgebraicClosure (ZMod p),
    ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
        ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹ = 0 →
      ι (a : ZMod p) * ζ ^ (n - 2) = ι (b : ZMod p) →
        aeval ζ M_bar ≠ 0

/-- Repaired Case (6)(I)(iii) condition of Theorem 1.2: when `p` is odd,
`p ∤ abc`, and `p ∤ n(n - 1)`, every root `ζ : AlgebraicClosure (ZMod p)` of the quadratic
`ζ^2 + (b - nb)⁻¹(ab - (n-1)ab - cn) ζ - (b - nb)⁻¹(n-1)ac = 0` that also satisfies
`ζ^(n - 2)(n ζ + a(n - 1)) + b = 0` has `aeval ζ M_bar ≠ 0`. -/
@[expose] def thm12Case6OddSub3 (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) : Prop :=
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  let d := ι ((b : ZMod p) - (n : ZMod p) * (b : ZMod p))
  let q₁ := d⁻¹ * ι ((a : ZMod p) * (b : ZMod p) -
    ((n : ZMod p) - 1) * (a : ZMod p) * (b : ZMod p) - (c : ZMod p) * (n : ZMod p))
  let q₀ := -(d⁻¹ * ι (((n : ZMod p) - 1) * (a : ZMod p) * (c : ZMod p)))
  ∀ ζ : AlgebraicClosure (ZMod p),
    ζ ^ 2 + q₁ * ζ + q₀ = 0 →
      ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι ((a : ZMod p) * ((n : ZMod p) - 1))) +
        ι (b : ZMod p) = 0 →
        aeval ζ M_bar ≠ 0

/-- Combined Case (6) condition of Theorem 1.2 when `p ∤ abc`. -/
@[expose] def thm12Case6 (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime] (M_bar : (ZMod p)[X]) : Prop :=
  (Odd p ∧
    (((p : ℤ) ∣ ((n : ℤ) - 1) ∧ thm12Case6OddSub1 n a b c p) ∨
     ((p : ℤ) ∣ (n : ℤ) ∧ thm12Case6OddSub2 n a b c p M_bar) ∨
     (¬ (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1)) ∧ thm12Case6OddSub3 n a b c p M_bar))) ∨
  (p = 2 ∧
    ((Even n ∧ ¬ (X + 1 ∣ M_bar)) ∨
     (Odd n ∧ ((2 : ℤ) ∣ ((b + 1) / 2) ↔ ¬ (2 : ℤ) ∣ ((a + c) / 2)))))

/-- Full condition of Theorem 1.2 for a prime `p` dividing the discriminant of
`quadrinomial n a b c`. -/
@[expose] def thm12Condition (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) : Prop :=
  ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ thm12Case1 c p) ∨
  ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ c ∧ thm12Case2 n b c p) ∨
  (¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ thm12Case3 c p) ∨
  (¬ (p : ℤ) ∣ (a * b) ∧ (p : ℤ) ∣ c ∧ thm12Case4 n a b p M_bar) ∨
  (¬ (p : ℤ) ∣ (a * c) ∧ (p : ℤ) ∣ b ∧ thm12Case5 n a c p M_bar) ∨
  (¬ (p : ℤ) ∣ (a * b * c) ∧ thm12Case6 n a b c p M_bar)

/-- Unfolding equation for `thm12Case1`. -/
theorem thm12Case1_def (c : ℤ) (p : ℕ) :
    thm12Case1 c p = ¬ (p : ℤ) ^ 2 ∣ c := by
  rw [thm12Case1]

/-- Unfolding equation for `thm12Case2`. -/
theorem thm12Case2_def (n : ℕ) (b c : ℤ) (p : ℕ) :
    thm12Case2 n b c p =
      let r := n.factorization p
      let b₁ := b / (p : ℤ)
      let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
      ((p : ℤ) ^ 2 ∣ b ∧ ¬ (p : ℤ) ∣ c₁) ∨ ¬ (p : ℤ) ∣ (b₁ * ((-c₁) ^ n + c * b₁ ^ n)) := by
  rw [thm12Case2]

/-- Unfolding equation for `thm12Case3`. -/
theorem thm12Case3_def (c : ℤ) (p : ℕ) :
    thm12Case3 c p = ¬ (p : ℤ) ^ 2 ∣ c := by
  rw [thm12Case3]

/-- Unfolding equation for `thm12Case4`. -/
theorem thm12Case4_def (n : ℕ) (a b : ℤ) (p : ℕ) (M_bar : (ZMod p)[X]) :
    thm12Case4 n a b p M_bar =
      let n₁ : ZMod p := -(((n : ZMod p) - 1)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 2))
      (p : ℤ) ∣ ((n : ℤ) - 1) ∨
        ¬ (p : ℤ) ∣ (a * (-a * ((n : ℤ) - 2)) ^ (n - 2) + b * ((n : ℤ) - 1) ^ (n - 1)) ∨
        ¬ (X - C n₁ ∣ M_bar) := by
  rw [thm12Case4]

/-- Unfolding equation for `thm12Case5`. -/
theorem thm12Case5_def (n : ℕ) (a c : ℤ) (p : ℕ) (M_bar : (ZMod p)[X]) :
    thm12Case5 n a c p M_bar =
      let n₂ : ZMod p := -((n : ZMod p)⁻¹ * (a : ZMod p) * ((n : ZMod p) - 1))
      (p : ℤ) ∣ (n : ℤ) ∨
        ¬ (p : ℤ) ∣ (c * (n : ℤ) ^ n + a * (-a * ((n : ℤ) - 1)) ^ (n - 1)) ∨
        ¬ (X - C n₂ ∣ M_bar) := by
  rw [thm12Case5]

/-- Unfolding equation for `thm12Case6OddSub1`. -/
theorem thm12Case6OddSub1_def (n : ℕ) (a b c : ℤ) (p : ℕ) :
    thm12Case6OddSub1 n a b c p =
      let r₀ := (n - 1).factorization p
      let v₁ := (b + (-b) ^ (p ^ r₀)) / (p : ℤ)
      let v₀ := (c + a * (-b) ^ (p ^ r₀)) / (p : ℤ)
      ¬ (p : ℤ) ∣ (a * b - c) ∨
        ((p : ℤ) ∣ v₁ ∧ ¬ (p : ℤ) ∣ v₀) ∨
        ¬ (p : ℤ) ∣ (v₁ * ((-v₀) ^ (n - 1) + b * v₁ ^ (n - 1))) := by
  rw [thm12Case6OddSub1]

/-- Unfolding equation for `thm12Case6OddSub2`. -/
theorem thm12Case6OddSub2_def (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) :
    thm12Case6OddSub2 n a b c p M_bar =
      let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
      ∀ ζ : AlgebraicClosure (ZMod p),
        ζ ^ 2 + 2 * ι (a : ZMod p) * ζ +
            ι (a : ZMod p) * ι (c : ZMod p) * (ι (b : ZMod p))⁻¹ = 0 →
          ι (a : ZMod p) * ζ ^ (n - 2) = ι (b : ZMod p) →
            aeval ζ M_bar ≠ 0 := by
  rw [thm12Case6OddSub2]

/-- Unfolding equation for `thm12Case6OddSub3`. -/
theorem thm12Case6OddSub3_def (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) :
    thm12Case6OddSub3 n a b c p M_bar =
      let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
      let d := ι ((b : ZMod p) - (n : ZMod p) * (b : ZMod p))
      let q₁ := d⁻¹ * ι ((a : ZMod p) * (b : ZMod p) -
        ((n : ZMod p) - 1) * (a : ZMod p) * (b : ZMod p) - (c : ZMod p) * (n : ZMod p))
      let q₀ := -(d⁻¹ * ι (((n : ZMod p) - 1) * (a : ZMod p) * (c : ZMod p)))
      ∀ ζ : AlgebraicClosure (ZMod p),
        ζ ^ 2 + q₁ * ζ + q₀ = 0 →
          ζ ^ (n - 2) * (ι (n : ZMod p) * ζ + ι ((a : ZMod p) * ((n : ZMod p) - 1))) +
            ι (b : ZMod p) = 0 →
            aeval ζ M_bar ≠ 0 := by
  rw [thm12Case6OddSub3]

/-- Unfolding equation for `thm12Case6`. -/
theorem thm12Case6_def (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime] (M_bar : (ZMod p)[X]) :
    thm12Case6 n a b c p M_bar =
      ((Odd p ∧
        (((p : ℤ) ∣ ((n : ℤ) - 1) ∧ thm12Case6OddSub1 n a b c p) ∨
         ((p : ℤ) ∣ (n : ℤ) ∧ thm12Case6OddSub2 n a b c p M_bar) ∨
         (¬ (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1)) ∧ thm12Case6OddSub3 n a b c p M_bar))) ∨
      (p = 2 ∧
        ((Even n ∧ ¬ (X + 1 ∣ M_bar)) ∨
         (Odd n ∧ ((2 : ℤ) ∣ ((b + 1) / 2) ↔ ¬ (2 : ℤ) ∣ ((a + c) / 2)))))) := by
  rw [thm12Case6]

/-- Unfolding equation for `thm12Condition`. -/
theorem thm12Condition_def (n : ℕ) (a b c : ℤ) (p : ℕ) [Fact p.Prime]
    (M_bar : (ZMod p)[X]) :
    thm12Condition n a b c p M_bar =
      (((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ thm12Case1 c p) ∨
      ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ ¬ (p : ℤ) ∣ c ∧ thm12Case2 n b c p) ∨
      (¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ thm12Case3 c p) ∨
      (¬ (p : ℤ) ∣ (a * b) ∧ (p : ℤ) ∣ c ∧ thm12Case4 n a b p M_bar) ∨
      (¬ (p : ℤ) ∣ (a * c) ∧ (p : ℤ) ∣ b ∧ thm12Case5 n a c p M_bar) ∨
      (¬ (p : ℤ) ∣ (a * b * c) ∧ thm12Case6 n a b c p M_bar)) := by
  rw [thm12Condition]

end Papers.arxiv_2408_14524
