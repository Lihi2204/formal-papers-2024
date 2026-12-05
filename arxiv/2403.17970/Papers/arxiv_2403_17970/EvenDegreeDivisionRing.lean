module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Daniel Kawai and Bruno Leonardo Macedo Ferreira,
"Exploring Functional Identities: From Division Rings to Matrix Algebras",
arXiv:2403.17970 (v1), https://arxiv.org/abs/2403.17970v1.
Original paper copyright (c) 2024 Daniel Kawai and Bruno Leonardo Macedo Ferreira,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.Algebra.DivisionRing.HuaIdentity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Even-Degree Inversion Functional Identities on Division Rings

This module formalizes the even-degree division-ring results from Section 2 of Kawai and Ferreira
(`arXiv:2403.17970v1`). Over an arbitrary division ring $D$ (commutative or noncommutative) with
characteristic zero or characteristic strictly greater than an even integer $n > 2$, any pair of
additive maps $f, g : D \to+ D$ satisfying $x^{-n} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$
vanishes identically. The proof reduces the two-map identity to symmetric and skew single-map
identities on $f - g$ and $f + g$, applies Hua's identity to evaluate $h(a^2)$, decomposes the
resulting binomial relation into homogeneous components $t_0(a), \dots, t_n(a)$, eliminates each
component via the adjugate of the $(n + 1) \times (n + 1)$ integer Vandermonde matrix, and deduces
$h(1) = 0$ and $h = 0$. The module also formalizes the finite-field counterexamples on
$\mathbb{Z}/p\mathbb{Z}$ when $(p - 1) \mid (n - 2)$, demonstrating sharpness of the characteristic
bound at $p = 2$, $n = 4$, and $n = 6$, together with intended-domain specializations on
$\mathrm{Quaternion}\;\mathbb{R}$ and $(\mathbb{Z}/5\mathbb{Z})(X)$.

## Main declarations

- `DivisionRing.sub_inv_add_inv_sub_eq_mul_self`: Hua's algebraic identity in the nested-inverse
  difference form $a - (a^{-1} + (b^{-1} - a)^{-1})^{-1} = a b a$ for $a b \neq 0, 1$.
- `DivisionRing.inv_pow_mul_symm`, `DivisionRing.add_apply_add_pow_mul_inv_eq_zero`,
  `DivisionRing.sub_apply_eq_pow_mul_inv`: symmetry in $(f, g)$ and reduction to skew and symmetric
  single-map inversion identities on $f + g$ and $f - g$.
- `DivisionRing.apply_sq_eq_one_add_pow_sub_one_sub_pow`, `DivisionRing.evenHomogTerm`,
  `DivisionRing.sum_evenHomogTerm_eq_zero`,
  `DivisionRing.eq_zero_of_vandermonde_zsmul_sum_eq_zero`,
  `DivisionRing.evenHomogTerm_eq_zero`,
  `DivisionRing.apply_sq_eq_natCast_mul_of_even_gt_two`,
  `DivisionRing.natCast_mul_pow_pred_mul_apply_eq`,
  `DivisionRing.eq_zero_of_even_gt_two_of_pow_mul_inv`: Hua square identity, homogeneous binomial
  decomposition, Vandermonde adjugate elimination, degree-$2$ and degree-$n$ component identities,
  and single-map vanishing.
- `DivisionRing.eq_zero_of_even_inv_pow_mul_add_inv`,
  `DivisionRing.eq_zero_of_even_zpow_mul_add_inv`: vanishing of additive solutions $(f, g)$ for
  even $n > 2$ over any division ring of characteristic zero or characteristic strictly greater
  than $n$, in both $\mathbb{N}$-exponent and $\mathbb{Z}$-exponent forms.
- `DivisionRing.zmod_id_neg_id_zpow_mul_add_inv`,
  `DivisionRing.zmod_exists_ne_zero_zpow_mul_add_inv`,
  `DivisionRing.zmod_two_exists_ne_zero_zpow_mul_add_inv`,
  `DivisionRing.zmod_exists_ne_zero_four_of_prime_le_four`,
  `DivisionRing.zmod_exists_ne_zero_six_of_prime_le_six`: finite-field counterexample family over
  $\mathbb{Z}/p\mathbb{Z}$ when $(p - 1) \mid (n - 2)$ and characteristic-bound sharpness results.
- `DivisionRing.quaternion_even_zpow_four_eq_zero`,
  `DivisionRing.ratFunc_zmod5_even_zpow_four_eq_zero`: noncommutative characteristic-$0$ and
  transcendental characteristic-$5$ instantiations at $n = 4$.

## Source correspondence

All labels refer to `main.tex`:
- Section 2 preamble Hua identity (line 141): `DivisionRing.sub_inv_add_inv_sub_eq_mul_self`
- Theorem 2.2 Step 1 (`\label{a}`, `\label{b}`): `DivisionRing.inv_pow_mul_symm`,
  `DivisionRing.add_apply_add_pow_mul_inv_eq_zero`, `DivisionRing.sub_apply_eq_pow_mul_inv`
- Theorem 2.2 Step 2 (`\label{3}`, `\label{12}`, `\label{5}`, `\label{6}`):
  `DivisionRing.apply_sq_eq_one_add_pow_sub_one_sub_pow`, `DivisionRing.evenHomogTerm`,
  `DivisionRing.evenHomogTerm_def`, `DivisionRing.evenHomogTerm_apply`,
  `DivisionRing.evenHomogTerm_zsmul`, `DivisionRing.sum_evenHomogTerm_eq_zero`,
  `DivisionRing.eq_zero_of_vandermonde_zsmul_sum_eq_zero`, `DivisionRing.evenHomogTerm_eq_zero`,
  `DivisionRing.apply_sq_eq_natCast_mul_of_even_gt_two`,
  `DivisionRing.natCast_mul_pow_pred_mul_apply_eq`,
  `DivisionRing.eq_zero_of_even_gt_two_of_pow_mul_inv`
- Theorem 2.2 (`\label{t2}`, `\label{2}`):
  `DivisionRing.eq_zero_of_even_inv_pow_mul_add_inv`,
  `DivisionRing.eq_zero_of_even_zpow_mul_add_inv`,
  `DivisionRing.quaternion_even_zpow_four_eq_zero`,
  `DivisionRing.instFactPrimeFiveEvenDegree`,
  `DivisionRing.ratFunc_zmod5_even_zpow_four_eq_zero`
- Example 2.1 (`\label{ex}`) and Remark 2.1 (lines 336--346):
  `DivisionRing.ringChar_eq_zero_or_prime`,
  `DivisionRing.zmod_id_neg_id_zpow_mul_add_inv`,
  `DivisionRing.zmod_exists_ne_zero_zpow_mul_add_inv`,
  `DivisionRing.zmod_two_exists_ne_zero_zpow_mul_add_inv`,
  `DivisionRing.dvd_four_sub_two_of_prime_le_four`,
  `DivisionRing.zmod_exists_ne_zero_four_of_prime_le_four`,
  `DivisionRing.dvd_six_sub_two_of_prime_le_six`,
  `DivisionRing.zmod_exists_ne_zero_six_of_prime_le_six`
-/

@[expose] public section

namespace Papers.arxiv_2403_17970

open _root_.DivisionRing

namespace DivisionRing

section HuaPreambleIdentity

variable {D : Type*} [DivisionRing D]

/-- **Hua's algebraic identity** in nested-inverse difference form: in a division ring $D$, for any
$a, b \in D$ with $a b \neq 0$ and $a b \neq 1$, one has
$a - (a^{-1} + (b^{-1} - a)^{-1})^{-1} = a b a$. -/
theorem sub_inv_add_inv_sub_eq_mul_self {a b : D} (hab0 : a * b ≠ 0) (hab1 : a * b ≠ 1) :
    a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb : b ≠ 0 := right_ne_zero_of_mul hab0
  rw [← hua_identity ha hb hab1, inv_inv, sub_sub_cancel]

end HuaPreambleIdentity

section EvenDegreeStepOne

variable {D : Type*} [DivisionRing D]

/-- On a division ring $D$, if additive maps $f, g : D \to+ D$ satisfy
$(x^n)^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$, then
$(x^n)^{-1} g(x) + f(x^{-1}) = 0$ holds for all nonzero $x \in D$. -/
lemma inv_pow_mul_symm {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → (x ^ n)⁻¹ * f x + g x⁻¹ = 0) {x : D} (hx : x ≠ 0) :
    (x ^ n)⁻¹ * g x + f x⁻¹ = 0 := by
  have hinv := hfg x⁻¹ (inv_ne_zero hx)
  rw [inv_pow, inv_inv, inv_inv] at hinv
  have hmul : (x ^ n)⁻¹ * (x ^ n * f x⁻¹ + g x) = 0 := by rw [hinv, mul_zero]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hx), one_mul, add_comm] at hmul
  exact hmul

/-- On a division ring $D$, if additive maps $f, g : D \to+ D$ satisfy
$(x^n)^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$, then their sum $f + g$ satisfies
$(f + g)(x) + x^n (f + g)(x^{-1}) = 0$ for all nonzero $x \in D$. -/
lemma add_apply_add_pow_mul_inv_eq_zero {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → (x ^ n)⁻¹ * f x + g x⁻¹ = 0) {x : D} (hx : x ≠ 0) :
    (f + g) x + x ^ n * (f + g) x⁻¹ = 0 := by
  have ha : x ^ n * ((x ^ n)⁻¹ * f x + g x⁻¹) = 0 := by rw [hfg x hx, mul_zero]
  have hb : x ^ n * ((x ^ n)⁻¹ * g x + f x⁻¹) = 0 := by rw [inv_pow_mul_symm hfg hx, mul_zero]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx), one_mul] at ha hb
  simp only [AddMonoidHom.add_apply, mul_add, eq_neg_of_add_eq_zero_left ha,
    eq_neg_of_add_eq_zero_left hb]
  abel

/-- On a division ring $D$, if additive maps $f, g : D \to+ D$ satisfy
$(x^n)^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$, then their difference $f - g$
satisfies $(f - g)(x) = x^n (f - g)(x^{-1})$ for all nonzero $x \in D$. -/
lemma sub_apply_eq_pow_mul_inv {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → (x ^ n)⁻¹ * f x + g x⁻¹ = 0) {x : D} (hx : x ≠ 0) :
    (f - g) x = x ^ n * (f - g) x⁻¹ := by
  have ha : x ^ n * ((x ^ n)⁻¹ * f x + g x⁻¹) = 0 := by rw [hfg x hx, mul_zero]
  have hb : x ^ n * ((x ^ n)⁻¹ * g x + f x⁻¹) = 0 := by rw [inv_pow_mul_symm hfg hx, mul_zero]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx), one_mul] at ha hb
  simp only [AddMonoidHom.sub_apply, mul_sub, eq_neg_of_add_eq_zero_left ha,
    eq_neg_of_add_eq_zero_left hb]
  abel

end EvenDegreeStepOne

section EvenHomogeneousComponents

/-- Degree-$k$ homogeneous component $t_k(x)$ ($0 \le k \le n$) in the binomial decomposition of
$h(x^2) - (1 + x^n - (1 - x)^n) h(x) + x^n h(1)$ for an additive map $h : R \to+ R$ on a ring
$R$. -/
def evenHomogTerm {R : Type*} [Ring R] (n : ℕ) (h : R →+ R) (k : Fin (n + 1)) (x : R) : R :=
  if (k : ℕ) = 0 ∨ (k : ℕ) = 1 then 0
  else if (k : ℕ) = 2 then h (x ^ 2) - (n : R) * x * h x
  else if (k : ℕ) = n then -(n : R) * x ^ (n - 1) * h x + x ^ n * h 1
  else (-1 : R) ^ ((k : ℕ) - 1) * (n.choose ((k : ℕ) - 1) : R) * x ^ ((k : ℕ) - 1) * h x

/-- Function-level definitional unfolding of `DivisionRing.evenHomogTerm`. -/
lemma evenHomogTerm_def {R : Type*} [Ring R] (n : ℕ) (h : R →+ R) (k : Fin (n + 1)) :
    evenHomogTerm n h k = fun x ↦
      if (k : ℕ) = 0 ∨ (k : ℕ) = 1 then 0
      else if (k : ℕ) = 2 then h (x ^ 2) - (n : R) * x * h x
      else if (k : ℕ) = n then -(n : R) * x ^ (n - 1) * h x + x ^ n * h 1
      else (-1 : R) ^ ((k : ℕ) - 1) * (n.choose ((k : ℕ) - 1) : R) *
        x ^ ((k : ℕ) - 1) * h x := rfl

/-- Pointwise evaluation of `DivisionRing.evenHomogTerm` at $(n, h, k, x)$. -/
@[simp, grind =]
lemma evenHomogTerm_apply {R : Type*} [Ring R] (n : ℕ) (h : R →+ R) (k : Fin (n + 1)) (x : R) :
    evenHomogTerm n h k x =
      if (k : ℕ) = 0 ∨ (k : ℕ) = 1 then 0
      else if (k : ℕ) = 2 then h (x ^ 2) - (n : R) * x * h x
      else if (k : ℕ) = n then -(n : R) * x ^ (n - 1) * h x + x ^ n * h 1
      else (-1 : R) ^ ((k : ℕ) - 1) * (n.choose ((k : ℕ) - 1) : R) *
        x ^ ((k : ℕ) - 1) * h x := rfl

private lemma apply_intCast_mul {R : Type*} [Ring R] (h : R →+ R) (m : ℤ) (x : R) :
    h ((m : R) * x) = (m : R) * h x := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- Integer-scalar degree-$k$ homogeneity of `DivisionRing.evenHomogTerm`: on any ring $R$,
$t_k(m x) = m^k \cdot t_k(x)$ holds for all $n \in \mathbb{N}$, $k \in \mathrm{Fin}\,(n + 1)$,
$m \in \mathbb{Z}$, and $x \in R$. -/
lemma evenHomogTerm_zsmul {R : Type*} [Ring R] (n : ℕ) (h : R →+ R) (k : Fin (n + 1))
    (m : ℤ) (x : R) :
    evenHomogTerm n h k ((m : R) * x) = ((m ^ (k : ℕ)) : ℤ) • evenHomogTerm n h k x := by
  rw [zsmul_eq_mul, Int.cast_pow, evenHomogTerm_apply, evenHomogTerm_apply]
  by_cases hk01 : (k : ℕ) = 0 ∨ (k : ℕ) = 1
  · rw [ite_eq_left hk01, ite_eq_left hk01, mul_zero]
  rw [ite_eq_right hk01, ite_eq_right hk01]
  by_cases hk2 : (k : ℕ) = 2
  · rw [ite_eq_left hk2, ite_eq_left hk2, hk2, ((Int.commute_cast x m).symm).mul_pow 2,
      ← Int.cast_pow, apply_intCast_mul h (m ^ 2) (x ^ 2), Int.cast_pow, apply_intCast_mul h m x,
      mul_sub]
    have hcn : (n : R) * ((m : R) * x) = (m : R) * ((n : R) * x) := by
      rw [← mul_assoc, ← (Nat.commute_cast (m : R) n).eq, mul_assoc]
    have hcx : (n : R) * x * ((m : R) * h x) = (m : R) * ((n : R) * x * h x) := by
      rw [← mul_assoc, (Int.commute_cast ((n : R) * x) m).eq, mul_assoc]
    rw [hcn, mul_assoc (m : R), hcx, ← mul_assoc (m : R) (m : R), ← sq]
  rw [ite_eq_right hk2, ite_eq_right hk2]
  by_cases hkn : (k : ℕ) = n
  · have hn3 : 3 ≤ n := by omega
    rw [ite_eq_left hkn, ite_eq_left hkn, hkn, ((Int.commute_cast x m).symm).mul_pow (n - 1),
      ((Int.commute_cast x m).symm).mul_pow n, apply_intCast_mul h m x]
    have hterm1 : -(n : R) * ((m : R) ^ (n - 1) * x ^ (n - 1)) * ((m : R) * h x) =
        (m : R) ^ n * (-(n : R) * x ^ (n - 1) * h x) := by
      have hc1 : -(n : R) * (m : R) ^ (n - 1) = (m : R) ^ (n - 1) * (-(n : R)) :=
        (((Int.commute_cast (n : R) m).neg_left).pow_right (n - 1)).eq
      have hc2 : (-(n : R) * x ^ (n - 1)) * (m : R) = (m : R) * (-(n : R) * x ^ (n - 1)) :=
        (Int.commute_cast (-(n : R) * x ^ (n - 1)) m).eq
      calc -(n : R) * ((m : R) ^ (n - 1) * x ^ (n - 1)) * ((m : R) * h x)
        _ = (m : R) ^ (n - 1) * (-(n : R) * x ^ (n - 1)) * ((m : R) * h x) := by
            rw [← mul_assoc (-(n : R)), hc1, mul_assoc ((m : R) ^ (n - 1))]
        _ = (m : R) ^ (n - 1) * (m : R) * (-(n : R) * x ^ (n - 1) * h x) := by
            rw [mul_assoc ((m : R) ^ (n - 1)), ← mul_assoc (-(n : R) * x ^ (n - 1)), hc2,
              mul_assoc (m : R), ← mul_assoc ((m : R) ^ (n - 1))]
        _ = (m : R) ^ n * (-(n : R) * x ^ (n - 1) * h x) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hterm1, mul_assoc ((m : R) ^ n) (x ^ n) (h 1), ← mul_add]
  · have hk3 : 3 ≤ (k : ℕ) := by omega
    rw [ite_eq_right hkn, ite_eq_right hkn, ((Int.commute_cast x m).symm).mul_pow ((k : ℕ) - 1),
      apply_intCast_mul h m x]
    set c : R := (-1 : R) ^ ((k : ℕ) - 1) * (n.choose ((k : ℕ) - 1) : R)
    have hc1 : c * (m : R) ^ ((k : ℕ) - 1) = (m : R) ^ ((k : ℕ) - 1) * c :=
      ((Int.commute_cast c m).pow_right ((k : ℕ) - 1)).eq
    have hc2 : (c * x ^ ((k : ℕ) - 1)) * (m : R) = (m : R) * (c * x ^ ((k : ℕ) - 1)) :=
      (Int.commute_cast (c * x ^ ((k : ℕ) - 1)) m).eq
    calc c * ((m : R) ^ ((k : ℕ) - 1) * x ^ ((k : ℕ) - 1)) * ((m : R) * h x)
      _ = (m : R) ^ ((k : ℕ) - 1) * (c * x ^ ((k : ℕ) - 1)) * ((m : R) * h x) := by
          rw [← mul_assoc c, hc1, mul_assoc ((m : R) ^ ((k : ℕ) - 1))]
      _ = (m : R) ^ ((k : ℕ) - 1) * (m : R) * (c * x ^ ((k : ℕ) - 1) * h x) := by
          rw [mul_assoc ((m : R) ^ ((k : ℕ) - 1)), ← mul_assoc (c * x ^ ((k : ℕ) - 1)), hc2,
            mul_assoc (m : R), ← mul_assoc ((m : R) ^ ((k : ℕ) - 1))]
      _ = (m : R) ^ (k : ℕ) * (c * x ^ ((k : ℕ) - 1) * h x) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ (k : ℕ))]

end EvenHomogeneousComponents

section EvenDegreeVandermondeSteps

variable {D : Type*} [DivisionRing D]

/-- On a division ring $D$, for $n \ge 1$ and an additive map $h : D \to+ D$ satisfying either
$h(x) = x^n h(x^{-1})$ for all nonzero $x \in D$ or $h(x) + x^n h(x^{-1}) = 0$ for all nonzero
$x \in D$, one has $h(a^2) = (1 + a^n - (1 - a)^n) h(a) - a^n h(1)$ for every $a \in D$. -/
theorem apply_sq_eq_one_add_pow_sub_one_sub_pow {n : ℕ} (hn : 1 ≤ n) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0))
    (a : D) :
    h (a ^ 2) = (1 + a ^ n - (1 - a) ^ n) * h a - a ^ n * h 1 := by
  have hrec : h (a ^ 2 * 1) = huaPhi n a * h (a * 1) - a ^ n * h 1 := by
    rcases hh with hsym | hskew
    · exact apply_sq_mul_of_commute hn hsym (Commute.one_left a)
    · exact apply_sq_mul_of_add_pow_mul_inv_of_commute hn hskew (Commute.one_left a)
  rw [mul_one, mul_one, huaPhi_apply] at hrec
  have hphi : (1 : D) - (1 - a) ^ n + a ^ n = 1 + a ^ n - (1 - a) ^ n := by abel
  rwa [hphi] at hrec

/-- Binomial decomposition of the degree-$n$ Hua square identity into homogeneous components: on a
division ring $D$, for even $n > 2$ and $h : D \to+ D$ satisfying either $h(x) = x^n h(x^{-1})$
($x \neq 0$) or $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$), one has $\sum_{k = 0}^n t_k(a) = 0$ for
every $a \in D$. -/
theorem sum_evenHomogTerm_eq_zero {n : ℕ} (heven : Even n) (hn : 2 < n) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0))
    (a : D) :
    ∑ k : Fin (n + 1), evenHomogTerm n h k a = 0 := by
  have hsq := apply_sq_eq_one_add_pow_sub_one_sub_pow (by omega : 1 ≤ n) hh a
  have hn4 : 4 ≤ n := by rcases heven with ⟨q, rfl⟩; omega
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 4 := ⟨n - 4, by omega⟩
  have hodd_pred : Odd (r + 3) := by
    rcases heven with ⟨q, hq⟩
    exact ⟨q - 1, by omega⟩
  let S : D := ∑ i ∈ Finset.range (r + 1),
    (-1 : D) ^ (i + 2) * ((r + 4).choose (i + 2) : D) * a ^ (i + 2)
  have hbin : (1 - a) ^ (r + 4) =
      1 - ((r + 4 : ℕ) : D) * a + S - ((r + 4 : ℕ) : D) * a ^ (r + 3) + a ^ (r + 4) := by
    have hexp := (Commute.one_right (-a)).add_pow (r + 4)
    rw [show -a + 1 = 1 - a by abel] at hexp
    rw [hexp, show r + 4 + 1 = (r + 3) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [one_pow, mul_one]
    rw [heven.neg_pow, Nat.choose_self, Nat.cast_one, mul_one, hodd_pred.neg_pow,
      Nat.choose_succ_self_right (r + 3)]
    rw [show r + 3 = (r + 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, mul_one]
    have hmid : ∑ i ∈ Finset.range (r + 1), (-a) ^ (i + 1 + 1) * ((r + 4).choose (i + 1 + 1) : D) =
        S := Finset.sum_congr rfl fun i _ ↦ by
      rw [show i + 1 + 1 = i + 2 by omega, neg_eq_neg_one_mul a,
        (Commute.neg_one_left a).mul_pow (i + 2), mul_assoc ((-1 : D) ^ (i + 2)),
        (Nat.commute_cast (a ^ (i + 2)) ((r + 4).choose (i + 2))).eq, ← mul_assoc]
    have hcast1 : (-a) * ((r + 4 : ℕ) : D) = -(((r + 4 : ℕ) : D) * a) := by
      rw [neg_mul, (Nat.commute_cast a (r + 4)).eq]
    have hcast2 : -(a ^ (r + 3)) * ((r + 4 : ℕ) : D) = -(((r + 4 : ℕ) : D) * a ^ (r + 3)) := by
      rw [neg_mul, (Nat.commute_cast (a ^ (r + 3)) (r + 4)).eq]
    rw [hmid, show r + 1 + 1 + 1 + 1 = r + 4 by omega, show r + 1 + 1 + 1 = r + 3 by omega,
      hcast1, hcast2]
    abel
  let g : ℕ → D := fun k ↦
    if k = 0 ∨ k = 1 then 0
    else if k = 2 then h (a ^ 2) - ((r + 4 : ℕ) : D) * a * h a
    else if k = r + 4 then -((r + 4 : ℕ) : D) * a ^ (r + 3) * h a + a ^ (r + 4) * h 1
    else (-1 : D) ^ (k - 1) * ((r + 4).choose (k - 1) : D) * a ^ (k - 1) * h a
  have hsum_eq : ∑ k : Fin (r + 4 + 1), evenHomogTerm (r + 4) h k a =
      ∑ k ∈ Finset.range (r + 4 + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hsum_eq, Finset.sum_range_succ,
    show r + 4 = (r + 1) + 1 + 1 + 1 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hg2 : g 2 = h (a ^ 2) - ((r + 4 : ℕ) : D) * a * h a := by simp [g]
  have hgn : g ((r + 1) + 1 + 1 + 1) =
      -((r + 4 : ℕ) : D) * a ^ (r + 3) * h a + a ^ (r + 4) * h 1 := by
    dsimp only [g]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hg_mid : ∑ i ∈ Finset.range (r + 1), g (i + 1 + 1 + 1) = S * h a := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < r + 1 := Finset.mem_range.mp hi
    dsimp only [g]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show i + 1 + 1 + 1 - 1 = i + 2 by omega]
  rw [hg0, hg1, hg2, hgn, hg_mid, show (r + 1) + 1 + 1 + 1 = r + 4 by omega, hsq, hbin]
  noncomm_ring

private lemma natCast_ne_zero_of_pos_of_le {n : ℕ}
    (hchar : ringChar D = 0 ∨ n < ringChar D) {k : ℕ} (hk0 : 1 ≤ k) (hkn : k ≤ n) :
    (k : D) ≠ 0 := by
  intro hk
  have hdvd : ringChar D ∣ k := (ringChar.spec D k).mp hk
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · have hle : ringChar D ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma intCast_prod_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, (f i : D) ≠ 0) : ((∏ i ∈ s, f i : ℤ) : D) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Int.cast_mul]
    exact mul_ne_zero (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Vandermonde adjugate elimination on a division ring $D$ with $\mathrm{ringChar}\,D = 0$ or
$n < \mathrm{ringChar}\,D$: if $t : \mathrm{Fin}\,(n + 1) \to D$ satisfies
$\sum_{k = 0}^n m^k \cdot t_k = 0$ for every $m \in \{0, \dots, n\}$, then $t_k = 0$ for all
$k \in \mathrm{Fin}\,(n + 1)$. -/
theorem eq_zero_of_vandermonde_zsmul_sum_eq_zero {n : ℕ}
    (hchar : ringChar D = 0 ∨ n < ringChar D) {t : Fin (n + 1) → D}
    (hsum : ∀ m : Fin (n + 1), ∑ k : Fin (n + 1), ((m : ℤ) ^ (k : ℕ)) • t k = 0)
    (k : Fin (n + 1)) :
    t k = 0 := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.vandermonde fun i : Fin (n + 1) ↦ (i : ℤ)
  have hdet_smul : V.det • t k = 0 := by
    have hrow : ∑ j : Fin (n + 1), (V.adjugate * V) k j • t j =
        ∑ m : Fin (n + 1), V.adjugate k m • ∑ j : Fin (n + 1), V m j • t j := by
      simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    have hzero : ∑ j : Fin (n + 1), (V.adjugate * V) k j • t j = 0 := by
      rw [hrow]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      dsimp only [V]
      simp_rw [Matrix.vandermonde_apply]
      rw [hsum m, smul_zero]
    rw [Matrix.adjugate_mul] at hzero
    simpa [Matrix.one_apply] using hzero
  have hdet_ne : (V.det : D) ≠ 0 := by
    dsimp only [V]
    rw [Matrix.det_vandermonde]
    refine intCast_prod_ne_zero Finset.univ _ fun i _ ↦ ?_
    refine intCast_prod_ne_zero (Finset.Ioi i) _ fun j hj ↦ ?_
    have hij_fin : i < j := Finset.mem_Ioi.mp hj
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij_fin
    have hcast : (((j : ℤ) - (i : ℤ) : ℤ) : D) = (((j : ℕ) - (i : ℕ) : ℕ) : D) := by
      rw [Nat.cast_sub hij.le]
      simp
    rw [hcast]
    exact natCast_ne_zero_of_pos_of_le hchar (by omega) (by omega)
  rw [zsmul_eq_mul] at hdet_smul
  exact (mul_eq_zero.mp hdet_smul).resolve_left hdet_ne

/-- Over a division ring $D$ with $\mathrm{ringChar}\,D = 0$ or $n < \mathrm{ringChar}\,D$, for
any even $n > 2$ and any additive map $h : D \to+ D$ satisfying either $h(x) = x^n h(x^{-1})$
($x \neq 0$) or $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$), every homogeneous component $t_k(a)$
vanishes identically. -/
theorem evenHomogTerm_eq_zero {n : ℕ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < ringChar D) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0))
    (k : Fin (n + 1)) (a : D) :
    evenHomogTerm n h k a = 0 := by
  refine eq_zero_of_vandermonde_zsmul_sum_eq_zero (t := fun j ↦ evenHomogTerm n h j a)
    hchar (fun m ↦ ?_) k
  simp_rw [← evenHomogTerm_zsmul n h _ (m : ℤ) a]
  exact sum_evenHomogTerm_eq_zero heven hn hh (((m : ℤ) : D) * a)

/-- On a division ring $D$ with $\mathrm{ringChar}\,D = 0$ or $n < \mathrm{ringChar}\,D$, for any
even $n > 2$ and any additive map $h : D \to+ D$ satisfying either $h(x) = x^n h(x^{-1})$
($x \neq 0$) or $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$), one has $h(a^2) = n a h(a)$ for all
$a \in D$. -/
theorem apply_sq_eq_natCast_mul_of_even_gt_two {n : ℕ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < ringChar D) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0))
    (a : D) :
    h (a ^ 2) = (n : D) * a * h a := by
  have ht2 := evenHomogTerm_eq_zero heven hn hchar hh ⟨2, by omega⟩ a
  simp only [evenHomogTerm_apply, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte]
    at ht2
  exact sub_eq_zero.mp ht2

/-- On a division ring $D$ with $\mathrm{ringChar}\,D = 0$ or $n < \mathrm{ringChar}\,D$, for any
even $n > 2$ and any additive map $h : D \to+ D$ satisfying either $h(x) = x^n h(x^{-1})$
($x \neq 0$) or $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$), one has $n a^{n - 1} h(a) = a^n h(1)$ for
all $a \in D$. -/
theorem natCast_mul_pow_pred_mul_apply_eq {n : ℕ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < ringChar D) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0))
    (a : D) :
    (n : D) * a ^ (n - 1) * h a = a ^ n * h 1 := by
  have htn := evenHomogTerm_eq_zero heven hn hchar hh (Fin.last n) a
  rw [evenHomogTerm_apply, Fin.val_last, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl, neg_mul, neg_mul] at htn
  exact neg_add_eq_zero.mp htn

/-- On a division ring $D$ with $\mathrm{ringChar}\,D = 0$ or $n < \mathrm{ringChar}\,D$, for any
even $n > 2$, every additive map $h : D \to+ D$ satisfying either $h(x) = x^n h(x^{-1})$
($x \neq 0$) or $h(x) + x^n h(x^{-1}) = 0$ ($x \neq 0$) vanishes identically. -/
theorem eq_zero_of_even_gt_two_of_pow_mul_inv {n : ℕ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < ringChar D) {h : D →+ D}
    (hh : (∀ x : D, x ≠ 0 → h x = x ^ n * h x⁻¹) ∨
      (∀ x : D, x ≠ 0 → h x + x ^ n * h x⁻¹ = 0)) :
    h = 0 := by
  have hrel := natCast_mul_pow_pred_mul_apply_eq heven hn hchar hh
  have hh1 : h 1 = 0 := by
    have h1 := hrel 1
    rw [one_pow, one_pow, mul_one, one_mul] at h1
    have hsub : (((n - 1 : ℕ) : D)) * h 1 = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left
      (natCast_ne_zero_of_pos_of_le hchar (by omega) (by omega))
  ext a
  rw [AddMonoidHom.zero_apply]
  by_cases ha : a = 0
  · simp [ha]
  have ha_eq := hrel a
  rw [hh1, mul_zero] at ha_eq
  have hcoef : (n : D) * a ^ (n - 1) ≠ 0 :=
    mul_ne_zero (natCast_ne_zero_of_pos_of_le hchar (by omega) le_rfl) (pow_ne_zero (n - 1) ha)
  exact (mul_eq_zero.mp ha_eq).resolve_left hcoef

end EvenDegreeVandermondeSteps

section EvenDegreeMainTheorem

variable {D : Type*} [DivisionRing D]

/-- Over any division ring $D$ (commutative or noncommutative) with $\mathrm{ringChar}\,D = 0$ or
$n < \mathrm{ringChar}\,D$, for any even natural number $n > 2$, if additive maps
$f, g : D \to+ D$ satisfy $(x^n)^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$, then
$f = 0$ and $g = 0$. -/
theorem eq_zero_of_even_inv_pow_mul_add_inv {n : ℕ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < ringChar D) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → (x ^ n)⁻¹ * f x + g x⁻¹ = 0) :
    f = 0 ∧ g = 0 := by
  have hadd : f + g = 0 :=
    eq_zero_of_even_gt_two_of_pow_mul_inv heven hn hchar
      (Or.inr fun _ hx ↦ add_apply_add_pow_mul_inv_eq_zero hfg hx)
  have hsub : f - g = 0 :=
    eq_zero_of_even_gt_two_of_pow_mul_inv heven hn hchar
      (Or.inl fun _ hx ↦ sub_apply_eq_pow_mul_inv hfg hx)
  have h2 : (2 : D) ≠ 0 := by
    simpa using natCast_ne_zero_of_pos_of_le hchar (by decide : 1 ≤ 2) (by omega : 2 ≤ n)
  have hf : f = 0 := by
    ext x
    have hx1 := DFunLike.congr_fun hadd x
    have hx2 := DFunLike.congr_fun hsub x
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply] at hx1 hx2 ⊢
    have htwo : 2 * f x = 0 := by linear_combination (norm := noncomm_ring) hx1 + hx2
    exact (mul_eq_zero.mp htwo).resolve_left h2
  refine ⟨hf, ?_⟩
  rw [hf, zero_add] at hadd
  exact hadd

/-- Over any division ring $D$ (commutative or noncommutative) with $\mathrm{ringChar}\,D = 0$ or
$n < (\mathrm{ringChar}\,D : \mathbb{Z})$, for any even integer $n > 2$, if additive maps
$f, g : D \to+ D$ satisfy $x^{-n} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in D$, then $f = 0$
and $g = 0$. -/
theorem eq_zero_of_even_zpow_mul_add_inv {n : ℤ} (heven : Even n) (hn : 2 < n)
    (hchar : ringChar D = 0 ∨ n < (ringChar D : ℤ)) {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → x ^ (-n) * f x + g x⁻¹ = 0) :
    f = 0 ∧ g = 0 := by
  let m : ℕ := n.toNat
  have hm_eq : (m : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hm_even : Even m := (Int.even_natCast (n := m)).mp (hm_eq ▸ heven)
  have hm_gt : 2 < m := by omega
  have hm_char : ringChar D = 0 ∨ m < ringChar D := hchar.imp id fun hlt ↦ by omega
  refine eq_zero_of_even_inv_pow_mul_add_inv hm_even hm_gt hm_char fun x hx ↦ ?_
  have hpow : x ^ (-n) = (x ^ m)⁻¹ := by
    rw [← hm_eq, zpow_neg, zpow_natCast]
  simpa only [← hpow] using hfg x hx

end EvenDegreeMainTheorem

section CharacteristicSharpnessAndWitnesses

/-- Every division ring $D$ has characteristic $0$ or prime characteristic. -/
theorem ringChar_eq_zero_or_prime (D : Type*) [DivisionRing D] :
    ringChar D = 0 ∨ (ringChar D).Prime := by
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hp | h0
  · exact Or.inr hp
  · exact Or.inl h0

/-- For a prime $p$ and an integer $n$ such that $(p - 1) \mid (n - 2)$, the identity map
$f(x) = x$ and negation map $g(x) = -x$ on $\mathbb{Z}/p\mathbb{Z}$ satisfy
$x^{-n} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem zmod_id_neg_id_zpow_mul_add_inv {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hdvd : ((p : ℤ) - 1) ∣ (n - 2)) {x : ZMod p} (hx : x ≠ 0) :
    x ^ (-n) * AddMonoidHom.id (ZMod p) x + (-AddMonoidHom.id (ZMod p)) x⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hdvd
  have hn_eq : -n = ((p : ℤ) - 1) * (-k) + (-2) := by linarith
  have hfermat : x ^ ((p : ℤ) - 1) = 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le, zpow_natCast, ZMod.pow_card_sub_one_eq_one hx]
  have hpow : x ^ (-n) = (x ^ (2 : ℕ))⁻¹ := by
    rw [hn_eq, zpow_add₀ hx, zpow_mul, hfermat, one_zpow, one_mul,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
  rw [hpow, sq, mul_inv_rev, AddMonoidHom.id_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
    mul_assoc, inv_mul_cancel₀ hx, mul_one, add_neg_cancel]

/-- For a prime $p$ and an integer $n$ such that $(p - 1) \mid (n - 2)$, there exist additive maps
$f, g : \mathbb{Z}/p\mathbb{Z} \to+ \mathbb{Z}/p\mathbb{Z}$ satisfying
$x^{-n} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}/p\mathbb{Z}$ with
$f(1) \neq 0$. -/
theorem zmod_exists_ne_zero_zpow_mul_add_inv {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hdvd : ((p : ℤ) - 1) ∣ (n - 2)) :
    ∃ f g : ZMod p →+ ZMod p,
      (∀ x : ZMod p, x ≠ 0 → x ^ (-n) * f x + g x⁻¹ = 0) ∧ f 1 ≠ 0 :=
  ⟨AddMonoidHom.id (ZMod p), -AddMonoidHom.id (ZMod p),
    fun _ hx ↦ zmod_id_neg_id_zpow_mul_add_inv hdvd hx, one_ne_zero⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, for every integer $n \in \mathbb{Z}$, there exist additive maps
$f, g : \mathbb{Z}/2\mathbb{Z} \to+ \mathbb{Z}/2\mathbb{Z}$ satisfying
$x^{-n} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}/2\mathbb{Z}$ with
$f(1) \neq 0$. -/
theorem zmod_two_exists_ne_zero_zpow_mul_add_inv (n : ℤ) :
    ∃ f g : ZMod 2 →+ ZMod 2,
      (∀ x : ZMod 2, x ≠ 0 → x ^ (-n) * f x + g x⁻¹ = 0) ∧ f 1 ≠ 0 :=
  zmod_exists_ne_zero_zpow_mul_add_inv (by norm_num : ((2 : ℤ) - 1) ∣ (n - 2))

/-- Every prime $p \le 4$ satisfies $(p - 1) \mid (4 - 2)$ in $\mathbb{Z}$. -/
theorem dvd_four_sub_two_of_prime_le_four {p : ℕ} (hp : p.Prime) (hle : p ≤ 4) :
    ((p : ℤ) - 1) ∣ ((4 : ℤ) - 2) := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · decide
  · decide
  · exact absurd hp (by decide)

/-- For every prime $p \le 4$, there exist additive maps
$f, g : \mathbb{Z}/p\mathbb{Z} \to+ \mathbb{Z}/p\mathbb{Z}$ satisfying
$x^{-4} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}/p\mathbb{Z}$ with
$f(1) \neq 0$. -/
theorem zmod_exists_ne_zero_four_of_prime_le_four {p : ℕ} [Fact p.Prime] (hle : p ≤ 4) :
    ∃ f g : ZMod p →+ ZMod p,
      (∀ x : ZMod p, x ≠ 0 → x ^ (-(4 : ℤ)) * f x + g x⁻¹ = 0) ∧ f 1 ≠ 0 :=
  zmod_exists_ne_zero_zpow_mul_add_inv (dvd_four_sub_two_of_prime_le_four Fact.out hle)

/-- Every prime $p \le 6$ satisfies $(p - 1) \mid (6 - 2)$ in $\mathbb{Z}$. -/
theorem dvd_six_sub_two_of_prime_le_six {p : ℕ} (hp : p.Prime) (hle : p ≤ 6) :
    ((p : ℤ) - 1) ∣ ((6 : ℤ) - 2) := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · decide
  · decide
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)

/-- For every prime $p \le 6$, there exist additive maps
$f, g : \mathbb{Z}/p\mathbb{Z} \to+ \mathbb{Z}/p\mathbb{Z}$ satisfying
$x^{-6} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}/p\mathbb{Z}$ with
$f(1) \neq 0$. -/
theorem zmod_exists_ne_zero_six_of_prime_le_six {p : ℕ} [Fact p.Prime] (hle : p ≤ 6) :
    ∃ f g : ZMod p →+ ZMod p,
      (∀ x : ZMod p, x ≠ 0 → x ^ (-(6 : ℤ)) * f x + g x⁻¹ = 0) ∧ f 1 ≠ 0 :=
  zmod_exists_ne_zero_zpow_mul_add_inv (dvd_six_sub_two_of_prime_le_six Fact.out hle)

/-- On the noncommutative characteristic-$0$ division ring $\mathrm{Quaternion}\;\mathbb{R}$, any
additive maps $f, g : \mathrm{Quaternion}\;\mathbb{R} \to+ \mathrm{Quaternion}\;\mathbb{R}$
satisfying $x^{-4} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in \mathrm{Quaternion}\;\mathbb{R}$
vanish identically. -/
theorem quaternion_even_zpow_four_eq_zero {f g : Quaternion ℝ →+ Quaternion ℝ}
    (hfg : ∀ x : Quaternion ℝ, x ≠ 0 → x ^ (-(4 : ℤ)) * f x + g x⁻¹ = 0) :
    f = 0 ∧ g = 0 := by
  have hre : ∀ k : ℕ, (k : Quaternion ℝ).re = (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [ih]
  have hchar : ringChar (Quaternion ℝ) = 0 := by
    have h0 : ((ringChar (Quaternion ℝ) : ℕ) : Quaternion ℝ) = 0 := ringChar.Nat.cast_ringChar
    have hre0 := congrArg (·.re) h0
    rw [hre] at hre0
    exact Nat.cast_eq_zero.mp hre0
  exact eq_zero_of_even_zpow_mul_add_inv (⟨2, by decide⟩ : Even (4 : ℤ)) (by decide : (2 : ℤ) < 4)
    (Or.inl hchar) hfg

/-- Scoped primality witness for $5$, equipping $\mathbb{Z}/5\mathbb{Z}$ and
$(\mathbb{Z}/5\mathbb{Z})(X)$ with their field and division-ring instances. -/
scoped instance instFactPrimeFiveEvenDegree : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- On the characteristic-$5$ rational function field $(\mathbb{Z}/5\mathbb{Z})(X)$, any additive
maps $f, g : (\mathbb{Z}/5\mathbb{Z})(X) \to+ (\mathbb{Z}/5\mathbb{Z})(X)$ satisfying
$x^{-4} f(x) + g(x^{-1}) = 0$ for all nonzero $x \in (\mathbb{Z}/5\mathbb{Z})(X)$ vanish
identically. -/
theorem ratFunc_zmod5_even_zpow_four_eq_zero
    {f g : RatFunc (ZMod 5) →+ RatFunc (ZMod 5)}
    (hfg : ∀ x : RatFunc (ZMod 5), x ≠ 0 → x ^ (-(4 : ℤ)) * f x + g x⁻¹ = 0) :
    f = 0 ∧ g = 0 := by
  have h5_zero : ((5 : ℕ) : RatFunc (ZMod 5)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 5) (RatFunc (ZMod 5))) 5]
    have h5 : ((5 : ℕ) : ZMod 5) = 0 := ZMod.natCast_self 5
    rw [h5, map_zero]
  have hdvd : ringChar (RatFunc (ZMod 5)) ∣ 5 :=
    (ringChar.spec (RatFunc (ZMod 5)) 5).mp h5_zero
  have hne1 : ringChar (RatFunc (ZMod 5)) ≠ 1 := fun h1 ↦
    (one_ne_zero : (1 : RatFunc (ZMod 5)) ≠ 0)
      (by simpa using (ringChar.spec (RatFunc (ZMod 5)) 1).mpr (h1 ▸ dvd_rfl))
  have hchar5 : ringChar (RatFunc (ZMod 5)) = 5 :=
    ((Nat.dvd_prime Nat.prime_five).mp hdvd).resolve_left hne1
  exact eq_zero_of_even_zpow_mul_add_inv (⟨2, by decide⟩ : Even (4 : ℤ)) (by decide : (2 : ℤ) < 4)
    (Or.inr (by rw [hchar5]; decide)) hfg

end CharacteristicSharpnessAndWitnesses

end DivisionRing

end Papers.arxiv_2403_17970
