module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Jedwab, Thomas Pender, "Two
   constructions of quaternary Legendre pairs of even length", arXiv:2408.08472,
   https://arxiv.org/abs/2408.08472, DOI: https://doi.org/10.5070/c65265417. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Goethals–Seidel $2 \times 2$ Operators over $\mathrm{GF}(q)$

Formalization of the commuting $2 \times 2$ linear operators $V, W$ over $\mathrm{GF}(q)$ arising
from a primitive element $g$ of the quadratic extension $\mathrm{GF}(q^2)$ in Section 4.2 of
`arXiv:2408.08472`, together with their explicit integer-power formulas and projective
non-proportionality for $q \equiv 1 \pmod{4}$ (as well as the scalar-collapse obstruction when
$q \equiv 3 \pmod{4}$):

1. **Base-field membership (`gsDiag_mem_range_algebraMap`, `gsUpper_mem_range_algebraMap`,
   `gsLower_mem_range_algebraMap`, `gsNorm_mem_range_algebraMap`, `toBase`)**: Frobenius
   fixed-point membership of the generator expressions in $\mathrm{GF}(q)$.
2. **Goethals–Seidel operators (`gsMatV`, `gsMatW`, `gsMatVZPow`, `gsMatV_zpow`,
   `gsMatV_zpow_mul_gsMatW`, `gsMatV_mul_gsMatW`, `det_gsMatV`, `gsMatV_pow_half`)**: explicit
   formulas for $V^k$ and $V^k W$, commutativity $V W = W V$, $\det(V) = 1$, and
   $V^{(1 + q) / 2} = -I$.
3. **Projective non-proportionality and $q \equiv 3 \pmod{4}$ obstruction (`gsVec`,
   `gsVec_ne_zero`, `gs_no2scalar_of_mod_four_eq_one`, `gs_remark_failure_of_mod_four_eq_three`)**:
   pairwise non-proportionality of the $1 + q$ vectors
   $\{V^k x, V^k W x : 0 \le k \le (q - 1) / 2\}$ for $q \equiv 1 \pmod{4}$, and explicit scalar
   collapse $V^{(1 + q) / 4} W = g^{(1 + q)^2 / 4} I$ when $q \equiv 3 \pmod{4}$.

## Source correspondence

`main.tex` (Section 4.2, `\label{subsec:gs}`, lines 636–715 and
968–979):
- `\eqref{eq:Vk}` & `\eqref{eq: matrix powers}` (lines 659–688): `gsMatV`, `gsMatW`,
  `gsMatVZPow`, `gsMatV_zpow`, `gsMatV_zpow_mul_gsMatW`, `gsMatV_mul_gsMatW`, `det_gsMatV`,
  `gsMatV_pow_half`.
- `\eqref{eq: no2scalar}` (lines 690–715): `gsVec`, `gsVec_ne_zero`,
  `gs_no2scalar_of_mod_four_eq_one`.
- Remark (i) (lines 968–979): `gs_remark_failure_of_mod_four_eq_three`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

open scoped Matrix

/-! ### 1. Goethals–Seidel $2 \times 2$ Matrices `V` and `W` over $\mathrm{GF}(q)$ -/

section Matrices

private lemma ringChar_ne_two_of_odd {K : Type*} [Field K] [Fintype K]
    (hq : Odd (Fintype.card K)) : ringChar K ≠ 2 := by
  rw [ne_eq, FiniteField.even_card_iff_char_two]
  obtain ⟨m, hm⟩ := hq
  omega
private lemma natCard_extension_eq_sq {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] :
    Nat.card E = Fintype.card K ^ 2 := by
  have : Finite E := Module.finite_of_finite K
  rw [Module.natCard_eq_pow_finrank (K := K) (V := E), Nat.card_eq_fintype_card,
    Algebra.IsQuadraticExtension.finrank_eq_two K E]
private lemma two_ne_zero_extension {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] (hq : Odd (Fintype.card K)) : (2 : E) ≠ 0 := by
  intro h2
  have h2K : (2 : K) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd hq)
  exact h2K ((algebraMap K E).injective (by rw [map_ofNat, map_zero]; exact h2))
private lemma orderOf_primitive_eq {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    {g : Eˣ} (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    orderOf g = Fintype.card K ^ 2 - 1 := by
  have : Finite E := Module.finite_of_finite K
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
    natCard_extension_eq_sq (K := K) (E := E)]
private lemma zpow_card_sq_sub_one_eq_one {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] (g : Eˣ) :
    (g : E) ^ (((Fintype.card K ^ 2 - 1 : ℕ) : ℤ)) = 1 := by
  have : Finite E := Module.finite_of_finite K
  let _ := Fintype.ofFinite E
  classical
  have h1 : g ^ (Nat.card E - 1) = 1 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_units, pow_card_eq_one]
  have h2 : ((g ^ (Nat.card E - 1) : Eˣ) : E) = 1 := by rw [h1]; rfl
  rw [Units.val_pow_eq_pow_val, natCard_extension_eq_sq (K := K) (E := E), ← zpow_natCast] at h2
  exact h2
private lemma zpow_half_mul_sub_one_eq_neg_one {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
    (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (g : E) ^ ((((1 + Fintype.card K) / 2 : ℕ) : ℤ) * ((Fintype.card K : ℤ) - 1)) = -1 := by
  set q := Fintype.card K
  set h := (1 + q) / 2
  have hh2 : 2 * h = 1 + q := by obtain ⟨m, hm⟩ := hq; omega
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hqsq1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1
  have hprod : 2 * (h * (q - 1)) = q ^ 2 - 1 := by
    zify [hq1, hqsq1] at hh2 ⊢
    linear_combination ((q : ℤ) - 1) * hh2
  have hsq : ((g : E) ^ (((h * (q - 1) : ℕ) : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← Nat.cast_mul, hprod]
    exact zpow_card_sq_sub_one_eq_one (K := K) g
  rcases sq_eq_one_iff.mp hsq with h1 | hneg1
  · exfalso
    have hunit : g ^ (h * (q - 1)) = 1 := by
      ext
      rw [Units.val_pow_eq_pow_val, ← zpow_natCast]
      exact h1
    have hdvd : orderOf g ∣ h * (q - 1) := orderOf_dvd_of_pow_eq_one hunit
    rw [orderOf_primitive_eq (K := K) hg] at hdvd
    have hq_gt1 : 1 < q := Fintype.one_lt_card
    have hpos : 0 < h * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hlt : h * (q - 1) < q ^ 2 - 1 := by omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  · simpa [Nat.cast_mul, Nat.cast_sub hq1] using hneg1
private lemma frobenius_zpow_card {K E : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E] (y : E) :
    ((y ^ Fintype.card K) ^ Fintype.card K) = y := by
  rw [← Nat.card_eq_fintype_card]
  exact TauCeti.FiniteField.pow_natCard_pow_natCard y

variable {K E : Type*} [Field K] [Fintype K]
  [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
private lemma frobenius_zpow_sub_one (g : Eˣ) (k : ℤ) :
    ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1))) ^ Fintype.card K =
      (g : E) ^ (k * (1 - (Fintype.card K : ℤ))) := by
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h1 : (((g : E) ^ k) ^ Fintype.card K) ^ Fintype.card K = (g : E) ^ k :=
    frobenius_zpow_card (K := K) ((g : E) ^ k)
  have hexp : k * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) =
      k * (Fintype.card K : ℤ) * (Fintype.card K : ℤ) - k * (Fintype.card K : ℤ) := by ring
  have hexp2 : k * (1 - (Fintype.card K : ℤ)) = k - k * (Fintype.card K : ℤ) := by ring
  rw [← zpow_natCast, ← zpow_mul, hexp, zpow_sub₀ hgne, zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast, h1, hexp2, zpow_sub₀ hgne, zpow_mul, zpow_natCast]
private lemma frobenius_zpow_one_sub (g : Eˣ) (k : ℤ) :
    ((g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ^ Fintype.card K =
      (g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) := by
  have h := congrArg (· ^ Fintype.card K) (frobenius_zpow_sub_one (K := K) g k)
  rw [frobenius_zpow_card (K := K)] at h
  exact h.symm
private lemma frobenius_zpow_half (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    ((g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ)) ^ Fintype.card K =
      -((g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ)) := by
  set h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have hexp : h * (Fintype.card K : ℤ) = h + h * ((Fintype.card K : ℤ) - 1) := by ring
  rw [← zpow_natCast, ← zpow_mul, hexp, zpow_add₀ hgne,
    zpow_half_mul_sub_one_eq_neg_one (K := K) hq hg, mul_neg_one]
private lemma frobenius_zpow_neg_half (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    ((g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ))) ^ Fintype.card K =
      -((g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ))) := by
  rw [zpow_neg, inv_pow, frobenius_zpow_half (K := K) hq hg, inv_neg]
private lemma gsDiagZPow_mem_range_algebraMap (g : Eˣ) (k : ℤ) :
    (g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) +
      (g : E) ^ (k * (1 - (Fintype.card K : ℤ))) ∈ Set.range (algebraMap K E) := by
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have hfix : ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) +
      (g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ^ Fintype.card K =
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1))) ^ Fintype.card K +
        ((g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ^ Fintype.card K := by
    have := map_add (_root_.FiniteField.frobeniusAlgHom K E)
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)))
      ((g : E) ^ (k * (1 - (Fintype.card K : ℤ))))
    simp only [_root_.FiniteField.coe_frobeniusAlgHom] at this
    exact this
  rw [hfix, frobenius_zpow_sub_one (K := K), frobenius_zpow_one_sub (K := K), add_comm]
private lemma gsUpperZPow_mem_range_algebraMap (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ) *
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ∈ Set.range (algebraMap K E) := by
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have hfix : (((g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ)) *
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ))))) ^ Fintype.card K =
      (((g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ)) ^ Fintype.card K) *
        (((g : E) ^ (k * ((Fintype.card K : ℤ) - 1))) ^ Fintype.card K -
          ((g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ^ Fintype.card K) := by
    have := map_mul (_root_.FiniteField.frobeniusAlgHom K E)
      ((g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ))
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ))))
    rw [map_sub] at this
    simp only [_root_.FiniteField.coe_frobeniusAlgHom] at this
    exact this
  rw [hfix, frobenius_zpow_half (K := K) hq hg, frobenius_zpow_sub_one (K := K),
    frobenius_zpow_one_sub (K := K)]
  ring
private lemma gsLowerZPow_mem_range_algebraMap (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ)) *
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ∈ Set.range (algebraMap K E) := by
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have hfix : (((g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ))) *
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ))))) ^ Fintype.card K =
      (((g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ))) ^ Fintype.card K) *
        (((g : E) ^ (k * ((Fintype.card K : ℤ) - 1))) ^ Fintype.card K -
          ((g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) ^ Fintype.card K) := by
    have := map_mul (_root_.FiniteField.frobeniusAlgHom K E)
      ((g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ)))
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) -
        (g : E) ^ (k * (1 - (Fintype.card K : ℤ))))
    rw [map_sub] at this
    simp only [_root_.FiniteField.coe_frobeniusAlgHom] at this
    exact this
  rw [hfix, frobenius_zpow_neg_half (K := K) hq hg, frobenius_zpow_sub_one (K := K),
    frobenius_zpow_one_sub (K := K)]
  ring

variable (K) in
/-- In a quadratic extension `E / K` of a finite field `K` with `q` elements, `g ^ (q - 1) +
g ^ (1 - q)` is fixed by `x ↦ x ^ q` and hence lies in `Set.range (algebraMap K E)`. -/
theorem gsDiag_mem_range_algebraMap (g : Eˣ) :
    (g : E) ^ ((Fintype.card K : ℤ) - 1) + (g : E) ^ (1 - (Fintype.card K : ℤ)) ∈
      Set.range (algebraMap K E) := by
  simpa using gsDiagZPow_mem_range_algebraMap (K := K) g 1

variable (K) in
/-- In a quadratic extension `E / K` of a finite field `K` of odd cardinality `q` with primitive
element `g : Eˣ`, `g ^ ((1 + q) / 2) * (g ^ (q - 1) - g ^ (1 - q))` lies in
`Set.range (algebraMap K E)`. -/
theorem gsUpper_mem_range_algebraMap (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ) *
      ((g : E) ^ ((Fintype.card K : ℤ) - 1) - (g : E) ^ (1 - (Fintype.card K : ℤ))) ∈
      Set.range (algebraMap K E) := by
  simpa using gsUpperZPow_mem_range_algebraMap (K := K) hq hg 1

variable (K) in
/-- In a quadratic extension `E / K` of a finite field `K` of odd cardinality `q` with primitive
element `g : Eˣ`, `g ^ (-((1 + q) / 2 : ℤ)) * (g ^ (q - 1) - g ^ (1 - q))` lies in
`Set.range (algebraMap K E)`. -/
theorem gsLower_mem_range_algebraMap (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ)) *
      ((g : E) ^ ((Fintype.card K : ℤ) - 1) - (g : E) ^ (1 - (Fintype.card K : ℤ))) ∈
      Set.range (algebraMap K E) := by
  simpa using gsLowerZPow_mem_range_algebraMap (K := K) hq hg 1

variable (K) in
/-- In a quadratic extension `E / K` of a finite field `K` of odd cardinality `q` with primitive
element `g : Eˣ`, the relative norm `g ^ (1 + q)` lies in `Set.range (algebraMap K E)`. -/
theorem gsNorm_mem_range_algebraMap (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (g : E) ^ (1 + Fintype.card K) ∈ Set.range (algebraMap K E) := by
  rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  set h := (1 + Fintype.card K) / 2
  have hh2 : 2 * h = 1 + Fintype.card K := by obtain ⟨m, hm⟩ := hq; omega
  have hpow : (g : E) ^ (1 + Fintype.card K) = ((g : E) ^ (h : ℤ)) ^ 2 := by
    rw [← hh2, zpow_natCast, pow_mul']
  rw [hpow, ← pow_mul, mul_comm, pow_mul, frobenius_zpow_half (K := K) hq hg, neg_sq]

variable (K E) in
/-- Pulls back an element of `E` along `algebraMap K E` via `Function.invFun`. -/
noncomputable def toBase (y : E) : K :=
  Function.invFun (algebraMap K E) y

omit [Fintype K] [Algebra.IsQuadraticExtension K E] in
private lemma algebraMap_toBase {y : E} (hy : y ∈ Set.range (algebraMap K E)) :
    algebraMap K E (toBase K E y) = y :=
  Function.invFun_eq hy

variable (K E) in
/-- The first $2 \times 2$ Goethals–Seidel matrix `V` over `K` associated with a primitive element
`g : Eˣ` of the quadratic extension `E / K` (`q = Fintype.card K`):
$$V = \frac{1}{2} \begin{pmatrix} g^{q-1} + g^{1-q} & g^{(1+q)/2}(g^{q-1} - g^{1-q}) \\
g^{-(1+q)/2}(g^{q-1} - g^{1-q}) & g^{q-1} + g^{1-q} \end{pmatrix}.$$ -/
noncomputable def gsMatV (g : Eˣ) : Matrix (Fin 2) (Fin 2) K :=
  let q : ℤ := Fintype.card K
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (2 : K)⁻¹ * toBase K E ((g : E) ^ (q - 1) + (g : E) ^ (1 - q))
    | 0, 1 => (2 : K)⁻¹ * toBase K E ((g : E) ^ h * ((g : E) ^ (q - 1) - (g : E) ^ (1 - q)))
    | 1, 0 => (2 : K)⁻¹ * toBase K E ((g : E) ^ (-h) * ((g : E) ^ (q - 1) - (g : E) ^ (1 - q)))
    | 1, 1 => (2 : K)⁻¹ * toBase K E ((g : E) ^ (q - 1) + (g : E) ^ (1 - q))

variable (K E) in
/-- The second $2 \times 2$ Goethals–Seidel matrix `W` over `K` associated with a primitive element
`g : Eˣ` of the quadratic extension `E / K` (`q = Fintype.card K`):
$$W = \begin{pmatrix} 0 & g^{1+q} \\ 1 & 0 \end{pmatrix}.$$ -/
noncomputable def gsMatW (g : Eˣ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => toBase K E ((g : E) ^ (1 + Fintype.card K))
    | 1, 0 => 1
    | 1, 1 => 0

variable (K E) in
/-- Integer powers $V^k$ (`k : ℤ`) of `gsMatV K E g`: $V^n$ for $k = n \ge 0$, and
$(V⁻¹)^{n + 1}$ for $k = -(n + 1) < 0$. -/
noncomputable def gsMatVZPow (g : Eˣ) (k : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  Int.rec (fun n ↦ gsMatV K E g ^ n) (fun n ↦ (gsMatV K E g)⁻¹ ^ (n + 1)) k

variable (K E) in
private noncomputable def gsMatVZPowAux (g : Eˣ) (k : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let q : ℤ := Fintype.card K
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (2 : K)⁻¹ * toBase K E ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q)))
    | 0, 1 =>
        (2 : K)⁻¹ * toBase K E ((g : E) ^ h * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
    | 1, 0 =>
        (2 : K)⁻¹ * toBase K E
          ((g : E) ^ (-h) * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
    | 1, 1 => (2 : K)⁻¹ * toBase K E ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q)))
private lemma gsMatVZPowAux_map (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (gsMatVZPowAux K E g k).map (algebraMap K E) =
      Matrix.of fun (i j : Fin 2) ↦
        let q : ℤ := Fintype.card K
        let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
        match i, j with
        | 0, 0 => (2 : E)⁻¹ * ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q)))
        | 0, 1 => (2 : E)⁻¹ * ((g : E) ^ h * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
        | 1, 0 => (2 : E)⁻¹ * ((g : E) ^ (-h) * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
        | 1, 1 => (2 : E)⁻¹ * ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, gsMatVZPowAux, Matrix.of_apply, map_mul, map_inv₀, map_ofNat]
  · rw [algebraMap_toBase (gsDiagZPow_mem_range_algebraMap (K := K) g k)]
  · rw [algebraMap_toBase (gsUpperZPow_mem_range_algebraMap (K := K) hq hg k)]
  · rw [algebraMap_toBase (gsLowerZPow_mem_range_algebraMap (K := K) hq hg k)]
  · rw [algebraMap_toBase (gsDiagZPow_mem_range_algebraMap (K := K) g k)]
private lemma gsMatW_map (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (gsMatW K E g).map (algebraMap K E) =
      Matrix.of fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => (0 : E)
        | 0, 1 => (g : E) ^ (1 + Fintype.card K)
        | 1, 0 => 1
        | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gsMatW, algebraMap_toBase (gsNorm_mem_range_algebraMap (K := K) hq hg)]
private lemma gsMatVZPowAux_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    gsMatVZPowAux K E g 0 = 1 := by
  ext i j
  apply (algebraMap K E).injective
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  have hmap := congrFun (congrFun (gsMatVZPowAux_map (K := K) hq hg 0) i) j
  simp only [Matrix.map_apply] at hmap
  rw [hmap]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> norm_num

omit [Algebra.IsQuadraticExtension K E] in
private lemma gsMatVZPowAux_one (g : Eˣ) :
    gsMatVZPowAux K E g 1 = gsMatV K E g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gsMatVZPowAux, gsMatV]
private lemma gsMatVZPowAux_add (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k m : ℤ) :
    gsMatVZPowAux K E g k * gsMatVZPowAux K E g m = gsMatVZPowAux K E g (k + m) := by
  ext i j
  apply (algebraMap K E).injective
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  let q : ℤ := (Fintype.card K : ℤ)
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have hmul_map : (gsMatVZPowAux K E g k * gsMatVZPowAux K E g m).map (algebraMap K E) =
      (gsMatVZPowAux K E g (k + m)).map (algebraMap K E) := by
    rw [Matrix.map_mul, gsMatVZPowAux_map (K := K) hq hg k,
      gsMatVZPowAux_map (K := K) hq hg m, gsMatVZPowAux_map (K := K) hq hg (k + m)]
    ext a b
    have hgh : (g : E) ^ h ≠ 0 := zpow_ne_zero _ hgne
    have hneg_h : (g : E) ^ (-h) = ((g : E) ^ h)⁻¹ := zpow_neg _ _
    have ha_add : (g : E) ^ ((k + m) * (q - 1)) =
        (g : E) ^ (k * (q - 1)) * (g : E) ^ (m * (q - 1)) := by
      rw [← zpow_add₀ hgne, add_mul]
    have hb_add : (g : E) ^ ((k + m) * (1 - q)) =
        (g : E) ^ (k * (1 - q)) * (g : E) ^ (m * (1 - q)) := by
      rw [← zpow_add₀ hgne, add_mul]
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
      rw [ha_add, hb_add] <;> (try rw [hneg_h]) <;> field_simp <;> ring
  exact congrFun (congrFun hmul_map i) j
private lemma gsMatVZPowAux_eq_gsMatVZPow (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    gsMatVZPow K E g k = gsMatVZPowAux K E g k := by
  have hnat (n : ℕ) : gsMatV K E g ^ n = gsMatVZPowAux K E g n := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, gsMatVZPowAux_zero (K := K) hq hg]
    | succ n ih =>
      rw [pow_succ, ih, ← gsMatVZPowAux_one (K := K) g, gsMatVZPowAux_add (K := K) hq hg,
        Nat.cast_succ]
  have hinv : (gsMatV K E g)⁻¹ = gsMatVZPowAux K E g (-1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← gsMatVZPowAux_one (K := K) g, gsMatVZPowAux_add (K := K) hq hg, add_neg_cancel,
      gsMatVZPowAux_zero (K := K) hq hg]
  have hneg (n : ℕ) : (gsMatV K E g)⁻¹ ^ (n + 1) = gsMatVZPowAux K E g (Int.negSucc n) := by
    induction n with
    | zero => simpa using hinv
    | succ n ih =>
      rw [pow_succ, ih, hinv, gsMatVZPowAux_add (K := K) hq hg]
      congr 1
  cases k with
  | ofNat n => exact hnat n
  | negSucc n => exact hneg n

variable (K) in
/-- Integer powers of `gsMatV` multiply additively: `V ^ k * V ^ m = V ^ (k + m)` for `k m : ℤ`. -/
theorem gsMatVZPow_add (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k m : ℤ) :
    gsMatVZPow K E g k * gsMatVZPow K E g m = gsMatVZPow K E g (k + m) := by
  rw [gsMatVZPowAux_eq_gsMatVZPow (K := K) hq hg k,
    gsMatVZPowAux_eq_gsMatVZPow (K := K) hq hg m,
    gsMatVZPowAux_eq_gsMatVZPow (K := K) hq hg (k + m),
    gsMatVZPowAux_add (K := K) hq hg]

variable (K) in
/-- The zeroth integer power `gsMatVZPow K E g 0` equals `1`. -/
@[simp]
theorem gsMatVZPow_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    gsMatVZPow K E g 0 = 1 := by
  rw [gsMatVZPowAux_eq_gsMatVZPow (K := K) hq hg 0, gsMatVZPowAux_zero (K := K) hq hg]

omit [Algebra.IsQuadraticExtension K E] in
variable (K) in
/-- Nonnegative integer powers `gsMatVZPow K E g (n : ℤ)` agree with `gsMatV K E g ^ n`. -/
@[simp]
theorem gsMatVZPow_natCast (g : Eˣ) (n : ℕ) :
    gsMatVZPow K E g (n : ℤ) = gsMatV K E g ^ n := rfl

variable (K) in
/-- Explicit formula for all integer powers $V^k$ (`k : ℤ`) of the Goethals–Seidel matrix `V`,
mapped into `E`:
$$V^k = \frac{1}{2} \begin{pmatrix} g^{k(q-1)} + g^{k(1-q)} &
g^{(1+q)/2}(g^{k(q-1)} - g^{k(1-q)}) \\
g^{-(1+q)/2}(g^{k(q-1)} - g^{k(1-q)}) & g^{k(q-1)} + g^{k(1-q)} \end{pmatrix}.$$ -/
theorem gsMatV_zpow (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (gsMatVZPow K E g k).map (algebraMap K E) =
      Matrix.of fun (i j : Fin 2) ↦
        let q : ℤ := Fintype.card K
        let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
        match i, j with
        | 0, 0 => (2 : E)⁻¹ * ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q)))
        | 0, 1 => (2 : E)⁻¹ * ((g : E) ^ h * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
        | 1, 0 => (2 : E)⁻¹ * ((g : E) ^ (-h) * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
        | 1, 1 => (2 : E)⁻¹ * ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q))) := by
  rw [gsMatVZPowAux_eq_gsMatVZPow (K := K) hq hg k, gsMatVZPowAux_map (K := K) hq hg k]

variable (K) in
/-- Explicit formula for $V^k W$ (`k : ℤ`) mapped into `E`:
$$V^k W = \frac{1}{2} \begin{pmatrix} g^{(1+q)/2}(g^{k(q-1)} - g^{k(1-q)}) &
g^{1+q}(g^{k(q-1)} + g^{k(1-q)}) \\ g^{k(q-1)} + g^{k(1-q)} &
g^{(1+q)/2}(g^{k(q-1)} - g^{k(1-q)}) \end{pmatrix}.$$ -/
theorem gsMatV_zpow_mul_gsMatW (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (gsMatVZPow K E g k * gsMatW K E g).map (algebraMap K E) =
      Matrix.of fun (i j : Fin 2) ↦
        let q : ℤ := Fintype.card K
        let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
        match i, j with
        | 0, 0 => (2 : E)⁻¹ * ((g : E) ^ h * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q))))
        | 0, 1 => (2 : E)⁻¹ * ((g : E) ^ (1 + Fintype.card K) *
            ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q))))
        | 1, 0 => (2 : E)⁻¹ * ((g : E) ^ (k * (q - 1)) + (g : E) ^ (k * (1 - q)))
        | 1, 1 =>
            (2 : E)⁻¹ * ((g : E) ^ h * ((g : E) ^ (k * (q - 1)) - (g : E) ^ (k * (1 - q)))) := by
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have hh2 : 2 * ((1 + Fintype.card K) / 2) = 1 + Fintype.card K := by
    obtain ⟨m, hm⟩ := hq; omega
  have hnorm_half : (g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ)) *
      (g : E) ^ (1 + Fintype.card K) = (g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hgne]
    congr 1
    zify at hh2 ⊢
    linarith
  rw [Matrix.map_mul, gsMatV_zpow (K := K) hq hg k, gsMatW_map (K := K) hq hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      mul_zero, add_zero, zero_add, mul_one]
  · ring
  · linear_combination (2 : E)⁻¹ *
      ((g : E) ^ (k * ((Fintype.card K : ℤ) - 1)) - (g : E) ^ (k * (1 - (Fintype.card K : ℤ)))) *
      hnorm_half

variable (K) in
/-- The Goethals–Seidel matrices `V` and `W` commute: `V * W = W * V`. -/
theorem gsMatV_mul_gsMatW (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    gsMatV K E g * gsMatW K E g = gsMatW K E g * gsMatV K E g := by
  ext i j
  apply (algebraMap K E).injective
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have hh2 : 2 * ((1 + Fintype.card K) / 2) = 1 + Fintype.card K := by
    obtain ⟨m, hm⟩ := hq; omega
  have hnorm_half : (g : E) ^ (1 + Fintype.card K) *
      (g : E) ^ (-(((1 + Fintype.card K) / 2 : ℕ) : ℤ)) =
      (g : E) ^ (((1 + Fintype.card K) / 2 : ℕ) : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hgne]
    congr 1
    zify at hh2 ⊢
    linarith
  have hV1 : gsMatVZPow K E g 1 = gsMatV K E g := pow_one (gsMatV K E g)
  have hVW := gsMatV_zpow_mul_gsMatW (K := K) hq hg 1
  rw [hV1] at hVW
  have hWV : (gsMatW K E g * gsMatV K E g).map (algebraMap K E) =
      (gsMatW K E g).map (algebraMap K E) * (gsMatVZPow K E g 1).map (algebraMap K E) := by
    rw [Matrix.map_mul, hV1]
  rw [gsMatW_map (K := K) hq hg, gsMatV_zpow (K := K) hq hg 1] at hWV
  have hVWij := congrFun (congrFun hVW i) j
  have hWVij := congrFun (congrFun hWV i) j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_mul, add_zero, zero_add, one_mul] at hWVij hVWij ⊢ <;>
    rw [hVWij, hWVij]
  · linear_combination -(2 : E)⁻¹ *
      ((g : E) ^ ((Fintype.card K : ℤ) - 1) - (g : E) ^ (1 - (Fintype.card K : ℤ))) * hnorm_half
  · ring

variable (K) in
/-- The Goethals–Seidel matrix `V` has determinant `1`. -/
theorem det_gsMatV (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    (gsMatV K E g).det = 1 := by
  apply (algebraMap K E).injective
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  let q : ℤ := (Fintype.card K : ℤ)
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have hV1 : gsMatVZPow K E g 1 = gsMatV K E g := pow_one (gsMatV K E g)
  have hVmap := gsMatV_zpow (K := K) hq hg 1
  rw [hV1] at hVmap
  have h00 := congrFun (congrFun hVmap 0) 0
  have h01 := congrFun (congrFun hVmap 0) 1
  have h10 := congrFun (congrFun hVmap 1) 0
  have h11 := congrFun (congrFun hVmap 1) 1
  simp only [Matrix.map_apply, Matrix.of_apply, Fin.isValue, one_mul] at h00 h01 h10 h11
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_one]
  rw [h00, h01, h10, h11]
  have hgh : (g : E) ^ h ≠ 0 := zpow_ne_zero _ hgne
  have hgq : (g : E) ^ (q - 1) ≠ 0 := zpow_ne_zero _ hgne
  have hneg_h : (g : E) ^ (-h) = ((g : E) ^ h)⁻¹ := zpow_neg _ _
  have hneg_q : (g : E) ^ (1 - q) = ((g : E) ^ (q - 1))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    ring
  rw [hneg_h, hneg_q]
  field_simp
  ring

variable (K) in
/-- Every integer power `gsMatVZPow K E g k` has determinant `1`. -/
theorem det_gsMatVZPow (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (gsMatVZPow K E g k).det = 1 := by
  have hdet1 : (gsMatV K E g).det = 1 := det_gsMatV (K := K) hq hg
  cases k with
  | ofNat n => simp [gsMatVZPow, hdet1]
  | negSucc n =>
    simp only [gsMatVZPow, Matrix.det_pow, Matrix.det_nonsing_inv, hdet1, Ring.inverse_one, one_pow]

variable (K) in
/-- Raising `V` to the power `(1 + q) / 2` yields `-1 : Matrix (Fin 2) (Fin 2) K`. -/
theorem gsMatV_pow_half (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    gsMatV K E g ^ ((1 + Fintype.card K) / 2) = -1 := by
  ext i j
  apply (algebraMap K E).injective
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have ha : (g : E) ^ (h * ((Fintype.card K : ℤ) - 1)) = -1 :=
    zpow_half_mul_sub_one_eq_neg_one (K := K) hq hg
  have hb : (g : E) ^ (h * (1 - (Fintype.card K : ℤ))) = -1 := by
    have hinv : (g : E) ^ (h * ((Fintype.card K : ℤ) - 1)) *
        (g : E) ^ (h * (1 - (Fintype.card K : ℤ))) = 1 := by
      rw [← zpow_add₀ hgne, show h * ((Fintype.card K : ℤ) - 1) +
        h * (1 - (Fintype.card K : ℤ)) = 0 by ring, zpow_zero]
    rw [ha] at hinv
    linear_combination -hinv
  have hmap :=
    congrFun (congrFun (gsMatV_zpow (K := K) hq hg (((1 + Fintype.card K) / 2 : ℕ) : ℤ)) i) j
  rw [gsMatVZPow_natCast] at hmap
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      map_neg, map_one, map_zero] at hmap ⊢ <;>
    rw [hmap, ha, hb] <;> field_simp <;> ring

/-! ### 2. Projective Non-Proportionality and $q \equiv 3 \pmod{4}$ Failure -/

variable (K E) in
/-- The `1 + q` vectors $\{x, V x, \dots, V^{(q-1)/2} x, W x, V W x, \dots, V^{(q-1)/2} W x\}$ in
`Fin 2 → K` (with $x = (1, 0)^{\mathsf{T}}$), indexed by `Fin (1 + Fintype.card K)`. -/
noncomputable def gsVec (g : Eˣ) (j : Fin (1 + Fintype.card K)) : Fin 2 → K :=
  if j.val < (1 + Fintype.card K) / 2 then
    gsMatV K E g ^ j.val *ᵥ (![1, 0] : Fin 2 → K)
  else
    (gsMatV K E g ^ (j.val - (1 + Fintype.card K) / 2) * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)

private def colDet {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then u i else v i).det
private lemma colDet_eq {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    colDet u v = u 0 * v 1 - v 0 * u 1 := by
  simp [colDet, Matrix.det_fin_two]
private lemma colDet_smul_right {R : Type*} [CommRing R] (u v : Fin 2 → R) (c : R) :
    colDet u (c • v) = c * colDet u v := by
  simp only [colDet_eq, Pi.smul_apply, smul_eq_mul]
  ring
private lemma colDet_mulVec_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    colDet (M *ᵥ u) (M *ᵥ v) = M.det * colDet u v := by
  simp only [colDet_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring
private lemma zpow_sub_eq_zpow_inv_iff_dvd (_hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (m : ℤ) :
    (g : E) ^ (m * ((Fintype.card K : ℤ) - 1)) = (g : E) ^ (-m * ((Fintype.card K : ℤ) - 1)) ↔
      ((Fintype.card K + 1 : ℕ) : ℤ) ∣ 2 * m := by
  set q := Fintype.card K
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqsq1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq1.le
  have hqsub : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hiff1 : (g : E) ^ (m * ((q : ℤ) - 1)) = (g : E) ^ (-m * ((q : ℤ) - 1)) ↔
      (g : E) ^ ((2 * m) * ((q : ℤ) - 1)) = 1 := by
    constructor
    · intro h
      have hmul := congrArg (· * (g : E) ^ (m * ((q : ℤ) - 1))) h
      rw [← zpow_add₀ hgne, ← zpow_add₀ hgne] at hmul
      have h0 : -m * ((q : ℤ) - 1) + m * ((q : ℤ) - 1) = 0 := by ring
      have h2m : m * ((q : ℤ) - 1) + m * ((q : ℤ) - 1) = 2 * m * ((q : ℤ) - 1) := by ring
      rw [h0, zpow_zero, h2m] at hmul
      exact hmul
    · intro h
      have hmul := congrArg (· * (g : E) ^ (-m * ((q : ℤ) - 1))) h
      rw [one_mul, ← zpow_add₀ hgne] at hmul
      have hexp : 2 * m * ((q : ℤ) - 1) + -m * ((q : ℤ) - 1) = m * ((q : ℤ) - 1) := by ring
      rwa [hexp] at hmul
  rw [hiff1]
  have hunit_iff : (g : E) ^ ((2 * m) * ((q : ℤ) - 1)) = 1 ↔
      g ^ ((2 * m) * ((q : ℤ) - 1)) = 1 := by
    simp [Units.ext_iff, Units.val_zpow_eq_zpow_val]
  rw [hunit_iff, ← orderOf_dvd_iff_zpow_eq_one, orderOf_primitive_eq (K := K) hg]
  have hcard : ((q ^ 2 - 1 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) * ((q : ℤ) - 1) := by
    zify [hqsq1]
    ring
  rw [hcard]
  exact mul_dvd_mul_iff_right hqsub.ne'
private lemma colDet_vpow_vpow_ne_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) {k l : ℕ}
    (hk : k < (1 + Fintype.card K) / 2) (hl : l < (1 + Fintype.card K) / 2) (hkl : k ≠ l) :
    colDet (gsMatV K E g ^ k *ᵥ (![1, 0] : Fin 2 → K))
      (gsMatV K E g ^ l *ᵥ (![1, 0] : Fin 2 → K)) ≠ 0 := by
  intro hzero
  have hE : algebraMap K E (colDet (gsMatV K E g ^ k *ᵥ (![1, 0] : Fin 2 → K))
      (gsMatV K E g ^ l *ᵥ (![1, 0] : Fin 2 → K))) = 0 := by simp [hzero]
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  let q : ℤ := (Fintype.card K : ℤ)
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have hVk := gsMatV_zpow (K := K) hq hg (k : ℤ)
  have hVl := gsMatV_zpow (K := K) hq hg (l : ℤ)
  rw [gsMatVZPow_natCast] at hVk hVl
  have hVk00 := congrFun (congrFun hVk 0) 0
  have hVk10 := congrFun (congrFun hVk 1) 0
  have hVl00 := congrFun (congrFun hVl 0) 0
  have hVl10 := congrFun (congrFun hVl 1) 0
  simp only [Matrix.map_apply, Matrix.of_apply, Fin.isValue] at hVk00 hVk10 hVl00 hVl10
  simp only [colDet_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, map_sub, map_mul] at hE
  rw [hVk00, hVk10, hVl00, hVl10] at hE
  have hdiff : (g : E) ^ (((l : ℤ) - (k : ℤ)) * (q - 1)) =
      (g : E) ^ (-(((l : ℤ) - (k : ℤ))) * (q - 1)) := by
    have hexp1 : ((l : ℤ) - (k : ℤ)) * (q - 1) = (l : ℤ) * (q - 1) + (k : ℤ) * (1 - q) := by ring
    have hexp2 : -(((l : ℤ) - (k : ℤ))) * (q - 1) =
        (k : ℤ) * (q - 1) + (l : ℤ) * (1 - q) := by ring
    rw [hexp1, hexp2, zpow_add₀ hgne, zpow_add₀ hgne]
    field_simp at hE
    apply mul_left_cancel₀ (mul_ne_zero h2E (zpow_ne_zero (-h) hgne))
    linear_combination hE
  obtain ⟨c, hc⟩ := (zpow_sub_eq_zpow_inv_iff_dvd (K := K) hq hg ((l : ℤ) - (k : ℤ))).mp hdiff
  have : -((Fintype.card K + 1 : ℕ) : ℤ) < 2 * ((l : ℤ) - (k : ℤ)) ∧
      2 * ((l : ℤ) - (k : ℤ)) < ((Fintype.card K + 1 : ℕ) : ℤ) := by omega
  have : c = 0 := by nlinarith
  subst this; omega
private lemma det_gsMatW_ne_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) : (gsMatW K E g).det ≠ 0 := by
  rw [show (gsMatW K E g).det = -toBase K E ((g : E) ^ (1 + Fintype.card K)) by
    simp [gsMatW, Matrix.det_fin_two], neg_ne_zero]
  intro h0
  have hE := congrArg (algebraMap K E) h0
  rw [algebraMap_toBase (gsNorm_mem_range_algebraMap (K := K) hq hg), map_zero] at hE
  exact pow_ne_zero _ g.ne_zero hE
private lemma colDet_vpowW_vpowW_ne_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) {k l : ℕ}
    (hk : k < (1 + Fintype.card K) / 2) (hl : l < (1 + Fintype.card K) / 2) (hkl : k ≠ l) :
    colDet ((gsMatV K E g ^ k * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K))
      ((gsMatV K E g ^ l * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) ≠ 0 := by
  have hcomm : ∀ n : ℕ, gsMatV K E g ^ n * gsMatW K E g = gsMatW K E g * gsMatV K E g ^ n :=
    fun n ↦ (Commute.pow_left (gsMatV_mul_gsMatW (K := K) hq hg) n).eq
  rw [hcomm k, hcomm l, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, colDet_mulVec_mulVec]
  exact mul_ne_zero (det_gsMatW_ne_zero (K := K) hq hg)
    (colDet_vpow_vpow_ne_zero (K := K) hq hg hk hl hkl)
private lemma colDet_vpow_vpowW_ne_zero (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (k l : ℤ) :
    colDet (gsMatVZPow K E g k *ᵥ (![1, 0] : Fin 2 → K))
      ((gsMatVZPow K E g l * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K)) ≠ 0 := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  intro hzero
  have hE : algebraMap K E (colDet (gsMatVZPow K E g k *ᵥ (![1, 0] : Fin 2 → K))
      ((gsMatVZPow K E g l * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K))) = 0 := by simp [hzero]
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  let q : ℤ := (Fintype.card K : ℤ)
  let h : ℤ := (((1 + Fintype.card K) / 2 : ℕ) : ℤ)
  have hVk := gsMatV_zpow (K := K) hq hg k
  have hVlW := gsMatV_zpow_mul_gsMatW (K := K) hq hg l
  have hVk00 := congrFun (congrFun hVk 0) 0
  have hVk10 := congrFun (congrFun hVk 1) 0
  have hVl00 := congrFun (congrFun hVlW 0) 0
  have hVl10 := congrFun (congrFun hVlW 1) 0
  simp only [Matrix.map_apply, Matrix.of_apply, Fin.isValue] at hVk00 hVk10 hVl00 hVl10
  simp only [colDet_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, map_sub, map_mul] at hE
  rw [hVk00, hVk10, hVl00, hVl10] at hE
  have hgh : (g : E) ^ h ≠ 0 := zpow_ne_zero _ hgne
  have hneg_h : (g : E) ^ (-h) = ((g : E) ^ h)⁻¹ := zpow_neg _ _
  rw [hneg_h] at hE
  field_simp at hE
  have hsum : (g : E) ^ ((k - l) * (q - 1)) + (g : E) ^ (-((k - l)) * (q - 1)) = 0 := by
    have hexp1 : (k - l) * (q - 1) = k * (q - 1) + l * (1 - q) := by ring
    have hexp2 : -((k - l)) * (q - 1) = k * (1 - q) + l * (q - 1) := by ring
    rw [hexp1, hexp2, zpow_add₀ hgne, zpow_add₀ hgne]
    apply mul_left_cancel₀ (mul_ne_zero h2E hgh)
    linear_combination hE
  set m := k - l
  have hneg_one : (g : E) ^ ((2 * m) * (q - 1)) = -1 := by
    have hmul := congrArg (· * (g : E) ^ (m * (q - 1))) hsum
    rw [zero_mul, add_mul, ← zpow_add₀ hgne, ← zpow_add₀ hgne] at hmul
    have hexp1 : m * (q - 1) + m * (q - 1) = 2 * m * (q - 1) := by ring
    have hexp2 : -m * (q - 1) + m * (q - 1) = 0 := by ring
    rw [hexp1, hexp2, zpow_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hone : (g : E) ^ ((4 * m) * (q - 1)) = 1 := by
    have hexp4 : (4 * m) * (q - 1) = (2 * m) * (q - 1) + (2 * m) * (q - 1) := by ring
    rw [hexp4, zpow_add₀ hgne, hneg_one, neg_mul_neg, one_mul]
  have hunit_one : g ^ ((4 * m) * (q - 1)) = 1 := by
    ext
    simpa [Units.val_zpow_eq_zpow_val] using hone
  have hdvd4 : ((Fintype.card K ^ 2 - 1 : ℕ) : ℤ) ∣ (4 * m) * (q - 1) := by
    rw [← orderOf_primitive_eq (K := K) hg, orderOf_dvd_iff_zpow_eq_one]
    exact hunit_one
  have hq_gt1 : 1 < Fintype.card K := Fintype.one_lt_card
  have hqsq1 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow 2 _ hq_gt1.le
  have hqsub : (0 : ℤ) < q - 1 := by dsimp only [q]; omega
  have hcard : ((Fintype.card K ^ 2 - 1 : ℕ) : ℤ) = (q + 1) * (q - 1) := by
    zify [hqsq1]
    ring
  rw [hcard] at hdvd4
  have hdvd4' : (q + 1) ∣ 4 * m := (mul_dvd_mul_iff_right hqsub.ne').mp hdvd4
  have hdvd2' : (q + 1) ∣ 2 * m := by
    obtain ⟨c, hc⟩ := hdvd4'
    have hodd_half : Odd ((Fintype.card K + 1) / 2) := ⟨Fintype.card K / 4, by omega⟩
    have hq_plus_one : q + 1 = 2 * ((Fintype.card K + 1) / 2 : ℕ) := by dsimp only [q]; omega
    rw [hq_plus_one] at hc ⊢
    have hc' : (((Fintype.card K + 1) / 2 : ℕ) : ℤ) ∣ 2 * m := ⟨c, by linarith⟩
    have hcop : IsCoprime (((Fintype.card K + 1) / 2 : ℕ) : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hodd_half)
    obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_left hc'
    exact ⟨d, by linarith⟩
  have hdvd2 : ((Fintype.card K ^ 2 - 1 : ℕ) : ℤ) ∣ (2 * m) * (q - 1) := by
    rw [hcard]
    exact mul_dvd_mul_right hdvd2' (q - 1)
  have hunit2 : g ^ ((2 * m) * (q - 1)) = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_primitive_eq (K := K) hg]
    exact hdvd2
  have hone2 : (g : E) ^ ((2 * m) * (q - 1)) = 1 := by
    have := congrArg Units.val hunit2
    simpa [Units.val_zpow_eq_zpow_val] using this
  rw [hneg_one] at hone2
  have h2E' : (2 : E) = 0 := by linear_combination -hone2
  exact h2E h2E'

variable (K) in
/-- Every one of the `1 + q` vectors `gsVec K E g j` is nonzero. -/
theorem gsVec_ne_zero (hq : Odd (Fintype.card K)) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) (j : Fin (1 + Fintype.card K)) :
    gsVec K E g j ≠ 0 := by
  have hdetV : (gsMatV K E g).det = 1 := det_gsMatV (K := K) hq hg
  have hcol1 : colDet (![1, 0] : Fin 2 → K) (![0, 1] : Fin 2 → K) = 1 := by simp [colDet_eq]
  simp only [gsVec]
  split_ifs with hj
  · intro h
    have hcol : colDet (gsMatV K E g ^ j.val *ᵥ (![1, 0] : Fin 2 → K))
        (gsMatV K E g ^ j.val *ᵥ (![0, 1] : Fin 2 → K)) = 0 := by rw [h, colDet_eq]; simp
    rw [colDet_mulVec_mulVec, Matrix.det_pow, hdetV, one_pow, one_mul, hcol1] at hcol
    exact one_ne_zero hcol
  · intro h
    have hcol : colDet ((gsMatV K E g ^ (j.val - (1 + Fintype.card K) / 2) * gsMatW K E g) *ᵥ
          (![1, 0] : Fin 2 → K))
        ((gsMatV K E g ^ (j.val - (1 + Fintype.card K) / 2) * gsMatW K E g) *ᵥ
          (![0, 1] : Fin 2 → K)) = 0 := by rw [h, colDet_eq]; simp
    rw [colDet_mulVec_mulVec, Matrix.det_mul, Matrix.det_pow, hdetV, one_pow, one_mul, hcol1,
      mul_one] at hcol
    exact det_gsMatW_ne_zero (K := K) hq hg hcol

variable (K) in
/-- **Projective non-proportionality (`\eqref{eq: no2scalar}`)**: when `q ≡ 1 (mod 4)`, no two
distinct vectors in `{x, V x, ..., V^((q-1)/2) x, W x, V W x, ..., V^((q-1)/2) W x}` are scalar
multiples of each other. -/
theorem gs_no2scalar_of_mod_four_eq_one (hq1 : Fintype.card K % 4 = 1) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) {i j : Fin (1 + Fintype.card K)} {c : K}
    (h : gsVec K E g i = c • gsVec K E g j) : i = j := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hcol : colDet (gsVec K E g j) (gsVec K E g i) = 0 := by
    rw [h, colDet_smul_right, colDet_eq]
    ring
  ext
  simp only [gsVec] at hcol
  split_ifs at hcol with hj hi hi
  · by_contra hij
    exact colDet_vpow_vpow_ne_zero (K := K) hq hg hj hi (Ne.symm hij) hcol
  · exfalso
    have hcol' : colDet (gsMatVZPow K E g (j.val : ℤ) *ᵥ (![1, 0] : Fin 2 → K))
        ((gsMatVZPow K E g ((i.val - (1 + Fintype.card K) / 2 : ℕ) : ℤ) * gsMatW K E g) *ᵥ
          (![1, 0] : Fin 2 → K)) = 0 := by
      simpa [gsMatVZPow_natCast] using hcol
    exact colDet_vpow_vpowW_ne_zero (K := K) hq1 hg _ _ hcol'
  · exfalso
    have hswap : colDet (gsMatVZPow K E g (i.val : ℤ) *ᵥ (![1, 0] : Fin 2 → K))
        ((gsMatVZPow K E g ((j.val - (1 + Fintype.card K) / 2 : ℕ) : ℤ) * gsMatW K E g) *ᵥ
          (![1, 0] : Fin 2 → K)) = 0 := by
      simp only [gsMatVZPow_natCast, colDet_eq] at hcol ⊢
      linear_combination -hcol
    exact colDet_vpow_vpowW_ne_zero (K := K) hq1 hg _ _ hswap
  · by_contra hij
    have hsub_ne : j.val - (1 + Fintype.card K) / 2 ≠ i.val - (1 + Fintype.card K) / 2 := by omega
    exact colDet_vpowW_vpowW_ne_zero (K := K) hq hg (by omega) (by omega) hsub_ne hcol

variable (K) in
/-- **Remark (i) failure for $q \equiv 3 \pmod{4}$**: when `q % 4 = 3`, setting `k = (1 + q) / 4`
gives `V ^ ((1 + q) / 4) * W = c • 1` for a nonzero scalar `c : K` (namely `c = g ^ ((1 + q)^2 / 4)`
in `E`), so `V ^ ((1 + q) / 4) * W *ᵥ x = c • x` is a scalar multiple of `x`. -/
theorem gs_remark_failure_of_mod_four_eq_three (hq3 : Fintype.card K % 4 = 3) {g : Eˣ}
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    ∃ c : K, c ≠ 0 ∧
      gsMatV K E g ^ ((1 + Fintype.card K) / 4) * gsMatW K E g =
        c • (1 : Matrix (Fin 2) (Fin 2) K) ∧
      (gsMatV K E g ^ ((1 + Fintype.card K) / 4) * gsMatW K E g) *ᵥ (![1, 0] : Fin 2 → K) =
        c • (![1, 0] : Fin 2 → K) := by
  have hq : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hgne : (g : E) ≠ 0 := g.ne_zero
  have h2E : (2 : E) ≠ 0 := two_ne_zero_extension (K := K) hq
  set q := Fintype.card K
  set k := (1 + q) / 4
  set h := (1 + q) / 2
  have hh2 : 2 * k = h := by omega
  have ha : (g : E) ^ ((k : ℤ) * ((q : ℤ) - 1)) * (g : E) ^ ((k : ℤ) * ((q : ℤ) - 1)) = -1 := by
    rw [← zpow_add₀ hgne]
    have hexp : (k : ℤ) * ((q : ℤ) - 1) + (k : ℤ) * ((q : ℤ) - 1) =
        (h : ℤ) * ((q : ℤ) - 1) := by
      zify at hh2
      linear_combination ((q : ℤ) - 1) * hh2
    rw [hexp]
    exact zpow_half_mul_sub_one_eq_neg_one (K := K) hq hg
  have hb : (g : E) ^ ((k : ℤ) * (1 - (q : ℤ))) = -((g : E) ^ ((k : ℤ) * ((q : ℤ) - 1))) := by
    have hab : (g : E) ^ ((k : ℤ) * ((q : ℤ) - 1)) *
        (g : E) ^ ((k : ℤ) * (1 - (q : ℤ))) = 1 := by
      rw [← zpow_add₀ hgne, show (k : ℤ) * ((q : ℤ) - 1) + (k : ℤ) * (1 - (q : ℤ)) = 0 by ring,
        zpow_zero]
    linear_combination ((g : E) ^ ((k : ℤ) * (1 - (q : ℤ)))) * ha -
      ((g : E) ^ ((k : ℤ) * ((q : ℤ) - 1))) * hab
  set cE : E := (g : E) ^ ((h : ℤ) + (k : ℤ) * ((q : ℤ) - 1))
  have hcE_mem : cE ∈ Set.range (algebraMap K E) := by
    rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
    have hfix : cE ^ q =
        ((g : E) ^ (h : ℤ)) ^ q * ((g : E) ^ ((k : ℤ) * ((q : ℤ) - 1))) ^ q := by
      have := map_mul (_root_.FiniteField.frobeniusAlgHom K E)
        ((g : E) ^ (h : ℤ)) ((g : E) ^ ((k : ℤ) * ((q : ℤ) - 1)))
      dsimp only [cE]
      rw [zpow_add₀ hgne]
      simp only [_root_.FiniteField.coe_frobeniusAlgHom] at this ⊢
      exact this
    rw [hfix, frobenius_zpow_half (K := K) hq hg, frobenius_zpow_sub_one (K := K),
      hb, neg_mul_neg, ← zpow_add₀ hgne]
  have hmat : gsMatV K E g ^ k * gsMatW K E g =
      toBase K E cE • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    apply (algebraMap K E).injective
    have hVW := gsMatV_zpow_mul_gsMatW (K := K) hq hg (k : ℤ)
    rw [gsMatVZPow_natCast] at hVW
    have hVWij := congrFun (congrFun hVW i) j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, map_mul, map_zero, algebraMap_toBase hcE_mem, Fin.ext_iff,
        zero_ne_one, one_ne_zero, ↓reduceIte, mul_one] at hVWij ⊢ <;>
      rw [hVWij, hb]
    · dsimp only [cE]; rw [zpow_add₀ hgne]; field_simp; ring
    · ring
    · ring
    · dsimp only [cE]; rw [zpow_add₀ hgne]; field_simp; ring
  refine ⟨toBase K E cE, ?_, hmat, ?_⟩
  · intro hc0
    have hE0 := congrArg (algebraMap K E) hc0
    rw [algebraMap_toBase hcE_mem, map_zero] at hE0
    exact zpow_ne_zero _ hgne hE0
  · rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]

end Matrices

end Papers.arxiv_2408_08472
