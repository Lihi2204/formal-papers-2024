module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On Generalized
   Bihyperbolic Third-order Jacobsthal Polynomials", arXiv:2404.05738 (v1),
   https://arxiv.org/abs/2404.05738v1, DOI: https://doi.org/10.21136/MB.2024.0037-24. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05738.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp

/-!
# Binet Formulas and Vajda, Catalan, Cassini, and d'Ocagne Identities

This module formalizes the Binet formulas and classical quadratic identities from Section 2
(`\label{sec:2}`, lines 172–298) of Gamaliel Cerda-Morales, *"On Generalized Bihyperbolic
Third-order Jacobsthal Polynomials"* (`arXiv:2404.05738v1`).

Over any field `L` containing distinct roots `ω₁ ≠ ω₂` of `X ^ 2 + X + 1 = 0` and any `x : L`
with `x ^ 3 ≠ 1`, the generalized bihyperbolic third-order Jacobsthal polynomial
`BJ^{(a,b,c)}_n(x)` admits an explicit Binet representation in terms of `thetaElem x a b c` and
`phiElem ω₁ a b c`, `phiElem ω₂ a b c`. Introducing the auxiliary sequences `zAux`, `aAux`, and
`bAux` yields Vajda's identity, together with its specializations to Catalan's, Cassini's, and
d'Ocagne's identities (both in inverse-power and division-free natural-power forms), as well as
a concrete specialization over `ℂ`.

## Main declarations

* `Papers.arxiv_2404_05738.phiElem`: auxiliary element `1 + ω ^ a j₁ + ω ^ b j₂ + ω ^ c j₃`
  with `phiElem_def` and `@[simp, grind =]` coordinate projections `coord₀_phiElem` through
  `coord₃_phiElem`.
* `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_binet`,
  `Papers.arxiv_2404_05738.bihyperbolicJacobsthal_binet`: Binet formulas for generalized
  bihyperbolic third-order Jacobsthal polynomials and for `(a, b, c) = (1, 2, 3)`.
* `Papers.arxiv_2404_05738.zAux`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_eq_sub_zAux`,
  `Papers.arxiv_2404_05738.zAux_add_three_eq_zero`: auxiliary sequence `Z_n(x)` for `n : ℤ`,
  simplified Binet presentation, and three-term vanishing relation.
* `Papers.arxiv_2404_05738.aAux`, `Papers.arxiv_2404_05738.bAux`: auxiliary scalar and
  bihyperbolic sequences `A_n` and `B_n(p)` with `aAux_def`, `aAux_one`, and `bAux_def`.
* `Papers.arxiv_2404_05738.vajda_zAux_int`, `Papers.arxiv_2404_05738.vajda_zAux`,
  `Papers.arxiv_2404_05738.vajda_genBihyperbolicJacobsthal_int`,
  `Papers.arxiv_2404_05738.vajda_genBihyperbolicJacobsthal`: Vajda identities over `ℤ` and `ℕ`.
* `Papers.arxiv_2404_05738.catalan_genBihyperbolicJacobsthal`,
  `Papers.arxiv_2404_05738.cassini_genBihyperbolicJacobsthal`,
  `Papers.arxiv_2404_05738.docagne_genBihyperbolicJacobsthal`, and division-free variants
  `catalan_genBihyperbolicJacobsthal_natPow`, `cassini_genBihyperbolicJacobsthal_natPow`,
  `docagne_genBihyperbolicJacobsthal_natPow`: Catalan, Cassini, and d'Ocagne identities.
* `Papers.arxiv_2404_05738.omega₁ℂ`, `Papers.arxiv_2404_05738.omega₂ℂ`,
  `Papers.arxiv_2404_05738.genBihyperbolicJacobsthal_binet_complex`: complex primitive cube
  roots of unity and concrete complex Binet formula.

## Source correspondence

Formalizes `main.tex` (`arXiv:2404.05738v1`), Section 2
(`lines 172–298`):
* Theorem 2.4 (`\ref{bb}`): `phiElem`, `genBihyperbolicJacobsthal_binet`.
* Corollary 2.5: `bihyperbolicJacobsthal_binet`.
* Equations `\eqref{sam}`, `\eqref{sim}`, and line 211: `zAux`,
  `genBihyperbolicJacobsthal_eq_sub_zAux`, `zAux_add_three_eq_zero`.
* Theorem 2.6 (`\ref{pp}`, `\eqref{t1}`–`\eqref{t2}`): `aAux`, `bAux`, `vajda_zAux_int`,
  `vajda_zAux`, `vajda_genBihyperbolicJacobsthal_int`, `vajda_genBihyperbolicJacobsthal`.
* Catalan identity (`\eqref{c1}`): `catalan_genBihyperbolicJacobsthal`,
  `catalan_genBihyperbolicJacobsthal_natPow`.
* Cassini identity (`\eqref{c2}`): `cassini_genBihyperbolicJacobsthal`,
  `cassini_genBihyperbolicJacobsthal_natPow`.
* d'Ocagne identity (`\eqref{t2}`, line 289): `docagne_genBihyperbolicJacobsthal`,
  `docagne_genBihyperbolicJacobsthal_natPow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_05738

/-! ### Auxiliary element `phiElem` and Binet formulas -/

/-- The bihyperbolic element `Φ(ω) = 1 + ω ^ a j₁ + ω ^ b j₂ + ω ^ c j₃` associated with a root
`ω` of `X ^ 2 + X + 1 = 0`. -/
def phiElem {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) : Bihyperbolic L :=
  1 + ω ^ a • Bihyperbolic.j₁ + ω ^ b • Bihyperbolic.j₂ + ω ^ c • Bihyperbolic.j₃

/-- Unfolding equation for `phiElem`. -/
theorem phiElem_def {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) :
    phiElem ω a b c =
      1 + ω ^ a • Bihyperbolic.j₁ + ω ^ b • Bihyperbolic.j₂ + ω ^ c • Bihyperbolic.j₃ := rfl

/-- Zeroth coordinate of `phiElem ω a b c`. -/
@[simp, grind =]
theorem coord₀_phiElem {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) :
    Bihyperbolic.coord₀ (phiElem ω a b c) = 1 := by
  simp [phiElem_def]

/-- First coordinate of `phiElem ω a b c`. -/
@[simp, grind =]
theorem coord₁_phiElem {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) :
    Bihyperbolic.coord₁ (phiElem ω a b c) = ω ^ a := by
  simp [phiElem_def]

/-- Second coordinate of `phiElem ω a b c`. -/
@[simp, grind =]
theorem coord₂_phiElem {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) :
    Bihyperbolic.coord₂ (phiElem ω a b c) = ω ^ b := by
  simp [phiElem_def]

/-- Third coordinate of `phiElem ω a b c`. -/
@[simp, grind =]
theorem coord₃_phiElem {L : Type*} [CommRing L] (ω : L) (a b c : ℕ) :
    Bihyperbolic.coord₃ (phiElem ω a b c) = ω ^ c := by
  simp [phiElem_def]

private lemma omega_ne_zero {L : Type*} [Field L] {ω : L} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  norm_num at hω

private lemma omega_pair_identities {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) :
    ω₁ + ω₂ = -1 ∧ ω₁ * ω₂ = 1 ∧ ω₁ ^ 2 = ω₂ ∧ ω₂ ^ 2 = ω₁ ∧ ω₁ ^ 3 = 1 ∧ ω₂ ^ 3 = 1 ∧
      ∀ x : L, (x - ω₁) * (x - ω₂) = x ^ 2 + x + 1 := by
  have hmul : (ω₁ - ω₂) * (ω₁ + ω₂ + 1) = 0 := by
    calc
      (ω₁ - ω₂) * (ω₁ + ω₂ + 1) = (ω₁ ^ 2 + ω₁ + 1) - (ω₂ ^ 2 + ω₂ + 1) := by ring
      _ = 0 := by rw [hω₁, hω₂, sub_zero]
  have hsum1 : ω₁ + ω₂ + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hsum : ω₁ + ω₂ = -1 := eq_neg_of_add_eq_zero_left hsum1
  have hprod0 : 1 - ω₁ * ω₂ = 0 := by
    calc
      1 - ω₁ * ω₂ = (ω₁ ^ 2 + ω₁ + 1) - ω₁ * (ω₁ + ω₂ + 1) := by ring
      _ = 0 := by rw [hω₁, hsum1, mul_zero, sub_zero]
  have hprod : ω₁ * ω₂ = 1 := (sub_eq_zero.mp hprod0).symm
  have hsq₁ : ω₁ ^ 2 = ω₂ := by linear_combination hω₁ - hsum1
  have hsq₂ : ω₂ ^ 2 = ω₁ := by linear_combination hω₂ - hsum1
  have hcube₁ : ω₁ ^ 3 = 1 := by
    calc
      ω₁ ^ 3 = (ω₁ - 1) * (ω₁ ^ 2 + ω₁ + 1) + 1 := by ring
      _ = 1 := by rw [hω₁, mul_zero, zero_add]
  have hcube₂ : ω₂ ^ 3 = 1 := by
    calc
      ω₂ ^ 3 = (ω₂ - 1) * (ω₂ ^ 2 + ω₂ + 1) + 1 := by ring
      _ = 1 := by rw [hω₂, mul_zero, zero_add]
  refine ⟨hsum, hprod, hsq₁, hsq₂, hcube₁, hcube₂, fun x ↦ ?_⟩
  calc
    (x - ω₁) * (x - ω₂) = x ^ 2 - (ω₁ + ω₂) * x + ω₁ * ω₂ := by ring
    _ = x ^ 2 + x + 1 := by rw [hsum, hprod]; ring

private lemma quad_ne_zero_of_cube_ne_one {L : Type*} [Field L] {x : L} (hx : x ^ 3 ≠ 1) :
    x ^ 2 + x + 1 ≠ 0 := by
  intro h
  apply hx
  calc
    x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
    _ = 1 := by rw [h, mul_zero, zero_add]

private lemma binet_coord_step {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (n k : ℕ) :
    (Polynomial.thirdOrderJacobsthalPoly L (n + k)).eval x =
      (x ^ 2 + x + 1)⁻¹ * (x ^ (n + 1) * x ^ k) -
        ((x - ω₁) * (ω₁ - ω₂))⁻¹ * (ω₁ ^ (n + 1) * ω₁ ^ k) +
        ((x - ω₂) * (ω₁ - ω₂))⁻¹ * (ω₂ ^ (n + 1) * ω₂ ^ k) := by
  rw [Polynomial.eval_thirdOrderJacobsthalPoly_eq_binet hω₁ hω₂ hne hx (n + k)]
  have hxpow : x ^ (n + k + 1) = x ^ (n + 1) * x ^ k := by
    rw [show n + k + 1 = n + 1 + k by omega, pow_add]
  have h1pow : ω₁ ^ (n + k + 1) = ω₁ ^ (n + 1) * ω₁ ^ k := by
    rw [show n + k + 1 = n + 1 + k by omega, pow_add]
  have h2pow : ω₂ ^ (n + k + 1) = ω₂ ^ (n + 1) * ω₂ ^ k := by
    rw [show n + k + 1 = n + 1 + k by omega, pow_add]
  rw [hxpow, h1pow, h2pow]
  simp only [div_eq_inv_mul]

/-- **Binet formula for generalized bihyperbolic third-order Jacobsthal polynomials.**
Over any field `L` with distinct roots `ω₁ ≠ ω₂` of `X ^ 2 + X + 1 = 0` and any `x : L` with
`x ^ 3 ≠ 1`,
`BJ^{(a,b,c)}_n(x) = (x ^ 2 + x + 1)⁻¹ • (x ^ (n + 1) • Θ(x)) -
  ((x - ω₁) * (ω₁ - ω₂))⁻¹ • (ω₁ ^ (n + 1) • Φ(ω₁)) +
  ((x - ω₂) * (ω₁ - ω₂))⁻¹ • (ω₂ ^ (n + 1) • Φ(ω₂))`. -/
theorem genBihyperbolicJacobsthal_binet {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c n =
      (x ^ 2 + x + 1)⁻¹ • (x ^ (n + 1) • thetaElem x a b c) -
        ((x - ω₁) * (ω₁ - ω₂))⁻¹ • (ω₁ ^ (n + 1) • phiElem ω₁ a b c) +
        ((x - ω₂) * (ω₁ - ω₂))⁻¹ • (ω₂ ^ (n + 1) • phiElem ω₂ a b c) := by
  ext
  · simpa [smul_eq_mul] using binet_coord_step hω₁ hω₂ hne hx n 0
  · simpa [smul_eq_mul] using binet_coord_step hω₁ hω₂ hne hx n a
  · simpa [smul_eq_mul] using binet_coord_step hω₁ hω₂ hne hx n b
  · simpa [smul_eq_mul] using binet_coord_step hω₁ hω₂ hne hx n c

/-- **Binet formula for bihyperbolic third-order Jacobsthal polynomials** (`(a, b, c) = (1, 2, 3)`).
-/
theorem bihyperbolicJacobsthal_binet {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (n : ℕ) :
    bihyperbolicJacobsthal x n =
      (x ^ 2 + x + 1)⁻¹ •
          (x ^ (n + 1) • (1 + x • Bihyperbolic.j₁ + x ^ 2 • Bihyperbolic.j₂ +
            x ^ 3 • Bihyperbolic.j₃)) -
        ((x - ω₁) * (ω₁ - ω₂))⁻¹ •
          (ω₁ ^ (n + 1) • (1 + ω₁ • Bihyperbolic.j₁ + ω₂ • Bihyperbolic.j₂ +
            Bihyperbolic.j₃)) +
        ((x - ω₂) * (ω₁ - ω₂))⁻¹ •
          (ω₂ ^ (n + 1) • (1 + ω₂ • Bihyperbolic.j₁ + ω₁ • Bihyperbolic.j₂ +
            Bihyperbolic.j₃)) := by
  obtain ⟨_, _, hsq₁, hsq₂, hcube₁, hcube₂, _⟩ := omega_pair_identities hω₁ hω₂ hne
  have h1 : phiElem ω₁ 1 2 3 =
      1 + ω₁ • Bihyperbolic.j₁ + ω₂ • Bihyperbolic.j₂ + Bihyperbolic.j₃ := by
    rw [phiElem_def, pow_one, hsq₁, hcube₁, one_smul]
  have h2 : phiElem ω₂ 1 2 3 =
      1 + ω₂ • Bihyperbolic.j₁ + ω₁ • Bihyperbolic.j₂ + Bihyperbolic.j₃ := by
    rw [phiElem_def, pow_one, hsq₂, hcube₂, one_smul]
  rw [bihyperbolicJacobsthal_def, genBihyperbolicJacobsthal_binet hω₁ hω₂ hne hx 1 2 3 n,
    thetaElem_def, pow_one, h1, h2]

/-! ### Auxiliary sequences `zAux`, `aAux`, `bAux` and simplified Binet formula -/

/-- Auxiliary bihyperbolic sequence
`Z_n(x) = (ω₁ - ω₂)⁻¹ • (((ω₁ * x - 1) * ω₁ ^ n) • Φ(ω₁) - ((ω₂ * x - 1) * ω₂ ^ n) • Φ(ω₂))`
indexed by `n : ℤ`. -/
def zAux {L : Type*} [Field L] (x ω₁ ω₂ : L) (a b c : ℕ) (n : ℤ) : Bihyperbolic L :=
  (ω₁ - ω₂)⁻¹ •
    (((ω₁ * x - 1) * ω₁ ^ n) • phiElem ω₁ a b c -
      ((ω₂ * x - 1) * ω₂ ^ n) • phiElem ω₂ a b c)

/-- Unfolding equation for `zAux`. -/
theorem zAux_def {L : Type*} [Field L] (x ω₁ ω₂ : L) (a b c : ℕ) (n : ℤ) :
    zAux x ω₁ ω₂ a b c n =
      (ω₁ - ω₂)⁻¹ •
        (((ω₁ * x - 1) * ω₁ ^ n) • phiElem ω₁ a b c -
          ((ω₂ * x - 1) * ω₂ ^ n) • phiElem ω₂ a b c) := rfl

/-- Simplified Binet representation
`BJ^{(a,b,c)}_n(x) = (x ^ 2 + x + 1)⁻¹ • (x ^ (n + 1) • Θ(x) - Z_n(x))`. -/
theorem genBihyperbolicJacobsthal_eq_sub_zAux {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c n =
      (x ^ 2 + x + 1)⁻¹ • (x ^ (n + 1) • thetaElem x a b c - zAux x ω₁ ω₂ a b c n) := by
  obtain ⟨_, hprod, _, _, _, _, hpoly⟩ := omega_pair_identities hω₁ hω₂ hne
  have hquad_ne : x ^ 2 + x + 1 ≠ 0 := quad_ne_zero_of_cube_ne_one hx
  have hmul_ne : (x - ω₁) * (x - ω₂) ≠ 0 := by rw [hpoly]; exact hquad_ne
  have hxω₁ : x - ω₁ ≠ 0 := left_ne_zero_of_mul hmul_ne
  have hxω₂ : x - ω₂ ≠ 0 := right_ne_zero_of_mul hmul_ne
  have hω_ne : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hc₁ : ((x - ω₁) * (ω₁ - ω₂))⁻¹ * ω₁ ^ (n + 1) =
      (x ^ 2 + x + 1)⁻¹ * ((ω₁ - ω₂)⁻¹ * ((ω₁ * x - 1) * ω₁ ^ (n : ℤ))) := by
    rw [← hpoly x, zpow_natCast]
    field_simp
    calc
      ω₁ ^ (n + 1) * (x - ω₂) = (x * ω₁ - ω₁ * ω₂) * ω₁ ^ n := by ring
      _ = (x * ω₁ - 1) * ω₁ ^ n := by rw [hprod]
  have hc₂ : ((x - ω₂) * (ω₁ - ω₂))⁻¹ * ω₂ ^ (n + 1) =
      (x ^ 2 + x + 1)⁻¹ * ((ω₁ - ω₂)⁻¹ * ((ω₂ * x - 1) * ω₂ ^ (n : ℤ))) := by
    rw [← hpoly x, zpow_natCast]
    field_simp
    calc
      ω₂ ^ (n + 1) * (x - ω₁) = (x * ω₂ - ω₁ * ω₂) * ω₂ ^ n := by ring
      _ = (x * ω₂ - 1) * ω₂ ^ n := by rw [hprod]
  rw [genBihyperbolicJacobsthal_binet hω₁ hω₂ hne hx a b c n, zAux_def]
  simp only [smul_sub, ← mul_smul, hc₁, hc₂]
  abel

/-- Three-term vanishing relation `Z_n(x) + Z_{n+1}(x) + Z_{n+2}(x) = 0` for all `n : ℤ`. -/
theorem zAux_add_three_eq_zero {L : Type*} [Field L] (x : L) {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (a b c : ℕ) (n : ℤ) :
    zAux x ω₁ ω₂ a b c n + zAux x ω₁ ω₂ a b c (n + 1) + zAux x ω₁ ω₂ a b c (n + 2) = 0 := by
  have hsum : ∀ ω : L, ω ^ 2 + ω + 1 = 0 →
      (ω * x - 1) * ω ^ n + (ω * x - 1) * ω ^ (n + 1) + (ω * x - 1) * ω ^ (n + 2) = 0 := by
    intro ω hω
    have hnz : ω ≠ 0 := omega_ne_zero hω
    rw [zpow_add₀ hnz, zpow_add₀ hnz, zpow_one, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    calc
      (ω * x - 1) * ω ^ n + (ω * x - 1) * (ω ^ n * ω) + (ω * x - 1) * (ω ^ n * ω ^ 2)
        = (ω * x - 1) * ω ^ n * (ω ^ 2 + ω + 1) := by ring
      _ = 0 := by rw [hω, mul_zero]
  simp only [zAux_def, ← smul_add]
  have hcomb :
      (((ω₁ * x - 1) * ω₁ ^ n) • phiElem ω₁ a b c -
          ((ω₂ * x - 1) * ω₂ ^ n) • phiElem ω₂ a b c) +
        (((ω₁ * x - 1) * ω₁ ^ (n + 1)) • phiElem ω₁ a b c -
          ((ω₂ * x - 1) * ω₂ ^ (n + 1)) • phiElem ω₂ a b c) +
        (((ω₁ * x - 1) * ω₁ ^ (n + 2)) • phiElem ω₁ a b c -
          ((ω₂ * x - 1) * ω₂ ^ (n + 2)) • phiElem ω₂ a b c) = 0 := by
    calc
      _ = ((ω₁ * x - 1) * ω₁ ^ n + (ω₁ * x - 1) * ω₁ ^ (n + 1) +
            (ω₁ * x - 1) * ω₁ ^ (n + 2)) • phiElem ω₁ a b c -
          ((ω₂ * x - 1) * ω₂ ^ n + (ω₂ * x - 1) * ω₂ ^ (n + 1) +
            (ω₂ * x - 1) * ω₂ ^ (n + 2)) • phiElem ω₂ a b c := by
          module
      _ = 0 := by rw [hsum ω₁ hω₁, hsum ω₂ hω₂, zero_smul, zero_smul, sub_zero]
  rw [hcomb, smul_zero]

/-- Auxiliary scalar sequence `A_n = (ω₁ ^ n - ω₂ ^ n) / (ω₁ - ω₂)` for `n : ℤ`. -/
def aAux {L : Type*} [Field L] (ω₁ ω₂ : L) (n : ℤ) : L :=
  (ω₁ ^ n - ω₂ ^ n) / (ω₁ - ω₂)

/-- Unfolding equation for `aAux`. -/
theorem aAux_def {L : Type*} [Field L] (ω₁ ω₂ : L) (n : ℤ) :
    aAux ω₁ ω₂ n = (ω₁ ^ n - ω₂ ^ n) / (ω₁ - ω₂) := rfl

/-- At index `1`, `aAux ω₁ ω₂ 1 = 1` whenever `ω₁ ≠ ω₂`. -/
theorem aAux_one {L : Type*} [Field L] {ω₁ ω₂ : L} (hne : ω₁ ≠ ω₂) :
    aAux ω₁ ω₂ 1 = 1 := by
  rw [aAux_def, zpow_one, zpow_one, div_self (sub_ne_zero.mpr hne)]

private lemma aAux_neg {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) (p : ℤ) :
    aAux ω₁ ω₂ (-p) = -aAux ω₁ ω₂ p := by
  obtain ⟨_, hprod, _, _, _, _, _⟩ := omega_pair_identities hω₁ hω₂ hne
  have hi₁ : ω₁⁻¹ = ω₂ := inv_eq_of_mul_eq_one_right hprod
  have hi₂ : ω₂⁻¹ = ω₁ := inv_eq_of_mul_eq_one_left hprod
  rw [aAux_def, aAux_def, zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, hi₁, hi₂]
  ring

/-- Auxiliary bihyperbolic difference `B_n(p) = Z_{n+p}(x) - x ^ p • Z_n(x)` for `n p : ℤ`. -/
def bAux {L : Type*} [Field L] (x ω₁ ω₂ : L) (a b c : ℕ) (n p : ℤ) : Bihyperbolic L :=
  zAux x ω₁ ω₂ a b c (n + p) - x ^ p • zAux x ω₁ ω₂ a b c n

/-- Unfolding equation for `bAux`. -/
theorem bAux_def {L : Type*} [Field L] (x ω₁ ω₂ : L) (a b c : ℕ) (n p : ℤ) :
    bAux x ω₁ ω₂ a b c n p =
      zAux x ω₁ ω₂ a b c (n + p) - x ^ p • zAux x ω₁ ω₂ a b c n := rfl

/-! ### Vajda, Catalan, Cassini, and d'Ocagne identities -/

/-- **Vajda identity for the auxiliary sequence `zAux`** over `ℤ`:
`Z_{n+p}(x) * Z_{n+q}(x) - Z_n(x) * Z_{n+p+q}(x) =
  ((x ^ 2 + x + 1) * A_p * A_q) • (Φ(ω₁) * Φ(ω₂))`. -/
theorem vajda_zAux_int {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    (x : L) (a b c : ℕ) (n p q : ℤ) :
    zAux x ω₁ ω₂ a b c (n + p) * zAux x ω₁ ω₂ a b c (n + q) -
        zAux x ω₁ ω₂ a b c n * zAux x ω₁ ω₂ a b c (n + p + q) =
      ((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) •
        (phiElem ω₁ a b c * phiElem ω₂ a b c) := by
  obtain ⟨hsum, hprod, _, _, _, _, _⟩ := omega_pair_identities hω₁ hω₂ hne
  have h1 : ω₁ ≠ 0 := omega_ne_zero hω₁
  have h2 : ω₂ ≠ 0 := omega_ne_zero hω₂
  let A : L := ω₁ * x - 1
  let B : L := ω₂ * x - 1
  let Φ₁ : Bihyperbolic L := phiElem ω₁ a b c
  let Φ₂ : Bihyperbolic L := phiElem ω₂ a b c
  have hAB : A * B = x ^ 2 + x + 1 := by
    calc
      (ω₁ * x - 1) * (ω₂ * x - 1) = (ω₁ * ω₂) * x ^ 2 - (ω₁ + ω₂) * x + 1 := by ring
      _ = x ^ 2 + x + 1 := by rw [hprod, hsum]; ring
  have h1_eq : A * ω₁ ^ (n + p) * (A * ω₁ ^ (n + q)) =
      A * ω₁ ^ n * (A * ω₁ ^ (n + p + q)) := by
    have hp : ω₁ ^ (n + p) * ω₁ ^ (n + q) = ω₁ ^ n * ω₁ ^ (n + p + q) := by
      rw [← zpow_add₀ h1, ← zpow_add₀ h1, show n + p + (n + q) = n + (n + p + q) by ring]
    calc
      A * ω₁ ^ (n + p) * (A * ω₁ ^ (n + q)) = A ^ 2 * (ω₁ ^ (n + p) * ω₁ ^ (n + q)) := by ring
      _ = A * ω₁ ^ n * (A * ω₁ ^ (n + p + q)) := by rw [hp]; ring
  have h2_eq : B * ω₂ ^ (n + p) * (B * ω₂ ^ (n + q)) =
      B * ω₂ ^ n * (B * ω₂ ^ (n + p + q)) := by
    have hp : ω₂ ^ (n + p) * ω₂ ^ (n + q) = ω₂ ^ n * ω₂ ^ (n + p + q) := by
      rw [← zpow_add₀ h2, ← zpow_add₀ h2, show n + p + (n + q) = n + (n + p + q) by ring]
    calc
      B * ω₂ ^ (n + p) * (B * ω₂ ^ (n + q)) = B ^ 2 * (ω₂ ^ (n + p) * ω₂ ^ (n + q)) := by ring
      _ = B * ω₂ ^ n * (B * ω₂ ^ (n + p + q)) := by rw [hp]; ring
  have hcross :
      (A * ω₁ ^ n * (B * ω₂ ^ (n + p + q)) + B * ω₂ ^ n * (A * ω₁ ^ (n + p + q))) -
          (A * ω₁ ^ (n + p) * (B * ω₂ ^ (n + q)) + B * ω₂ ^ (n + p) * (A * ω₁ ^ (n + q))) =
        (x ^ 2 + x + 1) * (ω₁ ^ p - ω₂ ^ p) * (ω₁ ^ q - ω₂ ^ q) := by
    simp only [zpow_add₀ h1, zpow_add₀ h2]
    calc
      (A * ω₁ ^ n * (B * (ω₂ ^ n * ω₂ ^ p * ω₂ ^ q)) +
            B * ω₂ ^ n * (A * (ω₁ ^ n * ω₁ ^ p * ω₁ ^ q))) -
          (A * (ω₁ ^ n * ω₁ ^ p) * (B * (ω₂ ^ n * ω₂ ^ q)) +
            B * (ω₂ ^ n * ω₂ ^ p) * (A * (ω₁ ^ n * ω₁ ^ q)))
        = (A * B) * (ω₁ ^ n * ω₂ ^ n) * (ω₁ ^ p - ω₂ ^ p) * (ω₁ ^ q - ω₂ ^ q) := by ring
      _ = (x ^ 2 + x + 1) * (ω₁ ^ p - ω₂ ^ p) * (ω₁ ^ q - ω₂ ^ q) := by
          rw [hAB, ← mul_zpow, hprod, one_zpow, mul_one]
  have hexp : ∀ u₁ u₂ v₁ v₂ : L,
      (u₁ • Φ₁ - u₂ • Φ₂) * (v₁ • Φ₁ - v₂ • Φ₂) =
        (u₁ * v₁) • (Φ₁ * Φ₁) - (u₁ * v₂ + u₂ * v₁) • (Φ₁ * Φ₂) +
          (u₂ * v₂) • (Φ₂ * Φ₂) := by
    intro u₁ u₂ v₁ v₂
    have hcomm : Φ₂ * Φ₁ = Φ₁ * Φ₂ := mul_comm Φ₂ Φ₁
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hcomm]
    module
  simp only [zAux_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← mul_smul]
  change ((ω₁ - ω₂)⁻¹ * (ω₁ - ω₂)⁻¹) •
      (((A * ω₁ ^ (n + p)) • Φ₁ - (B * ω₂ ^ (n + p)) • Φ₂) *
          ((A * ω₁ ^ (n + q)) • Φ₁ - (B * ω₂ ^ (n + q)) • Φ₂) -
        ((A * ω₁ ^ n) • Φ₁ - (B * ω₂ ^ n) • Φ₂) *
          ((A * ω₁ ^ (n + p + q)) • Φ₁ - (B * ω₂ ^ (n + p + q)) • Φ₂)) =
    ((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) • (Φ₁ * Φ₂)
  rw [hexp, hexp, h1_eq, h2_eq]
  have hcancel : ∀ x₁ y₁ z₁ y₂ : Bihyperbolic L,
      (x₁ - y₁ + z₁) - (x₁ - y₂ + z₁) = y₂ - y₁ := fun _ _ _ _ ↦ by abel
  rw [hcancel, ← sub_smul, hcross, ← mul_smul, aAux_def, aAux_def]
  congr 1
  ring

/-- **Vajda identity for the auxiliary sequence `zAux`** over `ℕ`. -/
theorem vajda_zAux {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    (x : L) (a b c n p q : ℕ) :
    zAux x ω₁ ω₂ a b c (n + p) * zAux x ω₁ ω₂ a b c (n + q) -
        zAux x ω₁ ω₂ a b c n * zAux x ω₁ ω₂ a b c (n + p + q) =
      ((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) •
        (phiElem ω₁ a b c * phiElem ω₂ a b c) := by
  simpa [Nat.cast_add, add_assoc] using vajda_zAux_int hω₁ hω₂ hne x a b c n p q

private lemma genBihyperbolicJacobsthal_zero_eq {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    (hx : (0 : L) ^ 3 ≠ 1) (a b c k : ℕ) :
    genBihyperbolicJacobsthal (0 : L) a b c k = -zAux 0 ω₁ ω₂ a b c k := by
  rw [genBihyperbolicJacobsthal_eq_sub_zAux hω₁ hω₂ hne hx a b c k,
    zero_pow (Nat.succ_ne_zero k), zero_smul, zero_sub]
  simp

/-- **Vajda identity for generalized bihyperbolic third-order Jacobsthal polynomials** over `ℤ`.
-/
theorem vajda_genBihyperbolicJacobsthal_int {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (hx0 : x ≠ 0) (a b c : ℕ) (n p q : ℤ)
    (hn : 0 ≤ n) (hnp : 0 ≤ n + p) (hnq : 0 ≤ n + q) (hnpq : 0 ≤ n + p + q) :
    genBihyperbolicJacobsthal x a b c (n + p).toNat *
        genBihyperbolicJacobsthal x a b c (n + q).toNat -
      genBihyperbolicJacobsthal x a b c n.toNat *
        genBihyperbolicJacobsthal x a b c (n + p + q).toNat =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) •
            (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          (x ^ (n + 1) • thetaElem x a b c) *
            (bAux x ω₁ ω₂ a b c (n + q) p - x ^ q • bAux x ω₁ ω₂ a b c n p)) := by
  let Θ : Bihyperbolic L := thetaElem x a b c
  let Z : ℤ → Bihyperbolic L := zAux x ω₁ ω₂ a b c
  let d : L := (x ^ 2 + x + 1)⁻¹
  have hrep : ∀ k : ℤ, 0 ≤ k →
      genBihyperbolicJacobsthal x a b c k.toNat = d • (x ^ (k + 1) • Θ - Z k) := by
    intro k hk
    rw [genBihyperbolicJacobsthal_eq_sub_zAux hω₁ hω₂ hne hx a b c k.toNat,
      Int.toNat_of_nonneg hk, ← zpow_natCast x (k.toNat + 1), Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg hk]
  rw [hrep (n + p) hnp, hrep (n + q) hnq, hrep n hn, hrep (n + p + q) hnpq]
  have hexp : ∀ u₁ u₂ : L, ∀ z₁ z₂ : Bihyperbolic L,
      (d • (u₁ • Θ - z₁)) * (d • (u₂ • Θ - z₂)) =
        (d ^ 2) • ((u₁ * u₂) • (Θ * Θ) - Θ * (u₁ • z₂ + u₂ • z₁) + z₁ * z₂) := by
    intro u₁ u₂ z₁ z₂
    have hcomm : z₁ * Θ = Θ * z₁ := mul_comm z₁ Θ
    simp only [smul_mul_assoc, mul_smul_comm, ← mul_smul, sq d]
    congr 1
    simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, hcomm]
    module
  rw [hexp, hexp, ← smul_sub]
  have hΘ : x ^ (n + p + 1) * x ^ (n + q + 1) = x ^ (n + 1) * x ^ (n + p + q + 1) := by
    rw [← zpow_add₀ hx0, ← zpow_add₀ hx0,
      show n + p + 1 + (n + q + 1) = n + 1 + (n + p + q + 1) by ring]
  have hZ : Z (n + p) * Z (n + q) - Z n * Z (n + p + q) =
      ((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) •
        (phiElem ω₁ a b c * phiElem ω₂ a b c) :=
    vajda_zAux_int hω₁ hω₂ hne x a b c n p q
  have hB :
      (x ^ (n + 1) • Z (n + p + q) + x ^ (n + p + q + 1) • Z n) -
          (x ^ (n + p + 1) • Z (n + q) + x ^ (n + q + 1) • Z (n + p)) =
        x ^ (n + 1) • (bAux x ω₁ ω₂ a b c (n + q) p - x ^ q • bAux x ω₁ ω₂ a b c n p) := by
    simp only [bAux_def, smul_sub, ← mul_smul, ← zpow_add₀ hx0]
    rw [show n + q + p = n + p + q by ring, show n + 1 + p = n + p + 1 by ring,
      show n + 1 + q = n + q + 1 by ring, show n + 1 + (q + p) = n + p + q + 1 by ring]
    abel
  have hcancel : ∀ u p₁ z₁ p₂ z₂ : Bihyperbolic L,
      (u - Θ * p₁ + z₁) - (u - Θ * p₂ + z₂) = (z₁ - z₂) + Θ * (p₂ - p₁) := by
    intro u p₁ z₁ p₂ z₂
    simp only [mul_sub]
    abel
  rw [hΘ, hcancel, hZ, hB, mul_smul_comm, ← smul_mul_assoc (x ^ (n + 1)) Θ, inv_pow]

/-- **Vajda identity for generalized bihyperbolic third-order Jacobsthal polynomials** over `ℕ`.
-/
theorem vajda_genBihyperbolicJacobsthal {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c n p q : ℕ) :
    genBihyperbolicJacobsthal x a b c (n + p) * genBihyperbolicJacobsthal x a b c (n + q) -
        genBihyperbolicJacobsthal x a b c n *
          genBihyperbolicJacobsthal x a b c (n + p + q) =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (((x ^ 2 + x + 1) * aAux ω₁ ω₂ p * aAux ω₁ ω₂ q) •
            (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          (x ^ (n + 1) • thetaElem x a b c) *
            (bAux x ω₁ ω₂ a b c (n + q : ℕ) p - x ^ q • bAux x ω₁ ω₂ a b c n p)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hrep := genBihyperbolicJacobsthal_zero_eq hω₁ hω₂ hne hx a b c
    rw [hrep (n + p), hrep (n + q), hrep n, hrep (n + p + q)]
    simp only [neg_mul_neg, zero_pow (Nat.succ_ne_zero n), zero_smul, zero_mul, add_zero]
    have h1 : ((0 : L) ^ 2 + 1) = 1 := by ring
    rw [h1, one_pow, inv_one, one_smul]
    simpa [Nat.cast_add, add_assoc] using vajda_zAux_int hω₁ hω₂ hne (0 : L) a b c n p q
  · have h := vajda_genBihyperbolicJacobsthal_int hω₁ hω₂ hne hx hx0 a b c n p q
      (Int.natCast_nonneg n) (by positivity) (by positivity) (by positivity)
    simp only [← Nat.cast_add, Int.toNat_natCast] at h
    rw [zpow_natCast x q] at h
    rw [← zpow_natCast x (n + 1), Nat.cast_add, Nat.cast_one]
    exact h

/-- **Catalan identity** for generalized bihyperbolic third-order Jacobsthal polynomials
(for `p ≤ n` and `x ≠ 0`). -/
theorem catalan_genBihyperbolicJacobsthal {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (hx0 : x ≠ 0) (a b c n p : ℕ) (hnp : p ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + p) * genBihyperbolicJacobsthal x a b c (n - p) -
        genBihyperbolicJacobsthal x a b c n ^ 2 =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (-((x ^ 2 + x + 1) * aAux ω₁ ω₂ p ^ 2) • (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          (x ^ (n + 1) • thetaElem x a b c) *
            (bAux x ω₁ ω₂ a b c (n - p : ℕ) p - x ^ (-(p : ℤ)) • bAux x ω₁ ω₂ a b c n p)) := by
  have hsub : ((n - p : ℕ) : ℤ) = (n : ℤ) - p := Int.ofNat_sub hnp
  have hnq : (0 : ℤ) ≤ (n : ℤ) + -(p : ℤ) := by
    rw [← sub_eq_add_neg, ← hsub]
    exact Int.natCast_nonneg (n - p)
  have h := vajda_genBihyperbolicJacobsthal_int hω₁ hω₂ hne hx hx0 a b c n p (-(p : ℤ))
    (Int.natCast_nonneg n) (by positivity) hnq (by simp)
  have hto1 : ((n : ℤ) + (p : ℤ)).toNat = n + p := by
    rw [← Nat.cast_add, Int.toNat_natCast]
  have hto2 : ((n : ℤ) + -(p : ℤ)).toNat = n - p := by
    rw [← sub_eq_add_neg, ← hsub, Int.toNat_natCast]
  have hto3 : ((n : ℤ) + (p : ℤ) + -(p : ℤ)).toNat = n := by
    rw [add_neg_cancel_right, Int.toNat_natCast]
  rw [hto1, hto2, hto3, Int.toNat_natCast, ← sq, aAux_neg hω₁ hω₂ hne p] at h
  rw [h, ← sub_eq_add_neg, ← hsub, ← zpow_natCast x (n + 1), Nat.cast_add, Nat.cast_one]
  congr 2
  ring_nf

/-- **Division-free Catalan identity** for generalized bihyperbolic third-order Jacobsthal
polynomials (for `p ≤ n`, without requiring `x ≠ 0`). -/
theorem catalan_genBihyperbolicJacobsthal_natPow {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c n p : ℕ) (hnp : p ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + p) * genBihyperbolicJacobsthal x a b c (n - p) -
        genBihyperbolicJacobsthal x a b c n ^ 2 =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (-((x ^ 2 + x + 1) * aAux ω₁ ω₂ p ^ 2) • (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          thetaElem x a b c *
            (x ^ (n + 1) • bAux x ω₁ ω₂ a b c (n - p : ℕ) p -
              x ^ (n - p + 1) • bAux x ω₁ ω₂ a b c n p)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hrep := genBihyperbolicJacobsthal_zero_eq hω₁ hω₂ hne hx a b c
    rw [hrep (n + p), hrep (n - p), hrep n, sq, neg_mul_neg, neg_mul_neg]
    simp only [zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero (n - p)), zero_smul,
      sub_self, mul_zero, add_zero]
    have hsub : ((n - p : ℕ) : ℤ) = (n : ℤ) - p := Int.ofNat_sub hnp
    have hv := vajda_zAux_int hω₁ hω₂ hne (0 : L) a b c n p (-(p : ℤ))
    have h14 : (n : ℤ) + (p : ℤ) + -(p : ℤ) = n := by ring
    have h12 : (n : ℤ) + (p : ℤ) = ↑(n + p) := by push_cast; rfl
    have h13 : (n : ℤ) + -(p : ℤ) = ↑(n - p) := by rw [← sub_eq_add_neg, ← hsub]
    rw [h14, h12, h13, aAux_neg hω₁ hω₂ hne p] at hv
    have h1 : ((0 : L) ^ 2 + 1) = 1 := by ring
    rw [h1, one_pow, inv_one, one_smul]
    convert hv using 2
    ring
  · rw [catalan_genBihyperbolicJacobsthal hω₁ hω₂ hne hx hx0 a b c n p hnp]
    congr 2
    have hexp : x ^ (n + 1) * x ^ (-(p : ℤ)) = x ^ (n - p + 1) := by
      have hsub : ((n - p + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + -(p : ℤ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Int.ofNat_sub hnp]
        ring
      rw [← zpow_natCast x (n + 1), ← zpow_natCast x (n - p + 1), ← zpow_add₀ hx0, hsub]
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, ← mul_smul, hexp,
      mul_sub, mul_smul_comm, mul_smul_comm]

/-- **Cassini identity** for generalized bihyperbolic third-order Jacobsthal polynomials
(for `1 ≤ n` and `x ≠ 0`). -/
theorem cassini_genBihyperbolicJacobsthal {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (hx0 : x ≠ 0) (a b c n : ℕ) (hn : 1 ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + 1) * genBihyperbolicJacobsthal x a b c (n - 1) -
        genBihyperbolicJacobsthal x a b c n ^ 2 =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (-(x ^ 2 + x + 1) • (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          (x ^ (n + 1) • thetaElem x a b c) *
            (bAux x ω₁ ω₂ a b c (n - 1 : ℕ) 1 - x⁻¹ • bAux x ω₁ ω₂ a b c n 1)) := by
  have h := catalan_genBihyperbolicJacobsthal hω₁ hω₂ hne hx hx0 a b c n 1 hn
  rw [Nat.cast_one, aAux_one hne, one_pow, mul_one] at h
  simpa using h

/-- **Division-free Cassini identity** for generalized bihyperbolic third-order Jacobsthal
polynomials (for `1 ≤ n`, without requiring `x ≠ 0`). -/
theorem cassini_genBihyperbolicJacobsthal_natPow {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c n : ℕ) (hn : 1 ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + 1) * genBihyperbolicJacobsthal x a b c (n - 1) -
        genBihyperbolicJacobsthal x a b c n ^ 2 =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (-(x ^ 2 + x + 1) • (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          thetaElem x a b c *
            (x ^ (n + 1) • bAux x ω₁ ω₂ a b c (n - 1 : ℕ) 1 -
              x ^ n • bAux x ω₁ ω₂ a b c n 1)) := by
  have h := catalan_genBihyperbolicJacobsthal_natPow hω₁ hω₂ hne hx a b c n 1 hn
  rw [Nat.cast_one, aAux_one hne, one_pow, mul_one, Nat.sub_add_cancel hn] at h
  exact h

/-- **d'Ocagne identity** for generalized bihyperbolic third-order Jacobsthal polynomials
(for `m ≤ n` and `x ≠ 0`). -/
theorem docagne_genBihyperbolicJacobsthal {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (hx0 : x ≠ 0) (a b c m n : ℕ) (hmn : m ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + 1) * genBihyperbolicJacobsthal x a b c m -
        genBihyperbolicJacobsthal x a b c n * genBihyperbolicJacobsthal x a b c (m + 1) =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (((x ^ 2 + x + 1) * aAux ω₁ ω₂ ((m : ℤ) - n)) •
            (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          (x ^ (n + 1) • thetaElem x a b c) *
            (bAux x ω₁ ω₂ a b c m 1 - x ^ ((m : ℤ) - n) • bAux x ω₁ ω₂ a b c n 1)) := by
  have hsub : ((n - m : ℕ) : ℤ) = (n : ℤ) - m := Int.ofNat_sub hmn
  have hq : -((n - m : ℕ) : ℤ) = (m : ℤ) - n := by rw [hsub]; ring
  have hnq : (0 : ℤ) ≤ (n : ℤ) + ((m : ℤ) - n) := by
    rw [← hq, hsub, show (n : ℤ) + -((n : ℤ) - m) = m by ring]
    exact Int.natCast_nonneg m
  have hnpq : (0 : ℤ) ≤ (n : ℤ) + 1 + ((m : ℤ) - n) := by
    rw [← hq, hsub, show (n : ℤ) + 1 + -((n : ℤ) - m) = (m : ℤ) + 1 by ring]
    positivity
  have h := vajda_genBihyperbolicJacobsthal_int hω₁ hω₂ hne hx hx0 a b c n 1 ((m : ℤ) - n)
    (Int.natCast_nonneg n) (by positivity) hnq hnpq
  have hto1 : ((n : ℤ) + 1).toNat = n + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]
  have hto2 : ((n : ℤ) + ((m : ℤ) - n)).toNat = m := by
    rw [add_sub_cancel, Int.toNat_natCast]
  have hto3 : ((n : ℤ) + 1 + ((m : ℤ) - n)).toNat = m + 1 := by
    rw [show (n : ℤ) + 1 + ((m : ℤ) - n) = (m + 1 : ℕ) by push_cast; ring, Int.toNat_natCast]
  rw [hto1, hto2, hto3, Int.toNat_natCast, add_sub_cancel, aAux_one hne, mul_one] at h
  rw [← zpow_natCast x (n + 1), Nat.cast_add, Nat.cast_one]
  exact h

/-- **Division-free d'Ocagne identity** for generalized bihyperbolic third-order Jacobsthal
polynomials (for `m ≤ n`, without requiring `x ≠ 0`). -/
theorem docagne_genBihyperbolicJacobsthal_natPow {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (a b c m n : ℕ) (hmn : m ≤ n) :
    genBihyperbolicJacobsthal x a b c (n + 1) * genBihyperbolicJacobsthal x a b c m -
        genBihyperbolicJacobsthal x a b c n * genBihyperbolicJacobsthal x a b c (m + 1) =
      ((x ^ 2 + x + 1) ^ 2)⁻¹ •
        (((x ^ 2 + x + 1) * aAux ω₁ ω₂ ((m : ℤ) - n)) •
            (phiElem ω₁ a b c * phiElem ω₂ a b c) +
          thetaElem x a b c *
            (x ^ (n + 1) • bAux x ω₁ ω₂ a b c m 1 -
              x ^ (m + 1) • bAux x ω₁ ω₂ a b c n 1)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hrep := genBihyperbolicJacobsthal_zero_eq hω₁ hω₂ hne hx a b c
    rw [hrep (n + 1), hrep m, hrep n, hrep (m + 1), neg_mul_neg, neg_mul_neg]
    simp only [zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero m), zero_smul, sub_self,
      mul_zero, add_zero]
    have hsub : ((n - m : ℕ) : ℤ) = (n : ℤ) - m := Int.ofNat_sub hmn
    have hv := vajda_zAux_int hω₁ hω₂ hne (0 : L) a b c n 1 ((m : ℤ) - n)
    have hm1 : (n : ℤ) + 1 + ((m : ℤ) - n) = ↑(m + 1) := by
      rw [show (m : ℤ) - n = -((n - m : ℕ) : ℤ) by rw [hsub]; ring]
      push_cast
      rw [hsub]
      ring
    have hn1 : (n : ℤ) + 1 = ↑(n + 1) := by push_cast; rfl
    have hmn1 : (n : ℤ) + ((m : ℤ) - n) = m := by ring
    rw [hm1, hn1, hmn1, aAux_one hne, mul_one,
      show ((0 : L) ^ 2 + 0 + 1) = 1 by ring] at hv
    have h1 : ((0 : L) ^ 2 + 1) = 1 := by ring
    rw [h1, one_pow, inv_one, one_smul]
    exact hv
  · rw [docagne_genBihyperbolicJacobsthal hω₁ hω₂ hne hx hx0 a b c m n hmn]
    congr 2
    have hexp : x ^ (n + 1) * x ^ ((m : ℤ) - n) = x ^ (m + 1) := by
      have hsub : ((m + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + ((m : ℤ) - n) := by
        rw [show (m : ℤ) - n = -((n - m : ℕ) : ℤ) by rw [Int.ofNat_sub hmn]; ring]
        push_cast
        rw [Int.ofNat_sub hmn]
        ring
      rw [← zpow_natCast x (n + 1), ← zpow_natCast x (m + 1), ← zpow_add₀ hx0, hsub]
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, ← mul_smul, hexp,
      mul_sub, mul_smul_comm, mul_smul_comm]

/-! ### Complex specialization -/

/-- First primitive cube root of unity `ω₁ = (-1 + I * √3) / 2` in `ℂ`. -/
noncomputable def omega₁ℂ : ℂ := (-1 + Complex.I * √3) / 2

/-- Second primitive cube root of unity `ω₂ = (-1 - I * √3) / 2` in `ℂ`. -/
noncomputable def omega₂ℂ : ℂ := (-1 - Complex.I * √3) / 2

/-- `omega₁ℂ` satisfies `ω₁ ^ 2 + ω₁ + 1 = 0`. -/
theorem omega₁ℂ_sq_add : omega₁ℂ ^ 2 + omega₁ℂ + 1 = 0 := by
  have hsq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  calc
    omega₁ℂ ^ 2 + omega₁ℂ + 1
      = ((-1 + Complex.I * √3) / 2) ^ 2 + (-1 + Complex.I * √3) / 2 + 1 := rfl
    _ = ((1 - 2 * Complex.I * √3 + Complex.I ^ 2 * (√3 : ℂ) ^ 2) +
          2 * (-1 + Complex.I * √3) + 4) / 4 := by ring
    _ = 0 := by rw [Complex.I_sq, hsq]; ring

/-- `omega₂ℂ` satisfies `ω₂ ^ 2 + ω₂ + 1 = 0`. -/
theorem omega₂ℂ_sq_add : omega₂ℂ ^ 2 + omega₂ℂ + 1 = 0 := by
  have hsq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  calc
    omega₂ℂ ^ 2 + omega₂ℂ + 1
      = ((-1 - Complex.I * √3) / 2) ^ 2 + (-1 - Complex.I * √3) / 2 + 1 := rfl
    _ = ((1 + 2 * Complex.I * √3 + Complex.I ^ 2 * (√3 : ℂ) ^ 2) +
          2 * (-1 - Complex.I * √3) + 4) / 4 := by ring
    _ = 0 := by rw [Complex.I_sq, hsq]; ring

/-- The two complex primitive cube roots of unity `omega₁ℂ` and `omega₂ℂ` are distinct. -/
theorem omega₁ℂ_ne_omega₂ℂ : omega₁ℂ ≠ omega₂ℂ := by
  intro h
  have him := congrArg Complex.im h
  simp [omega₁ℂ, omega₂ℂ] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- **Complex Binet formula** for generalized bihyperbolic third-order Jacobsthal polynomials
using `omega₁ℂ` and `omega₂ℂ`. -/
theorem genBihyperbolicJacobsthal_binet_complex {x : ℂ} (hx : x ^ 3 ≠ 1) (a b c n : ℕ) :
    genBihyperbolicJacobsthal x a b c n =
      (x ^ 2 + x + 1)⁻¹ • (x ^ (n + 1) • thetaElem x a b c) -
        ((x - omega₁ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
          (omega₁ℂ ^ (n + 1) • phiElem omega₁ℂ a b c) +
        ((x - omega₂ℂ) * (omega₁ℂ - omega₂ℂ))⁻¹ •
          (omega₂ℂ ^ (n + 1) • phiElem omega₂ℂ a b c) :=
  genBihyperbolicJacobsthal_binet omega₁ℂ_sq_add omega₂ℂ_sq_add omega₁ℂ_ne_omega₂ℂ hx a b c n

end Papers.arxiv_2404_05738
