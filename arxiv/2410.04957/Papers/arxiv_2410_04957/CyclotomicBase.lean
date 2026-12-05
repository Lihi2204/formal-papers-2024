module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Papers.arxiv_2410_04957.Defs
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Homogeneous

/-!
# Cyclotomic Factors of Lucas Sequences

This module constructs the universal symmetric cyclotomic polynomials `lucasCyclotomicPoly n` in
`ℤ[e₁, e₂]` and their specialization `lucasCyclotomic P Q n` (classically `Q_n(P, Q)`) over any
commutative ring `R`, proving the divisor-product factorization of `lucasU P Q n`, the
half-totient product formula over integral domains and fields containing a primitive `n`-th root
of unity, and the unit inverse-sum characterization.

1. **Universal symmetric cyclotomic polynomials (`lucasCyclotomicPoly`, `lucasCyclotomic`)**:
   for `n ≠ 1`, the homogenization `(Polynomial.cyclotomic n ℤ).homogenize n.totient` is
   symmetric in two variables (`isSymmetric_homogenize_cyclotomic`), so by the fundamental theorem
   of symmetric polynomials it corresponds to a unique bivariate polynomial `lucasCyclotomicPoly n`
   in `ℤ[e₁, e₂]` (taking `lucasCyclotomicPoly 0 = lucasCyclotomicPoly 1 = 1`). Specializing at
   `e₁ = P, e₂ = Q` defines `lucasCyclotomic P Q n` over any commutative ring `R`, matching
   `TauCeti.homogeneousCyclotomic n a b` whenever `a + b = P` and `a * b = Q` (`n ≥ 2`), with
   explicit formulas for `n = 0, 1, 2, 3, 4, 6`.
2. **Divisor product identity (`prod_divisors_lucasCyclotomic_eq_lucasU`)**: for `1 ≤ n` over
   any commutative ring `R`, `∏ d ∈ n.divisors, lucasCyclotomic P Q d = lucasU P Q n`, yielding
   the divisibility `lucasCyclotomic P Q d ∣ lucasU P Q n` for `d ∣ n`.
3. **Half-totient product formula (`halfCoprimeRange`,
   `lucasCyclotomic_eq_prod_halfCoprimeRange`)**: for `n ≥ 3`, the set `halfCoprimeRange n` of `k`
   with `0 < k`, `2 * k < n`, and `Nat.Coprime k n` has cardinality `n.totient / 2`. Over an
   integral domain (or field) containing a primitive `n`-th root of unity `ζ`,
   `lucasCyclotomic P Q n` factors as a product of quadratic expressions
   `P ^ 2 - (2 + ζ ^ k + ζ ^ (n - k)) * Q` over `k ∈ halfCoprimeRange n`.
4. **Unit inverse-sum characterization (`units_add_inv_eq_iff`, `add_inv_eq_iff_of_ne_zero`)**:
   over an integral domain, `α + α⁻¹ = β + β⁻¹` holds for units `α, β` if and only if `α = β` or
   `α = β⁻¹`.

## Main declarations

* `Papers.«arxiv-2410.04957».isSymmetric_homogenize_cyclotomic`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_def`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_zero`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_one`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_of_two_le`,
  `Papers.«arxiv-2410.04957».eval₂_lucasCyclotomicPoly_add_mul`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_two`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_three`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_four`,
  `Papers.«arxiv-2410.04957».lucasCyclotomicPoly_six`.
* `Papers.«arxiv-2410.04957».lucasCyclotomic`, `Papers.«arxiv-2410.04957».lucasCyclotomic_def`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_zero`, `Papers.«arxiv-2410.04957».lucasCyclotomic_one`,
  `Papers.«arxiv-2410.04957».map_lucasCyclotomic`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_add_mul_eq_homogeneousCyclotomic`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_homogeneousCyclotomic`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_two`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_three`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_four`, `Papers.«arxiv-2410.04957».lucasCyclotomic_six`.
* `Papers.«arxiv-2410.04957».prod_divisors_lucasCyclotomicPoly_eq_lucasU`,
  `Papers.«arxiv-2410.04957».prod_divisors_lucasCyclotomic_eq_lucasU`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_dvd_lucasU`.
* `Papers.«arxiv-2410.04957».halfCoprimeRange`, `Papers.«arxiv-2410.04957».halfCoprimeRange_def`,
  `Papers.«arxiv-2410.04957».mem_halfCoprimeRange_iff`,
  `Papers.«arxiv-2410.04957».filter_coprime_eq_union_halfCoprimeRange`,
  `Papers.«arxiv-2410.04957».two_mul_card_halfCoprimeRange`,
  `Papers.«arxiv-2410.04957».two_le_card_halfCoprimeRange_of_two_lt_totient`,
  `Papers.«arxiv-2410.04957».homogeneousCyclotomic_eq_prod_coprime`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_prod_halfCoprimeRange`,
  `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_prod_halfCoprimeRange_inv`.
* `Papers.«arxiv-2410.04957».units_add_inv_eq_iff`,
  `Papers.«arxiv-2410.04957».add_inv_eq_iff_of_ne_zero`.

## Source correspondence

* `arXiv:2410.04957`, Section 3 (`Section3`):
  * Definition of `Q_n` (lines 371–387): `Papers.«arxiv-2410.04957».lucasCyclotomicPoly`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic`,
    `Papers.«arxiv-2410.04957».isSymmetric_homogenize_cyclotomic`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_homogeneousCyclotomic`.
  * `\eqref{U_n=ProdQ_n}`: `Papers.«arxiv-2410.04957».prod_divisors_lucasCyclotomic_eq_lucasU`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_dvd_lucasU`.
  * `\eqref{QnProdFormula}`: `Papers.«arxiv-2410.04957».halfCoprimeRange`,
    `Papers.«arxiv-2410.04957».two_mul_card_halfCoprimeRange`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_prod_halfCoprimeRange`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_eq_prod_halfCoprimeRange_inv`.
  * `\label{Lemmaa+a-1}`: `Papers.«arxiv-2410.04957».units_add_inv_eq_iff`,
    `Papers.«arxiv-2410.04957».add_inv_eq_iff_of_ne_zero`.
  * Explicit `Q_2, Q_3, Q_4, Q_6` and finite-field counterexample check:
    `Papers.«arxiv-2410.04957».lucasCyclotomic_two`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_three`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_four`,
    `Papers.«arxiv-2410.04957».lucasCyclotomic_six`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

/-! ### Universal symmetric cyclotomic polynomials -/

section CyclotomicPoly

private theorem aeval_eq_eval₂_intCast {σ A : Type*} [CommRing A] [Algebra ℤ A] (f : σ → A)
    (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval f p = MvPolynomial.eval₂ (Int.castRingHom A) f p := by
  rw [MvPolynomial.aeval_def]
  congr 1
  exact Subsingleton.elim _ _

private theorem eval₂_homogenize_cyclotomic {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![a, b]
        ((Polynomial.cyclotomic n ℤ).homogenize n.totient) =
      TauCeti.homogeneousCyclotomic n a b := by
  rw [TauCeti.homogeneousCyclotomic_def, ← Polynomial.map_cyclotomic n (Int.castRingHom R),
    Polynomial.homogenize_map, MvPolynomial.eval_map]

private theorem homogenize_cyclotomic_int_eq (n : ℕ) :
    ((Polynomial.cyclotomic n ℤ).homogenize n.totient : MvPolynomial (Fin 2) ℤ) =
      TauCeti.homogeneousCyclotomic n (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  rw [← eval₂_homogenize_cyclotomic]
  have hvec : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]
  symm
  rw [← aeval_eq_eval₂_intCast]
  exact MvPolynomial.aeval_X_left_apply _

private theorem esymm_fin_two_vec {R : Type*} [CommSemiring R] :
    (fun i : Fin 2 ↦ MvPolynomial.esymm (Fin 2) R (i + 1)) =
      ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1] := by
  ext i
  fin_cases i
  · simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
  · have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} := by decide
    simp [MvPolynomial.esymm, hpow, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem eval₂_add_mul_injective :
    Function.Injective
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
        ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]) := by
  have hinj := MvPolynomial.esymmAlgHom_injective (σ := Fin 2) ℤ (n := 2) (by decide)
  intro p q hpq
  apply hinj
  ext1
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply, esymm_fin_two_vec,
    aeval_eq_eval₂_intCast, aeval_eq_eval₂_intCast]
  exact hpq

/-- For `n ≠ 1`, the homogenization of `Polynomial.cyclotomic n ℤ` at degree `n.totient` is a
symmetric polynomial in two variables. -/
theorem isSymmetric_homogenize_cyclotomic {n : ℕ} (hn : n ≠ 1) :
    MvPolynomial.IsSymmetric ((Polynomial.cyclotomic n ℤ).homogenize n.totient) := by
  intro e
  have h01 : (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
    have hne : (e 0).val ≠ (e 1).val := fun h ↦ absurd (Fin.ext h) (e.injective.ne (by decide))
    have hlt0 : (e 0).val < 2 := (e 0).isLt
    have hlt1 : (e 1).val < 2 := (e 1).isLt
    rcases (by omega : ((e 0).val = 0 ∧ (e 1).val = 1) ∨ ((e 0).val = 1 ∧ (e 1).val = 0)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
    · exact Or.inr ⟨Fin.ext h0, Fin.ext h1⟩
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hid : e = Equiv.refl (Fin 2) := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [hid]
    simp
  · have hvec : (fun i : Fin 2 ↦ (MvPolynomial.X (e i) : MvPolynomial (Fin 2) ℤ)) =
        ![MvPolynomial.X 1, MvPolynomial.X 0] := by
      ext i
      fin_cases i <;> simp [h0, h1]
    have hrename :
        MvPolynomial.rename e ((Polynomial.cyclotomic n ℤ).homogenize n.totient) =
          MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
            ![MvPolynomial.X 1, MvPolynomial.X 0]
            ((Polynomial.cyclotomic n ℤ).homogenize n.totient) := by
      rw [← aeval_eq_eval₂_intCast, ← hvec]
      change (MvPolynomial.rename e : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] _) _ =
        MvPolynomial.aeval (fun i ↦ MvPolynomial.X (e i)) _
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rw [hrename, eval₂_homogenize_cyclotomic, TauCeti.homogeneousCyclotomic_comm hn,
      ← homogenize_cyclotomic_int_eq]

/-- The universal polynomial `lucasCyclotomicPoly n` in `ℤ[P, Q]`, defined as `1` for `n ≤ 1` and
as the elementary-symmetric pullback of `(Polynomial.cyclotomic n ℤ).homogenize n.totient` for
`n ≥ 2`. -/
@[expose]
noncomputable def lucasCyclotomicPoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if hn : n ≤ 1 then 1
  else
    (MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).symm
      ⟨(Polynomial.cyclotomic n ℤ).homogenize n.totient,
        isSymmetric_homogenize_cyclotomic (by omega)⟩

/-- Definitional unfolding of `lucasCyclotomicPoly`. -/
theorem lucasCyclotomicPoly_def (n : ℕ) :
    lucasCyclotomicPoly n =
      if hn : n ≤ 1 then 1
      else
        (MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).symm
          ⟨(Polynomial.cyclotomic n ℤ).homogenize n.totient,
            isSymmetric_homogenize_cyclotomic (by omega)⟩ :=
  rfl

@[simp, grind =]
theorem lucasCyclotomicPoly_zero : lucasCyclotomicPoly 0 = 1 := by
  simp [lucasCyclotomicPoly_def]

@[simp, grind =]
theorem lucasCyclotomicPoly_one : lucasCyclotomicPoly 1 = 1 := by
  simp [lucasCyclotomicPoly_def]

/-- For `n ≥ 2`, `lucasCyclotomicPoly n` is the preimage under `esymmAlgEquiv` of the homogenized
`n`-th cyclotomic polynomial. -/
theorem lucasCyclotomicPoly_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    lucasCyclotomicPoly n =
      (MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).symm
        ⟨(Polynomial.cyclotomic n ℤ).homogenize n.totient,
          isSymmetric_homogenize_cyclotomic (by omega)⟩ := by
  rw [lucasCyclotomicPoly_def, dite_eq_right]
  intro hle
  omega

/-- Evaluating `lucasCyclotomicPoly n` at `(X 0 + X 1, X 0 * X 1)` recovers
`(Polynomial.cyclotomic n ℤ).homogenize n.totient` whenever `n ≠ 1`. -/
theorem eval₂_lucasCyclotomicPoly_add_mul {n : ℕ} (hn : n ≠ 1) :
    MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
        ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
        (lucasCyclotomicPoly n) =
      (Polynomial.cyclotomic n ℤ).homogenize n.totient := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn2 : 2 ≤ n := by omega
  rw [lucasCyclotomicPoly_of_two_le hn2]
  have hsymm : (Polynomial.cyclotomic n ℤ).homogenize n.totient ∈
      MvPolynomial.symmetricSubalgebra (Fin 2) ℤ :=
    isSymmetric_homogenize_cyclotomic hn
  have happ :=
    congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin 2) ℤ (Fintype.card_fin 2)).apply_symm_apply
        ⟨(Polynomial.cyclotomic n ℤ).homogenize n.totient, hsymm⟩)
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, esymm_fin_two_vec,
    aeval_eq_eval₂_intCast] at happ
  exact happ

/-- The `n`-th cyclotomic factor `Q_n(P, Q)` of a Lucas sequence with parameters `P, Q : R`,
obtained by evaluating the universal symmetric polynomial `lucasCyclotomicPoly n` at `![P, Q]`. -/
@[expose]
noncomputable def lucasCyclotomic {R : Type*} [CommRing R] (P Q : R) (n : ℕ) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) ![P, Q] (lucasCyclotomicPoly n)

/-- Definitional unfolding of `lucasCyclotomic`. -/
theorem lucasCyclotomic_def {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    lucasCyclotomic P Q n =
      MvPolynomial.eval₂ (Int.castRingHom R) ![P, Q] (lucasCyclotomicPoly n) :=
  rfl

@[simp, grind =]
theorem lucasCyclotomic_zero {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 0 = 1 := by
  simp [lucasCyclotomic_def]

@[simp, grind =]
theorem lucasCyclotomic_one {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 1 = 1 := by
  simp [lucasCyclotomic_def]

/-- Ring homomorphisms commute with `lucasCyclotomic`. -/
theorem map_lucasCyclotomic {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P Q : R) (n : ℕ) :
    φ (lucasCyclotomic P Q n) = lucasCyclotomic (φ P) (φ Q) n := by
  rw [lucasCyclotomic_def, lucasCyclotomic_def, MvPolynomial.hom_eval₂]
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  have hvec : (fun i : Fin 2 ↦ φ (![P, Q] i)) = ![φ P, φ Q] := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp, hvec]

/-- For `n ≠ 1`, `lucasCyclotomic (a + b) (a * b) n` equals `TauCeti.homogeneousCyclotomic n a b`
over any commutative ring `R`. -/
theorem lucasCyclotomic_add_mul_eq_homogeneousCyclotomic {R : Type*} [CommRing R] (a b : R)
    {n : ℕ} (hn : n ≠ 1) :
    lucasCyclotomic (a + b) (a * b) n = TauCeti.homogeneousCyclotomic n a b := by
  rw [lucasCyclotomic_def]
  have h1 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b])
    (eval₂_lucasCyclotomicPoly_add_mul hn)
  rw [MvPolynomial.coe_eval₂Hom, eval₂_homogenize_cyclotomic] at h1
  rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂] at h1
  have hcomp :
      (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]).comp
          (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) =
        Int.castRingHom R :=
    Subsingleton.elim _ _
  have hvec :
      (fun i : Fin 2 ↦
          MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b]
            (![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1] i)) =
        ![a + b, a * b] := by
    ext i
    fin_cases i <;> simp
  rw [hcomp, hvec] at h1
  exact h1

/-- Along an `R`-algebra map `R →+* L`, if `a + b = algebraMap R L P` and
`a * b = algebraMap R L Q`, then for `n ≥ 2`,
`algebraMap R L (lucasCyclotomic P Q n) = TauCeti.homogeneousCyclotomic n a b`. -/
theorem lucasCyclotomic_eq_homogeneousCyclotomic {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {P Q : R} {a b : L}
    (hsum : a + b = algebraMap R L P) (hprod : a * b = algebraMap R L Q)
    {n : ℕ} (hn : 2 ≤ n) :
    algebraMap R L (lucasCyclotomic P Q n) = TauCeti.homogeneousCyclotomic n a b := by
  rw [map_lucasCyclotomic, ← hsum, ← hprod]
  exact lucasCyclotomic_add_mul_eq_homogeneousCyclotomic a b (by omega)

/-- Closed form `lucasCyclotomicPoly 2 = X 0`. -/
theorem lucasCyclotomicPoly_two : lucasCyclotomicPoly 2 = MvPolynomial.X 0 := by
  apply eval₂_add_mul_injective
  rw [eval₂_lucasCyclotomicPoly_add_mul (by decide), homogenize_cyclotomic_int_eq,
    TauCeti.homogeneousCyclotomic_two]
  simp

/-- Closed form `lucasCyclotomicPoly 3 = X 0 ^ 2 - X 1`. -/
theorem lucasCyclotomicPoly_three :
    lucasCyclotomicPoly 3 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 := by
  apply eval₂_add_mul_injective
  rw [eval₂_lucasCyclotomicPoly_add_mul (by decide), homogenize_cyclotomic_int_eq,
    TauCeti.homogeneousCyclotomic_three, ← MvPolynomial.coe_eval₂Hom]
  simp only [map_sub, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed form `lucasCyclotomicPoly 4 = X 0 ^ 2 - 2 * X 1`. -/
theorem lucasCyclotomicPoly_four :
    lucasCyclotomicPoly 4 = MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 := by
  apply eval₂_add_mul_injective
  rw [eval₂_lucasCyclotomicPoly_add_mul (by decide), homogenize_cyclotomic_int_eq]
  have h4 :
      TauCeti.homogeneousCyclotomic 4
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
    have hp := TauCeti.homogeneousCyclotomic_prime_pow Nat.prime_two 1
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
    norm_num at hp
    simpa [TauCeti.homogeneousCyclotomic_two] using hp
  rw [h4, ← MvPolynomial.coe_eval₂Hom]
  simp only [map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed form `lucasCyclotomicPoly 6 = X 0 ^ 2 - 3 * X 1`. -/
theorem lucasCyclotomicPoly_six :
    lucasCyclotomicPoly 6 = MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 1 := by
  apply eval₂_add_mul_injective
  rw [eval₂_lucasCyclotomicPoly_add_mul (by decide), homogenize_cyclotomic_int_eq,
    TauCeti.homogeneousCyclotomic_six, ← MvPolynomial.coe_eval₂Hom]
  simp only [map_sub, map_pow, map_mul, map_ofNat, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Closed form `lucasCyclotomic P Q 2 = P` over any commutative ring `R`. -/
@[simp]
theorem lucasCyclotomic_two {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 2 = P := by
  simp [lucasCyclotomic_def, lucasCyclotomicPoly_two]

/-- Closed form `lucasCyclotomic P Q 3 = P ^ 2 - Q` over any commutative ring `R`. -/
theorem lucasCyclotomic_three {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 3 = P ^ 2 - Q := by
  simp [lucasCyclotomic_def, lucasCyclotomicPoly_three]

/-- Closed form `lucasCyclotomic P Q 4 = P ^ 2 - 2 * Q` over any commutative ring `R`. -/
theorem lucasCyclotomic_four {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 4 = P ^ 2 - 2 * Q := by
  simp [lucasCyclotomic_def, lucasCyclotomicPoly_four]

/-- Closed form `lucasCyclotomic P Q 6 = P ^ 2 - 3 * Q` over any commutative ring `R`. -/
theorem lucasCyclotomic_six {R : Type*} [CommRing R] (P Q : R) :
    lucasCyclotomic P Q 6 = P ^ 2 - 3 * Q := by
  simp [lucasCyclotomic_def, lucasCyclotomicPoly_six]

end CyclotomicPoly

/-! ### Divisor product identity -/

section DivisorProduct

/-- Universal polynomial divisor product identity: for `1 ≤ n`,
`∏ d ∈ n.divisors, lucasCyclotomicPoly d = lucasU (X 0) (X 1) n` in `MvPolynomial (Fin 2) ℤ`. -/
theorem prod_divisors_lucasCyclotomicPoly_eq_lucasU {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, lucasCyclotomicPoly d =
      lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) n := by
  apply eval₂_add_mul_injective
  let u : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have huv : u - v ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) ℤ ↦ f.coeff (Finsupp.single 0 1)) h
    simp [u, v] at hcoeff
  apply mul_left_cancel₀ huv
  have hlhs :
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u + v, u * v]
          (∏ d ∈ n.divisors, lucasCyclotomicPoly d) =
        ∏ d ∈ n.divisors, lucasCyclotomic (u + v) (u * v) d := by
    rw [← MvPolynomial.coe_eval₂Hom, map_prod]
    rfl
  have hrhs :
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u + v, u * v]
          (lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) n) =
        lucasU (u + v) (u * v) n := by
    rw [← MvPolynomial.coe_eval₂Hom, map_lucasU]
    simp [u, v]
  rw [hlhs, hrhs, sub_mul_lucasU_eq_sub_pow u v n]
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [← Finset.mul_prod_erase n.divisors _ h1mem, lucasCyclotomic_one, one_mul]
  have hprod :
      ∏ d ∈ n.divisors.erase 1, lucasCyclotomic (u + v) (u * v) d =
        ∏ d ∈ n.divisors.erase 1, TauCeti.homogeneousCyclotomic d u v := by
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    exact lucasCyclotomic_add_mul_eq_homogeneousCyclotomic u v (Finset.mem_erase.mp hd).1
  rw [hprod, ← TauCeti.homogeneousCyclotomic_one u v,
    Finset.mul_prod_erase n.divisors (fun d ↦ TauCeti.homogeneousCyclotomic d u v) h1mem]
  exact TauCeti.prod_homogeneousCyclotomic_eq_pow_sub_pow (by omega) u v

/-- Over any commutative ring `R`, for `1 ≤ n`, the Lucas term `lucasU P Q n` factors as the
product of `lucasCyclotomic P Q d` over the divisors `d` of `n`. -/
theorem prod_divisors_lucasCyclotomic_eq_lucasU {R : Type*} [CommRing R] (P Q : R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, lucasCyclotomic P Q d = lucasU P Q n := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![P, Q])
    (prod_divisors_lucasCyclotomicPoly_eq_lucasU hn)
  rw [map_prod, map_lucasU] at h
  simpa [lucasCyclotomic_def] using h

/-- For `d ∣ n` and `1 ≤ n`, `lucasCyclotomic P Q d` divides `lucasU P Q n` over any commutative
ring `R`. -/
theorem lucasCyclotomic_dvd_lucasU {R : Type*} [CommRing R] (P Q : R) {d n : ℕ}
    (hd : d ∣ n) (hn : 1 ≤ n) :
    lucasCyclotomic P Q d ∣ lucasU P Q n := by
  rw [← prod_divisors_lucasCyclotomic_eq_lucasU P Q hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hd, by omega⟩)

end DivisorProduct

/-! ### Half-totient product formula -/

section HalfCoprimeRange

/-- The finset of integers `k` satisfying `0 < k`, `2 * k < n`, and `Nat.Coprime k n`. -/
@[expose]
def halfCoprimeRange (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun k ↦ 0 < k ∧ 2 * k < n ∧ Nat.Coprime k n)

/-- Definitional unfolding of `halfCoprimeRange`. -/
theorem halfCoprimeRange_def (n : ℕ) :
    halfCoprimeRange n =
      (Finset.range n).filter (fun k ↦ 0 < k ∧ 2 * k < n ∧ Nat.Coprime k n) :=
  rfl

@[simp, grind =]
theorem mem_halfCoprimeRange_iff {n k : ℕ} :
    k ∈ halfCoprimeRange n ↔ 0 < k ∧ 2 * k < n ∧ Nat.Coprime k n := by
  rw [halfCoprimeRange_def, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨by omega, h⟩

private theorem coprime_sub_iff {n k : ℕ} (hk : k ≤ n) :
    Nat.Coprime (n - k) n ↔ Nat.Coprime k n := by
  have heq : (n - k) + k = n := Nat.sub_add_cancel hk
  constructor
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
    apply Nat.dvd_one.mp
    rw [← h]
    exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right k n) (Nat.gcd_dvd_left k n))
      (Nat.gcd_dvd_right k n)
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
    apply Nat.dvd_one.mp
    rw [← h]
    have hdvd_k : Nat.gcd (n - k) n ∣ k :=
      (Nat.dvd_add_right (Nat.gcd_dvd_left (n - k) n)).mp (heq.symm ▸ Nat.gcd_dvd_right (n - k) n)
    exact Nat.dvd_gcd hdvd_k (Nat.gcd_dvd_right (n - k) n)

/-- For `n ≥ 3`, the coprime residues modulo `n` in `Finset.range n` partition disjointly into
`halfCoprimeRange n` and its reflection `(halfCoprimeRange n).image (n - ·)`. -/
theorem filter_coprime_eq_union_halfCoprimeRange {n : ℕ} (hn : 3 ≤ n) :
    (Finset.range n).filter (fun k ↦ Nat.Coprime k n) =
      halfCoprimeRange n ∪ (halfCoprimeRange n).image (n - ·) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
    mem_halfCoprimeRange_iff]
  constructor
  · rintro ⟨hm, hcop⟩
    have hm0 : 0 < m := by
      by_contra h0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp at hcop
      omega
    have h2m : 2 * m ≠ n := by
      intro heq
      have hdvd : m ∣ n := ⟨2, by omega⟩
      have hm1 : m = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd)
      omega
    rcases lt_or_gt_of_ne h2m with hlt | hgt
    · exact Or.inl ⟨hm0, hlt, hcop⟩
    · refine Or.inr ⟨n - m, ⟨by omega, by omega, (coprime_sub_iff hm.le).mpr hcop⟩, by omega⟩
  · rintro (⟨_, h2m, hcop⟩ | ⟨k, ⟨hk0, h2k, hcop⟩, rfl⟩)
    · exact ⟨by omega, hcop⟩
    · exact ⟨by omega, (coprime_sub_iff (by omega)).mpr hcop⟩

private theorem disjoint_halfCoprimeRange_image_sub (n : ℕ) :
    Disjoint (halfCoprimeRange n) ((halfCoprimeRange n).image (n - ·)) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  rw [mem_halfCoprimeRange_iff] at hm1
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm2
  rw [mem_halfCoprimeRange_iff] at hk
  omega

/-- For `n ≥ 3`, `2 * (halfCoprimeRange n).card = n.totient`. -/
theorem two_mul_card_halfCoprimeRange {n : ℕ} (hn : 3 ≤ n) :
    2 * (halfCoprimeRange n).card = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  have hfilt :
      (Finset.range n).filter (fun a ↦ n.Coprime a) =
        (Finset.range n).filter (fun k ↦ Nat.Coprime k n) := by
    ext k
    simp [Nat.coprime_comm]
  rw [hfilt, filter_coprime_eq_union_halfCoprimeRange hn,
    Finset.card_union_of_disjoint (disjoint_halfCoprimeRange_image_sub n),
    Finset.card_image_of_injOn]
  · omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, mem_halfCoprimeRange_iff] at ha hb
    dsimp only at hab
    omega

/-- For `n ≥ 3` with `2 < n.totient`, `halfCoprimeRange n` contains at least two elements. -/
theorem two_le_card_halfCoprimeRange_of_two_lt_totient {n : ℕ} (hn : 3 ≤ n)
    (ht : 2 < n.totient) :
    2 ≤ (halfCoprimeRange n).card := by
  have h := two_mul_card_halfCoprimeRange hn
  omega

/-- Over an integral domain `L` containing a primitive `n`-th root of unity `ζ` (`0 < n`),
`TauCeti.homogeneousCyclotomic n a b` factors as
`∏ m ∈ (Finset.range n).filter (fun m ↦ Nat.Coprime m n), (a - ζ ^ m * b)`. -/
theorem homogeneousCyclotomic_eq_prod_coprime {L : Type*} [CommRing L] [IsDomain L]
    (a b : L) {n : ℕ} (hn : 0 < n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    TauCeti.homogeneousCyclotomic n a b =
      ∏ m ∈ (Finset.range n).filter (fun m ↦ Nat.Coprime m n), (a - ζ ^ m * b) := by
  classical
  have hcyc : Polynomial.cyclotomic n L =
      ∏ μ ∈ primitiveRoots n L, (Polynomial.X - Polynomial.C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have hdeg : ∀ μ ∈ primitiveRoots n L,
      (Polynomial.X - Polynomial.C μ : Polynomial L).natDegree ≤ 1 :=
    fun μ _ ↦ Polynomial.natDegree_X_sub_C_le μ
  have hsum : (∑ _ ∈ primitiveRoots n L, 1) = n.totient := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hζ.card_primitiveRoots]
  have hhom : (Polynomial.cyclotomic n L).homogenize n.totient =
      ∏ μ ∈ primitiveRoots n L,
        (MvPolynomial.X 0 - MvPolynomial.C μ * MvPolynomial.X 1) := by
    rw [hcyc, ← hsum, Polynomial.homogenize_finsetProd hdeg]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rw [Polynomial.homogenize_sub, Polynomial.homogenize_X one_ne_zero, Polynomial.homogenize_C]
    simp
  rw [TauCeti.homogeneousCyclotomic_def, hhom, map_prod]
  have hprod :
      ∏ μ ∈ primitiveRoots n L,
          MvPolynomial.eval ![a, b] (MvPolynomial.X 0 - MvPolynomial.C μ * MvPolynomial.X 1) =
        ∏ μ ∈ primitiveRoots n L, (a - μ * b) := by
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    simp
  rw [hprod]
  symm
  refine Finset.prod_bij (fun m _ ↦ ζ ^ m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [mem_primitiveRoots hn]
    exact hζ.pow_of_coprime m hm.2
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    exact hζ.pow_inj hm₁.1 hm₂.1 heq
  · intro μ hμ
    rw [mem_primitiveRoots hn] at hμ
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, hmn, hcop, rfl⟩ := (hζ.isPrimitiveRoot_iff).mp hμ
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hcop⟩, rfl⟩
  · intro m _
    rfl

/-- Half-totient product formula over an integral domain `L` containing a primitive `n`-th root of
unity `ζ` (`n ≥ 3`):
`lucasCyclotomic P Q n = ∏ k ∈ halfCoprimeRange n, (P ^ 2 - (2 + ζ ^ k + ζ ^ (n - k)) * Q)`. -/
theorem lucasCyclotomic_eq_prod_halfCoprimeRange {L : Type*} [CommRing L] [IsDomain L]
    (P Q : L) {n : ℕ} (hn : 3 ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    lucasCyclotomic P Q n =
      ∏ k ∈ halfCoprimeRange n, (P ^ 2 - (2 + ζ ^ k + ζ ^ (n - k)) * Q) := by
  let Kbar := AlgebraicClosure (FractionRing L)
  have hinj : Function.Injective (algebraMap L Kbar) := by
    rw [IsScalarTower.algebraMap_eq L (FractionRing L) Kbar]
    exact (RingHom.injective (algebraMap (FractionRing L) Kbar)).comp
      (IsFractionRing.injective L (FractionRing L))
  apply hinj
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas P Q
  have hζ' : IsPrimitiveRoot (algebraMap L Kbar ζ) n := hζ.map_of_injective hinj
  rw [lucasCyclotomic_eq_homogeneousCyclotomic hsum hprod (by omega),
    homogeneousCyclotomic_eq_prod_coprime a b (by omega) hζ',
    filter_coprime_eq_union_halfCoprimeRange hn,
    Finset.prod_union (disjoint_halfCoprimeRange_image_sub n),
    Finset.prod_image (fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, mem_halfCoprimeRange_iff] at hx hy
      omega),
    ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [mem_halfCoprimeRange_iff] at hk
  have hpow : (algebraMap L Kbar ζ) ^ k * (algebraMap L Kbar ζ) ^ (n - k) = 1 := by
    rw [← pow_add, show k + (n - k) = n by omega, hζ'.pow_eq_one]
  calc
    (a - (algebraMap L Kbar ζ) ^ k * b) * (a - (algebraMap L Kbar ζ) ^ (n - k) * b)
      = a ^ 2 - ((algebraMap L Kbar ζ) ^ k + (algebraMap L Kbar ζ) ^ (n - k)) * (a * b) +
          ((algebraMap L Kbar ζ) ^ k * (algebraMap L Kbar ζ) ^ (n - k)) * b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 -
          ((algebraMap L Kbar ζ) ^ k + (algebraMap L Kbar ζ) ^ (n - k)) * (a * b) := by
        rw [hpow, one_mul]; ring
    _ = (a + b) ^ 2 -
          (2 + (algebraMap L Kbar ζ) ^ k + (algebraMap L Kbar ζ) ^ (n - k)) * (a * b) := by
        ring
    _ = algebraMap L Kbar (P ^ 2 - (2 + ζ ^ k + ζ ^ (n - k)) * Q) := by
        dsimp only [Kbar] at hsum hprod ⊢
        rw [hsum, hprod]
        simp only [map_sub, map_pow, map_mul, map_add, map_ofNat]

/-- Half-totient product formula over a field `L` containing a primitive `n`-th root of unity `ζ`
(`n ≥ 3`), written with `ζ⁻¹ ^ k`:
`lucasCyclotomic P Q n = ∏ k ∈ halfCoprimeRange n, (P ^ 2 - (2 + ζ ^ k + ζ⁻¹ ^ k) * Q)`. -/
theorem lucasCyclotomic_eq_prod_halfCoprimeRange_inv {L : Type*} [Field L]
    (P Q : L) {n : ℕ} (hn : 3 ≤ n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    lucasCyclotomic P Q n =
      ∏ k ∈ halfCoprimeRange n, (P ^ 2 - (2 + ζ ^ k + ζ⁻¹ ^ k) * Q) := by
  rw [lucasCyclotomic_eq_prod_halfCoprimeRange P Q hn hζ]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [mem_halfCoprimeRange_iff] at hk
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hk_pow : ζ ^ k ≠ 0 := pow_ne_zero k hζ0
  have hinv : ζ ^ (n - k) = ζ⁻¹ ^ k := by
    apply mul_left_cancel₀ hk_pow
    rw [← pow_add, show k + (n - k) = n by omega, hζ.pow_eq_one, ← mul_pow,
      mul_inv_cancel₀ hζ0, one_pow]
  rw [hinv]

end HalfCoprimeRange

/-! ### Equality of `α + α⁻¹` and `β + β⁻¹` -/

section AddInvEq

/-- Over an integral domain `R`, two units `α, β : Rˣ` satisfy `α + α⁻¹ = β + β⁻¹` in `R` if and
only if `α = β` or `α = β⁻¹`. -/
theorem units_add_inv_eq_iff {R : Type*} [CommRing R] [IsDomain R] (α β : Rˣ) :
    (α : R) + (α⁻¹ : Rˣ) = (β : R) + (β⁻¹ : Rˣ) ↔ α = β ∨ α = β⁻¹ := by
  constructor
  · intro h
    have hα : (α : R) * (α⁻¹ : Rˣ) = 1 := α.mul_inv
    have hβ : (β : R) * (β⁻¹ : Rˣ) = 1 := β.mul_inv
    have hfac : ((α : R) - (β : R)) * ((α : R) * (β : R) - 1) = 0 := by
      calc
        ((α : R) - (β : R)) * ((α : R) * (β : R) - 1)
          = (α : R) * (β : R) * (((α : R) + (α⁻¹ : Rˣ)) - ((β : R) + (β⁻¹ : Rˣ))) -
              (β : R) * ((α : R) * (α⁻¹ : Rˣ) - 1) +
              (α : R) * ((β : R) * (β⁻¹ : Rˣ) - 1) := by ring
        _ = 0 := by rw [h, hα, hβ]; ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · refine Or.inr (eq_inv_of_mul_eq_one_left (Units.ext ?_))
      exact sub_eq_zero.mp h2
  · rintro (rfl | rfl)
    · rfl
    · simp [add_comm]

/-- Field version of `units_add_inv_eq_iff`: for nonzero elements `α, β : K`,
`α + α⁻¹ = β + β⁻¹` if and only if `α = β` or `α = β⁻¹`. -/
theorem add_inv_eq_iff_of_ne_zero {K : Type*} [Field K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    α + α⁻¹ = β + β⁻¹ ↔ α = β ∨ α = β⁻¹ := by
  let u : Kˣ := Units.mk0 α hα
  let v : Kˣ := Units.mk0 β hβ
  have hu : (u : K) + ((u⁻¹ : Kˣ) : K) = α + α⁻¹ := by simp [u]
  have hv : (v : K) + ((v⁻¹ : Kˣ) : K) = β + β⁻¹ := by simp [v]
  rw [← hu, ← hv, units_add_inv_eq_iff]
  simp [u, v, Units.ext_iff]

end AddInvEq

/-! ### Concrete benchmarks -/

section Benchmarks

open scoped Polynomial

/-- Concrete check: `halfCoprimeRange 5 = {1, 2}`. -/
example : halfCoprimeRange 5 = {1, 2} := by
  decide

/-- Concrete check: `halfCoprimeRange 6 = {1}`. -/
example : halfCoprimeRange 6 = {1} := by
  decide

/-- Non-vacuity check for `two_le_card_halfCoprimeRange_of_two_lt_totient` at `n = 5`. -/
example : 2 ≤ (halfCoprimeRange 5).card :=
  two_le_card_halfCoprimeRange_of_two_lt_totient (by decide) (by decide)

/-- Sharpness check: `n = 6` has `Nat.totient 6 = 2` and `(halfCoprimeRange 6).card = 1 < 2`. -/
example : ¬ 2 ≤ (halfCoprimeRange 6).card := by
  decide

private theorem seven_eq_zero_zmod_poly : (7 : (ZMod 7)[X]) = 0 := by
  rw [show (7 : (ZMod 7)[X]) = ((7 : ℕ) : (ZMod 7)[X]) from rfl, ← Polynomial.C_eq_natCast,
    show ((7 : ℕ) : ZMod 7) = 0 from by decide, Polynomial.C_0]

/-- Sha's counterexample over `(ZMod 7)[X]`: for `P = 4 * X` and `Q = 3 * X ^ 2 - 1`,
`lucasCyclotomic P Q 6 = 3`. -/
example :
    lucasCyclotomic (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) 6 = 3 := by
  rw [lucasCyclotomic_six]
  calc
    (4 * Polynomial.X : (ZMod 7)[X]) ^ 2 - 3 * (3 * Polynomial.X ^ 2 - 1)
      = 7 * Polynomial.X ^ 2 + 3 := by ring
    _ = 3 := by rw [seven_eq_zero_zmod_poly, zero_mul, zero_add]

/-- Divisor-product benchmark on Sha's counterexample over `(ZMod 7)[X]`:
`∏ d ∈ (6 : ℕ).divisors, lucasCyclotomic P Q d = lucasU P Q 6` and
`lucasU P Q 6 = 3 * lucasU P Q 2 * lucasU P Q 3`. -/
example :
    ∏ d ∈ (6 : ℕ).divisors,
        lucasCyclotomic (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) d =
      lucasU (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) 6 ∧
    lucasU (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) 6 =
      3 * lucasU (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) 2 *
        lucasU (4 * Polynomial.X : (ZMod 7)[X]) (3 * Polynomial.X ^ 2 - 1) 3 := by
  let P : (ZMod 7)[X] := 4 * Polynomial.X
  let Q : (ZMod 7)[X] := 3 * Polynomial.X ^ 2 - 1
  have hprod : ∏ d ∈ (6 : ℕ).divisors, lucasCyclotomic P Q d = lucasU P Q 6 :=
    prod_divisors_lucasCyclotomic_eq_lucasU P Q (by decide)
  refine ⟨hprod, ?_⟩
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have h6 : lucasCyclotomic P Q 6 = 3 := by
    rw [lucasCyclotomic_six]
    calc
      P ^ 2 - 3 * Q = 7 * Polynomial.X ^ 2 + 3 := by dsimp [P, Q]; ring
      _ = 3 := by rw [seven_eq_zero_zmod_poly, zero_mul, zero_add]
  have hU2 : lucasU P Q 2 = P := by simp [lucasU_add_two]
  have hU3 : lucasU P Q 3 = P ^ 2 - Q := by
    have h3 : lucasU P Q 3 = P * lucasU P Q 2 - Q * lucasU P Q 1 := lucasU_add_two P Q 1
    rw [hU2, lucasU_one, mul_one, ← sq] at h3
    exact h3
  have hprod_eval :
      ∏ d ∈ (6 : ℕ).divisors, lucasCyclotomic P Q d = 1 * P * (P ^ 2 - Q) * 3 := by
    rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, lucasCyclotomic_one,
      lucasCyclotomic_two, lucasCyclotomic_three, h6]
    ring
  change _ = 3 * lucasU P Q 2 * lucasU P Q 3
  rw [← hprod, hprod_eval, hU2, hU3]
  ring

/-- Negative non-tautology witness for `add_inv_eq_iff_of_ne_zero` over `ℚ`. -/
example : (2 : ℚ) + (2 : ℚ)⁻¹ ≠ (3 : ℚ) + (3 : ℚ)⁻¹ := by
  intro h
  rw [add_inv_eq_iff_of_ne_zero (by norm_num) (by norm_num)] at h
  norm_num at h

/-- Positive check over `ℤ[X]`: for `(P, Q) = (X, -1)`, `lucasCyclotomic X (-1) 4 = X ^ 2 + 2`
and `∏ d ∈ (4 : ℕ).divisors, lucasCyclotomic X (-1) d = lucasU X (-1) 4`. -/
example :
    lucasCyclotomic (Polynomial.X : ℤ[X]) (-1) 4 = Polynomial.X ^ 2 + 2 ∧
      ∏ d ∈ (4 : ℕ).divisors, lucasCyclotomic (Polynomial.X : ℤ[X]) (-1) d =
        lucasU (Polynomial.X : ℤ[X]) (-1) 4 := by
  refine ⟨?_, prod_divisors_lucasCyclotomic_eq_lucasU Polynomial.X (-1) (by decide)⟩
  rw [lucasCyclotomic_four]
  ring

end Benchmarks

end Papers.arxiv_2410_04957
