module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v2),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Superirreducible Univariate Polynomials: Definitions and Low-Degree Obstructions

This module formalizes the foundational definitions, invariance properties, motivating examples,
and low-degree non-existence results for $k$-superirreducible and weakly $k$-superirreducible
univariate polynomials over integral domains, $\mathbb{Z}$, and $\mathbb{Q}$, following
Sections 1, 2, and Definition 6.1 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(arXiv:2409.16206v2). All results in this file are proved under standard Lean axioms.

## Main declarations

* `IsKSuperirreducible`: a polynomial $f \in R[X]$ over a commutative ring $R$ is
  $k$-superirreducible if $f$ is irreducible and $f \circ g$ is irreducible for every non-constant
  $g \in R[X]$ of degree at most $k$.
* `isKSuperirreducible_iff`, `IsKSuperirreducible.irreducible`, `IsKSuperirreducible.comp`,
  `IsKSuperirreducible.mono`, `isKSuperirreducible_zero_iff`,
  `Irreducible.isKSuperirreducible_one`: basic API for $k$-superirreducibility, including the
  fact that every irreducible polynomial over a field is $1$-superirreducible.
* `IsWeaklyKSuperirreducible`, `isWeaklyKSuperirreducible_iff`,
  `isWeaklyKSuperirreducible_iff_of_one_le`, `IsWeaklyKSuperirreducible.irreducible`,
  `IsWeaklyKSuperirreducible.comp_monomial`, `IsKSuperirreducible.isWeaklyKSuperirreducible`: weak
  $k$-superirreducibility with respect to substitutions $a X^j + b$ ($a \neq 0$, $1 \le j \le k$),
  including redundancy of `Irreducible f` when $1 \le k$.
* `isKSuperirreducible_comp_linear_iff`, `scalePoly`, `scalePoly_apply`,
  `isKSuperirreducible_scalePoly_iff`: invariance of $k$-superirreducibility over a field under
  non-constant linear substitutions and scaling $a^{\deg f} f(X / a)$.
* `bfmwPoly`, `irreducible_bfmwPoly_int`, `irreducible_bfmwPoly_rat`,
  `not_isKSuperirreducible_two_bfmwPoly_rat`: the quartic $X^4 + X^2 + 2X + 3$, which is
  irreducible over $\mathbb{Z}$ and $\mathbb{Q}$ yet factors into two quartics over $\mathbb{Q}$
  under substitution of $-\frac{1}{2}(X^2 + X + 3)$.
* `not_isKSuperirreducible_two_linear_rat`, `not_isKSuperirreducible_two_linear_int`,
  `not_isKSuperirreducible_two_linear`, `not_isKSuperirreducible_two_quadratic`,
  `not_isKSuperirreducible_one_int_of_natDegree_eq_one`: low-degree obstructions over
  $\mathbb{Q}$, $\mathbb{Z}$, and general integral domains.
* `not_irreducible_comp_mul_add_X`, `exists_natDegree_eq_and_not_irreducible_comp`,
  `not_isKSuperirreducible_add_of_natDegree_eq`, `prop_degs1_2_counterexample_zero`,
  `prop_degs1_2_counterexample_one`: repaired form of Proposition 2.1 showing that a polynomial
  of degree $n \ge 1$ is not $(n + k)$-superirreducible whenever $n + k \ge 2$, the general
  $q(X)f(X) + X$ construction, and counterexamples showing the necessity of $n \ge 1$ and
  $n + k \ge 2$.
* `not_isKSuperirreducible_two_X_pow_four_add_one_int`,
  `irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat`,
  `irreducible_int_comp_of_isKSuperirreducible_rat_of_monic`: counterexample showing $X^4 + 1$
  fails $2$-superirreducibility over $\mathbb{Z}$ under $2X^2 + 1$, together with the sharp
  primitivity criterion transferring $k$-superirreducibility from $\mathbb{Q}$ to $\mathbb{Z}$.

## Source correspondence

* Section 1 (Definition of $k$-superirreducibility): `IsKSuperirreducible`,
  `isKSuperirreducible_iff`, `Irreducible.isKSuperirreducible_one`.
* Section 1 (Fraction-field vs. domain remark, counterexample & primitivity transfer):
  `not_isKSuperirreducible_two_X_pow_four_add_one_int`,
  `irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat`,
  `irreducible_int_comp_of_isKSuperirreducible_rat_of_monic`.
* Section 1 (Bober--Fretwell--Martin--Wooley example): `bfmwPoly`, `irreducible_bfmwPoly_int`,
  `irreducible_bfmwPoly_rat`, `not_isKSuperirreducible_two_bfmwPoly_rat`.
* Section 1 (Remark on scaling invariance): `isKSuperirreducible_comp_linear_iff`, `scalePoly`,
  `scalePoly_apply`, `isKSuperirreducible_scalePoly_iff`.
* Section 2 (Linear and quadratic obstructions): `not_isKSuperirreducible_two_linear_rat`,
  `not_isKSuperirreducible_two_linear_int`, `not_isKSuperirreducible_two_linear`,
  `not_isKSuperirreducible_two_quadratic`, `not_isKSuperirreducible_one_int_of_natDegree_eq_one`.
* Section 2 (Proposition 2.1 & $q(X)f(X) + X$ remark): `not_irreducible_comp_mul_add_X`,
  `exists_natDegree_eq_and_not_irreducible_comp`, `not_isKSuperirreducible_add_of_natDegree_eq`,
  `prop_degs1_2_counterexample_zero`, `prop_degs1_2_counterexample_one`.
* Section 6 (Definition 6.1): `IsWeaklyKSuperirreducible`, `isWeaklyKSuperirreducible_iff`,
  `isWeaklyKSuperirreducible_iff_of_one_le`, `IsKSuperirreducible.isWeaklyKSuperirreducible`.

## Formalization notes

* Section 1 (line 334 of arXiv:2409.16206v2) states that if $f$ is $2$-superirreducible over the
  fraction field $F$ of a domain $R$, then $f$ is also $2$-superirreducible over $R$. Over
  $\mathbb{Z}$, substituting a non-monic quadratic can introduce integer content: $(X^4 + 1) \circ
  (2X^2 + 1)$ is divisible by $2$ in $\mathbb{Z}[X]$
  (`not_isKSuperirreducible_two_X_pow_four_add_one_int`), whereas $X^4 + 1$ is
  $2$-superirreducible over $\mathbb{Q}$.
* Proposition 2.1 of arXiv:2409.16206v2 states that for any integral domain $R$, any polynomial
  $f \in R[X]$ of degree $n$, and any integer $k \ge 0$, $f$ is not $(n + k)$-superirreducible
  over $R$. Two boundary cases fail: when $n = 0$ (e.g., $f = 2 \in \mathbb{Z}[X]$), $f$ is
  irreducible and $f \circ g = 2$ remains irreducible for all $g$, so $f$ is
  $(0 + k)$-superirreducible for every $k \ge 0$ (`prop_degs1_2_counterexample_zero`); when
  $n = 1$ and $k = 0$ over a field (e.g., $f = X \in \mathbb{Q}[X]$), $f$ is
  $1$-superirreducible (`prop_degs1_2_counterexample_one`). Adding $1 \le n$ and $2 \le n + k$
  repairs the proposition (`not_isKSuperirreducible_add_of_natDegree_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16206

open Polynomial

section CoreDefinitions

/-- A polynomial `f` over a commutative ring `R` is `k`-superirreducible if `f` is irreducible
and for every non-constant polynomial `g` over `R` of degree at most `k`, the composition
`f.comp g` is irreducible. -/
def IsKSuperirreducible {R : Type*} [CommRing R] (k : ℕ) (f : R[X]) : Prop :=
  Irreducible f ∧
    ∀ g : R[X], 0 < g.degree → g.degree ≤ (k : WithBot ℕ) → Irreducible (f.comp g)

/-- Characterization of `k`-superirreducibility in terms of `natDegree`. -/
@[simp]
theorem isKSuperirreducible_iff {R : Type*} [CommRing R] (k : ℕ) (f : R[X]) :
    IsKSuperirreducible k f ↔
      Irreducible f ∧
        ∀ g : R[X], 0 < g.natDegree → g.natDegree ≤ k → Irreducible (f.comp g) := by
  simp only [IsKSuperirreducible, natDegree_pos_iff_degree_pos, natDegree_le_iff_degree_le]

/-- A `k`-superirreducible polynomial is irreducible. -/
theorem IsKSuperirreducible.irreducible {R : Type*} [CommRing R] {k : ℕ} {f : R[X]}
    (hf : IsKSuperirreducible k f) : Irreducible f :=
  hf.1

/-- If `f` is `k`-superirreducible and `g` is non-constant of degree at most `k`, then `f.comp g`
is irreducible. -/
theorem IsKSuperirreducible.comp {R : Type*} [CommRing R] {k : ℕ} {f g : R[X]}
    (hf : IsKSuperirreducible k f) (hg0 : 0 < g.degree) (hgk : g.degree ≤ (k : WithBot ℕ)) :
    Irreducible (f.comp g) :=
  hf.2 g hg0 hgk

/-- Monotonicity of `k`-superirreducibility in `k`: if `k ≤ m` and `f` is `m`-superirreducible,
then `f` is `k`-superirreducible. -/
theorem IsKSuperirreducible.mono {R : Type*} [CommRing R] {k m : ℕ} {f : R[X]}
    (hkm : k ≤ m) (hf : IsKSuperirreducible m f) : IsKSuperirreducible k f :=
  ⟨hf.1, fun g hg0 hgk => hf.2 g hg0 (hgk.trans (WithBot.coe_le_coe.mpr hkm))⟩

/-- Every irreducible polynomial is `0`-superirreducible. -/
theorem isKSuperirreducible_zero_iff {R : Type*} [CommRing R] (f : R[X]) :
    IsKSuperirreducible 0 f ↔ Irreducible f := by
  rw [isKSuperirreducible_iff]
  simp only [Nat.le_zero, and_iff_left_iff_imp]
  intro _ g hg0 hg_le
  omega

private theorem irreducible_comp_linear_iff {F : Type*} [Field F] (f : F[X])
    {a b : F} (ha : a ≠ 0) :
    Irreducible (f.comp (C a * X + C b)) ↔ Irreducible f := by
  have hinv : Invertible a := invertibleOfNonzero ha
  exact MulEquiv.irreducible_iff (f := (algEquivCMulXAddC a b).toMulEquiv)

/-- Over a field `F`, every irreducible polynomial `f : F[X]` is `1`-superirreducible. -/
theorem Irreducible.isKSuperirreducible_one {F : Type*} [Field F] {f : F[X]}
    (hf : Irreducible f) : IsKSuperirreducible 1 f := by
  rw [isKSuperirreducible_iff]
  refine ⟨hf, fun g hg0 hg1 => ?_⟩
  have hdeg : g.natDegree = 1 := by omega
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hdeg
  exact (irreducible_comp_linear_iff f ha).mpr hf

/-- A polynomial `f` over a commutative ring `R` is weakly `k`-superirreducible if `f` is
irreducible and `f.comp (C a * X ^ j + C b)` is irreducible for all `a, b : R` with `a ≠ 0`
and `1 ≤ j ≤ k`. -/
def IsWeaklyKSuperirreducible {R : Type*} [CommRing R] (k : ℕ) (f : R[X]) : Prop :=
  Irreducible f ∧
    ∀ (a b : R) (j : ℕ), a ≠ 0 → 1 ≤ j → j ≤ k → Irreducible (f.comp (C a * X ^ j + C b))

/-- Characterization of weak `k`-superirreducibility using `0 < j`. -/
@[simp]
theorem isWeaklyKSuperirreducible_iff {R : Type*} [CommRing R]
    (k : ℕ) (f : R[X]) :
    IsWeaklyKSuperirreducible k f ↔
      Irreducible f ∧
        ∀ (a b : R) (j : ℕ), a ≠ 0 → 0 < j → j ≤ k → Irreducible (f.comp (C a * X ^ j + C b)) :=
  Iff.rfl

/-- A weakly `k`-superirreducible polynomial is irreducible. -/
theorem IsWeaklyKSuperirreducible.irreducible {R : Type*} [CommRing R]
    {k : ℕ} {f : R[X]} (hf : IsWeaklyKSuperirreducible k f) : Irreducible f :=
  hf.1

/-- If `f` is weakly `k`-superirreducible, then `f.comp (C a * X ^ j + C b)` is irreducible for
any `a ≠ 0` and `1 ≤ j ≤ k`. -/
theorem IsWeaklyKSuperirreducible.comp_monomial {R : Type*} [CommRing R]
    {k : ℕ} {f : R[X]} (hf : IsWeaklyKSuperirreducible k f)
    {a b : R} {j : ℕ} (ha : a ≠ 0) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Irreducible (f.comp (C a * X ^ j + C b)) :=
  hf.2 a b j ha hj1 hjk

/-- Every `k`-superirreducible polynomial is weakly `k`-superirreducible. -/
theorem IsKSuperirreducible.isWeaklyKSuperirreducible {R : Type*} [CommRing R]
    {k : ℕ} {f : R[X]} (hf : IsKSuperirreducible k f) :
    IsWeaklyKSuperirreducible k f := by
  refine ⟨hf.1, fun a b j ha hj1 hjk => ?_⟩
  have hlt : (C b).degree < (C a * X ^ j).degree := by
    rw [degree_C_mul_X_pow j ha]
    exact degree_C_le.trans_lt (WithBot.coe_pos.mpr hj1)
  have hdeg : (C a * X ^ j + C b).degree = (j : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow j ha]
  exact hf.2 (C a * X ^ j + C b) (hdeg ▸ WithBot.coe_pos.mpr hj1)
    (hdeg ▸ WithBot.coe_le_coe.mpr hjk)

/-- When `1 ≤ k` over a nontrivial commutative ring `R`, `Irreducible f` in
`IsWeaklyKSuperirreducible k f` follows automatically from the monomial substitution condition
at `a = 1, b = 0, j = 1` (Definition 6.1). -/
theorem isWeaklyKSuperirreducible_iff_of_one_le {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) (f : R[X]) :
    IsWeaklyKSuperirreducible k f ↔
      ∀ (a b : R) (j : ℕ), a ≠ 0 → 1 ≤ j → j ≤ k →
        Irreducible (f.comp (C a * X ^ j + C b)) := by
  refine ⟨fun hf => hf.2, fun h => ⟨?_, h⟩⟩
  simpa using h 1 0 1 one_ne_zero le_rfl hk

end CoreDefinitions

section LinearAndScalingInvariance

private theorem isKSuperirreducible_C_mul_iff {R : Type*} [CommRing R]
    {k : ℕ} {f : R[X]} {u : R} (hu : IsUnit u) :
    IsKSuperirreducible k (C u * f) ↔ IsKSuperirreducible k f := by
  have hCu : IsUnit (C u) := isUnit_C.mpr hu
  simp only [isKSuperirreducible_iff, C_mul_comp]
  refine and_congr (associated_unit_mul_left f _ hCu).irreducible_iff ?_
  refine forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact (associated_unit_mul_left (f.comp g) _ hCu).irreducible_iff

/-- Over a field `F`, `k`-superirreducibility is invariant under composition with any
non-constant linear polynomial `C a * X + C b` (`a ≠ 0`). -/
theorem isKSuperirreducible_comp_linear_iff {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    {a b : F} (ha : a ≠ 0) :
    IsKSuperirreducible k (f.comp (C a * X + C b)) ↔ IsKSuperirreducible k f := by
  let L : F[X] := C a * X + C b
  let L' : F[X] := C a⁻¹ * (X - C b)
  have hLL' : L.comp L' = X := by
    simp [L, L', ← C_mul, ← mul_assoc, mul_inv_cancel₀ ha]
  have hdegL : L.natDegree = 1 := natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩
  have hdegL' : L'.natDegree = 1 := by
    have hL' : C a⁻¹ * X + C (-(a⁻¹ * b)) = L' := by
      simp only [L', mul_sub, ← C_mul, map_neg, sub_eq_add_neg]
    exact natDegree_eq_one.mpr ⟨a⁻¹, inv_ne_zero ha, -(a⁻¹ * b), hL'⟩
  simp only [isKSuperirreducible_iff]
  refine and_congr (irreducible_comp_linear_iff f ha) ⟨fun H h hh0 hhk => ?_, fun H g hg0 hgk => ?_⟩
  · have hcomp_deg : (L'.comp h).natDegree = h.natDegree := by
      rw [natDegree_comp, hdegL', one_mul]
    have hirr := H (L'.comp h) (hcomp_deg ▸ hh0) (hcomp_deg ▸ hhk)
    rwa [comp_assoc, ← comp_assoc L L' h, hLL', X_comp] at hirr
  · have hcomp_deg : (L.comp g).natDegree = g.natDegree := by
      rw [natDegree_comp, hdegL, one_mul]
    rw [comp_assoc]
    exact H (L.comp g) (hcomp_deg ▸ hg0) (hcomp_deg ▸ hgk)

/-- Rescaling of a polynomial `f : F[X]` by `a : F`, defined as
`a ^ f.natDegree * f(a⁻¹ * X)`. -/
def scalePoly {F : Type*} [Field F] (a : F) (f : F[X]) : F[X] :=
  C (a ^ f.natDegree) * f.comp (C a⁻¹ * X)

/-- Unfolding lemma for `scalePoly`. -/
@[simp]
theorem scalePoly_apply {F : Type*} [Field F] (a : F) (f : F[X]) :
    scalePoly a f = C (a ^ f.natDegree) * f.comp (C a⁻¹ * X) := by
  rfl

/-- Over a field `F`, `scalePoly a f` is `k`-superirreducible if and only if `f` is, for any
nonzero `a : F`. -/
theorem isKSuperirreducible_scalePoly_iff {F : Type*} [Field F] {k : ℕ} {f : F[X]}
    {a : F} (ha : a ≠ 0) :
    IsKSuperirreducible k (scalePoly a f) ↔ IsKSuperirreducible k f := by
  rw [scalePoly_apply, isKSuperirreducible_C_mul_iff (pow_ne_zero f.natDegree ha).isUnit]
  have hlin : C a⁻¹ * X = C a⁻¹ * X + C (0 : F) := by simp
  rw [hlin]
  exact isKSuperirreducible_comp_linear_iff (inv_ne_zero ha)

end LinearAndScalingInvariance

section BFMWExample

/-- The Bober--Fretwell--Martin--Wooley quartic `X^4 + X^2 + 2X + 3` over `ℚ`. -/
def bfmwPoly : ℚ[X] :=
  X ^ 4 + X ^ 2 + C 2 * X + C 3

/-- The Bober--Fretwell--Martin--Wooley quartic `X^4 + X^2 + 2X + 3` is irreducible over `ℤ`. -/
theorem irreducible_bfmwPoly_int :
    Irreducible (X ^ 4 + X ^ 2 + C 2 * X + C 3 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 4 + X ^ 2 + C 2 * X + C 3
  change Irreducible f
  have hf_le : f.natDegree ≤ 4 := by dsimp only [f]; compute_degree!
  have hf_c4 : f.coeff 4 = 1 := by simp [f, coeff_X]
  have hf_monic : f.Monic := monic_of_natDegree_le_of_coeff_eq_one 4 hf_le hf_c4
  have hf_deg : f.natDegree = 4 := le_antisymm hf_le (le_natDegree_of_ne_zero (by simp [hf_c4]))
  rw [irreducible_iff]
  refine ⟨fun hu => not_isUnit_of_natDegree_pos f (by omega) hu, fun p q hpq => ?_⟩
  have hp0 : p ≠ 0 := fun h => hf_monic.ne_zero (by simp [hpq, h])
  have hq0 : q ≠ 0 := fun h => hf_monic.ne_zero (by simp [hpq, h])
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hpq, hf_monic.leadingCoeff]
  wlog hp_monic : p.Monic generalizing p q
  · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hp_monic
    · have hmp : (-p).Monic := by simp [Monic, h1]
      have hmul : f = (-p) * (-q) := by rw [neg_mul_neg, hpq]
      simpa [IsUnit.neg_iff] using this (-p) (-q) hmul (neg_ne_zero.mpr hp0)
        (neg_ne_zero.mpr hq0) (by simp [h1, h2]) hmp
  have hq_monic : q.Monic := by simpa [Monic, hp_monic.leadingCoeff] using hlc
  wlog hp_le : p.natDegree ≤ q.natDegree generalizing p q
  · exact (this q p (hpq.trans (mul_comm p q)) hq0 hp0
      (mul_comm q.leadingCoeff p.leadingCoeff ▸ hlc) hq_monic hp_monic (by omega)).symm
  have hdeg_sum : p.natDegree + q.natDegree = 4 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hf_deg]
  rcases (by omega : p.natDegree = 0 ∨ p.natDegree = 1 ∨ p.natDegree = 2) with
    hp_deg | hp_deg | hp_deg
  · exact Or.inl (eq_one_of_monic_natDegree_zero hp_monic hp_deg ▸ isUnit_one)
  · exfalso
    let r : ℤ := -p.coeff 0
    have hp1 : p.coeff 1 = 1 := hp_deg ▸ hp_monic.coeff_natDegree
    have hp_lin : p = X - C r := by
      ext n
      obtain rfl | rfl | hn2 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
      · simp [r]
      · simp only [coeff_sub, coeff_X, coeff_C, hp1]
        norm_num
      · have h0 : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [h0, coeff_sub, coeff_X, coeff_C, ite_eq_right (by omega : 1 ≠ n),
          ite_eq_right (by omega : n ≠ 0), sub_self]
    have hroot : f.IsRoot r := dvd_iff_isRoot.mp ⟨q, hp_lin ▸ hpq⟩
    have heval : r ^ 4 + r ^ 2 + 2 * r + 3 = 0 := by
      simpa [f, IsRoot] using hroot
    nlinarith [sq_nonneg (r ^ 2), sq_nonneg (r + 1)]
  · exfalso
    have hq_deg : q.natDegree = 2 := by omega
    generalize ha_eq : p.coeff 1 = a
    generalize hb_eq : p.coeff 0 = b
    generalize hd_eq : q.coeff 1 = d
    generalize hc_eq : q.coeff 0 = c
    have hp2 : p.coeff 2 = 1 := hp_deg ▸ hp_monic.coeff_natDegree
    have hq2 : q.coeff 2 = 1 := hq_deg ▸ hq_monic.coeff_natDegree
    have hp_quad : p = X ^ 2 + C a * X + C b := by
      ext n
      obtain rfl | rfl | rfl | hn3 : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
      · simp [hb_eq]
      · simp only [ha_eq, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      · simp only [hp2, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      · have h0 : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [h0, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
          ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : 1 ≠ n),
          ite_eq_right (by omega : n ≠ 0), mul_zero, add_zero]
    have hq_quad : q = X ^ 2 + C d * X + C c := by
      ext n
      obtain rfl | rfl | rfl | hn3 : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
      · simp [hc_eq]
      · simp only [hd_eq, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      · simp only [hq2, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      · have h0 : q.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [h0, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
          ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : 1 ≠ n),
          ite_eq_right (by omega : n ≠ 0), mul_zero, add_zero]
    have hprod : p * q = X ^ 4 + C (a + d) * X ^ 3 + C (b + c + a * d) * X ^ 2 +
        C (a * c + d * b) * X + C (b * c) := by
      rw [hp_quad, hq_quad]
      simp only [map_add, map_mul]
      ring
    have hc3 := congr_arg (fun u : ℤ[X] => u.coeff 3) (hpq.trans hprod)
    have hc2 := congr_arg (fun u : ℤ[X] => u.coeff 2) (hpq.trans hprod)
    have hc0 := congr_arg (fun u : ℤ[X] => u.coeff 0) (hpq.trans hprod)
    simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc3 hc2 hc0
    norm_num at hc3 hc2 hc0
    have hd_neg : d = -a := by omega
    subst hd_neg
    have hsum : b + c = a * a + 1 := by ring_nf at hc2 ⊢; omega
    have hbc_pos : 1 ≤ b + c := by nlinarith
    have hb_pos : 1 ≤ b := by nlinarith
    have hc_pos : 1 ≤ c := by nlinarith
    have hb_le : b ≤ 3 := by nlinarith
    have ha_sq_ne : a * a ≠ 3 := by
      intro ha2
      have ha_bdd : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩
      rcases (by omega : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num at ha2
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl
    · exact ha_sq_ne (by omega)
    · omega
    · exact ha_sq_ne (by omega)

/-- The polynomial `X^4 + X^2 + 2X + 3` is irreducible over `ℚ`. -/
theorem irreducible_bfmwPoly_rat : Irreducible bfmwPoly := by
  have hprim : (X ^ 4 + X ^ 2 + C 2 * X + C 3 : ℤ[X]).IsPrimitive :=
    (monic_of_natDegree_le_of_coeff_eq_one 4 (by compute_degree!)
      (by simp [coeff_X])).isPrimitive
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
    irreducible_bfmwPoly_int
  have hmap : (X ^ 4 + X ^ 2 + C 2 * X + C 3 : ℤ[X]).map (Int.castRingHom ℚ) = bfmwPoly := by
    simp only [bfmwPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C]
    norm_num
  exact hmap ▸ hirr

/-- The polynomial `X^4 + X^2 + 2X + 3` is not `2`-superirreducible over `ℚ`, as substituting
`g(X) = -(1 / 2) * (X^2 + X + 3)` yields a product of two quartics over `ℚ`. -/
theorem not_isKSuperirreducible_two_bfmwPoly_rat : ¬ IsKSuperirreducible 2 bfmwPoly := by
  rw [isKSuperirreducible_iff]
  push Not
  intro _
  let g : ℚ[X] := C (-1 / 2 : ℚ) * (X ^ 2 + X + C 3)
  let q₁ : ℚ[X] := X ^ 4 + 2 * X ^ 3 + 7 * X ^ 2 + 2 * X + 9
  let q₂ : ℚ[X] := X ^ 4 + 2 * X ^ 3 + 7 * X ^ 2 + 10 * X + 13
  let p₁ : ℚ[X] := C (1 / 4 : ℚ) * q₁
  let p₂ : ℚ[X] := C (1 / 4 : ℚ) * q₂
  have hg_deg : g.natDegree = 2 :=
    le_antisymm (by dsimp only [g]; compute_degree!)
      (le_natDegree_of_ne_zero (by simp [g, coeff_X]))
  refine ⟨g, by omega, by omega, fun hirr => ?_⟩
  have h2g : 2 * g = -(X ^ 2 + X + 3) := by
    have h2c : (2 : ℚ[X]) * C (-1 / 2 : ℚ) = -1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    calc
      2 * g = (2 * C (-1 / 2 : ℚ)) * (X ^ 2 + X + C 3) := by
        simp only [g, mul_assoc]
      _ = -(X ^ 2 + X + 3) := by
        rw [h2c, neg_one_mul]
        rfl
  have h4c : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat C 4, ← C_mul]
    norm_num
  have h4p₁ : 4 * p₁ = q₁ := by
    rw [show p₁ = C (1 / 4 : ℚ) * q₁ from rfl, ← mul_assoc, h4c, one_mul]
  have h4p₂ : 4 * p₂ = q₂ := by
    rw [show p₂ = C (1 / 4 : ℚ) * q₂ from rfl, ← mul_assoc, h4c, one_mul]
  have h16 : (16 : ℚ[X]) * bfmwPoly.comp g = (16 : ℚ[X]) * (p₁ * p₂) := by
    have hcomp_eq : 16 * bfmwPoly.comp g =
        (2 * g) ^ 4 + 4 * (2 * g) ^ 2 + 16 * (2 * g) + 48 := by
      simp only [bfmwPoly, add_comp, mul_comp, pow_comp, C_comp, X_comp]
      change 16 * (g ^ 4 + g ^ 2 + 2 * g + 3) =
        (2 * g) ^ 4 + 4 * (2 * g) ^ 2 + 16 * (2 * g) + 48
      ring
    have hrhs : (16 : ℚ[X]) * (p₁ * p₂) = q₁ * q₂ := by
      calc
        (16 : ℚ[X]) * (p₁ * p₂) = (4 * p₁) * (4 * p₂) := by ring
        _ = q₁ * q₂ := by rw [h4p₁, h4p₂]
    rw [hcomp_eq, h2g, hrhs]
    dsimp only [q₁, q₂]
    ring
  have hcomp : bfmwPoly.comp g = p₁ * p₂ := mul_left_cancel₀ (by norm_num) h16
  have hp₁_deg : p₁.natDegree = 4 :=
    le_antisymm (by dsimp only [p₁, q₁]; compute_degree!)
      (le_natDegree_of_ne_zero (by simp [p₁, q₁, coeff_X]))
  have hp₂_deg : p₂.natDegree = 4 :=
    le_antisymm (by dsimp only [p₂, q₂]; compute_degree!)
      (le_natDegree_of_ne_zero (by simp [p₂, q₂, coeff_X]))
  rcases hirr.isUnit_or_isUnit hcomp with hu | hu
  · exact not_isUnit_of_natDegree_pos p₁ (by omega) hu
  · exact not_isUnit_of_natDegree_pos p₂ (by omega) hu

end BFMWExample

section LowDegreeObstructions

private theorem not_irreducible_of_dvd_of_natDegree_lt {R : Type*} [CommRing R] [IsDomain R]
    {p h : R[X]} (hh : h ≠ 0) (hdvd : p ∣ h) (hp0 : 0 < p.natDegree)
    (hph : p.natDegree < h.natDegree) : ¬ Irreducible h := by
  intro hirr
  obtain ⟨q, rfl⟩ := hdvd
  have hp_ne : p ≠ 0 := left_ne_zero_of_mul hh
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul hh
  have hdeg : p.natDegree + q.natDegree = (p * q).natDegree := (natDegree_mul hp_ne hq_ne).symm
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_of_natDegree_pos p hp0 hu
  · exact not_isUnit_of_natDegree_pos q (by omega) hu

private theorem dvd_comp_mul_add_X {R : Type*} [CommRing R] (f q : R[X]) :
    f ∣ f.comp (q * f + X) := by
  suffices h : ∀ p : R[X], f ∣ p.comp (q * f + X) - p by
    simpa using dvd_add (h f) dvd_rfl
  intro p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_comp]
    have hsplit : p₁.comp (q * f + X) + p₂.comp (q * f + X) - (p₁ + p₂) =
        (p₁.comp (q * f + X) - p₁) + (p₂.comp (q * f + X) - p₂) := by ring
    rw [hsplit]
    exact dvd_add ih₁ ih₂
  | monomial n a =>
    have hsub : (q * f + X) - X = q * f := by ring
    have hpow : q * f ∣ (q * f + X) ^ n - X ^ n := by
      have h := sub_dvd_pow_sub_pow (q * f + X) X n
      rwa [hsub] at h
    have hdvd : f ∣ (q * f + X) ^ n - X ^ n := (dvd_mul_left f q).trans hpow
    have hrew : (monomial n a).comp (q * f + X) - monomial n a =
        C a * ((q * f + X) ^ n - X ^ n) := by
      rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_sub]
    rw [hrew]
    exact dvd_mul_of_dvd_right hdvd (C a)

/-- No non-constant linear polynomial over `ℚ` is `2`-superirreducible. -/
theorem not_isKSuperirreducible_two_linear_rat {a b : ℚ} (ha : a ≠ 0) :
    ¬ IsKSuperirreducible 2 (C a * X + C b) := by
  rw [isKSuperirreducible_iff]
  push Not
  intro _
  let g : ℚ[X] := X ^ 2 - C (b / a)
  have hg_deg : g.natDegree = 2 :=
    le_antisymm (by dsimp only [g]; compute_degree!)
      (le_natDegree_of_ne_zero (by simp [g]))
  refine ⟨g, by omega, by omega, fun hirr => ?_⟩
  have hcomp : (C a * X + C b).comp g = (C a * X) * X := by
    simp only [g, add_comp, mul_comp, C_comp, X_comp, mul_sub, ← C_mul, mul_div_cancel₀ b ha]
    ring
  rcases hirr.isUnit_or_isUnit hcomp with hu | hu
  · exact not_isUnit_of_natDegree_pos (C a * X) (by simp [ha]) hu
  · exact not_isUnit_of_natDegree_pos X (by simp) hu

/-- No non-constant linear polynomial over `ℤ` is `2`-superirreducible. -/
theorem not_isKSuperirreducible_two_linear_int {a b : ℤ} (ha : a ≠ 0) :
    ¬ IsKSuperirreducible 2 (C a * X + C b) := by
  rw [isKSuperirreducible_iff]
  push Not
  intro _
  let g : ℤ[X] := C a * X ^ 2 + C (b + 1) * X
  have hg_deg : g.natDegree = 2 := by
    have hlt : (C (b + 1) * X).degree < (C a * X ^ 2).degree := by
      rw [degree_C_mul_X_pow 2 ha]
      exact (degree_C_mul_X_le _).trans_lt (by decide)
    exact natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt hlt).trans (degree_C_mul_X_pow 2 ha))
  refine ⟨g, by omega, by omega, fun hirr => ?_⟩
  have hcomp : (C a * X + C b).comp g = (C a * X + C b) * (C a * X + 1) := by
    simp only [g, add_comp, mul_comp, C_comp, X_comp, map_add, map_one]
    ring
  have hdeg1 : (C a * X + C b).natDegree = 1 := natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩
  have hdeg2 : (C a * X + 1 : ℤ[X]).natDegree = 1 :=
    natDegree_eq_one.mpr ⟨a, ha, 1, by simp⟩
  rcases hirr.isUnit_or_isUnit hcomp with hu | hu
  · exact not_isUnit_of_natDegree_pos _ (by omega) hu
  · exact not_isUnit_of_natDegree_pos _ (by omega) hu

/-- No degree `1` polynomial over `ℤ` is `1`-superirreducible. -/
theorem not_isKSuperirreducible_one_int_of_natDegree_eq_one {f : ℤ[X]} (hf : f.natDegree = 1) :
    ¬ IsKSuperirreducible 1 f := by
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp hf
  rw [isKSuperirreducible_iff]
  push Not
  intro _
  let p : ℕ := (a.natAbs + 1).minFac
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ a.natAbs + 1 := Nat.minFac_dvd (a.natAbs + 1)
  have hp_ndvd : ¬ p ∣ a.natAbs := by
    intro hdvd
    have hdvd1 : p ∣ 1 := by
      simpa using Nat.dvd_sub hp_dvd hdvd
    exact hp.not_dvd_one hdvd1
  have hcop : Nat.Coprime a.natAbs p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hgcd : (Int.gcd a (p : ℤ) : ℤ) = 1 := by
    have hg : Int.gcd a (p : ℤ) = Nat.gcd a.natAbs p := by
      simp [Int.gcd]
    rw [hg, hcop.gcd_eq_one, Nat.cast_one]
  have hbez : (p : ℤ) ∣ a * (-b * Int.gcdA a (p : ℤ)) + b := by
    refine ⟨b * Int.gcdB a (p : ℤ), ?_⟩
    have hab := Int.gcd_eq_gcd_ab a (p : ℤ)
    rw [hgcd] at hab
    calc
      a * (-b * Int.gcdA a (p : ℤ)) + b =
          -b * (a * Int.gcdA a (p : ℤ)) +
            b * (a * Int.gcdA a (p : ℤ) + (p : ℤ) * Int.gcdB a (p : ℤ)) := by
        rw [← hab, mul_one]
        ring
      _ = (p : ℤ) * (b * Int.gcdB a (p : ℤ)) := by ring
  obtain ⟨m, hm⟩ := hbez
  let c : ℤ := -b * Int.gcdA a (p : ℤ)
  let g : ℤ[X] := C (p : ℤ) * X + C c
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hg_deg : g.natDegree = 1 := natDegree_eq_one.mpr ⟨(p : ℤ), hp_ne, c, rfl⟩
  refine ⟨g, by omega, by omega, fun hirr => ?_⟩
  have hcomp : (C a * X + C b).comp g = C (p : ℤ) * (C a * X + C m) := by
    simp only [g, add_comp, mul_comp, C_comp, X_comp]
    have hc_eq : C (a * c + b) = C ((p : ℤ) * m) := congrArg C hm
    calc
      C a * (C (p : ℤ) * X + C c) + C b = C (p : ℤ) * (C a * X) + C (a * c + b) := by
        simp only [map_add, map_mul]
        ring
      _ = C (p : ℤ) * (C a * X) + C ((p : ℤ) * m) := by rw [hc_eq]
      _ = C (p : ℤ) * (C a * X + C m) := by
        simp only [map_mul]
        ring
  rcases hirr.isUnit_or_isUnit hcomp with hu | hu
  · rw [isUnit_C, Int.isUnit_iff] at hu
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · have hdegm : (C a * X + C m).natDegree = 1 := natDegree_eq_one.mpr ⟨a, ha, m, rfl⟩
    exact not_isUnit_of_natDegree_pos _ (by omega) hu

/-- Over any integral domain `R`, for any `f : R[X]` of degree `≥ 1` and any nonzero `q : R[X]`
with `2 ≤ f.natDegree + q.natDegree`, the polynomial `g = q * f + X` has degree
`f.natDegree + q.natDegree` and `f.comp g` is reducible over `R` (Section 2 prose). -/
theorem not_irreducible_comp_mul_add_X {R : Type*} [CommRing R] [IsDomain R]
    {f q : R[X]} (hf : 1 ≤ f.natDegree) (hq : q ≠ 0)
    (hfq : 2 ≤ f.natDegree + q.natDegree) :
    (q * f + X).natDegree = f.natDegree + q.natDegree ∧
      ¬ Irreducible (f.comp (q * f + X)) := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hqf_deg : (q * f).natDegree = q.natDegree + f.natDegree := natDegree_mul hq hf0
  have hlt : (X : R[X]).natDegree < (q * f).natDegree := by
    rw [natDegree_X, hqf_deg]
    omega
  have hg_deg : (q * f + X).natDegree = f.natDegree + q.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hqf_deg]
    omega
  refine ⟨hg_deg, ?_⟩
  have hcomp_deg : (f.comp (q * f + X)).natDegree =
      f.natDegree * (f.natDegree + q.natDegree) := by
    rw [natDegree_comp, hg_deg]
  have hcomp_ne : f.comp (q * f + X) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by nlinarith)
  have hdeg_lt : f.natDegree < (f.comp (q * f + X)).natDegree := by
    rw [hcomp_deg]
    nlinarith
  exact not_irreducible_of_dvd_of_natDegree_lt hcomp_ne (dvd_comp_mul_add_X f q)
    (by omega) hdeg_lt

/-- Over any integral domain `R`, for any polynomial `f : R[X]` of degree `≥ 1` and any
`m ≥ f.natDegree` with `2 ≤ m`, there exists `g : R[X]` of exact degree `m` such that `f.comp g`
is reducible over `R` (Section 2 prose). -/
theorem exists_natDegree_eq_and_not_irreducible_comp {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : 1 ≤ f.natDegree) {m : ℕ} (hfm : f.natDegree ≤ m) (hm2 : 2 ≤ m) :
    ∃ g : R[X], g.natDegree = m ∧ ¬ Irreducible (f.comp g) := by
  let k : ℕ := m - f.natDegree
  have hxk_ne : (X : R[X]) ^ k ≠ 0 := pow_ne_zero k X_ne_zero
  have hxk_deg : (X ^ k : R[X]).natDegree = k := natDegree_X_pow k
  obtain ⟨hg_deg, hnot⟩ :=
    not_irreducible_comp_mul_add_X hf hxk_ne (by rw [hxk_deg]; omega)
  exact ⟨X ^ k * f + X, by rw [hg_deg, hxk_deg]; omega, hnot⟩

/-- Over any integral domain `R`, a polynomial `f : R[X]` of degree `n ≥ 1` is not
`(n + k)`-superirreducible whenever `n + k ≥ 2`. -/
theorem not_isKSuperirreducible_add_of_natDegree_eq {R : Type*} [CommRing R] [IsDomain R]
    {n k : ℕ} {f : R[X]} (hf : f.natDegree = n) (hn : 1 ≤ n) (hnk : 2 ≤ n + k) :
    ¬ IsKSuperirreducible (n + k) f := by
  rw [isKSuperirreducible_iff]
  push Not
  intro _
  obtain ⟨g, hg_deg, hnot⟩ :=
    exists_natDegree_eq_and_not_irreducible_comp (hf ▸ hn) (m := n + k) (by omega) hnk
  exact ⟨g, by omega, by omega, hnot⟩

/-- Over any integral domain `R`, no linear polynomial `f : R[X]` of degree `1` is
`2`-superirreducible. -/
theorem not_isKSuperirreducible_two_linear {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.natDegree = 1) : ¬ IsKSuperirreducible 2 f :=
  not_isKSuperirreducible_add_of_natDegree_eq (n := 1) (k := 1) hf (by omega) (by omega)

/-- Over any integral domain `R`, no quadratic polynomial `f : R[X]` is `2`-superirreducible. -/
theorem not_isKSuperirreducible_two_quadratic {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.natDegree = 2) : ¬ IsKSuperirreducible 2 f :=
  not_isKSuperirreducible_add_of_natDegree_eq (n := 2) (k := 0) hf (by omega) (by omega)

/-- Boundary example at degree `0`: `C 2 : ℤ[X]` has degree `0` and is `(0 + k)`-superirreducible
for every `k : ℕ`. -/
theorem prop_degs1_2_counterexample_zero (k : ℕ) :
    (C 2 : ℤ[X]).natDegree = 0 ∧ IsKSuperirreducible (0 + k) (C 2 : ℤ[X]) := by
  refine ⟨natDegree_C 2, ?_⟩
  have hirr2 : Irreducible (2 : ℤ) := by
    refine ⟨by decide, fun {a b} hab => ?_⟩
    have hab_nat : a.natAbs * b.natAbs = 2 := by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs hab).symm
    have ha_nat : a.natAbs ≤ 2 := Nat.le_of_dvd (by decide) ⟨b.natAbs, hab_nat.symm⟩
    have ha_bdd : -2 ≤ a ∧ a ≤ 2 := ⟨by omega, by omega⟩
    rcases (by omega : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) with
      rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by rw [show b = -1 by omega]; decide)
    · exact Or.inl (by decide)
    · omega
    · exact Or.inl (by decide)
    · exact Or.inr (by rw [show b = 1 by omega]; decide)
  have hirrC2 : Irreducible (C 2 : ℤ[X]) := by
    rw [irreducible_iff]
    refine ⟨fun hu => hirr2.not_isUnit (isUnit_C.mp hu), fun {p q} hpq => ?_⟩
    have hne : (C 2 : ℤ[X]) ≠ 0 := C_ne_zero.mpr (by decide)
    have hp0 : p ≠ 0 := fun h => hne (by simp [hpq, h])
    have hq0 : q ≠ 0 := fun h => hne (by simp [hpq, h])
    have hdeg : p.natDegree + q.natDegree = 0 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, natDegree_C]
    have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hmul : (2 : ℤ) = p.coeff 0 * q.coeff 0 := by
      apply C_inj.mp
      rw [map_mul, ← hp_eq, ← hq_eq, hpq]
    rcases hirr2.isUnit_or_isUnit hmul with hu | hu
    · exact Or.inl (hp_eq ▸ isUnit_C.mpr hu)
    · exact Or.inr (hq_eq ▸ isUnit_C.mpr hu)
  rw [isKSuperirreducible_iff]
  refine ⟨hirrC2, fun g _ _ => ?_⟩
  simpa using hirrC2

/-- Boundary example at `n = 1, k = 0`: `X : ℚ[X]` has degree `1` and is
`(1 + 0)`-superirreducible. -/
theorem prop_degs1_2_counterexample_one :
    (X : ℚ[X]).natDegree = 1 ∧ IsKSuperirreducible (1 + 0) (X : ℚ[X]) :=
  ⟨natDegree_X, Irreducible.isKSuperirreducible_one irreducible_X⟩

end LowDegreeObstructions

section FractionFieldCounterexample

/-- Over `ℤ`, `X ^ 4 + 1` is not `2`-superirreducible because substituting `2 * X ^ 2 + 1`
introduces integer content `2`:
`(X ^ 4 + 1).comp (2 * X ^ 2 + 1) = 2 * (8 * X ^ 8 + 16 * X ^ 6 + 12 * X ^ 4 + 4 * X ^ 2 + 1)`. -/
theorem not_isKSuperirreducible_two_X_pow_four_add_one_int :
    ¬ IsKSuperirreducible 2 (X ^ 4 + 1 : ℤ[X]) := by
  intro h
  let g : ℤ[X] := C 2 * X ^ 2 + 1
  let Q : ℤ[X] := C 8 * X ^ 8 + C 16 * X ^ 6 + C 12 * X ^ 4 + C 4 * X ^ 2 + 1
  have hg_deg : g.natDegree = 2 := by
    refine le_antisymm (by dsimp only [g]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp only [g]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]; norm_num
  have hQ_deg : Q.natDegree = 8 := by
    refine le_antisymm (by dsimp only [Q]; compute_degree!) (le_natDegree_of_ne_zero ?_)
    dsimp only [Q]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]; norm_num
  have hcomp : (X ^ 4 + 1 : ℤ[X]).comp g = C 2 * Q := by
    refine Polynomial.funext fun x => ?_
    dsimp only [g, Q]
    simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  have hirr := ((isKSuperirreducible_iff 2 _).mp h).2 g (by omega) (by omega)
  rcases hirr.isUnit_or_isUnit hcomp with hu | hu
  · rw [isUnit_C, Int.isUnit_iff] at hu; omega
  · exact not_isUnit_of_natDegree_pos Q (by omega) hu

/-- Repaired fraction-field to `ℤ` transfer: if `f : ℤ[X]` has positive degree and
`f.map (Int.castRingHom ℚ)` is `k`-superirreducible over `ℚ`, then for any `g : ℤ[X]` with
`0 < g.natDegree ≤ k`, `f.comp g` is irreducible in `ℤ[X]` if and only if `f.comp g` is
primitive. -/
theorem irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat {k : ℕ} {f : ℤ[X]}
    (hf_pos : 0 < f.natDegree) (hsup : IsKSuperirreducible k (f.map (Int.castRingHom ℚ)))
    {g : ℤ[X]} (hg0 : 0 < g.natDegree) (hgk : g.natDegree ≤ k) :
    Irreducible (f.comp g) ↔ (f.comp g).IsPrimitive := by
  have hcomp_deg : (f.comp g).natDegree = f.natDegree * g.natDegree := natDegree_comp
  have hcomp_pos : 0 < (f.comp g).natDegree := by
    rw [hcomp_deg]
    exact Nat.mul_pos hf_pos hg0
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hgQ_deg : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective hinj g
  have hirrQ : Irreducible ((f.comp g).map (Int.castRingHom ℚ)) := by
    rw [Polynomial.map_comp]
    exact ((isKSuperirreducible_iff k _).mp hsup).2 _ (hgQ_deg ▸ hg0) (hgQ_deg ▸ hgk)
  exact ⟨fun hirr => hirr.isPrimitive hcomp_pos.ne',
    fun hprim => (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr hirrQ⟩

/-- Monic specialization of `irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat`:
if `f : ℤ[X]` is monic of positive degree and `k`-superirreducible over `ℚ`, then `f.comp g` is
irreducible in `ℤ[X]` for every monic `g : ℤ[X]` with `0 < g.natDegree ≤ k`. -/
theorem irreducible_int_comp_of_isKSuperirreducible_rat_of_monic {k : ℕ} {f : ℤ[X]}
    (hf_mon : f.Monic) (hf_pos : 0 < f.natDegree)
    (hsup : IsKSuperirreducible k (f.map (Int.castRingHom ℚ)))
    {g : ℤ[X]} (hg_mon : g.Monic) (hg0 : 0 < g.natDegree) (hgk : g.natDegree ≤ k) :
    Irreducible (f.comp g) :=
  (irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat hf_pos hsup hg0 hgk).mpr
    (hf_mon.comp hg_mon hg0.ne').isPrimitive

end FractionFieldCounterexample

end Papers.arxiv_2409_16206
