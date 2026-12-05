module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunwen Chi, Kangquan Li, Longjiang Qu,
   "Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions",
   arXiv:2401.17094, https://arxiv.org/abs/2401.17094. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_17094/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2401_17094.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# First Infinite Class of $3$-Homogeneous Rotatable Permutations of $\mathbb{F}_{2^m}^3$

This module formalizes the first infinite family of $3$-homogeneous rotatable permutations of
$\mathbb{F}_{2^m}^3$ ($m$ odd) from Section 3 of Chi, Li, and Qu (`arXiv:2401.17094v1`), proved
under standard Lean axioms. Over any finite field $F$ of characteristic $2$ with odd degree
$[F : \mathbb{F}_2]$, the rotatable cubic map
$$F(x, y, z) = (f(x, y, z),\, f(y, z, x),\, f(z, x, y)), \qquad
  f(x, y, z) = x^3 + y^3 + x^2 z + x y^2 + y z^2,$$
is a bijection on $F^3$ (`bijective_cubicClass1Map_of_odd_finrank`), and in particular on
`GaloisField 2 m ^ 3` and `Fin 3 → GaloisField 2 m` for every odd `m`
(`bijective_cubicClass1Map_galoisField`, `bijective_cubicClass1VecMap_galoisField`).

The proof follows the resultant-elimination and depressed-cubic strategy of the source paper:
1. Composing with the linear bijection $\phi(u, v, w) = (v + w, u + w, u + v + w)$ reduces
   bijectivity to unique solvability of the system
   $x^3 + y^3 = a$, $y^3 + z^3 = b$, $x y^2 + y z^2 + x^2 z = c$.
2. Sylvester resultant elimination of $x$ (`sylvesterResultant_cubicClass1_P1_P3`, Eq. (2.4)) and
   of $z$ (`sylvesterResultant_cubicClass1_G_P2`, Eq. (2.5)) produces the cubic equation
   $A Y^3 + B Y^2 + C Y + D = 0$ in $Y = y^3$.
3. When $A = 0$, factorization over odd-degree characteristic-$2$ fields reduces $(a, b, c)$ to
   three degenerate loci, each solved directly using injectivity of $u \mapsto u^3$.
4. When $A \neq 0$ and $A D + B C = 0$, either $A C + B^2 = 0$ (giving a unique triple root) or
   one of three cubic side conditions holds, where the spurious root of the shifted depressed
   cubic fails to satisfy the original system.
5. When $A \neq 0$ and $A D + B C \neq 0$, an explicit quadratic identity for the element
   $\alpha = \beta / (A (A D + B C))$ yields $\alpha^2 + \alpha = P^3 / Q^2$, which forces the
   depressed cubic $Y_1^3 + P Y_1 + Q = 0$ to have at most one root in $F$ because no element of an
   odd-degree finite field of characteristic $2$ satisfies $w^2 + w = 1$.

## Main declarations

- `Papers.arxiv_2401_17094.cubicClass1Component`: component polynomial
  $f(x, y, z) = x^3 + y^3 + x^2 z + x y^2 + y z^2$.
- `Papers.arxiv_2401_17094.cubicClass1Map`: rotatable map on $F \times F \times F$.
- `Papers.arxiv_2401_17094.cubicClass1VecMapOf`,
  `Papers.arxiv_2401_17094.cubicClass1VecMap`,
  `Papers.arxiv_2401_17094.isRotatable_cubicClass1VecMapOf`: rotatable map on `Fin 3 → F` and
  `Fin 3 → GaloisField 2 m`.
- `Papers.arxiv_2401_17094.cubicClass1P1Poly`, `Papers.arxiv_2401_17094.cubicClass1P3Poly`,
  `Papers.arxiv_2401_17094.cubicClass1GPoly`, `Papers.arxiv_2401_17094.cubicClass1P2Poly`,
  `Papers.arxiv_2401_17094.cubicClass1ResA`–`cubicClass1ResD`,
  `Papers.arxiv_2401_17094.sylvesterResultant_cubicClass1_P1_P3`,
  `Papers.arxiv_2401_17094.sylvesterResultant_cubicClass1_G_P2`: exact Sylvester resultant
  identities for Eqs. (2.4) and (2.5).
- `Papers.arxiv_2401_17094.bijective_cubicClass1Map_of_odd_finrank`: bijectivity for any finite
  characteristic-$2$ field of odd degree over $\mathbb{F}_2$.
- `Papers.arxiv_2401_17094.bijective_cubicClass1Map_galoisField`,
  `Papers.arxiv_2401_17094.bijective_cubicClass1VecMap_galoisField`: specializations to
  `GaloisField 2 m` for odd `m`.
- `Papers.arxiv_2401_17094.cubicClass1Perm`,
  `Papers.arxiv_2401_17094.cubicClass1GaloisPerm`,
  `Papers.arxiv_2401_17094.cubicClass1VecPerm`: bundled self-equivalences (`Equiv.Perm`).
- `Papers.arxiv_2401_17094.bijective_cubicClass1Map_galoisField_two_three`: concrete verification
  on `GaloisField 2 3`.

## Source correspondence

- `main.tex`, Section 3 (`\label{th-4}`, `arXiv:2401.17094v1`):
  - Component polynomial $f(x, y, z) = x^3 + y^3 + x^2 z + x y^2 + y z^2$ and rotatable map $F$:
    `cubicClass1Component`, `cubicClass1Map`, `cubicClass1VecMap`,
    `isRotatable_cubicClass1VecMapOf`.
  - Linear equivalence $\phi$ and system (2.1)–(2.3): `phiLin`, `phiLin_comp_cubicClass1Map`.
  - Sylvester resultant polynomials $g = R_x(P_1, P_3)$ and $h = R_z(g, P_2)$ (equations
    (2.4)–(2.5)): `sylvesterResultant_cubicClass1_P1_P3`, `sylvesterResultant_cubicClass1_G_P2`,
    `resultant_x_eq_zero`, `resultant_z_eq_zero`.
  - Cases $A = 0$, $A D + B C = 0$, and $A D + B C \neq 0$:
    `unique_of_resA_eq_zero`, `unique_of_resAD_add_resBC_eq_zero`,
    `unique_of_resAD_add_resBC_ne_zero`.
  - Main theorem: `bijective_cubicClass1Map_of_odd_finrank`,
    `bijective_cubicClass1Map_galoisField`, `bijective_cubicClass1VecMap_galoisField`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17094

open Polynomial

/-! ### 1. Component Polynomial, Rotatable Map, and Homogeneity -/

section Definitions

/-- The $3$-homogeneous component polynomial
$f(x, y, z) = x^3 + y^3 + x^2 z + x y^2 + y z^2$ defining the first infinite permutation class. -/
def cubicClass1Component {F : Type*} [Semiring F] (x y z : F) : F :=
  x ^ 3 + y ^ 3 + x ^ 2 * z + x * y ^ 2 + y * z ^ 2

/-- Definitional unfolding of `cubicClass1Component`. -/
@[simp]
theorem cubicClass1Component_def {F : Type*} [Semiring F] (x y z : F) :
    cubicClass1Component x y z = x ^ 3 + y ^ 3 + x ^ 2 * z + x * y ^ 2 + y * z ^ 2 :=
  rfl

/-- Evaluating `cubicClass1Component` at $(0, 0, 0)$ yields $0$. -/
theorem cubicClass1Component_zero {F : Type*} [Semiring F] :
    cubicClass1Component (0 : F) 0 0 = 0 := by
  simp

/-- `cubicClass1Component` is $3$-homogeneous: scaling all arguments by $c$ scales the output by
$c^3$. -/
theorem cubicClass1Component_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass1Component (c * x) (c * y) (c * z) = c ^ 3 * cubicClass1Component x y z := by
  simp only [cubicClass1Component_def]
  ring

/-- The rotatable polynomial map $F(x, y, z) = (f(x, y, z), f(y, z, x), f(z, x, y))$ on $F^3$,
where $f$ is `cubicClass1Component`. -/
def cubicClass1Map (F : Type*) [Semiring F] : F × F × F → F × F × F :=
  fun (x, y, z) ↦
    (cubicClass1Component x y z, cubicClass1Component y z x, cubicClass1Component z x y)

/-- Definitional unfolding of `cubicClass1Map`. -/
theorem cubicClass1Map_def (F : Type*) [Semiring F] :
    cubicClass1Map F = fun (x, y, z) ↦
      (cubicClass1Component x y z, cubicClass1Component y z x, cubicClass1Component z x y) :=
  rfl

/-- Pointwise evaluation of `cubicClass1Map`. -/
@[simp, grind =]
theorem cubicClass1Map_apply {F : Type*} [Semiring F] (x y z : F) :
    cubicClass1Map F (x, y, z) =
      (cubicClass1Component x y z, cubicClass1Component y z x, cubicClass1Component z x y) :=
  rfl

/-- `cubicClass1Map` fixes $(0, 0, 0)$. -/
theorem cubicClass1Map_zero (F : Type*) [Semiring F] :
    cubicClass1Map F (0, 0, 0) = (0, 0, 0) := by
  simp

/-- `cubicClass1Map` is $3$-homogeneous on $F^3$. -/
theorem cubicClass1Map_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass1Map F (c * x, c * y, c * z) =
      let p := cubicClass1Map F (x, y, z)
      (c ^ 3 * p.1, c ^ 3 * p.2.1, c ^ 3 * p.2.2) := by
  simp only [cubicClass1Map_apply, cubicClass1Component_smul]

/-- `cubicClass1Map` is rotatable: a cyclic shift of the input coordinates produces the cyclic
shift of the output coordinates. -/
theorem cubicClass1Map_rotatable {F : Type*} [Semiring F] (x y z : F) :
    cubicClass1Map F (y, z, x) =
      let p := cubicClass1Map F (x, y, z)
      (p.2.1, p.2.2, p.1) :=
  rfl

/-- Vector-space formulation of `cubicClass1Map` on `Fin 3 → F`. -/
def cubicClass1VecMapOf (F : Type*) [Semiring F] : (Fin 3 → F) → (Fin 3 → F) :=
  fun v ↦
    ![cubicClass1Component (v 0) (v 1) (v 2),
      cubicClass1Component (v 1) (v 2) (v 0),
      cubicClass1Component (v 2) (v 0) (v 1)]

/-- Definitional unfolding of `cubicClass1VecMapOf`. -/
theorem cubicClass1VecMapOf_def (F : Type*) [Semiring F] :
    cubicClass1VecMapOf F = fun v ↦
      ![cubicClass1Component (v 0) (v 1) (v 2),
        cubicClass1Component (v 1) (v 2) (v 0),
        cubicClass1Component (v 2) (v 0) (v 1)] :=
  rfl

/-- Pointwise evaluation of `cubicClass1VecMapOf`. -/
@[simp, grind =]
theorem cubicClass1VecMapOf_apply {F : Type*} [Semiring F] (v : Fin 3 → F) :
    cubicClass1VecMapOf F v =
      ![cubicClass1Component (v 0) (v 1) (v 2),
        cubicClass1Component (v 1) (v 2) (v 0),
        cubicClass1Component (v 2) (v 0) (v 1)] :=
  rfl

/-- `cubicClass1VecMapOf` is $3$-homogeneous on `Fin 3 → F`. -/
theorem cubicClass1VecMapOf_smul {F : Type*} [CommSemiring F] (c : F) (v : Fin 3 → F) :
    cubicClass1VecMapOf F (c • v) = c ^ 3 • cubicClass1VecMapOf F v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `cubicClass1VecMapOf` is rotatable on `Fin 3 → F`. -/
theorem isRotatable_cubicClass1VecMapOf (F : Type*) [Semiring F] :
    IsRotatable (cubicClass1VecMapOf F) := by
  have heq : cubicClass1VecMapOf F =
      (finThreeEquivProd F).symm ∘ rotatableTriple (cubicClass1Component (F := F)) ∘
        finThreeEquivProd F := by
    ext v i
    fin_cases i <;> rfl
  rw [heq]
  exact isRotatable_rotatableTriple (cubicClass1Component (F := F))

/-- Specialization of `cubicClass1VecMapOf` to $\mathbb{F}_{2^m}^3$ (`Fin 3 → GaloisField 2 m`). -/
noncomputable def cubicClass1VecMap (m : ℕ) :
    (Fin 3 → GaloisField 2 m) → (Fin 3 → GaloisField 2 m) :=
  cubicClass1VecMapOf (GaloisField 2 m)

/-- Definitional unfolding of `cubicClass1VecMap`. -/
theorem cubicClass1VecMap_def (m : ℕ) :
    cubicClass1VecMap m = cubicClass1VecMapOf (GaloisField 2 m) :=
  rfl

/-- Pointwise evaluation of `cubicClass1VecMap`. -/
@[simp, grind =]
theorem cubicClass1VecMap_apply (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    cubicClass1VecMap m v =
      ![cubicClass1Component (v 0) (v 1) (v 2),
        cubicClass1Component (v 1) (v 2) (v 0),
        cubicClass1Component (v 2) (v 0) (v 1)] :=
  rfl

/-- `cubicClass1VecMap` is $3$-homogeneous on `Fin 3 → GaloisField 2 m`. -/
theorem cubicClass1VecMap_smul (m : ℕ) (c : GaloisField 2 m) (v : Fin 3 → GaloisField 2 m) :
    cubicClass1VecMap m (c • v) = c ^ 3 • cubicClass1VecMap m v :=
  cubicClass1VecMapOf_smul c v

end Definitions

/-! ### 2. Odd-Degree Characteristic-$2$ Field Preliminaries -/

section CharTwoPrelims

private lemma pow_two_add_one_mod_three {k : ℕ} : 2 ^ (2 * k + 2) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by ring
    omega

private lemma pow_three_eq_one_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Module (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {u : F} (hu : u ^ 3 = 1) :
    u = 1 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  let d : ℕ := Module.finrank (ZMod 2) F
  have hcardF : Nat.card F = 2 ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_eq_fintype_card,
      ZMod.card]
  have hd_pos : 0 < d := hm.pos
  have h2d_ge : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    simpa using this
  let ux : Fˣ := Units.mk0 u hu0
  have hcard_u : Nat.card Fˣ = 2 ^ d - 1 := by rw [Nat.card_units, hcardF]
  have hux_ord : ux ^ (2 ^ d - 1) = 1 := by
    let _ := Fintype.ofFinite Fˣ
    rw [← hcard_u, Nat.card_eq_fintype_card, pow_card_eq_one]
  have hu_pow : u ^ (2 ^ d - 1) = 1 := by
    simpa [ux] using congrArg Units.val hux_ord
  rcases hm with ⟨k, hk⟩
  have hmod : 2 ^ (d + 1) % 3 = 1 := by
    rw [show d + 1 = 2 * k + 2 by omega]
    exact pow_two_add_one_mod_three
  have h2d1_pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd3 : 3 ∣ 2 ^ (d + 1) - 1 := by omega
  let q : ℕ := (2 ^ (d + 1) - 1) / 3
  have h3q : 3 * q = 2 * (2 ^ d - 1) + 1 := by
    have hpow_succ : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    omega
  calc
    u = (u ^ (2 ^ d - 1)) ^ 2 * u := by rw [hu_pow, one_pow, one_mul]
    _ = u ^ (2 * (2 ^ d - 1) + 1) := by rw [← pow_mul, ← pow_succ, mul_comm 2 (2 ^ d - 1)]
    _ = u ^ (3 * q) := by rw [h3q]
    _ = (u ^ 3) ^ q := by rw [pow_mul]
    _ = 1 := by rw [hu, one_pow]

private lemma pow_three_injective_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Module (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Injective (fun x : F ↦ x ^ 3) := by
  intro x y hxy
  dsimp only at hxy
  by_cases hy : y = 0
  · subst hy
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hxy
    by_contra hx
    exact pow_ne_zero 3 hx hxy
  · have hdiv : (x / y) ^ 3 = 1 := by
      rw [div_pow, hxy, div_self (pow_ne_zero 3 hy)]
    have h1 : x / y = 1 := pow_three_eq_one_of_odd_finrank hm hdiv
    exact eq_of_div_eq_one h1

private lemma charP_two_of_algebra {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

private lemma sq_add_mul_add_sq_eq_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {u v : F}
    (h : u ^ 2 + u * v + v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hcube : u ^ 3 = v ^ 3 := by
    have hid : u ^ 3 + v ^ 3 = (u + v) * (u ^ 2 + u * v + v ^ 2) := by grind [CharTwo.two_eq_zero]
    rw [h, mul_zero] at hid
    exact CharTwo.add_eq_zero.mp hid
  have huv : u = v := pow_three_injective_of_odd_finrank hm hcube
  subst huv
  have hu2 : u ^ 2 = 0 := by
    have h3 : u ^ 2 = u ^ 2 + u * u + u ^ 2 := by grind [CharTwo.two_eq_zero]
    rw [h3]; exact h
  have hu0 : u = 0 := sq_eq_zero_iff.mp hu2
  exact ⟨hu0, hu0⟩

private lemma no_artin_schreier_one_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {w : F} (hw : w ^ 2 + w = 1) :
    False := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hw3 : w ^ 3 = 1 := by
    have hid : w ^ 3 + 1 = (w + 1) * (w ^ 2 + w + 1) := by grind [CharTwo.two_eq_zero]
    have h0 : w ^ 2 + w + 1 = 0 := by rw [hw]; exact CharTwo.add_self_eq_zero 1
    rw [h0, mul_zero] at hid
    exact CharTwo.add_eq_zero.mp hid
  have hw1 : w = 1 := pow_three_eq_one_of_odd_finrank hm hw3
  subst hw1
  have h10 : (1 : F) = 0 := by
    have h2 : (1 : F) ^ 2 + 1 = 0 := by simpa using CharTwo.add_self_eq_zero (1 : F)
    rw [hw] at h2
    exact h2
  exact one_ne_zero h10

end CharTwoPrelims

/-! ### 3. Linear Reduction and Resultant Elimination -/

section ResultantElimination

private def phiLin (F : Type*) [AddCommMonoid F] : F × F × F → F × F × F :=
  fun (u, v, w) ↦ (v + w, u + w, u + v + w)

private lemma phiLin_bijective {F : Type*} [CommRing F] [CharP F 2] :
    Function.Bijective (phiLin F) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun (a, b, c) ↦ (a + c, b + c, a + b + c), ?_, ?_⟩
  · rintro ⟨u, v, w⟩
    simp only [phiLin, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind [CharTwo.two_eq_zero]
  · rintro ⟨a, b, c⟩
    simp only [phiLin, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind [CharTwo.two_eq_zero]

private lemma phiLin_comp_cubicClass1Map {F : Type*} [CommRing F] [CharP F 2] (x y z : F) :
    phiLin F (cubicClass1Map F (x, y, z)) =
      (x ^ 3 + y ^ 3, y ^ 3 + z ^ 3, x * y ^ 2 + y * z ^ 2 + x ^ 2 * z) := by
  simp only [phiLin, cubicClass1Map_apply, cubicClass1Component_def, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind [CharTwo.two_eq_zero]

/-- Leading cubic coefficient $A$ of the eliminated resultant $h = R_z(g, P_2)$ in $Y = y^3$. -/
def cubicClass1ResA {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 + a ^ 5 * b + a ^ 3 * b ^ 3 + a ^ 2 * b * c ^ 3 + a * b ^ 5 + a * b ^ 2 * c ^ 3 +
    b ^ 6 + c ^ 6

/-- Quadratic coefficient $B$ of the eliminated resultant $h = R_z(g, P_2)$ in $Y = y^3$. -/
def cubicClass1ResB {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b + a ^ 4 * b ^ 3 + a ^ 4 * c ^ 3 + a ^ 3 * b * c ^ 3 + a ^ 2 * b ^ 5 +
    a ^ 2 * b ^ 2 * c ^ 3 + a * b ^ 3 * c ^ 3 + a * c ^ 6 + b ^ 4 * c ^ 3 + b * c ^ 6

/-- Linear coefficient $C$ of the eliminated resultant $h = R_z(g, P_2)$ in $Y = y^3$. -/
def cubicClass1ResC {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b ^ 2 + a ^ 5 * b ^ 3 + a ^ 4 * b ^ 4 + a ^ 3 * b ^ 2 * c ^ 3 +
    a ^ 2 * b ^ 3 * c ^ 3 + a ^ 2 * c ^ 6 + b ^ 2 * c ^ 6

/-- Constant term $D$ of the eliminated resultant $h = R_z(g, P_2)$ in $Y = y^3$. -/
def cubicClass1ResD {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b ^ 3 + a ^ 4 * b ^ 2 * c ^ 3 + a ^ 2 * b * c ^ 6 + c ^ 9

private def resA {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 + a ^ 5 * b + a ^ 3 * b ^ 3 + a ^ 2 * b * c ^ 3 + a * b ^ 5 + a * b ^ 2 * c ^ 3 +
    b ^ 6 + c ^ 6

private def resB {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b + a ^ 4 * b ^ 3 + a ^ 4 * c ^ 3 + a ^ 3 * b * c ^ 3 + a ^ 2 * b ^ 5 +
    a ^ 2 * b ^ 2 * c ^ 3 + a * b ^ 3 * c ^ 3 + a * c ^ 6 + b ^ 4 * c ^ 3 + b * c ^ 6

private def resC {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b ^ 2 + a ^ 5 * b ^ 3 + a ^ 4 * b ^ 4 + a ^ 3 * b ^ 2 * c ^ 3 +
    a ^ 2 * b ^ 3 * c ^ 3 + a ^ 2 * c ^ 6 + b ^ 2 * c ^ 6

private def resD {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 6 * b ^ 3 + a ^ 4 * b ^ 2 * c ^ 3 + a ^ 2 * b * c ^ 6 + c ^ 9

/-- Univariate polynomial $P_1(X) = X^3 + y^3 + a \in F[X]$ in $x$ from Eq. (2.1). -/
noncomputable def cubicClass1P1Poly {F : Type*} [CommRing F] (y a : F) : F[X] :=
  X ^ 3 + C (y ^ 3 + a)

/-- Univariate polynomial $P_3(X) = z X^2 + y^2 X + (y z^2 + c) \in F[X]$ in $x$ from Eq. (2.3). -/
noncomputable def cubicClass1P3Poly {F : Type*} [CommRing F] (y z c : F) : F[X] :=
  C z * X ^ 2 + C (y ^ 2) * X + C (y * z ^ 2 + c)

/-- Eliminated polynomial $g(Z) = R_x(P_1, P_3) \in F[Z]$ in the variable $z$ from Eq. (2.4). -/
noncomputable def cubicClass1GPoly {F : Type*} [CommRing F] (y a c : F) : F[X] :=
  C (y ^ 3) * X ^ 6 + C (y ^ 2 * c) * X ^ 4 + C (y ^ 3 * a + a ^ 2) * X ^ 3 +
    C (y * c ^ 2) * X ^ 2 + C (y ^ 5 * c + y ^ 2 * a * c) * X + C (y ^ 9 + y ^ 6 * a + c ^ 3)

/-- Univariate polynomial $P_2(Z) = Z^3 + y^3 + b \in F[Z]$ in $z$ from Eq. (2.2). -/
noncomputable def cubicClass1P2Poly {F : Type*} [CommRing F] (y b : F) : F[X] :=
  X ^ 3 + C (y ^ 3 + b)

private def sylvCubicQuad {F : Type*} [CommRing F] (u q₂ q₁ q₀ : F) : Matrix (Fin 5) (Fin 5) F :=
  Matrix.of ![![1, 0, 0, u, 0], ![0, 1, 0, 0, u],
    ![q₂, q₁, q₀, 0, 0], ![0, q₂, q₁, q₀, 0], ![0, 0, q₂, q₁, q₀]]

private lemma sylvesterResultant_X_cube_add_C_quad {F : Type*} [CommRing F] [CharP F 2]
    (u q₂ q₁ q₀ : F) :
    sylvesterResultant 3 2 (X ^ 3 + C u) (C q₂ * X ^ 2 + C q₁ * X + C q₀) =
      q₀ ^ 3 + q₁ ^ 3 * u + q₂ ^ 3 * u ^ 2 + q₀ * q₁ * q₂ * u := by
  have hc0 : (Fin.castAdd 3 (0 : Fin 2) : Fin 5) = 0 := rfl
  have hc1 : (Fin.castAdd 3 (1 : Fin 2) : Fin 5) = 1 := rfl
  have hn0 : (Fin.natAdd 2 (0 : Fin 3) : Fin 5) = 2 := rfl
  have hn1 : (Fin.natAdd 2 (1 : Fin 3) : Fin 5) = 3 := rfl
  have hn2 : (Fin.natAdd 2 (2 : Fin 3) : Fin 5) = 4 := rfl
  have hmat : sylvesterMatrix 3 2 (X ^ 3 + C u) (C q₂ * X ^ 2 + C q₁ * X + C q₀) =
      sylvCubicQuad u q₂ q₁ q₀ := by
    ext i j
    refine Fin.addCases (fun i₀ ↦ ?_) (fun i₀ ↦ ?_) i
    · rw [sylvesterMatrix_castAdd]
      fin_cases i₀ <;> fin_cases j <;> simp [sylvCubicQuad, hc0, hc1]
    · rw [sylvesterMatrix_natAdd]
      fin_cases i₀ <;> fin_cases j <;> simp [sylvCubicQuad, hn0, hn1, hn2]
  rw [sylvesterResultant_def, hmat, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [sylvCubicQuad, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four,
    ← CharTwo.add_eq_zero]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod]
  norm_num

/-- Exact Sylvester resultant identity (`Eq. (2.4)`): in characteristic $2$, the formal-degree
$(3, 2)$ Sylvester resultant $R_x(P_1, P_3)$ equals $g(y, z, a, c)$. -/
theorem sylvesterResultant_cubicClass1_P1_P3 {F : Type*} [CommRing F] [CharP F 2]
    (y z a c : F) :
    sylvesterResultant 3 2 (cubicClass1P1Poly y a) (cubicClass1P3Poly y z c) =
      y ^ 9 + y ^ 6 * a + y ^ 5 * z * c + y ^ 3 * z ^ 6 + y ^ 3 * z ^ 3 * a + y ^ 2 * z ^ 4 * c +
        y ^ 2 * z * a * c + y * z ^ 2 * c ^ 2 + z ^ 3 * a ^ 2 + c ^ 3 := by
  rw [cubicClass1P1Poly, cubicClass1P3Poly, sylvesterResultant_X_cube_add_C_quad]
  grind [CharTwo.two_eq_zero]

private lemma natDegree_cubic_le_three {F : Type*} [CommRing F] (c₃ c₁ c₀ : F) :
    (C c₃ * X ^ 3 + C c₁ * X + C c₀ : F[X]).natDegree ≤ 3 := by
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ (by rw [Polynomial.natDegree_C]; decide))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le c₃ (X ^ 3)).trans (Polynomial.natDegree_X_pow_le 3)
  · exact (Polynomial.natDegree_C_mul_le c₁ X).trans (Polynomial.natDegree_X_le.trans (by decide))

private lemma natDegree_quad_le_two {F : Type*} [CommRing F] (q₂ q₁ q₀ : F) :
    (C q₂ * X ^ 2 + C q₁ * X + C q₀ : F[X]).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ (by rw [Polynomial.natDegree_C]; decide))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le q₂ (X ^ 2)).trans (Polynomial.natDegree_X_pow_le 2)
  · exact (Polynomial.natDegree_C_mul_le q₁ X).trans (Polynomial.natDegree_X_le.trans (by decide))

/-- Exact Sylvester resultant identity (`Eq. (2.5)`): in characteristic $2$, the formal-degree
$(6, 3)$ Sylvester resultant $R_z(g, P_2)$ equals $A y^9 + B y^6 + C y^3 + D$. -/
theorem sylvesterResultant_cubicClass1_G_P2 {F : Type*} [CommRing F] [CharP F 2]
    (y a b c : F) :
    sylvesterResultant 6 3 (cubicClass1GPoly y a c) (cubicClass1P2Poly y b) =
      cubicClass1ResA a b c * (y ^ 3) ^ 3 + cubicClass1ResB a b c * (y ^ 3) ^ 2 +
        cubicClass1ResC a b c * (y ^ 3) + cubicClass1ResD a b c := by
  let q₀ : F := (a ^ 2 + a * b + b ^ 2) * y ^ 3 + a ^ 2 * b + c ^ 3
  let q₁ : F := (a + b) * y ^ 2 * c
  let q₂ : F := y * c ^ 2
  let qPoly : F[X] := C q₂ * X ^ 2 + C q₁ * X + C q₀
  let mPoly : F[X] := C (y ^ 3) * X ^ 3 + C (y ^ 2 * c) * X +
    C (y ^ 6 + y ^ 3 * b + y ^ 3 * a + a ^ 2)
  have hdiv : cubicClass1GPoly y a c = qPoly + cubicClass1P2Poly y b * mPoly := by
    simp only [cubicClass1GPoly, cubicClass1P2Poly, qPoly, mPoly, q₀, q₁, q₂,
      map_add, map_mul, map_pow]
    grind [CharTwo.two_eq_zero]
  have hm_deg : mPoly.natDegree + 3 ≤ 6 := by
    dsimp only [mPoly]
    have h := natDegree_cubic_le_three (y ^ 3) (y ^ 2 * c) (y ^ 6 + y ^ 3 * b + y ^ 3 * a + a ^ 2)
    omega
  have hp2_deg : (cubicClass1P2Poly y b).natDegree ≤ 3 := by
    dsimp only [cubicClass1P2Poly]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le 3) (by rw [Polynomial.natDegree_C]; decide))
  have hq_deg : qPoly.natDegree ≤ 2 := natDegree_quad_le_two q₂ q₁ q₀
  have hp2_c3 : (cubicClass1P2Poly y b).coeff 3 = 1 := by
    simp only [cubicClass1P2Poly, coeff_add, coeff_X_pow, coeff_C, ↓reduceIte,
      OfNat.ofNat_ne_zero, add_zero]
  have hneg1 : (-1 : F) = 1 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc (-1 : F) = 1 - 2 := by ring
      _ = 1 := by rw [h2, sub_zero]
  rw [sylvesterResultant_eq_resultant_of_charP_two, hdiv,
    Polynomial.resultant_add_mul_left qPoly (cubicClass1P2Poly y b) mPoly 6 3 hm_deg hp2_deg]
  have hstep {k : ℕ} (hk : 2 ≤ k) :
      Polynomial.resultant qPoly (cubicClass1P2Poly y b) (k + 1) 3 =
        Polynomial.resultant qPoly (cubicClass1P2Poly y b) k 3 := by
    rw [Polynomial.resultant_succ_left_deg qPoly (cubicClass1P2Poly y b) k 3 (hq_deg.trans hk),
      hp2_c3, hneg1, one_pow, one_mul, one_mul]
  rw [hstep (by decide : 2 ≤ 5), hstep (by decide : 2 ≤ 4), hstep (by decide : 2 ≤ 3),
    hstep (by decide : 2 ≤ 2), Polynomial.resultant_comm, hneg1, one_pow, one_mul,
    ← sylvesterResultant_eq_resultant_of_charP_two]
  dsimp [cubicClass1P2Poly, qPoly]
  rw [sylvesterResultant_X_cube_add_C_quad]
  simp only [q₀, q₁, q₂, cubicClass1ResA, cubicClass1ResB, cubicClass1ResC, cubicClass1ResD]
  grind [CharTwo.two_eq_zero]

private lemma resultant_x_eq_zero {F : Type*} [CommRing F] [CharP F 2]
    {x y z a c : F} (h1 : x ^ 3 + y ^ 3 = a) (h3 : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c) :
    y ^ 9 + y ^ 6 * a + y ^ 5 * z * c + y ^ 3 * z ^ 6 + y ^ 3 * z ^ 3 * a + y ^ 2 * z ^ 4 * c +
      y ^ 2 * z * a * c + y * z ^ 2 * c ^ 2 + z ^ 3 * a ^ 2 + c ^ 3 = 0 := by
  have hu : x ^ 3 = y ^ 3 + a := by rw [← h1]; grind [CharTwo.two_eq_zero]
  have hv : x ^ 2 * z + x * y ^ 2 = y * z ^ 2 + c := by rw [← h3]; grind [CharTwo.two_eq_zero]
  have hcube : (x ^ 2 * z + x * y ^ 2) ^ 3 =
      (x ^ 3) ^ 2 * z ^ 3 + x ^ 3 * y ^ 6 + x ^ 3 * y ^ 2 * z * (x ^ 2 * z + x * y ^ 2) := by
    grind [CharTwo.two_eq_zero]
  rw [hu, hv] at hcube
  have hsub : (y * z ^ 2 + c) ^ 3 +
      ((y ^ 3 + a) ^ 2 * z ^ 3 + (y ^ 3 + a) * y ^ 6 +
        (y ^ 3 + a) * y ^ 2 * z * (y * z ^ 2 + c)) = 0 :=
    CharTwo.add_eq_zero.mpr hcube
  have hid :
      y ^ 9 + y ^ 6 * a + y ^ 5 * z * c + y ^ 3 * z ^ 6 + y ^ 3 * z ^ 3 * a + y ^ 2 * z ^ 4 * c +
        y ^ 2 * z * a * c + y * z ^ 2 * c ^ 2 + z ^ 3 * a ^ 2 + c ^ 3 =
      (y * z ^ 2 + c) ^ 3 +
        ((y ^ 3 + a) ^ 2 * z ^ 3 + (y ^ 3 + a) * y ^ 6 +
          (y ^ 3 + a) * y ^ 2 * z * (y * z ^ 2 + c)) := by
    grind [CharTwo.two_eq_zero]
  rw [hid]
  exact hsub

private lemma resultant_z_eq_zero {F : Type*} [CommRing F] [CharP F 2]
    {x y z a b c : F} (h1 : x ^ 3 + y ^ 3 = a) (h2_eq : y ^ 3 + z ^ 3 = b)
    (h3 : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c) :
    resA a b c * (y ^ 3) ^ 3 + resB a b c * (y ^ 3) ^ 2 +
      resC a b c * (y ^ 3) + resD a b c = 0 := by
  have hg := resultant_x_eq_zero h1 h3
  have hz3 : z ^ 3 = y ^ 3 + b := by rw [← h2_eq]; grind [CharTwo.two_eq_zero]
  let q0 : F := (a ^ 2 + a * b + b ^ 2) * y ^ 3 + a ^ 2 * b + c ^ 3
  let q1 : F := (a + b) * y ^ 2 * c
  let q2 : F := y * c ^ 2
  have hq : q0 + q1 * z + q2 * z ^ 2 = 0 := by
    have hq_id : q0 + q1 * z + q2 * z ^ 2 =
        (y ^ 9 + y ^ 6 * a + y ^ 5 * z * c + y ^ 3 * z ^ 6 + y ^ 3 * z ^ 3 * a +
          y ^ 2 * z ^ 4 * c + y ^ 2 * z * a * c + y * z ^ 2 * c ^ 2 + z ^ 3 * a ^ 2 + c ^ 3) +
        (z ^ 3 + y ^ 3 + b) * (y ^ 3 * z ^ 3 + y ^ 6 + y ^ 3 * b + y ^ 3 * a + a ^ 2 +
          y ^ 2 * z * c) := by
      dsimp only [q0, q1, q2]
      grind [CharTwo.two_eq_zero]
    have hzb : z ^ 3 + y ^ 3 + b = 0 := by rw [hz3]; grind [CharTwo.two_eq_zero]
    rw [hq_id, hg, hzb, zero_mul, add_zero]
  have hpoly :
      q0 ^ 3 + q1 ^ 3 * (y ^ 3 + b) + q2 ^ 3 * (y ^ 3 + b) ^ 2 + q0 * q1 * q2 * (y ^ 3 + b) =
        resA a b c * (y ^ 3) ^ 3 + resB a b c * (y ^ 3) ^ 2 +
          resC a b c * (y ^ 3) + resD a b c := by
    simp only [q0, q1, q2, resA, resB, resC, resD]
    grind [CharTwo.two_eq_zero]
  rw [← hpoly]
  let p0 : F := y ^ 3 + b
  have hz_cube : z ^ 3 = p0 := hz3
  have hz4 : z ^ 4 = p0 * z := by rw [show z ^ 4 = z ^ 3 * z by ring, hz_cube]
  have hmul :
      (q0 + q1 * z + q2 * z ^ 2) *
        ((q0 ^ 2 + q1 * q2 * p0) + (q0 * q1 + q2 ^ 2 * p0) * z + (q1 ^ 2 + q0 * q2) * z ^ 2) =
      q0 ^ 3 + q1 ^ 3 * p0 + q2 ^ 3 * p0 ^ 2 + q0 * q1 * q2 * p0 := by
    calc
      (q0 + q1 * z + q2 * z ^ 2) *
          ((q0 ^ 2 + q1 * q2 * p0) + (q0 * q1 + q2 ^ 2 * p0) * z + (q1 ^ 2 + q0 * q2) * z ^ 2)
          = q0 ^ 3 + q0 * q1 * q2 * p0 + (q1 ^ 3 + q2 ^ 3 * p0) * z ^ 3 +
            (q0 * q2 ^ 2 + q1 ^ 2 * q2) * (p0 * z + z ^ 4) := by
          grind [CharTwo.two_eq_zero]
      _ = q0 ^ 3 + q1 ^ 3 * p0 + q2 ^ 3 * p0 ^ 2 + q0 * q1 * q2 * p0 := by
          rw [hz_cube, hz4, CharTwo.add_self_eq_zero, mul_zero, add_zero]
          ring
  rw [← hmul, hq, zero_mul]

end ResultantElimination

/-! ### 4. Uniqueness Analysis for the Eliminated System -/

section UniquenessAnalysis

private lemma resA_factorization {F : Type*} [CommRing F] [CharP F 2] (a b c : F) :
    resA a b c =
      ((a + c) ^ 2 + (a + c) * b + b ^ 2) *
      ((b + c) ^ 2 + (b + c) * a + a ^ 2) *
      ((a + b) ^ 2 + (a + b) * (a + c) + (a + c) ^ 2) := by
  simp only [resA]
  grind [CharTwo.two_eq_zero]

private lemma resA_eq_zero_cases {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {a b c : F}
    (hA : resA a b c = 0) :
    (b = 0 ∧ a = c) ∨ (a = 0 ∧ b = c) ∨ (a = b ∧ a = c) := by
  have _ : CharP F 2 := charP_two_of_algebra
  rw [resA_factorization, mul_eq_zero, mul_eq_zero] at hA
  rcases hA with (h1 | h1) | h1
  · obtain ⟨hac, hb⟩ := sq_add_mul_add_sq_eq_zero hm h1
    exact Or.inl ⟨hb, CharTwo.add_eq_zero.mp hac⟩
  · obtain ⟨hbc, ha⟩ := sq_add_mul_add_sq_eq_zero hm h1
    exact Or.inr (Or.inl ⟨ha, CharTwo.add_eq_zero.mp hbc⟩)
  · obtain ⟨hab, hac⟩ := sq_add_mul_add_sq_eq_zero hm h1
    exact Or.inr (Or.inr ⟨CharTwo.add_eq_zero.mp hab, CharTwo.add_eq_zero.mp hac⟩)

private lemma unique_of_resA_eq_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {a b c : F}
    (hA : resA a b c = 0) {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hx₁ : x₁ ^ 3 + y₁ ^ 3 = a) (hy₁ : y₁ ^ 3 + z₁ ^ 3 = b)
    (hz₁ : x₁ * y₁ ^ 2 + y₁ * z₁ ^ 2 + x₁ ^ 2 * z₁ = c)
    (hx₂ : x₂ ^ 3 + y₂ ^ 3 = a) (hy₂ : y₂ ^ 3 + z₂ ^ 3 = b)
    (hz₂ : x₂ * y₂ ^ 2 + y₂ * z₂ ^ 2 + x₂ ^ 2 * z₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hinj := pow_three_injective_of_odd_finrank hm
  rcases resA_eq_zero_cases hm hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have solve : ∀ {x y z : F}, x ^ 3 + y ^ 3 = a → y ^ 3 + z ^ 3 = 0 →
        x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = a → x = 0 ∧ y ^ 3 = a ∧ z = y := by
      intro x y z hx hy hz
      have hyz : y = z := hinj (show y ^ 3 = z ^ 3 from CharTwo.add_eq_zero.mp hy)
      subst hyz
      have hxy : (x + y) ^ 3 = y ^ 3 := by
        have hid : (x + y) ^ 3 + y ^ 3 = (x * y ^ 2 + y * y ^ 2 + x ^ 2 * y) + (x ^ 3 + y ^ 3) := by
          grind [CharTwo.two_eq_zero]
        rw [hz, hx, CharTwo.add_self_eq_zero] at hid
        exact CharTwo.add_eq_zero.mp hid
      have hx0 : x = 0 := by
        have hxy' : x + y = y := hinj hxy
        linear_combination hxy'
      subst hx0
      exact ⟨rfl, by simpa using hx, rfl⟩
    obtain ⟨hx₁0, hy₁a, hz₁y⟩ := solve hx₁ hy₁ hz₁
    obtain ⟨hx₂0, hy₂a, hz₂y⟩ := solve hx₂ hy₂ hz₂
    have hy : y₁ = y₂ := hinj (hy₁a.trans hy₂a.symm)
    exact ⟨hx₁0.trans hx₂0.symm, hy, hz₁y.trans (hy.trans hz₂y.symm)⟩
  · have solve : ∀ {x y z : F}, x ^ 3 + y ^ 3 = 0 → y ^ 3 + z ^ 3 = b →
        x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = b → z = 0 ∧ y ^ 3 = b ∧ x = y := by
      intro x y z hx hy hz
      have hxy : x = y := hinj (show x ^ 3 = y ^ 3 from CharTwo.add_eq_zero.mp hx)
      rw [hxy] at hz
      have hyz : (y + z) ^ 3 = y ^ 3 := by
        have hid : (y + z) ^ 3 + y ^ 3 = (y * y ^ 2 + y * z ^ 2 + y ^ 2 * z) + (y ^ 3 + z ^ 3) := by
          grind [CharTwo.two_eq_zero]
        rw [hz, hy, CharTwo.add_self_eq_zero] at hid
        exact CharTwo.add_eq_zero.mp hid
      have hz0 : z = 0 := by
        have hyz' : y + z = y := hinj hyz
        linear_combination hyz'
      subst hz0
      exact ⟨rfl, by simpa using hy, hxy⟩
    obtain ⟨hz₁0, hy₁b, hx₁y⟩ := solve hx₁ hy₁ hz₁
    obtain ⟨hz₂0, hy₂b, hx₂y⟩ := solve hx₂ hy₂ hz₂
    have hy : y₁ = y₂ := hinj (hy₁b.trans hy₂b.symm)
    exact ⟨hx₁y.trans (hy.trans hx₂y.symm), hy, hz₁0.trans hz₂0.symm⟩
  · have solve : ∀ {x y z : F}, x ^ 3 + y ^ 3 = a → y ^ 3 + z ^ 3 = a →
        x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = a → y = 0 ∧ x ^ 3 = a ∧ z = x := by
      intro x y z hx hy hz
      have hxz : x = z := hinj (show x ^ 3 = z ^ 3 by
        rw [← CharTwo.add_eq_zero]
        have hsum : x ^ 3 + z ^ 3 = (x ^ 3 + y ^ 3) + (y ^ 3 + z ^ 3) := by
          grind [CharTwo.two_eq_zero]
        rw [hsum, hx, hy, CharTwo.add_self_eq_zero])
      subst hxz
      have hxy : (x + y) ^ 3 = x ^ 3 := by
        have hid : (x + y) ^ 3 + x ^ 3 = (x * y ^ 2 + y * x ^ 2 + x ^ 2 * x) + (x ^ 3 + y ^ 3) := by
          grind [CharTwo.two_eq_zero]
        rw [hz, hx, CharTwo.add_self_eq_zero] at hid
        exact CharTwo.add_eq_zero.mp hid
      have hy0 : y = 0 := by
        have hxy' : x + y = x := hinj hxy
        linear_combination hxy'
      subst hy0
      exact ⟨rfl, by simpa using hx, rfl⟩
    obtain ⟨hy₁0, hx₁a, hz₁x⟩ := solve hx₁ hy₁ hz₁
    obtain ⟨hy₂0, hx₂a, hz₂x⟩ := solve hx₂ hy₂ hz₂
    have hx : x₁ = x₂ := hinj (hx₁a.trans hx₂a.symm)
    exact ⟨hx, hy₁0.trans hy₂0.symm, hz₁x.trans (hx.trans hz₂x.symm)⟩

private lemma depressed_cubic_eq {F : Type*} [Field F] [CharP F 2] {a b c y : F}
    (hA : resA a b c ≠ 0)
    (hres : resA a b c * (y ^ 3) ^ 3 + resB a b c * (y ^ 3) ^ 2 +
      resC a b c * (y ^ 3) + resD a b c = 0) :
    let A := resA a b c
    let B := resB a b c
    let C := resC a b c
    let D := resD a b c
    let Y₁ := y ^ 3 + A⁻¹ * B
    Y₁ ^ 3 + A⁻¹ ^ 2 * (A * C + B ^ 2) * Y₁ + A⁻¹ ^ 2 * (A * D + B * C) = 0 := by
  dsimp only
  have hmul : (resA a b c)⁻¹ * (resA a b c * (y ^ 3) ^ 3 + resB a b c * (y ^ 3) ^ 2 +
      resC a b c * (y ^ 3) + resD a b c) = 0 := by rw [hres, mul_zero]
  have hid :
      (y ^ 3 + (resA a b c)⁻¹ * resB a b c) ^ 3 +
        (resA a b c)⁻¹ ^ 2 * (resA a b c * resC a b c + resB a b c ^ 2) *
          (y ^ 3 + (resA a b c)⁻¹ * resB a b c) +
        (resA a b c)⁻¹ ^ 2 * (resA a b c * resD a b c + resB a b c * resC a b c) =
      (resA a b c)⁻¹ * (resA a b c * (y ^ 3) ^ 3 + resB a b c * (y ^ 3) ^ 2 +
        resC a b c * (y ^ 3) + resD a b c) := by
    field_simp [hA]
    grind [CharTwo.two_eq_zero]
  rw [hid]
  exact hmul

private lemma resAD_add_resBC_factorization {F : Type*} [CommRing F] [CharP F 2] (a b c : F) :
    resA a b c * resD a b c + resB a b c * resC a b c =
      c ^ 3 * (a * b ^ 2 + c ^ 3) * (a ^ 2 * b + b ^ 3 + c ^ 3) *
        (a ^ 2 * b + a * b ^ 2 + c ^ 3) * (a ^ 3 + a ^ 2 * b + c ^ 3) := by
  simp only [resA, resB, resC, resD]
  grind [CharTwo.two_eq_zero]

private lemma resAC_add_resB_sq_factorization {F : Type*} [CommRing F] [CharP F 2] (a b c : F) :
    resA a b c * resC a b c + resB a b c ^ 2 =
      a * b * c ^ 3 * (a + b) * (a ^ 2 + a * b + b ^ 2) *
        (a ^ 2 * b + a * b ^ 2 + c ^ 3) * (a ^ 3 + a * b ^ 2 + b ^ 3 + c ^ 3) := by
  simp only [resA, resB, resC]
  grind [CharTwo.two_eq_zero]

private lemma system_no_solution_case_ii {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y z a b c : F}
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hab0 : a + b ≠ 0) (hrel : c ^ 3 = a * b ^ 2)
    (hx : x ^ 3 + y ^ 3 = a) (hy : y ^ 3 + z ^ 3 = b)
    (hz : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c)
    (hy3 : y ^ 3 = a * b / (a + b)) : False := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hinj := pow_three_injective_of_odd_finrank hm
  have hx3 : x ^ 3 = a ^ 2 / (a + b) := by
    rw [show x ^ 3 = a + y ^ 3 by rw [← hx]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [hab0]
    grind [CharTwo.two_eq_zero]
  have hz3 : z ^ 3 = b ^ 2 / (a + b) := by
    rw [show z ^ 3 = b + y ^ 3 by rw [← hy]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [hab0]
    grind [CharTwo.two_eq_zero]
  have ht1 : x * y ^ 2 = a * c / (a + b) := by
    apply hinj
    dsimp only
    rw [show (x * y ^ 2) ^ 3 = x ^ 3 * (y ^ 3) ^ 2 by ring, hx3, hy3]
    field_simp [hab0]
    rw [hrel]
  have ht2 : y * z ^ 2 = b * c / (a + b) := by
    apply hinj
    dsimp only
    rw [show (y * z ^ 2) ^ 3 = y ^ 3 * (z ^ 3) ^ 2 by ring, hy3, hz3]
    field_simp [hab0]
    rw [hrel]
    ring
  have ht3 : x ^ 2 * z = a * c / (a + b) := by
    apply hinj
    dsimp only
    rw [show (x ^ 2 * z) ^ 3 = (x ^ 3) ^ 2 * z ^ 3 by ring, hx3, hz3]
    field_simp [hab0]
    rw [hrel]
  have hsum : a * c / (a + b) + b * c / (a + b) + a * c / (a + b) = c := by
    rw [ht1, ht2, ht3] at hz
    exact hz
  have hac : a * c = 0 := by
    have hmul : (a + b) * (a * c / (a + b) + b * c / (a + b) + a * c / (a + b)) =
        (a + b) * c := congrArg ((a + b) * ·) hsum
    have hmul' : a * c + b * c + a * c = (a + b) * c := by
      simpa [mul_add, mul_div_cancel₀ _ hab0] using hmul
    have hzero : a * c = (a * c + b * c + a * c) + (a + b) * c := by grind [CharTwo.two_eq_zero]
    rw [hzero, hmul', CharTwo.add_self_eq_zero]
  exact mul_ne_zero ha0 hc0 hac

private lemma system_no_solution_case_iii {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y z a b c : F}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hrel : c ^ 3 = a ^ 2 * b + b ^ 3)
    (hx : x ^ 3 + y ^ 3 = a) (hy : y ^ 3 + z ^ 3 = b)
    (hz : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c)
    (hy3 : y ^ 3 = b ^ 2 / a) : False := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hinj := pow_three_injective_of_odd_finrank hm
  have hrel' : c ^ 3 = b * (a + b) ^ 2 := by rw [hrel]; grind [CharTwo.two_eq_zero]
  have hx3 : x ^ 3 = (a + b) ^ 2 / a := by
    rw [show x ^ 3 = a + y ^ 3 by rw [← hx]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [ha0]
    grind [CharTwo.two_eq_zero]
  have hz3 : z ^ 3 = b * (a + b) / a := by
    rw [show z ^ 3 = b + y ^ 3 by rw [← hy]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [ha0]
  have ht1 : x * y ^ 2 = b * c / a := by
    apply hinj
    dsimp only
    rw [show (x * y ^ 2) ^ 3 = x ^ 3 * (y ^ 3) ^ 2 by ring, hx3, hy3]
    field_simp [ha0]
    rw [hrel']
  have ht2 : y * z ^ 2 = b * c / a := by
    apply hinj
    dsimp only
    rw [show (y * z ^ 2) ^ 3 = y ^ 3 * (z ^ 3) ^ 2 by ring, hy3, hz3]
    field_simp [ha0]
    rw [hrel']
  have ht3 : x ^ 2 * z = (a + b) * c / a := by
    apply hinj
    dsimp only
    rw [show (x ^ 2 * z) ^ 3 = (x ^ 3) ^ 2 * z ^ 3 by ring, hx3, hz3]
    field_simp [ha0]
    rw [hrel']
    ring
  have hsum : b * c / a + b * c / a + (a + b) * c / a = c := by
    rw [ht1, ht2, ht3] at hz
    exact hz
  have hbc : b * c = 0 := by
    have hmul : a * (b * c / a + b * c / a + (a + b) * c / a) = a * c := congrArg (a * ·) hsum
    have hmul' : b * c + b * c + (a + b) * c = a * c := by
      simpa [mul_add, mul_div_cancel₀ _ ha0] using hmul
    have hzero : b * c = (b * c + b * c + (a + b) * c) + a * c := by grind [CharTwo.two_eq_zero]
    rw [hzero, hmul', CharTwo.add_self_eq_zero]
  exact mul_ne_zero hb0 hc0 hbc

private lemma system_no_solution_case_v {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y z a b c : F}
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hab0 : a + b ≠ 0) (hrel : c ^ 3 = a ^ 3 + a ^ 2 * b)
    (hx : x ^ 3 + y ^ 3 = a) (hy : y ^ 3 + z ^ 3 = b)
    (hz : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c)
    (hy3 : y ^ 3 = a ^ 2 / b) : False := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hinj := pow_three_injective_of_odd_finrank hm
  have hrel' : c ^ 3 = a ^ 2 * (a + b) := by rw [hrel]; ring
  have hx3 : x ^ 3 = a * (a + b) / b := by
    rw [show x ^ 3 = a + y ^ 3 by rw [← hx]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [hb0]
    ring
  have hz3 : z ^ 3 = (a + b) ^ 2 / b := by
    rw [show z ^ 3 = b + y ^ 3 by rw [← hy]; grind [CharTwo.two_eq_zero], hy3]
    field_simp [hb0]
    grind [CharTwo.two_eq_zero]
  have ht1 : x * y ^ 2 = a * c / b := by
    apply hinj
    dsimp only
    rw [show (x * y ^ 2) ^ 3 = x ^ 3 * (y ^ 3) ^ 2 by ring, hx3, hy3]
    field_simp [hb0]
    rw [hrel']
    ring
  have ht2 : y * z ^ 2 = (a + b) * c / b := by
    apply hinj
    dsimp only
    rw [show (y * z ^ 2) ^ 3 = y ^ 3 * (z ^ 3) ^ 2 by ring, hy3, hz3]
    field_simp [hb0]
    rw [hrel']
  have ht3 : x ^ 2 * z = (a + b) * c / b := by
    apply hinj
    dsimp only
    rw [show (x ^ 2 * z) ^ 3 = (x ^ 3) ^ 2 * z ^ 3 by ring, hx3, hz3]
    field_simp [hb0]
    rw [hrel']
  have hsum : a * c / b + (a + b) * c / b + (a + b) * c / b = c := by
    rw [ht1, ht2, ht3] at hz
    exact hz
  have habc : (a + b) * c = 0 := by
    have hmul : b * (a * c / b + (a + b) * c / b + (a + b) * c / b) = b * c :=
      congrArg (b * ·) hsum
    have hmul' : a * c + (a + b) * c + (a + b) * c = b * c := by
      simpa [mul_add, mul_div_cancel₀ _ hb0] using hmul
    have hzero : (a + b) * c = (a * c + (a + b) * c + (a + b) * c) + b * c := by
      grind [CharTwo.two_eq_zero]
    rw [hzero, hmul', CharTwo.add_self_eq_zero]
  exact mul_ne_zero hab0 hc0 habc

private lemma y_pow_three_eq_of_resAD_add_resBC_eq_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y z a b c : F}
    (hA : resA a b c ≠ 0) (hADBC : resA a b c * resD a b c + resB a b c * resC a b c = 0)
    (hx : x ^ 3 + y ^ 3 = a) (hy : y ^ 3 + z ^ 3 = b)
    (hz : x * y ^ 2 + y * z ^ 2 + x ^ 2 * z = c) :
    y ^ 3 = (resA a b c)⁻¹ * resB a b c := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hres := resultant_z_eq_zero hx hy hz
  have hdep := depressed_cubic_eq hA hres
  dsimp only at hdep
  rw [hADBC, mul_zero, add_zero] at hdep
  set Y₁ : F := y ^ 3 + (resA a b c)⁻¹ * resB a b c
  have hfac : Y₁ * (Y₁ ^ 2 + (resA a b c)⁻¹ ^ 2 * (resA a b c * resC a b c + resB a b c ^ 2)) = 0 :=
    by rw [← hdep]; ring
  rw [mul_eq_zero] at hfac
  rcases hfac with hY₁ | hquad
  · exact CharTwo.add_eq_zero.mp hY₁
  · by_cases hACB : resA a b c * resC a b c + resB a b c ^ 2 = 0
    · rw [hACB, mul_zero, add_zero] at hquad
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hquad)
    · exfalso
      have hACB_fac := hACB
      rw [resAC_add_resB_sq_factorization] at hACB_fac
      have ha0 : a ≠ 0 := by intro h; apply hACB_fac; simp [h]
      have hb0 : b ≠ 0 := by intro h; apply hACB_fac; simp [h]
      have hc0 : c ≠ 0 := by intro h; apply hACB_fac; simp [h]
      have hab0 : a + b ≠ 0 := by intro h; apply hACB_fac; simp [h]
      have hfac40 : a ^ 2 * b + a * b ^ 2 + c ^ 3 ≠ 0 := by intro h; apply hACB_fac; simp [h]
      have hYsq : resA a b c * (y ^ 3) ^ 2 = resC a b c := by
        have hYsq' : (resA a b c * y ^ 3 + resB a b c) ^ 2 =
            resA a b c * resC a b c + resB a b c ^ 2 := by
          have hmul := congrArg (resA a b c ^ 2 * ·) hquad
          have hlhs : resA a b c ^ 2 *
              (Y₁ ^ 2 + (resA a b c)⁻¹ ^ 2 * (resA a b c * resC a b c + resB a b c ^ 2)) =
              (resA a b c * y ^ 3 + resB a b c) ^ 2 +
                (resA a b c * resC a b c + resB a b c ^ 2) := by
            simp only [Y₁]
            field_simp [hA]
          rw [hlhs, mul_zero] at hmul
          exact CharTwo.add_eq_zero.mp hmul
        have hsq_exp : (resA a b c * y ^ 3 + resB a b c) ^ 2 =
            resA a b c ^ 2 * (y ^ 3) ^ 2 + resB a b c ^ 2 := by
          rw [add_sq, mul_pow]; simp [CharTwo.two_eq_zero]
        rw [hsq_exp] at hYsq'
        apply mul_left_cancel₀ hA
        have hdiff : resA a b c ^ 2 * (y ^ 3) ^ 2 + resA a b c * resC a b c =
            (resA a b c ^ 2 * (y ^ 3) ^ 2 + resB a b c ^ 2) +
              (resA a b c * resC a b c + resB a b c ^ 2) := by grind [CharTwo.two_eq_zero]
        rw [hYsq', CharTwo.add_self_eq_zero] at hdiff
        have heq := CharTwo.add_eq_zero.mp hdiff
        linear_combination heq
      rw [resAD_add_resBC_factorization] at hADBC
      simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0)] at hADBC
      rcases hADBC with (((hc0' | hrel) | hrel) | hrel) | hrel
      · exact hc0 hc0'
      · have hrel' : c ^ 3 = a * b ^ 2 := (CharTwo.add_eq_zero.mp hrel).symm
        have hc6 : c ^ 6 = a ^ 2 * b ^ 4 := by
          rw [show c ^ 6 = (c ^ 3) ^ 2 by ring, hrel']; ring
        have hAC : resA a b c * (a * b) ^ 2 = resC a b c * (a + b) ^ 2 := by
          simp only [resA, resC, hrel', hc6]
          grind [CharTwo.two_eq_zero]
        have hsq_eq : (y ^ 3 * (a + b)) ^ 2 = (a * b) ^ 2 := by
          apply mul_left_cancel₀ hA
          calc
            resA a b c * (y ^ 3 * (a + b)) ^ 2 = resA a b c * (y ^ 3) ^ 2 * (a + b) ^ 2 := by ring
            _ = resC a b c * (a + b) ^ 2 := by rw [hYsq]
            _ = resA a b c * (a * b) ^ 2 := hAC.symm
        have hy_prod : y ^ 3 * (a + b) = a * b := by
          have hsq0 : (y ^ 3 * (a + b) + a * b) ^ 2 = 0 := by
            have hid : (y ^ 3 * (a + b) + a * b) ^ 2 = (y ^ 3 * (a + b)) ^ 2 + (a * b) ^ 2 := by
              grind [CharTwo.two_eq_zero]
            rw [hid, hsq_eq]
            exact CharTwo.add_self_eq_zero _
          exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        exact system_no_solution_case_ii hm ha0 hc0 hab0 hrel' hx hy hz
          (eq_div_of_mul_eq hab0 hy_prod)
      · have hrel' : c ^ 3 = a ^ 2 * b + b ^ 3 := by
          rw [← CharTwo.add_eq_zero, ← hrel]
          grind [CharTwo.two_eq_zero]
        have hc6 : c ^ 6 = (a ^ 2 * b + b ^ 3) ^ 2 := by
          rw [show c ^ 6 = (c ^ 3) ^ 2 by ring, hrel']
        have hAC : resA a b c * (b ^ 2) ^ 2 = resC a b c * a ^ 2 := by
          simp only [resA, resC, hrel', hc6]
          grind [CharTwo.two_eq_zero]
        have hsq_eq : (y ^ 3 * a) ^ 2 = (b ^ 2) ^ 2 := by
          apply mul_left_cancel₀ hA
          calc
            resA a b c * (y ^ 3 * a) ^ 2 = resA a b c * (y ^ 3) ^ 2 * a ^ 2 := by ring
            _ = resC a b c * a ^ 2 := by rw [hYsq]
            _ = resA a b c * (b ^ 2) ^ 2 := hAC.symm
        have hy_prod : y ^ 3 * a = b ^ 2 := by
          have hsq0 : (y ^ 3 * a + b ^ 2) ^ 2 = 0 := by
            have hid : (y ^ 3 * a + b ^ 2) ^ 2 = (y ^ 3 * a) ^ 2 + (b ^ 2) ^ 2 := by
              grind [CharTwo.two_eq_zero]
            rw [hid, hsq_eq]
            exact CharTwo.add_self_eq_zero _
          exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        exact system_no_solution_case_iii hm ha0 hb0 hc0 hrel' hx hy hz
          (eq_div_of_mul_eq ha0 hy_prod)
      · exact hfac40 hrel
      · have hrel' : c ^ 3 = a ^ 3 + a ^ 2 * b := by
          rw [← CharTwo.add_eq_zero, ← hrel]
          grind [CharTwo.two_eq_zero]
        have hc6 : c ^ 6 = (a ^ 3 + a ^ 2 * b) ^ 2 := by
          rw [show c ^ 6 = (c ^ 3) ^ 2 by ring, hrel']
        have hAC : resA a b c * (a ^ 2) ^ 2 = resC a b c * b ^ 2 := by
          simp only [resA, resC, hrel', hc6]
          grind [CharTwo.two_eq_zero]
        have hsq_eq : (y ^ 3 * b) ^ 2 = (a ^ 2) ^ 2 := by
          apply mul_left_cancel₀ hA
          calc
            resA a b c * (y ^ 3 * b) ^ 2 = resA a b c * (y ^ 3) ^ 2 * b ^ 2 := by ring
            _ = resC a b c * b ^ 2 := by rw [hYsq]
            _ = resA a b c * (a ^ 2) ^ 2 := hAC.symm
        have hy_prod : y ^ 3 * b = a ^ 2 := by
          have hsq0 : (y ^ 3 * b + a ^ 2) ^ 2 = 0 := by
            have hid : (y ^ 3 * b + a ^ 2) ^ 2 = (y ^ 3 * b) ^ 2 + (a ^ 2) ^ 2 := by
              grind [CharTwo.two_eq_zero]
            rw [hid, hsq_eq]
            exact CharTwo.add_self_eq_zero _
          exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        exact system_no_solution_case_v hm hb0 hc0 hab0 hrel' hx hy hz
          (eq_div_of_mul_eq hb0 hy_prod)

private lemma unique_of_resAD_add_resBC_eq_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {a b c : F}
    (hA : resA a b c ≠ 0) (hADBC : resA a b c * resD a b c + resB a b c * resC a b c = 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hx₁ : x₁ ^ 3 + y₁ ^ 3 = a) (hy₁ : y₁ ^ 3 + z₁ ^ 3 = b)
    (hz₁ : x₁ * y₁ ^ 2 + y₁ * z₁ ^ 2 + x₁ ^ 2 * z₁ = c)
    (hx₂ : x₂ ^ 3 + y₂ ^ 3 = a) (hy₂ : y₂ ^ 3 + z₂ ^ 3 = b)
    (hz₂ : x₂ * y₂ ^ 2 + y₂ * z₂ ^ 2 + x₂ ^ 2 * z₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have hinj := pow_three_injective_of_odd_finrank hm
  have hy₁_eq := y_pow_three_eq_of_resAD_add_resBC_eq_zero hm hA hADBC hx₁ hy₁ hz₁
  have hy₂_eq := y_pow_three_eq_of_resAD_add_resBC_eq_zero hm hA hADBC hx₂ hy₂ hz₂
  have hy3 : y₁ ^ 3 = y₂ ^ 3 := hy₁_eq.trans hy₂_eq.symm
  have hy_eq : y₁ = y₂ := hinj hy3
  have hx_eq : x₁ = x₂ := hinj (by linear_combination hx₁ - hx₂ - hy3)
  have hz_eq : z₁ = z₂ := hinj (by linear_combination hy₁ - hy₂ - hy3)
  exact ⟨hx_eq, hy_eq, hz_eq⟩

private lemma beta_factor_identity {F : Type*} [CommRing F] [CharP F 2] (a b c : F) :
    let M := a * b * (a + b) * (a ^ 2 + a * b + b ^ 2)
    let E := a ^ 3 + a * b ^ 2 + b ^ 3 + c ^ 3
    let R := a ^ 2 * b + a * b ^ 2 + c ^ 3
    M ^ 3 + resA a b c * (a * b ^ 2 + c ^ 3) * (a ^ 2 * b + b ^ 3 + c ^ 3) *
      (a ^ 3 + a ^ 2 * b + c ^ 3) = c ^ 3 * R * E ^ 3 := by
  dsimp only
  simp only [resA]
  grind [CharTwo.two_eq_zero]

private lemma beta_quadratic_identity {F : Type*} [CommRing F] [CharP F 2] (a b c : F) :
    let β := a ^ 3 * b ^ 3 * (a + b) ^ 3 * (a ^ 2 + a * b + b ^ 2) ^ 3 *
      c ^ 3 * (a ^ 2 * b + a * b ^ 2 + c ^ 3)
    β ^ 2 + resA a b c * (resA a b c * resD a b c + resB a b c * resC a b c) * β =
      (resA a b c * resC a b c + resB a b c ^ 2) ^ 3 := by
  dsimp only
  let M : F := a * b * (a + b) * (a ^ 2 + a * b + b ^ 2)
  let E : F := a ^ 3 + a * b ^ 2 + b ^ 3 + c ^ 3
  let R : F := a ^ 2 * b + a * b ^ 2 + c ^ 3
  have hβ : a ^ 3 * b ^ 3 * (a + b) ^ 3 * (a ^ 2 + a * b + b ^ 2) ^ 3 * c ^ 3 * R =
      M ^ 3 * c ^ 3 * R := by
    simp only [M]; ring
  have hADBC := resAD_add_resBC_factorization a b c
  have hACB := resAC_add_resB_sq_factorization a b c
  have hACB' : resA a b c * resC a b c + resB a b c ^ 2 = M * c ^ 3 * R * E := by
    rw [hACB]; simp only [M, R, E]; ring
  have hfac := beta_factor_identity a b c
  dsimp only at hfac
  rw [hβ, hADBC, hACB']
  have hmul := congrArg (M ^ 3 * c ^ 6 * R ^ 2 * ·) hfac
  calc
    (M ^ 3 * c ^ 3 * R) ^ 2 +
        resA a b c * (c ^ 3 * (a * b ^ 2 + c ^ 3) * (a ^ 2 * b + b ^ 3 + c ^ 3) * R *
          (a ^ 3 + a ^ 2 * b + c ^ 3)) * (M ^ 3 * c ^ 3 * R)
        = M ^ 3 * c ^ 6 * R ^ 2 *
          (M ^ 3 + resA a b c * (a * b ^ 2 + c ^ 3) * (a ^ 2 * b + b ^ 3 + c ^ 3) *
            (a ^ 3 + a ^ 2 * b + c ^ 3)) := by ring
    _ = M ^ 3 * c ^ 6 * R ^ 2 * (c ^ 3 * R * E ^ 3) := hmul
    _ = (M * c ^ 3 * R * E) ^ 3 := by ring

private lemma depressed_cubic_at_most_one_root {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {P Q α : F} (hQ : Q ≠ 0)
    (hα : α ^ 2 + α = P ^ 3 / Q ^ 2) {r₁ r₂ : F}
    (hr₁ : r₁ ^ 3 + P * r₁ + Q = 0) (hr₂ : r₂ ^ 3 + P * r₂ + Q = 0) :
    r₁ = r₂ := by
  have _ : CharP F 2 := charP_two_of_algebra
  by_contra hne
  have hsum : r₁ + r₂ ≠ 0 := by
    intro h0
    exact hne (CharTwo.add_eq_zero.mp h0)
  have hP : P = r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
    have hdiff : (r₁ + r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + P) = 0 := by
      have hid : (r₁ + r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + P) =
          (r₁ ^ 3 + P * r₁ + Q) + (r₂ ^ 3 + P * r₂ + Q) := by grind [CharTwo.two_eq_zero]
      rw [hid, hr₁, hr₂, add_zero]
    rcases mul_eq_zero.mp hdiff with h0 | h1
    · exact absurd h0 hsum
    · exact (CharTwo.add_eq_zero.mp h1).symm
  have hQ_eq : Q = r₁ * r₂ * (r₁ + r₂) := by
    have hid : Q + r₁ * r₂ * (r₁ + r₂) =
        (r₁ ^ 3 + P * r₁ + Q) + r₁ * (P + (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) := by
      grind [CharTwo.two_eq_zero]
    have hP0 : P + (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) = 0 := CharTwo.add_eq_zero.mpr hP
    rw [hr₁, hP0, mul_zero, add_zero] at hid
    exact CharTwo.add_eq_zero.mp hid
  let r₃ : F := r₁ + r₂
  let S : F := r₁ ^ 2 * r₂ + r₂ ^ 2 * r₃ + r₃ ^ 2 * r₁
  let u : F := S / Q
  have hu : u ^ 2 + u = P ^ 3 / Q ^ 2 + 1 := by
    have hpoly : S * (S + Q) = P ^ 3 + Q ^ 2 := by
      simp only [S, r₃, hP, hQ_eq]
      grind [CharTwo.two_eq_zero]
    dsimp only [u]
    field_simp [hQ]
    exact hpoly
  have hw : (u + α) ^ 2 + (u + α) = 1 := by
    calc
      (u + α) ^ 2 + (u + α) = (u ^ 2 + u) + (α ^ 2 + α) := by grind [CharTwo.two_eq_zero]
      _ = (P ^ 3 / Q ^ 2 + 1) + P ^ 3 / Q ^ 2 := by rw [hu, hα]
      _ = 1 := by grind [CharTwo.two_eq_zero]
  exact no_artin_schreier_one_of_odd_finrank hm hw

private lemma unique_of_resAD_add_resBC_ne_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {a b c : F}
    (hA : resA a b c ≠ 0) (hADBC : resA a b c * resD a b c + resB a b c * resC a b c ≠ 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hx₁ : x₁ ^ 3 + y₁ ^ 3 = a) (hy₁ : y₁ ^ 3 + z₁ ^ 3 = b)
    (hz₁ : x₁ * y₁ ^ 2 + y₁ * z₁ ^ 2 + x₁ ^ 2 * z₁ = c)
    (hx₂ : x₂ ^ 3 + y₂ ^ 3 = a) (hy₂ : y₂ ^ 3 + z₂ ^ 3 = b)
    (hz₂ : x₂ * y₂ ^ 2 + y₂ * z₂ ^ 2 + x₂ ^ 2 * z₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hinj := pow_three_injective_of_odd_finrank hm
  let A : F := resA a b c
  let B : F := resB a b c
  let C : F := resC a b c
  let D : F := resD a b c
  let P : F := A⁻¹ ^ 2 * (A * C + B ^ 2)
  let Q : F := A⁻¹ ^ 2 * (A * D + B * C)
  have hQ0 : Q ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hA)) hADBC
  let β : F := a ^ 3 * b ^ 3 * (a + b) ^ 3 * (a ^ 2 + a * b + b ^ 2) ^ 3 *
    c ^ 3 * (a ^ 2 * b + a * b ^ 2 + c ^ 3)
  let α : F := β / (A * (A * D + B * C))
  have hα : α ^ 2 + α = P ^ 3 / Q ^ 2 := by
    have hden : A * (A * D + B * C) ≠ 0 := mul_ne_zero hA hADBC
    have hβ := beta_quadratic_identity a b c
    dsimp only at hβ
    dsimp only [α, P, Q, A, B, C, D, β]
    field_simp [hA, hADBC, hden, hQ0]
    calc
      a ^ 3 * b ^ 3 * (a + b) ^ 3 * (a * (a + b) + b ^ 2) ^ 3 * c ^ 3 *
          (a * b * (a + b) + c ^ 3) *
          (a ^ 3 * b ^ 3 * (a + b) ^ 3 * (a * (a + b) + b ^ 2) ^ 3 * c ^ 3 *
            (a * b * (a + b) + c ^ 3) +
            resA a b c * (resA a b c * resD a b c + resB a b c * resC a b c))
          = β ^ 2 + resA a b c * (resA a b c * resD a b c + resB a b c * resC a b c) * β := by
          dsimp only [β]; ring
      _ = (resA a b c * resC a b c + resB a b c ^ 2) ^ 3 := hβ
  have hr₁ := depressed_cubic_eq hA (resultant_z_eq_zero hx₁ hy₁ hz₁)
  have hr₂ := depressed_cubic_eq hA (resultant_z_eq_zero hx₂ hy₂ hz₂)
  dsimp only at hr₁ hr₂
  have hr_eq : y₁ ^ 3 + A⁻¹ * B = y₂ ^ 3 + A⁻¹ * B :=
    depressed_cubic_at_most_one_root hm hQ0 hα hr₁ hr₂
  have hy3 : y₁ ^ 3 = y₂ ^ 3 := by linear_combination hr_eq
  have hy_eq : y₁ = y₂ := hinj hy3
  have hx_eq : x₁ = x₂ := hinj (by linear_combination hx₁ - hx₂ - hy3)
  have hz_eq : z₁ = z₂ := hinj (by linear_combination hy₁ - hy₂ - hy3)
  exact ⟨hx_eq, hy_eq, hz_eq⟩

private lemma system_unique_solution {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hx : x₁ ^ 3 + y₁ ^ 3 = x₂ ^ 3 + y₂ ^ 3)
    (hy : y₁ ^ 3 + z₁ ^ 3 = y₂ ^ 3 + z₂ ^ 3)
    (hz : x₁ * y₁ ^ 2 + y₁ * z₁ ^ 2 + x₁ ^ 2 * z₁ =
      x₂ * y₂ ^ 2 + y₂ * z₂ ^ 2 + x₂ ^ 2 * z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  set a : F := x₂ ^ 3 + y₂ ^ 3
  set b : F := y₂ ^ 3 + z₂ ^ 3
  set c : F := x₂ * y₂ ^ 2 + y₂ * z₂ ^ 2 + x₂ ^ 2 * z₂
  by_cases hA : resA a b c = 0
  · exact unique_of_resA_eq_zero hm hA hx hy hz rfl rfl rfl
  · by_cases hADBC : resA a b c * resD a b c + resB a b c * resC a b c = 0
    · exact unique_of_resAD_add_resBC_eq_zero hm hA hADBC hx hy hz rfl rfl rfl
    · exact unique_of_resAD_add_resBC_ne_zero hm hA hADBC hx hy hz rfl rfl rfl

end UniquenessAnalysis

/-! ### 5. Main Bijectivity Theorems and Bundled Permutations -/

section MainTheorems

/-- **Main theorem (general odd-degree characteristic-$2$ finite fields)**:
over any finite field $F$ of characteristic $2$ with odd $[F : \mathbb{F}_2]$, the rotatable
$3$-homogeneous map `cubicClass1Map F` is a bijection $F^3 \to F^3$. -/
theorem bijective_cubicClass1Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass1Map F) := by
  have _ : CharP F 2 := charP_two_of_algebra
  have hcomp_inj : Function.Injective (phiLin F ∘ cubicClass1Map F) := by
    rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
    simp only [Function.comp_apply, phiLin_comp_cubicClass1Map, Prod.mk.injEq] at h
    rcases system_unique_solution hm h.1 h.2.1 h.2.2 with ⟨rfl, rfl, rfl⟩
    rfl
  have hinj : Function.Injective (cubicClass1Map F) :=
    Function.Injective.of_comp (f := phiLin F) hcomp_inj
  exact Finite.injective_iff_bijective.mp hinj

/-- The bundled self-equivalence `Equiv.Perm (F × F × F)` induced by `cubicClass1Map F` when
`[F : 𝔽₂]` is odd. -/
noncomputable def cubicClass1Perm {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Equiv.Perm (F × F × F) :=
  Equiv.ofBijective (cubicClass1Map F) (bijective_cubicClass1Map_of_odd_finrank hm)

/-- Definitional unfolding of `cubicClass1Perm`. -/
theorem cubicClass1Perm_def {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) :
    cubicClass1Perm hm =
      Equiv.ofBijective (cubicClass1Map F) (bijective_cubicClass1Map_of_odd_finrank hm) :=
  rfl

/-- Applying `cubicClass1Perm` agrees with `cubicClass1Map`. -/
@[simp, grind =]
theorem cubicClass1Perm_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass1Perm hm p = cubicClass1Map F p :=
  rfl

/-- **Main theorem (`GaloisField 2 m` specialization)**:
for every odd natural number $m$, `cubicClass1Map (GaloisField 2 m)` is a bijection on
$\mathbb{F}_{2^m}^3$. -/
theorem bijective_cubicClass1Map_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass1Map (GaloisField 2 m)) := by
  have hm' : Odd (Module.finrank (ZMod 2) (GaloisField 2 m)) := by
    rwa [GaloisField.finrank 2 hm.pos.ne']
  exact bijective_cubicClass1Map_of_odd_finrank hm'

/-- The bundled permutation `Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m)`
for odd `m`. -/
noncomputable def cubicClass1GaloisPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) :=
  Equiv.ofBijective (cubicClass1Map (GaloisField 2 m))
    (bijective_cubicClass1Map_galoisField hm)

/-- Definitional unfolding of `cubicClass1GaloisPerm`. -/
theorem cubicClass1GaloisPerm_def {m : ℕ} (hm : Odd m) :
    cubicClass1GaloisPerm hm =
      Equiv.ofBijective (cubicClass1Map (GaloisField 2 m))
        (bijective_cubicClass1Map_galoisField hm) :=
  rfl

/-- Applying `cubicClass1GaloisPerm` agrees with `cubicClass1Map (GaloisField 2 m)`. -/
@[simp, grind =]
theorem cubicClass1GaloisPerm_apply {m : ℕ} (hm : Odd m)
    (p : GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) :
    cubicClass1GaloisPerm hm p = cubicClass1Map (GaloisField 2 m) p :=
  rfl

/-- **Main theorem (`Fin 3 → F` vector-space formulation)**:
for any finite field $F$ of characteristic $2$ with odd $[F : \mathbb{F}_2]$,
`cubicClass1VecMapOf F` is a bijection on `Fin 3 → F`. -/
theorem bijective_cubicClass1VecMapOf_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass1VecMapOf F) := by
  have hfn : cubicClass1VecMapOf F =
      (finThreeEquivProd F).symm ∘ cubicClass1Map F ∘ finThreeEquivProd F := by
    ext v i
    fin_cases i <;> rfl
  rw [hfn]
  exact ((finThreeEquivProd F).symm.bijective.comp
    (bijective_cubicClass1Map_of_odd_finrank hm)).comp (finThreeEquivProd F).bijective

/-- **Main theorem (`Fin 3 → GaloisField 2 m` vector-space formulation)**:
for every odd natural number $m$, `cubicClass1VecMap m` is a permutation of
`Fin 3 → GaloisField 2 m`. -/
theorem bijective_cubicClass1VecMap_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass1VecMap m) := by
  have hm' : Odd (Module.finrank (ZMod 2) (GaloisField 2 m)) := by
    rwa [GaloisField.finrank 2 hm.pos.ne']
  exact bijective_cubicClass1VecMapOf_of_odd_finrank hm'

/-- The bundled permutation `Equiv.Perm (Fin 3 → GaloisField 2 m)` for odd `m`. -/
noncomputable def cubicClass1VecPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (Fin 3 → GaloisField 2 m) :=
  Equiv.ofBijective (cubicClass1VecMap m) (bijective_cubicClass1VecMap_galoisField hm)

/-- Definitional unfolding of `cubicClass1VecPerm`. -/
theorem cubicClass1VecPerm_def {m : ℕ} (hm : Odd m) :
    cubicClass1VecPerm hm =
      Equiv.ofBijective (cubicClass1VecMap m) (bijective_cubicClass1VecMap_galoisField hm) :=
  rfl

/-- Applying `cubicClass1VecPerm` agrees with `cubicClass1VecMap`. -/
@[simp, grind =]
theorem cubicClass1VecPerm_apply {m : ℕ} (hm : Odd m) (v : Fin 3 → GaloisField 2 m) :
    cubicClass1VecPerm hm v = cubicClass1VecMap m v :=
  rfl

/-- Concrete intended-domain verification on $\mathbb{F}_8^3$ (`GaloisField 2 3`,
cardinality $512$). -/
theorem bijective_cubicClass1Map_galoisField_two_three :
    Function.Bijective (cubicClass1Map (GaloisField 2 3)) :=
  bijective_cubicClass1Map_galoisField (by decide : Odd 3)

end MainTheorems

end Papers.arxiv_2401_17094
