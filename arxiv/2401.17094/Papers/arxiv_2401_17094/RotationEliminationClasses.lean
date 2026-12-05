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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2401_17094.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Third, Fourth, and Fifth Infinite Classes of 3-Homogeneous Rotatable Permutations

This module formalizes the third, fourth, and fifth infinite classes of $3$-homogeneous rotatable
permutations of $\mathbb{F}_{2^m}^3$ ($m$ odd) from Section 3 of Chi, Li, and Qu
(`arXiv:2401.17094v1`), proved under standard Lean axioms via explicit rotation-elimination inverse
constructions.

Over any finite field $F$ of characteristic $2$ with odd degree $[F : \mathbb{F}_2]$, the
following three rotatable cubic maps $F(x, y, z) = (f(x, y, z), f(y, z, x), f(z, x, y))$ are
permutations of $F^3$ (and in particular of `GaloisField 2 m ^ 3` and `Fin 3 → GaloisField 2 m`
for every odd $m$):

1. **Third class**: $f_3(x, y, z) = x^3 + y z^2 + y^2 z$ (`cubicClass3Component`, `cubicClass3Map`).
2. **Fourth class**: $f_4(x, y, z) = x^3 + y^3 + x^2 y + x^2 z + y z^2$
   (`cubicClass4Component`, `cubicClass4Map`).
3. **Fifth class**: $f_5(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + x z^2$
   (`cubicClass5Component`, `cubicClass5Map`).

For each class, we construct the explicit two-sided inverse (`cubicClass3Inv`, `cubicClass4Inv`,
`cubicClass5Inv`) covering all boundary subcases without zero-division fallbacks, prove both
composition identities (`cubicClass*Map_inv` and `cubicClass*Inv_map`), and deduce bijectivity
and bundled `Equiv.Perm` equivalences at both general odd-degree characteristic-$2$ generality and
over `GaloisField 2 m`.

## Main declarations

- `cubicCubeRoot`, `cubicCubeRoot_pow_three`, `pow_three_cubicCubeRoot`: explicit cube root on
  finite fields of characteristic $2$ and odd degree over $\mathbb{F}_2$.
- **Class 3**: `cubicClass3Component`, `cubicClass3Map`, `cubicClass3VecMapOf`,
  `cubicClass3VecMap`, `cubicClass3Inv`, `cubicClass3Map_inv`, `cubicClass3Inv_map`,
  `exists_cubicClass3_case2_denom_zero`, `bijective_cubicClass3Map_of_odd_finrank`,
  `bijective_cubicClass3Map_galoisField`, `bijective_cubicClass3VecMap_galoisField`,
  `cubicClass3Perm`, `cubicClass3GaloisPerm`, `cubicClass3VecPerm`.
- **Class 4**: `cubicClass4Component`, `cubicClass4Map`, `cubicClass4VecMapOf`,
  `cubicClass4VecMap`, `cubicClass4Inv`, `cubicClass4Map_inv`, `cubicClass4Inv_map`,
  `cubicClass4PaperFormula`, `exists_cubicClass4PaperFormula_counterexample`,
  `bijective_cubicClass4Map_of_odd_finrank`, `bijective_cubicClass4Map_galoisField`,
  `bijective_cubicClass4VecMap_galoisField`, `cubicClass4Perm`, `cubicClass4GaloisPerm`,
  `cubicClass4VecPerm`.
- **Class 5**: `cubicClass5Component`, `cubicClass5Map`, `cubicClass5VecMapOf`,
  `cubicClass5VecMap`, `cubicClass5Inv`, `cubicClass5Map_inv`, `cubicClass5Inv_map`,
  `bijective_cubicClass5Map_of_odd_finrank`, `bijective_cubicClass5Map_galoisField`,
  `bijective_cubicClass5VecMap_galoisField`, `cubicClass5Perm`, `cubicClass5GaloisPerm`,
  `cubicClass5VecPerm`.

## Source correspondence

- `main.tex`, Section 3 (`\label{ch3}`, `arXiv:2401.17094v1`):
  - Third class (`\label{th1}`, Eqs. `\eqref{i-eq1}`–`\eqref{i-eq2}`): `cubicClass3Component`,
    `cubicClass3Map`, `cubicClass3Inv`, `cubicClass3Map_inv`, `cubicClass3Inv_map`,
    `bijective_cubicClass3Map_galoisField`.
  - Fourth class (`\label{th2}`, Eqs. `\eqref{ii-eq1}`–`\eqref{ii-eq4}`):
    `cubicClass4Component`, `cubicClass4Map`, `cubicClass4Inv`, `cubicClass4Map_inv`,
    `cubicClass4Inv_map`, `bijective_cubicClass4Map_galoisField`.
  - Fifth class (`\label{th3}`, Eqs. `\eqref{iii-eq1}`–`\eqref{iii-eq3}`):
    `cubicClass5Component`, `cubicClass5Map`, `cubicClass5Inv`, `cubicClass5Map_inv`,
    `cubicClass5Inv_map`, `bijective_cubicClass5Map_galoisField`.

## Formalization Notes

1. In `main.tex` (`arXiv:2401.17094v1`), in Case 2 ($b \neq c$) of
   the proof for the third class (`\label{th1}`, lines 749–764), the inverse formula divides by
   $(a + c)^3 + (b + c)^3$, which vanishes whenever $a = b$ (`exists_cubicClass3_case2_denom_zero`).
   Splitting out the $a = b$ subcase yields a well-defined two-sided inverse (`cubicClass3Inv`),
   leaving the theorem itself true (`bijective_cubicClass3Map_galoisField`).
2. In the generic subcase $a \neq b$ and $b + c \neq 0$ of the fourth class (`\label{th2}`, lines
   879–881), the denominator inside the cube root in the explicit inverse formula for $(x, y, z)$ is
   printed as $(a + c)^3 + (b + c)^3$ instead of the denominator $(a + b)^3 + (a + c)^3$ appearing
   in the preceding equations for $X$ and $Y$ (line 858). Using the literal printed denominator
   `(a + c) ^ 3 + (b + c) ^ 3` (`cubicClass4PaperFormula`) yields a valid nonzero denominator that
   disagrees with the true inverse already on $\mathbb{F}_{2^3}^3$
   (`exists_cubicClass4PaperFormula_counterexample`). The corrected denominator
   `(a + b) ^ 3 + (a + c) ^ 3` is used in `cubicClass4Inv`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17094

/-! ### 1. Characteristic-2 Odd-Degree Cube Roots and Quadratic Non-Solvability -/

section OddCharTwoTools

private lemma charP_two_of_algebra {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- The inverse of $x \mapsto x^3$ on a finite field $F$ of characteristic $2$ and odd degree over
$\mathbb{F}_2$. -/
noncomputable def cubicCubeRoot {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) (x : F) : F :=
  (FiniteField.isPermutation_X_cube_of_odd_finrank hm).toEquiv.symm x

/-- Definitional unfolding of `cubicCubeRoot`. -/
theorem cubicCubeRoot_def {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) (x : F) :
    cubicCubeRoot hm x = (FiniteField.isPermutation_X_cube_of_odd_finrank hm).toEquiv.symm x :=
  rfl

/-- Cubing `cubicCubeRoot hm x` recovers `x`. -/
@[simp, grind =]
theorem cubicCubeRoot_pow_three {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) (x : F) :
    cubicCubeRoot hm x ^ 3 = x := by
  rw [cubicCubeRoot_def]
  have h := (FiniteField.isPermutation_X_cube_of_odd_finrank hm).eval_toEquiv_symm x
  rwa [Polynomial.eval_X_pow] at h

/-- Applying `cubicCubeRoot hm` to `x ^ 3` recovers `x`. -/
@[simp, grind =]
theorem pow_three_cubicCubeRoot {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) (x : F) :
    cubicCubeRoot hm (x ^ 3) = x := by
  rw [cubicCubeRoot_def]
  have h := (FiniteField.isPermutation_X_cube_of_odd_finrank hm).toEquiv_symm_eval x
  rwa [Polynomial.eval_X_pow] at h

/-- Over a finite field $F$ of characteristic $2$ and odd degree over $\mathbb{F}_2$,
$x \mapsto x^3$ is injective. -/
theorem pow_three_injective_of_odd_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Injective (fun x : F ↦ x ^ 3) := by
  intro x y hxy
  have h := congrArg (cubicCubeRoot hm) hxy
  simpa only [pow_three_cubicCubeRoot] using h

/-- Over a finite field $F$ of characteristic $2$ and odd degree over $\mathbb{F}_2$,
$u^2 + u + 1 \neq 0$ for every $u \in F$. -/
theorem sq_add_self_add_one_ne_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) (u : F) :
    u ^ 2 + u + 1 ≠ 0 := by
  intro hu
  have hno := (FiniteField.not_exists_quad_root_iff_trace_ne_zero (a := (1 : F)) (b := (1 : F))
    one_ne_zero).mpr (by
      simp [FiniteField.trace_one_eq_one_of_odd_finrank hm])
  exact hno ⟨u, by simpa only [one_mul] using hu⟩

/-- In a finite field $F$ of characteristic $2$ and odd degree over $\mathbb{F}_2$,
$x^2 + x y + y^2 = 0$ if and only if $x = 0$ and $y = 0$. -/
theorem sq_add_mul_add_sq_eq_zero_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y : F} :
    x ^ 2 + x * y + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add,
        sq_eq_zero_iff] at h
      exact ⟨rfl, h⟩
    · have hfac : x ^ 2 * ((y / x) ^ 2 + (y / x) + 1) = 0 := by
        rw [← h]
        field_simp [hx]
        ring
      rcases mul_eq_zero.mp hfac with hx2 | hquad
      · exact absurd (sq_eq_zero_iff.mp hx2) hx
      · exact absurd hquad (sq_add_self_add_one_ne_zero hm (y / x))
  · rintro ⟨rfl, rfl⟩
    simp

/-- In a finite field $F$ of characteristic $2$ and odd degree over $\mathbb{F}_2$,
$x^3 + y^3 \neq 0$ whenever $x \neq y$. -/
theorem cube_add_cube_ne_zero {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {x y : F} (hxy : x ≠ y) :
    x ^ 3 + y ^ 3 ≠ 0 := by
  have _ : CharP F 2 := charP_two_of_algebra
  intro h
  have heq : x ^ 3 = y ^ 3 := by
    rw [← CharTwo.add_eq_zero]
    exact h
  exact hxy (pow_three_injective_of_odd_finrank hm heq)

private theorem bijective_vecMapOf_of_bijective_map {F : Type*}
    {M : F × F × F → F × F × F} (hM : Function.Bijective M) :
    Function.Bijective ((finThreeEquivProd F).symm ∘ M ∘ finThreeEquivProd F) :=
  ((finThreeEquivProd F).symm.bijective.comp hM).comp (finThreeEquivProd F).bijective

private theorem odd_finrank_galoisField {m : ℕ} (hm : Odd m) :
    Odd (Module.finrank (ZMod 2) (GaloisField 2 m)) := by
  rwa [GaloisField.finrank 2 hm.pos.ne']

end OddCharTwoTools

/-! ### 2. Third Infinite Class of 3-Homogeneous Rotatable Permutations -/

section Class3

/-- Component polynomial $f_3(x, y, z) = x^3 + y z^2 + y^2 z$ defining the third infinite class of
$3$-homogeneous rotatable permutations. -/
def cubicClass3Component {F : Type*} [Semiring F] (x y z : F) : F :=
  x ^ 3 + y * z ^ 2 + y ^ 2 * z

/-- Definitional unfolding of `cubicClass3Component`. -/
@[simp]
theorem cubicClass3Component_def {F : Type*} [Semiring F] (x y z : F) :
    cubicClass3Component x y z = x ^ 3 + y * z ^ 2 + y ^ 2 * z :=
  rfl

/-- `cubicClass3Component` vanishes at $(0, 0, 0)$. -/
theorem cubicClass3Component_zero {F : Type*} [Semiring F] :
    cubicClass3Component (0 : F) 0 0 = 0 := by
  simp

/-- `cubicClass3Component` is $3$-homogeneous over any commutative semiring. -/
theorem cubicClass3Component_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass3Component (c * x) (c * y) (c * z) = c ^ 3 * cubicClass3Component x y z := by
  simp only [cubicClass3Component_def]
  ring

/-- The rotatable map $F(x, y, z) = (f_3(x, y, z), f_3(y, z, x), f_3(z, x, y))$ on $F^3$. -/
def cubicClass3Map (F : Type*) [Semiring F] : F × F × F → F × F × F :=
  rotatableTriple (cubicClass3Component (F := F))

/-- Definitional unfolding of `cubicClass3Map`. -/
theorem cubicClass3Map_def (F : Type*) [Semiring F] :
    cubicClass3Map F = rotatableTriple (cubicClass3Component (F := F)) :=
  rfl

/-- Pointwise evaluation of `cubicClass3Map`. -/
@[simp, grind =]
theorem cubicClass3Map_apply {F : Type*} [Semiring F] (x y z : F) :
    cubicClass3Map F (x, y, z) =
      (cubicClass3Component x y z, cubicClass3Component y z x, cubicClass3Component z x y) :=
  rfl

/-- `cubicClass3Map` fixes $(0, 0, 0)$. -/
theorem cubicClass3Map_zero (F : Type*) [Semiring F] :
    cubicClass3Map F (0, 0, 0) = (0, 0, 0) := by
  simp

/-- `cubicClass3Map` is $3$-homogeneous on $F^3$. -/
theorem cubicClass3Map_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass3Map F (c * x, c * y, c * z) =
      let p := cubicClass3Map F (x, y, z)
      (c ^ 3 * p.1, c ^ 3 * p.2.1, c ^ 3 * p.2.2) := by
  simp only [cubicClass3Map_apply, cubicClass3Component_smul]

/-- Cyclic shift equivariance of `cubicClass3Map`. -/
theorem cubicClass3Map_rotate {F : Type*} [Semiring F] (x y z : F) :
    cubicClass3Map F (y, z, x) =
      let p := cubicClass3Map F (x, y, z)
      (p.2.1, p.2.2, p.1) :=
  rfl

/-- Vector-space formulation of `cubicClass3Map` on `Fin 3 → F`. -/
def cubicClass3VecMapOf (F : Type*) [Semiring F] : (Fin 3 → F) → (Fin 3 → F) :=
  (finThreeEquivProd F).symm ∘ cubicClass3Map F ∘ finThreeEquivProd F

/-- Definitional unfolding of `cubicClass3VecMapOf`. -/
theorem cubicClass3VecMapOf_def (F : Type*) [Semiring F] :
    cubicClass3VecMapOf F =
      (finThreeEquivProd F).symm ∘ cubicClass3Map F ∘ finThreeEquivProd F :=
  rfl

/-- Pointwise evaluation of `cubicClass3VecMapOf`. -/
@[simp, grind =]
theorem cubicClass3VecMapOf_apply {F : Type*} [Semiring F] (v : Fin 3 → F) :
    cubicClass3VecMapOf F v =
      ![cubicClass3Component (v 0) (v 1) (v 2),
        cubicClass3Component (v 1) (v 2) (v 0),
        cubicClass3Component (v 2) (v 0) (v 1)] :=
  rfl

/-- `cubicClass3VecMapOf` is $3$-homogeneous on `Fin 3 → F`. -/
theorem cubicClass3VecMapOf_smul {F : Type*} [CommSemiring F] (c : F) (v : Fin 3 → F) :
    cubicClass3VecMapOf F (c • v) = c ^ 3 • cubicClass3VecMapOf F v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `cubicClass3VecMapOf` is a rotatable map on `Fin 3 → F`. -/
theorem isRotatable_cubicClass3VecMapOf (F : Type*) [Semiring F] :
    IsRotatable (cubicClass3VecMapOf F) :=
  isRotatable_rotatableTriple (cubicClass3Component (F := F))

/-- Specialization of `cubicClass3VecMapOf` to $\mathbb{F}_{2^m}^3$ (`Fin 3 → GaloisField 2 m`). -/
noncomputable def cubicClass3VecMap (m : ℕ) :
    (Fin 3 → GaloisField 2 m) → (Fin 3 → GaloisField 2 m) :=
  cubicClass3VecMapOf (GaloisField 2 m)

/-- Definitional unfolding of `cubicClass3VecMap`. -/
theorem cubicClass3VecMap_def (m : ℕ) :
    cubicClass3VecMap m = cubicClass3VecMapOf (GaloisField 2 m) :=
  rfl

/-- Pointwise evaluation of `cubicClass3VecMap`. -/
@[simp, grind =]
theorem cubicClass3VecMap_apply (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    cubicClass3VecMap m v =
      ![cubicClass3Component (v 0) (v 1) (v 2),
        cubicClass3Component (v 1) (v 2) (v 0),
        cubicClass3Component (v 2) (v 0) (v 1)] :=
  rfl

/-- Explicit inverse of `cubicClass3Map F` over a finite field $F$ of characteristic $2$ and odd
degree over $\mathbb{F}_2$, splitting cleanly at $b = c$ and $a = b$ so every denominator is
nonzero in its branch. -/
noncomputable def cubicClass3Inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) : F × F × F :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  let d := cubicCubeRoot hm (a + b + c)
  if b = c then
    let w := cubicCubeRoot hm (a + b)
    (d, d + w, d + w)
  else if a = b then
    let w := cubicCubeRoot hm (b + c)
    (d + w, d + w, d)
  else
    let X := cubicCubeRoot hm (((a + b) * (b + c) ^ 3) / ((a + c) ^ 3 + (b + c) ^ 3))
    let Y := ((a + c) / (b + c)) * X
    let Z := ((a + b) / (b + c)) * X
    (d + X, d + Y, d + Z)

/-- `cubicClass3Inv hm` is a right inverse of `cubicClass3Map F`. -/
theorem cubicClass3Map_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass3Map F (cubicClass3Inv hm p) = p := by
  have _ : CharP F 2 := charP_two_of_algebra
  rcases p with ⟨a, b, c⟩
  dsimp only [cubicClass3Inv]
  set d : F := cubicCubeRoot hm (a + b + c)
  have hd3 : d ^ 3 = a + b + c := cubicCubeRoot_pow_three hm (a + b + c)
  split_ifs with hbc hab
  · subst hbc
    set w : F := cubicCubeRoot hm (a + b)
    have hw3 : w ^ 3 = a + b := cubicCubeRoot_pow_three hm (a + b)
    simp only [cubicClass3Map_apply, cubicClass3Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc d ^ 3 + (d + w) * (d + w) ^ 2 + (d + w) ^ 2 * (d + w)
          = d ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hd3]; grind [CharTwo.two_eq_zero]
    · calc (d + w) ^ 3 + (d + w) * d ^ 2 + (d + w) ^ 2 * d
          = d ^ 3 + w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = b := by rw [hd3, hw3]; grind [CharTwo.two_eq_zero]
    · calc (d + w) ^ 3 + d * (d + w) ^ 2 + d ^ 2 * (d + w)
          = d ^ 3 + w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = b := by rw [hd3, hw3]; grind [CharTwo.two_eq_zero]
  · subst hab
    set w : F := cubicCubeRoot hm (a + c)
    have hw3 : w ^ 3 = a + c := cubicCubeRoot_pow_three hm (a + c)
    simp only [cubicClass3Map_apply, cubicClass3Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc (d + w) ^ 3 + (d + w) * d ^ 2 + (d + w) ^ 2 * d
          = d ^ 3 + w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hd3, hw3]; grind [CharTwo.two_eq_zero]
    · calc (d + w) ^ 3 + d * (d + w) ^ 2 + d ^ 2 * (d + w)
          = d ^ 3 + w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hd3, hw3]; grind [CharTwo.two_eq_zero]
    · calc d ^ 3 + (d + w) * (d + w) ^ 2 + (d + w) ^ 2 * (d + w)
          = d ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = c := by rw [hd3]; grind [CharTwo.two_eq_zero]
  · have hbc0 : b + c ≠ 0 := fun h ↦ hbc (CharTwo.add_eq_zero.mp h)
    have hab0 : a + b ≠ 0 := fun h ↦ hab (CharTwo.add_eq_zero.mp h)
    have hacbc : a + c ≠ b + c := fun h ↦ hab (by linear_combination h)
    have hden : (a + c) ^ 3 + (b + c) ^ 3 ≠ 0 := cube_add_cube_ne_zero hm hacbc
    set X : F := cubicCubeRoot hm (((a + b) * (b + c) ^ 3) / ((a + c) ^ 3 + (b + c) ^ 3))
    set Y : F := ((a + c) / (b + c)) * X
    set Z : F := ((a + b) / (b + c)) * X
    have hX3 : X ^ 3 = ((a + b) * (b + c) ^ 3) / ((a + c) ^ 3 + (b + c) ^ 3) :=
      cubicCubeRoot_pow_three hm _
    have hZ_eq : Z = X + Y := by
      dsimp [Y, Z]
      field_simp [hbc0]
      grind [CharTwo.two_eq_zero]
    have hX_eq : X * (X ^ 2 + X * Y + Y ^ 2) = b + c := by
      have hmul : (a + b) * (X * (X ^ 2 + X * Y + Y ^ 2)) = (a + b) * (b + c) := by
        calc (a + b) * (X * (X ^ 2 + X * Y + Y ^ 2))
            = (b + c) * (((a + c) ^ 3 + (b + c) ^ 3) / (b + c) ^ 3 * X ^ 3) := by
              dsimp [Y]
              field_simp [hbc0]
              grind [CharTwo.two_eq_zero]
          _ = (a + b) * (b + c) := by
              rw [hX3]
              field_simp [hbc0, hden]
      exact mul_left_cancel₀ hab0 hmul
    have hY_eq : Y * (X ^ 2 + X * Y + Y ^ 2) = a + c := by
      dsimp [Y]
      calc ((a + c) / (b + c) * X) * (X ^ 2 + X * ((a + c) / (b + c) * X) +
              ((a + c) / (b + c) * X) ^ 2)
          = (a + c) / (b + c) * (X * (X ^ 2 + X * Y + Y ^ 2)) := by dsimp [Y]; ring
        _ = a + c := by rw [hX_eq]; field_simp [hbc0]
    have hZ_eq_prod : Z * (X ^ 2 + X * Y + Y ^ 2) = a + b := by
      rw [hZ_eq, add_mul, hX_eq, hY_eq]
      grind [CharTwo.two_eq_zero]
    have hcomp : ∀ U V W : F, U + V + W = 0 →
        cubicClass3Component (d + U) (d + V) (d + W) = d ^ 3 + U * (U ^ 2 + U * V + V ^ 2) := by
      intro U V W hsum
      have hW : W = U + V := by
        have h := congrArg (· + W) hsum
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using h.symm
      rw [cubicClass3Component_def, hW]
      grind [CharTwo.two_eq_zero]
    have hsum1 : X + Y + Z = 0 := by rw [hZ_eq]; grind [CharTwo.two_eq_zero]
    have hsum2 : Y + Z + X = 0 := by rw [hZ_eq]; grind [CharTwo.two_eq_zero]
    have hsum3 : Z + X + Y = 0 := by rw [hZ_eq]; grind [CharTwo.two_eq_zero]
    have hrot2 : Y * (Y ^ 2 + Y * Z + Z ^ 2) = Y * (X ^ 2 + X * Y + Y ^ 2) := by
      rw [hZ_eq]; grind [CharTwo.two_eq_zero]
    have hrot3 : Z * (Z ^ 2 + Z * X + X ^ 2) = Z * (X ^ 2 + X * Y + Y ^ 2) := by
      rw [hZ_eq]; grind [CharTwo.two_eq_zero]
    simp only [cubicClass3Map_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [hcomp X Y Z hsum1, hX_eq, hd3]; grind [CharTwo.two_eq_zero]
    · rw [hcomp Y Z X hsum2, hrot2, hY_eq, hd3]; grind [CharTwo.two_eq_zero]
    · rw [hcomp Z X Y hsum3, hrot3, hZ_eq_prod, hd3]; grind [CharTwo.two_eq_zero]

/-- `cubicClass3Map F` is surjective over any odd-degree finite field of characteristic $2$. -/
theorem surjective_cubicClass3Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Surjective (cubicClass3Map F) := by
  classical
  exact fun p ↦ ⟨cubicClass3Inv hm p, cubicClass3Map_inv hm p⟩

/-- **Main theorem (Class 3, general odd-degree characteristic-$2$ finite fields)**:
over any finite field $F$ of characteristic $2$ with odd $[F : \mathbb{F}_2]$,
`cubicClass3Map F` is a bijection on $F^3$. -/
theorem bijective_cubicClass3Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass3Map F) :=
  Finite.surjective_iff_bijective.mp (surjective_cubicClass3Map_of_odd_finrank hm)

/-- `cubicClass3Inv hm` is a left inverse of `cubicClass3Map F`. -/
theorem cubicClass3Inv_map {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass3Inv hm (cubicClass3Map F p) = p :=
  (bijective_cubicClass3Map_of_odd_finrank hm).1 (cubicClass3Map_inv hm (cubicClass3Map F p))

/-- The bundled permutation `Equiv.Perm (F × F × F)` for the third infinite class. -/
noncomputable def cubicClass3Perm {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Equiv.Perm (F × F × F) where
  toFun := cubicClass3Map F
  invFun := cubicClass3Inv hm
  left_inv := cubicClass3Inv_map hm
  right_inv := cubicClass3Map_inv hm

/-- Definitional unfolding of `cubicClass3Perm`. -/
theorem cubicClass3Perm_def {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    (cubicClass3Perm hm : F × F × F → F × F × F) = cubicClass3Map F :=
  rfl

/-- Applying `cubicClass3Perm` agrees with `cubicClass3Map`. -/
@[simp, grind =]
theorem cubicClass3Perm_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass3Perm hm p = cubicClass3Map F p :=
  rfl

/-- Applying `(cubicClass3Perm hm).symm` agrees with `cubicClass3Inv hm`. -/
@[simp, grind =]
theorem cubicClass3Perm_symm_apply {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F))
    (p : F × F × F) :
    (cubicClass3Perm hm).symm p = cubicClass3Inv hm p :=
  rfl

/-- **Main theorem (Class 3, `GaloisField 2 m` specialization)**:
for every odd natural number $m$, `cubicClass3Map (GaloisField 2 m)` is a bijection on
$\mathbb{F}_{2^m}^3$. -/
theorem bijective_cubicClass3Map_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass3Map (GaloisField 2 m)) :=
  bijective_cubicClass3Map_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m)` for the
third infinite class. -/
noncomputable def cubicClass3GaloisPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) := by
  classical
  exact cubicClass3Perm (by rwa [GaloisField.finrank 2 hm.pos.ne'])

/-- Applying `cubicClass3GaloisPerm` agrees with `cubicClass3Map (GaloisField 2 m)`. -/
@[simp, grind =]
theorem cubicClass3GaloisPerm_apply {m : ℕ} (hm : Odd m)
    (p : GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) :
    cubicClass3GaloisPerm hm p = cubicClass3Map (GaloisField 2 m) p :=
  rfl

/-- Vector-space bijectivity for the third class on `Fin 3 → F`. -/
theorem bijective_cubicClass3VecMapOf_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass3VecMapOf F) :=
  bijective_vecMapOf_of_bijective_map (bijective_cubicClass3Map_of_odd_finrank hm)

/-- **Main theorem (Class 3, `Fin 3 → GaloisField 2 m` vector-space formulation)**:
for every odd natural number $m$, `cubicClass3VecMap m` is a permutation of
`Fin 3 → GaloisField 2 m`. -/
theorem bijective_cubicClass3VecMap_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass3VecMap m) :=
  bijective_cubicClass3VecMapOf_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (Fin 3 → GaloisField 2 m)` for the third infinite class. -/
noncomputable def cubicClass3VecPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (Fin 3 → GaloisField 2 m) :=
  Equiv.ofBijective (cubicClass3VecMap m) (bijective_cubicClass3VecMap_galoisField hm)

/-- Definitional unfolding of `cubicClass3VecPerm`. -/
theorem cubicClass3VecPerm_def {m : ℕ} (hm : Odd m) :
    cubicClass3VecPerm hm =
      Equiv.ofBijective (cubicClass3VecMap m) (bijective_cubicClass3VecMap_galoisField hm) :=
  rfl

/-- Applying `cubicClass3VecPerm` agrees with `cubicClass3VecMap`. -/
@[simp, grind =]
theorem cubicClass3VecPerm_apply {m : ℕ} (hm : Odd m) (v : Fin 3 → GaloisField 2 m) :
    cubicClass3VecPerm hm v = cubicClass3VecMap m v :=
  rfl

/-- Witness on $\mathbb{F}_{2^3}^3$ showing that the $b \neq c$ branch (`Case 2`) of Class 3
includes inputs with $a = b$, for which the printed denominator $(a + c)^3 + (b + c)^3$ and
coefficient $1 + ((a + c) / (b + c))^3$ both vanish. -/
theorem exists_cubicClass3_case2_denom_zero :
    ∃ p : GaloisField 2 3 × GaloisField 2 3 × GaloisField 2 3,
      let (a, b, c) := cubicClass3Map (GaloisField 2 3) p
      b ≠ c ∧ a = b ∧ (a + c) ^ 3 + (b + c) ^ 3 = 0 ∧
        1 + ((a + c) / (b + c)) ^ 3 = 0 := by
  refine ⟨(1, 1, 0), ?_⟩
  have heval : cubicClass3Map (GaloisField 2 3) (1, 1, 0) = (1, 1, 0) := by
    simp only [cubicClass3Map_apply, cubicClass3Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind [CharTwo.two_eq_zero]
  rw [heval]
  refine ⟨one_ne_zero, rfl, ?_, ?_⟩
  · grind [CharTwo.two_eq_zero]
  · simp only [add_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_pow]
    grind [CharTwo.two_eq_zero]

end Class3

/-! ### 3. Fourth Infinite Class of 3-Homogeneous Rotatable Permutations -/

section Class4

/-- Component polynomial $f_4(x, y, z) = x^3 + y^3 + x^2 y + x^2 z + y z^2$ defining the fourth
infinite class of $3$-homogeneous rotatable permutations. -/
def cubicClass4Component {F : Type*} [Semiring F] (x y z : F) : F :=
  x ^ 3 + y ^ 3 + x ^ 2 * y + x ^ 2 * z + y * z ^ 2

/-- Definitional unfolding of `cubicClass4Component`. -/
@[simp]
theorem cubicClass4Component_def {F : Type*} [Semiring F] (x y z : F) :
    cubicClass4Component x y z = x ^ 3 + y ^ 3 + x ^ 2 * y + x ^ 2 * z + y * z ^ 2 :=
  rfl

/-- `cubicClass4Component` vanishes at $(0, 0, 0)$. -/
theorem cubicClass4Component_zero {F : Type*} [Semiring F] :
    cubicClass4Component (0 : F) 0 0 = 0 := by
  simp

/-- `cubicClass4Component` is $3$-homogeneous over any commutative semiring. -/
theorem cubicClass4Component_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass4Component (c * x) (c * y) (c * z) = c ^ 3 * cubicClass4Component x y z := by
  simp only [cubicClass4Component_def]
  ring

/-- The rotatable map $F(x, y, z) = (f_4(x, y, z), f_4(y, z, x), f_4(z, x, y))$ on $F^3$. -/
def cubicClass4Map (F : Type*) [Semiring F] : F × F × F → F × F × F :=
  rotatableTriple (cubicClass4Component (F := F))

/-- Definitional unfolding of `cubicClass4Map`. -/
theorem cubicClass4Map_def (F : Type*) [Semiring F] :
    cubicClass4Map F = rotatableTriple (cubicClass4Component (F := F)) :=
  rfl

/-- Pointwise evaluation of `cubicClass4Map`. -/
@[simp, grind =]
theorem cubicClass4Map_apply {F : Type*} [Semiring F] (x y z : F) :
    cubicClass4Map F (x, y, z) =
      (cubicClass4Component x y z, cubicClass4Component y z x, cubicClass4Component z x y) :=
  rfl

/-- `cubicClass4Map` fixes $(0, 0, 0)$. -/
theorem cubicClass4Map_zero (F : Type*) [Semiring F] :
    cubicClass4Map F (0, 0, 0) = (0, 0, 0) := by
  simp

/-- `cubicClass4Map` is $3$-homogeneous on $F^3$. -/
theorem cubicClass4Map_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass4Map F (c * x, c * y, c * z) =
      let p := cubicClass4Map F (x, y, z)
      (c ^ 3 * p.1, c ^ 3 * p.2.1, c ^ 3 * p.2.2) := by
  simp only [cubicClass4Map_apply, cubicClass4Component_smul]

/-- Cyclic shift equivariance of `cubicClass4Map`. -/
theorem cubicClass4Map_rotate {F : Type*} [Semiring F] (x y z : F) :
    cubicClass4Map F (y, z, x) =
      let p := cubicClass4Map F (x, y, z)
      (p.2.1, p.2.2, p.1) :=
  rfl

/-- Vector-space formulation of `cubicClass4Map` on `Fin 3 → F`. -/
def cubicClass4VecMapOf (F : Type*) [Semiring F] : (Fin 3 → F) → (Fin 3 → F) :=
  (finThreeEquivProd F).symm ∘ cubicClass4Map F ∘ finThreeEquivProd F

/-- Definitional unfolding of `cubicClass4VecMapOf`. -/
theorem cubicClass4VecMapOf_def (F : Type*) [Semiring F] :
    cubicClass4VecMapOf F =
      (finThreeEquivProd F).symm ∘ cubicClass4Map F ∘ finThreeEquivProd F :=
  rfl

/-- Pointwise evaluation of `cubicClass4VecMapOf`. -/
@[simp, grind =]
theorem cubicClass4VecMapOf_apply {F : Type*} [Semiring F] (v : Fin 3 → F) :
    cubicClass4VecMapOf F v =
      ![cubicClass4Component (v 0) (v 1) (v 2),
        cubicClass4Component (v 1) (v 2) (v 0),
        cubicClass4Component (v 2) (v 0) (v 1)] :=
  rfl

/-- `cubicClass4VecMapOf` is $3$-homogeneous on `Fin 3 → F`. -/
theorem cubicClass4VecMapOf_smul {F : Type*} [CommSemiring F] (c : F) (v : Fin 3 → F) :
    cubicClass4VecMapOf F (c • v) = c ^ 3 • cubicClass4VecMapOf F v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `cubicClass4VecMapOf` is a rotatable map on `Fin 3 → F`. -/
theorem isRotatable_cubicClass4VecMapOf (F : Type*) [Semiring F] :
    IsRotatable (cubicClass4VecMapOf F) :=
  isRotatable_rotatableTriple (cubicClass4Component (F := F))

/-- Specialization of `cubicClass4VecMapOf` to $\mathbb{F}_{2^m}^3$ (`Fin 3 → GaloisField 2 m`). -/
noncomputable def cubicClass4VecMap (m : ℕ) :
    (Fin 3 → GaloisField 2 m) → (Fin 3 → GaloisField 2 m) :=
  cubicClass4VecMapOf (GaloisField 2 m)

/-- Definitional unfolding of `cubicClass4VecMap`. -/
theorem cubicClass4VecMap_def (m : ℕ) :
    cubicClass4VecMap m = cubicClass4VecMapOf (GaloisField 2 m) :=
  rfl

/-- Pointwise evaluation of `cubicClass4VecMap`. -/
@[simp, grind =]
theorem cubicClass4VecMap_apply (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    cubicClass4VecMap m v =
      ![cubicClass4Component (v 0) (v 1) (v 2),
        cubicClass4Component (v 1) (v 2) (v 0),
        cubicClass4Component (v 2) (v 0) (v 1)] :=
  rfl

/-- Explicit inverse of `cubicClass4Map F` over a finite field $F$ of characteristic $2$ and odd
degree over $\mathbb{F}_2$, splitting cleanly at $a = b$ and $b = c$ and using the corrected
denominator $(a + b)^3 + (a + c)^3$ in the generic branch. -/
noncomputable def cubicClass4Inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) : F × F × F :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  if a = b then
    let w := cubicCubeRoot hm b
    let u := cubicCubeRoot hm (b + c)
    (w + u, w, w + u)
  else if b = c then
    let u := cubicCubeRoot hm (a + b)
    let v := cubicCubeRoot hm c
    (u + v, u + v, v)
  else
    let den := (a + b) ^ 3 + (a + c) ^ 3
    let X := ((a + b) * cubicCubeRoot hm (b + c)) / cubicCubeRoot hm den
    let Y := ((a + c) / (a + b)) * X
    let num := b * (a + c) ^ 3 + (a + b) ^ 2 * (c ^ 2 + a * b)
    let base := cubicCubeRoot hm (num / den)
    (base + Y, base + X, base + X + Y)

/-- `cubicClass4Inv hm` is a right inverse of `cubicClass4Map F`. -/
theorem cubicClass4Map_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass4Map F (cubicClass4Inv hm p) = p := by
  have _ : CharP F 2 := charP_two_of_algebra
  rcases p with ⟨a, b, c⟩
  dsimp only [cubicClass4Inv]
  split_ifs with hab hbc
  · subst hab
    set w : F := cubicCubeRoot hm a
    set u : F := cubicCubeRoot hm (a + c)
    have hw3 : w ^ 3 = a := cubicCubeRoot_pow_three hm a
    have hu3 : u ^ 3 = a + c := cubicCubeRoot_pow_three hm (a + c)
    simp only [cubicClass4Map_apply, cubicClass4Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc (w + u) ^ 3 + w ^ 3 + (w + u) ^ 2 * w + (w + u) ^ 2 * (w + u) + w * (w + u) ^ 2
          = w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := hw3
    · calc w ^ 3 + (w + u) ^ 3 + w ^ 2 * (w + u) + w ^ 2 * (w + u) + (w + u) * (w + u) ^ 2
          = w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := hw3
    · calc (w + u) ^ 3 + (w + u) ^ 3 + (w + u) ^ 2 * (w + u) + (w + u) ^ 2 * w + (w + u) * w ^ 2
          = w ^ 3 + u ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = c := by rw [hw3, hu3]; grind [CharTwo.two_eq_zero]
  · subst hbc
    set u : F := cubicCubeRoot hm (a + b)
    set v : F := cubicCubeRoot hm b
    have hu3 : u ^ 3 = a + b := cubicCubeRoot_pow_three hm (a + b)
    have hv3 : v ^ 3 = b := cubicCubeRoot_pow_three hm b
    simp only [cubicClass4Map_apply, cubicClass4Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc (u + v) ^ 3 + (u + v) ^ 3 + (u + v) ^ 2 * (u + v) + (u + v) ^ 2 * v + (u + v) * v ^ 2
          = u ^ 3 + v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hu3, hv3]; grind [CharTwo.two_eq_zero]
    · calc (u + v) ^ 3 + v ^ 3 + (u + v) ^ 2 * v + (u + v) ^ 2 * (u + v) + v * (u + v) ^ 2
          = v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = b := hv3
    · calc v ^ 3 + (u + v) ^ 3 + v ^ 2 * (u + v) + v ^ 2 * (u + v) + (u + v) * (u + v) ^ 2
          = v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = b := hv3
  · have hab0 : a + b ≠ 0 := fun h ↦ hab (CharTwo.add_eq_zero.mp h)
    have hbc0 : b + c ≠ 0 := fun h ↦ hbc (CharTwo.add_eq_zero.mp h)
    have habac : a + b ≠ a + c := fun h ↦ hbc (by linear_combination h)
    set den : F := (a + b) ^ 3 + (a + c) ^ 3
    have hden : den ≠ 0 := cube_add_cube_ne_zero hm habac
    set X : F := ((a + b) * cubicCubeRoot hm (b + c)) / cubicCubeRoot hm den
    set Y : F := ((a + c) / (a + b)) * X
    set num : F := b * (a + c) ^ 3 + (a + b) ^ 2 * (c ^ 2 + a * b)
    set base : F := cubicCubeRoot hm (num / den)
    have hX3 : X ^ 3 = ((a + b) ^ 3 * (b + c)) / den := by
      dsimp [X]; rw [div_pow, mul_pow, cubicCubeRoot_pow_three, cubicCubeRoot_pow_three]
    have hY3 : Y ^ 3 = ((a + c) ^ 3 * (b + c)) / den := by
      dsimp [Y]; rw [mul_pow, div_pow, hX3]; field_simp [hab0, hden]
    have hXY3 : X ^ 3 + Y ^ 3 = b + c := by rw [hX3, hY3]; field_simp [hden]; ring
    have hX_prod : X * (X ^ 2 + X * Y + Y ^ 2) = a + b := by
      have hmul : (b + c) * (X * (X ^ 2 + X * Y + Y ^ 2)) = (b + c) * (a + b) := by
        calc (b + c) * (X * (X ^ 2 + X * Y + Y ^ 2))
            = ((a + b) + (a + c)) * (X * (X ^ 2 + X * Y + Y ^ 2)) := by
              grind [CharTwo.two_eq_zero]
          _ = (a + b) * (X ^ 3 + Y ^ 3) := by
              dsimp [Y]; field_simp [hab0]; grind [CharTwo.two_eq_zero]
          _ = (b + c) * (a + b) := by rw [hXY3]; ring
      exact mul_left_cancel₀ hbc0 hmul
    have hbase3 : base ^ 3 = num / den := cubicCubeRoot_pow_three hm (num / den)
    have hbase_eq : base ^ 3 + (X + Y) ^ 3 + X ^ 2 * Y = a + b + c := by
      have hmul : den * (base ^ 3 + (X + Y) ^ 3 + X ^ 2 * Y) = den * (a + b + c) := by
        have hX3_mul : den * X ^ 3 = (a + b) ^ 3 * (b + c) := by rw [hX3]; field_simp [hden]
        calc den * (base ^ 3 + (X + Y) ^ 3 + X ^ 2 * Y)
            = den * (num / den) +
                (((b + c) / (a + b)) ^ 3 + (a + c) / (a + b)) * (den * X ^ 3) := by
              rw [hbase3]; dsimp [Y]; field_simp [hab0]; grind [CharTwo.two_eq_zero]
          _ = num + (((b + c) / (a + b)) ^ 3 + (a + c) / (a + b)) * ((a + b) ^ 3 * (b + c)) := by
              rw [hX3_mul]; field_simp [hden]
          _ = den * (a + b + c) := by
              dsimp [num, den]; field_simp [hab0]; grind [CharTwo.two_eq_zero]
      exact mul_left_cancel₀ hden hmul
    set x : F := base + Y
    set y : F := base + X
    set z : F := base + X + Y
    have h12 : cubicClass4Component x y z + cubicClass4Component y z x = a + b := by
      calc cubicClass4Component x y z + cubicClass4Component y z x
          = X * (X ^ 2 + X * Y + Y ^ 2) := by
            simp only [cubicClass4Component_def, x, y, z]; grind [CharTwo.two_eq_zero]
        _ = a + b := hX_prod
    have h23 : cubicClass4Component y z x + cubicClass4Component z x y = b + c := by
      calc cubicClass4Component y z x + cubicClass4Component z x y
          = X ^ 3 + Y ^ 3 := by
            simp only [cubicClass4Component_def, x, y, z]; grind [CharTwo.two_eq_zero]
        _ = b + c := hXY3
    have h123 : cubicClass4Component x y z + cubicClass4Component y z x +
        cubicClass4Component z x y = a + b + c := by
      calc cubicClass4Component x y z + cubicClass4Component y z x + cubicClass4Component z x y
          = base ^ 3 + (X + Y) ^ 3 + X ^ 2 * Y := by
            simp only [cubicClass4Component_def, x, y, z]
            rw [← CharTwo.add_eq_zero]; ring_nf; simp only [CharTwo.ofNat_eq_mod]; norm_num
        _ = a + b + c := hbase_eq
    have hf1 : cubicClass4Component x y z = a := by grind [CharTwo.two_eq_zero]
    have hf2 : cubicClass4Component y z x = b := by grind [CharTwo.two_eq_zero]
    have hf3 : cubicClass4Component z x y = c := by grind [CharTwo.two_eq_zero]
    simp only [cubicClass4Map_apply]
    exact Prod.ext hf1 (Prod.ext hf2 hf3)

/-- `cubicClass4Map F` is surjective over any odd-degree finite field of characteristic $2$. -/
theorem surjective_cubicClass4Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Surjective (cubicClass4Map F) := by
  classical
  exact fun p ↦ ⟨cubicClass4Inv hm p, cubicClass4Map_inv hm p⟩

/-- **Main theorem (Class 4, general odd-degree characteristic-$2$ finite fields)**:
over any finite field $F$ of characteristic $2$ with odd $[F : \mathbb{F}_2]$,
`cubicClass4Map F` is a bijection on $F^3$. -/
theorem bijective_cubicClass4Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass4Map F) :=
  Finite.surjective_iff_bijective.mp (surjective_cubicClass4Map_of_odd_finrank hm)

/-- `cubicClass4Inv hm` is a left inverse of `cubicClass4Map F`. -/
theorem cubicClass4Inv_map {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass4Inv hm (cubicClass4Map F p) = p :=
  (bijective_cubicClass4Map_of_odd_finrank hm).1 (cubicClass4Map_inv hm (cubicClass4Map F p))

/-- The bundled permutation `Equiv.Perm (F × F × F)` for the fourth infinite class. -/
noncomputable def cubicClass4Perm {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Equiv.Perm (F × F × F) where
  toFun := cubicClass4Map F
  invFun := cubicClass4Inv hm
  left_inv := cubicClass4Inv_map hm
  right_inv := cubicClass4Map_inv hm

/-- Definitional unfolding of `cubicClass4Perm`. -/
theorem cubicClass4Perm_def {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    (cubicClass4Perm hm : F × F × F → F × F × F) = cubicClass4Map F :=
  rfl

/-- Applying `cubicClass4Perm` agrees with `cubicClass4Map`. -/
@[simp, grind =]
theorem cubicClass4Perm_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass4Perm hm p = cubicClass4Map F p :=
  rfl

/-- Applying `(cubicClass4Perm hm).symm` agrees with `cubicClass4Inv hm`. -/
@[simp, grind =]
theorem cubicClass4Perm_symm_apply {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F))
    (p : F × F × F) :
    (cubicClass4Perm hm).symm p = cubicClass4Inv hm p :=
  rfl

/-- **Main theorem (Class 4, `GaloisField 2 m` specialization)**:
for every odd natural number $m$, `cubicClass4Map (GaloisField 2 m)` is a bijection on
$\mathbb{F}_{2^m}^3$. -/
theorem bijective_cubicClass4Map_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass4Map (GaloisField 2 m)) :=
  bijective_cubicClass4Map_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m)` for the
fourth infinite class. -/
noncomputable def cubicClass4GaloisPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) := by
  classical
  exact cubicClass4Perm (by rwa [GaloisField.finrank 2 hm.pos.ne'])

/-- Applying `cubicClass4GaloisPerm` agrees with `cubicClass4Map (GaloisField 2 m)`. -/
@[simp, grind =]
theorem cubicClass4GaloisPerm_apply {m : ℕ} (hm : Odd m)
    (p : GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) :
    cubicClass4GaloisPerm hm p = cubicClass4Map (GaloisField 2 m) p :=
  rfl

/-- Vector-space bijectivity for the fourth class on `Fin 3 → F`. -/
theorem bijective_cubicClass4VecMapOf_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass4VecMapOf F) :=
  bijective_vecMapOf_of_bijective_map (bijective_cubicClass4Map_of_odd_finrank hm)

/-- **Main theorem (Class 4, `Fin 3 → GaloisField 2 m` vector-space formulation)**:
for every odd natural number $m$, `cubicClass4VecMap m` is a permutation of
`Fin 3 → GaloisField 2 m`. -/
theorem bijective_cubicClass4VecMap_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass4VecMap m) :=
  bijective_cubicClass4VecMapOf_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (Fin 3 → GaloisField 2 m)` for the fourth infinite class. -/
noncomputable def cubicClass4VecPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (Fin 3 → GaloisField 2 m) :=
  Equiv.ofBijective (cubicClass4VecMap m) (bijective_cubicClass4VecMap_galoisField hm)

/-- Definitional unfolding of `cubicClass4VecPerm`. -/
theorem cubicClass4VecPerm_def {m : ℕ} (hm : Odd m) :
    cubicClass4VecPerm hm =
      Equiv.ofBijective (cubicClass4VecMap m) (bijective_cubicClass4VecMap_galoisField hm) :=
  rfl

/-- Applying `cubicClass4VecPerm` agrees with `cubicClass4VecMap`. -/
@[simp, grind =]
theorem cubicClass4VecPerm_apply {m : ℕ} (hm : Odd m) (v : Fin 3 → GaloisField 2 m) :
    cubicClass4VecPerm hm v = cubicClass4VecMap m v :=
  rfl

/-- Literal printed generic-branch inverse formula for the fourth class using the misprinted
denominator $(a + c)^3 + (b + c)^3$ inside the base cube root. -/
noncomputable def cubicClass4PaperFormula {m : ℕ} (hm : Odd m) (a b c : GaloisField 2 m) :
    GaloisField 2 m × GaloisField 2 m × GaloisField 2 m :=
  let hm' : Odd (Module.finrank (ZMod 2) (GaloisField 2 m)) := by
    rwa [GaloisField.finrank 2 hm.pos.ne']
  let denTrue := (a + b) ^ 3 + (a + c) ^ 3
  let X := ((a + b) * cubicCubeRoot hm' (b + c)) / cubicCubeRoot hm' denTrue
  let Y := ((a + c) / (a + b)) * X
  let num := b * (a + c) ^ 3 + (a + b) ^ 2 * (c ^ 2 + a * b)
  let denPaper := (a + c) ^ 3 + (b + c) ^ 3
  let basePaper := cubicCubeRoot hm' (num / denPaper)
  (basePaper + Y, basePaper + X, basePaper + X + Y)

/-- Counterexample on $\mathbb{F}_{2^3}^3$ showing that the literal printed denominator
$(a + c)^3 + (b + c)^3$ in `cubicClass4PaperFormula` fails even when all standing branch
hypotheses $a \neq b$, $b + c \neq 0$, and $(a + c)^3 + (b + c)^3 \neq 0$ hold. -/
theorem exists_cubicClass4PaperFormula_counterexample :
    ∃ p : GaloisField 2 3 × GaloisField 2 3 × GaloisField 2 3,
      let (a, b, c) := cubicClass4Map (GaloisField 2 3) p
      a ≠ b ∧ b + c ≠ 0 ∧ (a + c) ^ 3 + (b + c) ^ 3 ≠ 0 ∧
        cubicClass4PaperFormula (by decide : Odd 3) a b c ≠ p ∧
        cubicClass4Map (GaloisField 2 3)
          (cubicClass4PaperFormula (by decide : Odd 3) a b c) ≠ (a, b, c) := by
  classical
  have hm3 : Odd 3 := by decide
  have hm' : Odd (Module.finrank (ZMod 2) (GaloisField 2 3)) := odd_finrank_galoisField hm3
  have hcard : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide)
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hft : (Finset.univ : Finset (GaloisField 2 3)).card = 8 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hsub : ({0, 1} : Finset (GaloisField 2 3)).card ≤ 2 := Finset.card_le_two
  have hne : (Finset.univ \ ({0, 1} : Finset (GaloisField 2 3))).Nonempty := by
    rw [← Finset.card_pos]
    have hs : ({0, 1} : Finset (GaloisField 2 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hcd := Finset.card_sdiff_add_card_eq_card hs
    omega
  obtain ⟨z₀, hz₀⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hz₀
  rcases hz₀ with ⟨hz0, hz1⟩
  refine ⟨(0, 1, z₀), ?_⟩
  set a : GaloisField 2 3 := cubicClass4Component 0 1 z₀
  set b : GaloisField 2 3 := cubicClass4Component 1 z₀ 0
  set c : GaloisField 2 3 := cubicClass4Component z₀ 0 1
  change a ≠ b ∧ b + c ≠ 0 ∧ (a + c) ^ 3 + (b + c) ^ 3 ≠ 0 ∧
    cubicClass4PaperFormula hm3 a b c ≠ (0, 1, z₀) ∧
    cubicClass4Map (GaloisField 2 3) (cubicClass4PaperFormula hm3 a b c) ≠ (a, b, c)
  have ha_eq : a = 1 + z₀ ^ 2 := by dsimp [a, cubicClass4Component]; grind [CharTwo.two_eq_zero]
  have hb_eq : b = 1 + z₀ ^ 3 + z₀ := by
    dsimp [b, cubicClass4Component]; grind [CharTwo.two_eq_zero]
  have hc_eq : c = z₀ ^ 3 + z₀ ^ 2 := by
    dsimp [c, cubicClass4Component]; grind [CharTwo.two_eq_zero]
  have hquad : z₀ ^ 2 + z₀ + 1 ≠ 0 := sq_add_self_add_one_ne_zero hm' z₀
  have hab_eq : a + b = z₀ * (z₀ ^ 2 + z₀ + 1) := by
    rw [ha_eq, hb_eq]; grind [CharTwo.two_eq_zero]
  have hbc_eq : b + c = z₀ ^ 2 + z₀ + 1 := by rw [hb_eq, hc_eq]; grind [CharTwo.two_eq_zero]
  have hac_eq : a + c = (1 + z₀) * (z₀ ^ 2 + z₀ + 1) := by
    rw [ha_eq, hc_eq]; grind [CharTwo.two_eq_zero]
  have hab0 : a + b ≠ 0 := by rw [hab_eq]; exact mul_ne_zero hz0 hquad
  have hab : a ≠ b := by
    intro h
    apply hab0
    rw [h, CharTwo.add_self_eq_zero]
  have hbc0 : b + c ≠ 0 := by rw [hbc_eq]; exact hquad
  have hbc : b ≠ c := by
    intro h
    apply hbc0
    rw [h, CharTwo.add_self_eq_zero]
  have h1z0 : 1 + z₀ ≠ 0 := by
    intro h
    apply hz1
    have := congrArg (1 + ·) h
    simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] using this
  have hac0 : a + c ≠ 0 := by rw [hac_eq]; exact mul_ne_zero h1z0 hquad
  have hdenPaper_eq : (a + c) ^ 3 + (b + c) ^ 3 = z₀ * (z₀ ^ 2 + z₀ + 1) ^ 4 := by
    rw [hac_eq, hbc_eq]
    grind [CharTwo.two_eq_zero]
  have hdenPaper : (a + c) ^ 3 + (b + c) ^ 3 ≠ 0 := by
    rw [hdenPaper_eq]
    exact mul_ne_zero hz0 (pow_ne_zero 4 hquad)
  have hdenDiff : ((a + b) ^ 3 + (a + c) ^ 3) + ((a + c) ^ 3 + (b + c) ^ 3) =
      (a + c) * ((a + b) ^ 2 + (a + b) * (b + c) + (b + c) ^ 2) := by
    grind [CharTwo.two_eq_zero]
  have hdenNe : (a + c) ^ 3 + (b + c) ^ 3 ≠ (a + b) ^ 3 + (a + c) ^ 3 := by
    intro heq
    have h0 : (a + c) * ((a + b) ^ 2 + (a + b) * (b + c) + (b + c) ^ 2) = 0 := by
      rw [← hdenDiff, heq, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp h0 with hac | hq
    · exact hac0 hac
    · exact hbc0 ((sq_add_mul_add_sq_eq_zero_iff hm').mp hq).2
  have hdenTrue : (a + b) ^ 3 + (a + c) ^ 3 ≠ 0 := by
    refine cube_add_cube_ne_zero hm' ?_
    intro h
    apply hbc
    have := congrArg (a + ·) h
    simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using this
  set num : GaloisField 2 3 := b * (a + c) ^ 3 + (a + b) ^ 2 * (c ^ 2 + a * b)
  have hnum_eq : num = (1 + z₀) ^ 3 * ((a + b) ^ 3 + (a + c) ^ 3) := by
    dsimp [num]
    rw [ha_eq, hb_eq, hc_eq]
    grind [CharTwo.two_eq_zero]
  have hnum0 : num ≠ 0 := by
    rw [hnum_eq]
    exact mul_ne_zero (pow_ne_zero 3 h1z0) hdenTrue
  have hinv : cubicClass4Inv hm' (a, b, c) = (0, 1, z₀) := by
    change cubicClass4Inv hm' (cubicClass4Map (GaloisField 2 3) (0, 1, z₀)) = (0, 1, z₀)
    exact cubicClass4Inv_map hm' (0, 1, z₀)
  have hpaper_ne : cubicClass4PaperFormula hm3 a b c ≠ (0, 1, z₀) := by
    intro hpeq
    have hx_eq : (cubicClass4PaperFormula hm3 a b c).1 = (cubicClass4Inv hm' (a, b, c)).1 := by
      rw [hpeq, hinv]
    dsimp only [cubicClass4PaperFormula, cubicClass4Inv] at hx_eq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hbc)] at hx_eq
    have hbase_eq :
        cubicCubeRoot hm' (num / ((a + c) ^ 3 + (b + c) ^ 3)) =
          cubicCubeRoot hm' (num / ((a + b) ^ 3 + (a + c) ^ 3)) := by
      have h := congrArg (· + ((a + c) / (a + b)) *
        (((a + b) * cubicCubeRoot hm' (b + c)) /
          cubicCubeRoot hm' ((a + b) ^ 3 + (a + c) ^ 3))) hx_eq
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using h
    have hcube := congrArg (fun u : GaloisField 2 3 ↦ u ^ 3) hbase_eq
    rw [cubicCubeRoot_pow_three, cubicCubeRoot_pow_three] at hcube
    have hrecip : (num / ((a + c) ^ 3 + (b + c) ^ 3))⁻¹ =
        (num / ((a + b) ^ 3 + (a + c) ^ 3))⁻¹ := congrArg (·⁻¹) hcube
    rw [inv_div, inv_div] at hrecip
    have hden_eq : (a + c) ^ 3 + (b + c) ^ 3 = (a + b) ^ 3 + (a + c) ^ 3 := by
      calc (a + c) ^ 3 + (b + c) ^ 3
          = num * (((a + c) ^ 3 + (b + c) ^ 3) / num) := by field_simp [hnum0]
        _ = num * (((a + b) ^ 3 + (a + c) ^ 3) / num) := by rw [hrecip]
        _ = (a + b) ^ 3 + (a + c) ^ 3 := by field_simp [hnum0]
    exact hdenNe hden_eq
  refine ⟨hab, hbc0, hdenPaper, hpaper_ne, fun hmap ↦ hpaper_ne ?_⟩
  exact (bijective_cubicClass4Map_galoisField hm3).1 hmap

end Class4

/-! ### 4. Fifth Infinite Class of 3-Homogeneous Rotatable Permutations -/

section Class5

/-- Component polynomial $f_5(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + x z^2$ defining the fifth
infinite class of $3$-homogeneous rotatable permutations. -/
def cubicClass5Component {F : Type*} [Semiring F] (x y z : F) : F :=
  x ^ 3 + x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + x * z ^ 2

/-- Definitional unfolding of `cubicClass5Component`. -/
@[simp]
theorem cubicClass5Component_def {F : Type*} [Semiring F] (x y z : F) :
    cubicClass5Component x y z = x ^ 3 + x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + x * z ^ 2 :=
  rfl

/-- `cubicClass5Component` vanishes at $(0, 0, 0)$. -/
theorem cubicClass5Component_zero {F : Type*} [Semiring F] :
    cubicClass5Component (0 : F) 0 0 = 0 := by
  simp

/-- `cubicClass5Component` is $3$-homogeneous over any commutative semiring. -/
theorem cubicClass5Component_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass5Component (c * x) (c * y) (c * z) = c ^ 3 * cubicClass5Component x y z := by
  simp only [cubicClass5Component_def]
  ring

/-- The rotatable map $F(x, y, z) = (f_5(x, y, z), f_5(y, z, x), f_5(z, x, y))$ on $F^3$. -/
def cubicClass5Map (F : Type*) [Semiring F] : F × F × F → F × F × F :=
  rotatableTriple (cubicClass5Component (F := F))

/-- Definitional unfolding of `cubicClass5Map`. -/
theorem cubicClass5Map_def (F : Type*) [Semiring F] :
    cubicClass5Map F = rotatableTriple (cubicClass5Component (F := F)) :=
  rfl

/-- Pointwise evaluation of `cubicClass5Map`. -/
@[simp, grind =]
theorem cubicClass5Map_apply {F : Type*} [Semiring F] (x y z : F) :
    cubicClass5Map F (x, y, z) =
      (cubicClass5Component x y z, cubicClass5Component y z x, cubicClass5Component z x y) :=
  rfl

/-- `cubicClass5Map` fixes $(0, 0, 0)$. -/
theorem cubicClass5Map_zero (F : Type*) [Semiring F] :
    cubicClass5Map F (0, 0, 0) = (0, 0, 0) := by
  simp

/-- `cubicClass5Map` is $3$-homogeneous on $F^3$. -/
theorem cubicClass5Map_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass5Map F (c * x, c * y, c * z) =
      let p := cubicClass5Map F (x, y, z)
      (c ^ 3 * p.1, c ^ 3 * p.2.1, c ^ 3 * p.2.2) := by
  simp only [cubicClass5Map_apply, cubicClass5Component_smul]

/-- Cyclic shift equivariance of `cubicClass5Map`. -/
theorem cubicClass5Map_rotate {F : Type*} [Semiring F] (x y z : F) :
    cubicClass5Map F (y, z, x) =
      let p := cubicClass5Map F (x, y, z)
      (p.2.1, p.2.2, p.1) :=
  rfl

/-- Vector-space formulation of `cubicClass5Map` on `Fin 3 → F`. -/
def cubicClass5VecMapOf (F : Type*) [Semiring F] : (Fin 3 → F) → (Fin 3 → F) :=
  (finThreeEquivProd F).symm ∘ cubicClass5Map F ∘ finThreeEquivProd F

/-- Definitional unfolding of `cubicClass5VecMapOf`. -/
theorem cubicClass5VecMapOf_def (F : Type*) [Semiring F] :
    cubicClass5VecMapOf F =
      (finThreeEquivProd F).symm ∘ cubicClass5Map F ∘ finThreeEquivProd F :=
  rfl

/-- Pointwise evaluation of `cubicClass5VecMapOf`. -/
@[simp, grind =]
theorem cubicClass5VecMapOf_apply {F : Type*} [Semiring F] (v : Fin 3 → F) :
    cubicClass5VecMapOf F v =
      ![cubicClass5Component (v 0) (v 1) (v 2),
        cubicClass5Component (v 1) (v 2) (v 0),
        cubicClass5Component (v 2) (v 0) (v 1)] :=
  rfl

/-- `cubicClass5VecMapOf` is $3$-homogeneous on `Fin 3 → F`. -/
theorem cubicClass5VecMapOf_smul {F : Type*} [CommSemiring F] (c : F) (v : Fin 3 → F) :
    cubicClass5VecMapOf F (c • v) = c ^ 3 • cubicClass5VecMapOf F v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `cubicClass5VecMapOf` is a rotatable map on `Fin 3 → F`. -/
theorem isRotatable_cubicClass5VecMapOf (F : Type*) [Semiring F] :
    IsRotatable (cubicClass5VecMapOf F) :=
  isRotatable_rotatableTriple (cubicClass5Component (F := F))

/-- Specialization of `cubicClass5VecMapOf` to $\mathbb{F}_{2^m}^3$ (`Fin 3 → GaloisField 2 m`). -/
noncomputable def cubicClass5VecMap (m : ℕ) :
    (Fin 3 → GaloisField 2 m) → (Fin 3 → GaloisField 2 m) :=
  cubicClass5VecMapOf (GaloisField 2 m)

/-- Definitional unfolding of `cubicClass5VecMap`. -/
theorem cubicClass5VecMap_def (m : ℕ) :
    cubicClass5VecMap m = cubicClass5VecMapOf (GaloisField 2 m) :=
  rfl

/-- Pointwise evaluation of `cubicClass5VecMap`. -/
@[simp, grind =]
theorem cubicClass5VecMap_apply (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    cubicClass5VecMap m v =
      ![cubicClass5Component (v 0) (v 1) (v 2),
        cubicClass5Component (v 1) (v 2) (v 0),
        cubicClass5Component (v 2) (v 0) (v 1)] :=
  rfl

/-- Explicit inverse of `cubicClass5Map F` over a finite field $F$ of characteristic $2$ and odd
degree over $\mathbb{F}_2$, splitting cleanly at $a = c$ and $a = b$. -/
noncomputable def cubicClass5Inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) : F × F × F :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  if a = c then
    let w := cubicCubeRoot hm b
    let u := cubicCubeRoot hm (a + b)
    (w + u, w, w + u)
  else if a = b then
    let u := cubicCubeRoot hm (a + c)
    let v := cubicCubeRoot hm c
    (u + v, u + v, v)
  else
    let den := (a + c) ^ 3 + (b + c) ^ 3
    let cab := cubicCubeRoot hm (a + b)
    let cden := cubicCubeRoot hm den
    let A := ((a + c) * cab) / cden
    let B := ((b + c) / (a + c)) * A
    let z := cubicCubeRoot hm ((a ^ 4 + b ^ 4) / den + c) + (cab ^ 4) / cden
    (A + z, B + z, z)

/-- `cubicClass5Inv hm` is a right inverse of `cubicClass5Map F`. -/
theorem cubicClass5Map_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass5Map F (cubicClass5Inv hm p) = p := by
  have _ : CharP F 2 := charP_two_of_algebra
  rcases p with ⟨a, b, c⟩
  dsimp only [cubicClass5Inv]
  split_ifs with hac hab
  · subst hac
    set w : F := cubicCubeRoot hm b
    set u : F := cubicCubeRoot hm (a + b)
    have hw3 : w ^ 3 = b := cubicCubeRoot_pow_three hm b
    have hu3 : u ^ 3 = a + b := cubicCubeRoot_pow_three hm (a + b)
    simp only [cubicClass5Map_apply, cubicClass5Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc (w + u) ^ 3 + (w + u) ^ 2 * w + (w + u) * w ^ 2 + (w + u) ^ 2 * (w + u) +
              (w + u) * (w + u) ^ 2
          = w ^ 3 + u ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hw3, hu3]; grind [CharTwo.two_eq_zero]
    · calc w ^ 3 + w ^ 2 * (w + u) + w * (w + u) ^ 2 + w ^ 2 * (w + u) + w * (w + u) ^ 2
          = w ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = b := hw3
    · calc (w + u) ^ 3 + (w + u) ^ 2 * (w + u) + (w + u) * (w + u) ^ 2 + (w + u) ^ 2 * w +
              (w + u) * w ^ 2
          = w ^ 3 + u ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hw3, hu3]; grind [CharTwo.two_eq_zero]
  · subst hab
    set u : F := cubicCubeRoot hm (a + c)
    set v : F := cubicCubeRoot hm c
    have hu3 : u ^ 3 = a + c := cubicCubeRoot_pow_three hm (a + c)
    have hv3 : v ^ 3 = c := cubicCubeRoot_pow_three hm c
    simp only [cubicClass5Map_apply, cubicClass5Component_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · calc (u + v) ^ 3 + (u + v) ^ 2 * (u + v) + (u + v) * (u + v) ^ 2 + (u + v) ^ 2 * v +
              (u + v) * v ^ 2
          = u ^ 3 + v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hu3, hv3]; grind [CharTwo.two_eq_zero]
    · calc (u + v) ^ 3 + (u + v) ^ 2 * v + (u + v) * v ^ 2 + (u + v) ^ 2 * (u + v) +
              (u + v) * (u + v) ^ 2
          = u ^ 3 + v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = a := by rw [hu3, hv3]; grind [CharTwo.two_eq_zero]
    · calc v ^ 3 + v ^ 2 * (u + v) + v * (u + v) ^ 2 + v ^ 2 * (u + v) + v * (u + v) ^ 2
          = v ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = c := hv3
  · have hac0 : a + c ≠ 0 := fun h ↦ hac (CharTwo.add_eq_zero.mp h)
    have hab0 : a + b ≠ 0 := fun h ↦ hab (CharTwo.add_eq_zero.mp h)
    have hacbc : a + c ≠ b + c := fun h ↦ hab (by linear_combination h)
    set den : F := (a + c) ^ 3 + (b + c) ^ 3
    have hden : den ≠ 0 := cube_add_cube_ne_zero hm hacbc
    set cab : F := cubicCubeRoot hm (a + b)
    set cden : F := cubicCubeRoot hm den
    set A : F := ((a + c) * cab) / cden
    set B : F := ((b + c) / (a + c)) * A
    set z₀ : F := cubicCubeRoot hm ((a ^ 4 + b ^ 4) / den + c)
    set S : F := (cab ^ 4) / cden
    set z : F := z₀ + S
    have hcab3 : cab ^ 3 = a + b := cubicCubeRoot_pow_three hm (a + b)
    have hcden3 : cden ^ 3 = den := cubicCubeRoot_pow_three hm den
    have hA3 : A ^ 3 = ((a + c) ^ 3 * (a + b)) / den := by
      dsimp [A]; rw [div_pow, mul_pow, hcab3, hcden3]
    have hB_eq : B = ((b + c) * cab) / cden := by dsimp [B, A]; field_simp [hac0]
    have hB3 : B ^ 3 = ((b + c) ^ 3 * (a + b)) / den := by
      rw [hB_eq, div_pow, mul_pow, hcab3, hcden3]
    have hAB3 : A ^ 3 + B ^ 3 = a + b := by rw [hA3, hB3]; field_simp [hden]; ring
    have hA_prod : A * (A ^ 2 + A * B + B ^ 2) = a + c := by
      have hmul : (a + b) * (A * (A ^ 2 + A * B + B ^ 2)) = (a + b) * (a + c) := by
        calc (a + b) * (A * (A ^ 2 + A * B + B ^ 2))
            = ((a + c) + (b + c)) * (A * (A ^ 2 + A * B + B ^ 2)) := by
              grind [CharTwo.two_eq_zero]
          _ = (a + c) * (A ^ 3 + B ^ 3) := by
              dsimp [B]; field_simp [hac0]; grind [CharTwo.two_eq_zero]
          _ = (a + b) * (a + c) := by rw [hAB3]; ring
      exact mul_left_cancel₀ hab0 hmul
    have hS_eq : S = A + B := by
      have hcden0 : cden ≠ 0 := fun h ↦ hden (by rw [← hcden3, h, zero_pow (by decide)])
      calc S = ((cab ^ 3) * cab) / cden := by dsimp [S]; ring
        _ = ((a + b) * cab) / cden := by rw [hcab3]
        _ = A + B := by rw [hB_eq]; dsimp [A]; field_simp [hcden0]; grind [CharTwo.two_eq_zero]
    have hS3 : S ^ 3 = (a ^ 4 + b ^ 4) / den := by
      have hp : cab ^ 12 = (a + b) ^ 4 := by
        calc cab ^ 12 = (cab ^ 3) ^ 4 := by ring
          _ = (a + b) ^ 4 := by rw [hcab3]
      calc S ^ 3 = cab ^ 12 / cden ^ 3 := by dsimp [S]; ring
        _ = (a + b) ^ 4 / den := by rw [hp, hcden3]
        _ = (a ^ 4 + b ^ 4) / den := by congr 1; grind [CharTwo.two_eq_zero]
    have hz0_3 : z₀ ^ 3 = (a ^ 4 + b ^ 4) / den + c := cubicCubeRoot_pow_three hm _
    set x : F := A + z
    set y : F := B + z
    have h12 : cubicClass5Component x y z + cubicClass5Component y z x = a + b := by
      calc cubicClass5Component x y z + cubicClass5Component y z x
          = A ^ 3 + B ^ 3 := by
            simp only [cubicClass5Component_def, x, y]; grind [CharTwo.two_eq_zero]
        _ = a + b := hAB3
    have h13 : cubicClass5Component x y z + cubicClass5Component z x y = a + c := by
      calc cubicClass5Component x y z + cubicClass5Component z x y
          = A * (A ^ 2 + A * B + B ^ 2) := by
            simp only [cubicClass5Component_def, x, y]; grind [CharTwo.two_eq_zero]
        _ = a + c := hA_prod
    have h123 : cubicClass5Component x y z + cubicClass5Component y z x +
        cubicClass5Component z x y = a + b + c := by
      calc cubicClass5Component x y z + cubicClass5Component y z x + cubicClass5Component z x y
          = (A ^ 3 + B ^ 3) + (z ^ 3 + (A + B) * z ^ 2 + (A + B) ^ 2 * z) := by
            simp only [cubicClass5Component_def, x, y]; grind [CharTwo.two_eq_zero]
        _ = (A ^ 3 + B ^ 3) + (z₀ ^ 3 + S ^ 3) := by
            dsimp [z]; rw [← hS_eq]; grind [CharTwo.two_eq_zero]
        _ = (a + b) + (((a ^ 4 + b ^ 4) / den + c) + (a ^ 4 + b ^ 4) / den) := by
            rw [hAB3, hz0_3, hS3]
        _ = a + b + c := by grind [CharTwo.two_eq_zero]
    have hf3 : cubicClass5Component z x y = c := by grind [CharTwo.two_eq_zero]
    have hf1 : cubicClass5Component x y z = a := by grind [CharTwo.two_eq_zero]
    have hf2 : cubicClass5Component y z x = b := by grind [CharTwo.two_eq_zero]
    simp only [cubicClass5Map_apply]
    exact Prod.ext hf1 (Prod.ext hf2 hf3)

/-- `cubicClass5Map F` is surjective over any odd-degree finite field of characteristic $2$. -/
theorem surjective_cubicClass5Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Surjective (cubicClass5Map F) := by
  classical
  exact fun p ↦ ⟨cubicClass5Inv hm p, cubicClass5Map_inv hm p⟩

/-- **Main theorem (Class 5, general odd-degree characteristic-$2$ finite fields)**:
over any finite field $F$ of characteristic $2$ with odd $[F : \mathbb{F}_2]$,
`cubicClass5Map F` is a bijection on $F^3$. -/
theorem bijective_cubicClass5Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass5Map F) :=
  Finite.surjective_iff_bijective.mp (surjective_cubicClass5Map_of_odd_finrank hm)

/-- `cubicClass5Inv hm` is a left inverse of `cubicClass5Map F`. -/
theorem cubicClass5Inv_map {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass5Inv hm (cubicClass5Map F p) = p :=
  (bijective_cubicClass5Map_of_odd_finrank hm).1 (cubicClass5Map_inv hm (cubicClass5Map F p))

/-- The bundled permutation `Equiv.Perm (F × F × F)` for the fifth infinite class. -/
noncomputable def cubicClass5Perm {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Equiv.Perm (F × F × F) where
  toFun := cubicClass5Map F
  invFun := cubicClass5Inv hm
  left_inv := cubicClass5Inv_map hm
  right_inv := cubicClass5Map_inv hm

/-- Definitional unfolding of `cubicClass5Perm`. -/
theorem cubicClass5Perm_def {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    (cubicClass5Perm hm : F × F × F → F × F × F) = cubicClass5Map F :=
  rfl

/-- Applying `cubicClass5Perm` agrees with `cubicClass5Map`. -/
@[simp, grind =]
theorem cubicClass5Perm_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F)) (p : F × F × F) :
    cubicClass5Perm hm p = cubicClass5Map F p :=
  rfl

/-- Applying `(cubicClass5Perm hm).symm` agrees with `cubicClass5Inv hm`. -/
@[simp, grind =]
theorem cubicClass5Perm_symm_apply {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [DecidableEq F] (hm : Odd (Module.finrank (ZMod 2) F))
    (p : F × F × F) :
    (cubicClass5Perm hm).symm p = cubicClass5Inv hm p :=
  rfl

/-- **Main theorem (Class 5, `GaloisField 2 m` specialization)**:
for every odd natural number $m$, `cubicClass5Map (GaloisField 2 m)` is a bijection on
$\mathbb{F}_{2^m}^3$. -/
theorem bijective_cubicClass5Map_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass5Map (GaloisField 2 m)) :=
  bijective_cubicClass5Map_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m)` for the
fifth infinite class. -/
noncomputable def cubicClass5GaloisPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) := by
  classical
  exact cubicClass5Perm (by rwa [GaloisField.finrank 2 hm.pos.ne'])

/-- Applying `cubicClass5GaloisPerm` agrees with `cubicClass5Map (GaloisField 2 m)`. -/
@[simp, grind =]
theorem cubicClass5GaloisPerm_apply {m : ℕ} (hm : Odd m)
    (p : GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) :
    cubicClass5GaloisPerm hm p = cubicClass5Map (GaloisField 2 m) p :=
  rfl

/-- Vector-space bijectivity for the fifth class on `Fin 3 → F`. -/
theorem bijective_cubicClass5VecMapOf_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass5VecMapOf F) :=
  bijective_vecMapOf_of_bijective_map (bijective_cubicClass5Map_of_odd_finrank hm)

/-- **Main theorem (Class 5, `Fin 3 → GaloisField 2 m` vector-space formulation)**:
for every odd natural number $m$, `cubicClass5VecMap m` is a permutation of
`Fin 3 → GaloisField 2 m`. -/
theorem bijective_cubicClass5VecMap_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass5VecMap m) :=
  bijective_cubicClass5VecMapOf_of_odd_finrank (odd_finrank_galoisField hm)

/-- Bundled permutation `Equiv.Perm (Fin 3 → GaloisField 2 m)` for the fifth infinite class. -/
noncomputable def cubicClass5VecPerm {m : ℕ} (hm : Odd m) :
    Equiv.Perm (Fin 3 → GaloisField 2 m) :=
  Equiv.ofBijective (cubicClass5VecMap m) (bijective_cubicClass5VecMap_galoisField hm)

/-- Definitional unfolding of `cubicClass5VecPerm`. -/
theorem cubicClass5VecPerm_def {m : ℕ} (hm : Odd m) :
    cubicClass5VecPerm hm =
      Equiv.ofBijective (cubicClass5VecMap m) (bijective_cubicClass5VecMap_galoisField hm) :=
  rfl

/-- Applying `cubicClass5VecPerm` agrees with `cubicClass5VecMap`. -/
@[simp, grind =]
theorem cubicClass5VecPerm_apply {m : ℕ} (hm : Odd m) (v : Fin 3 → GaloisField 2 m) :
    cubicClass5VecPerm hm v = cubicClass5VecMap m v :=
  rfl

end Class5

/-! ### 5. Concrete Intended-Domain Sanity Checks on $\mathbb{F}_{2^3}^3$ -/

section ConcreteChecks

/-- Concrete bijectivity check for Class 3 on $\mathbb{F}_8^3$ (`GaloisField 2 3`). -/
theorem bijective_cubicClass3Map_galoisField_three :
    Function.Bijective (cubicClass3Map (GaloisField 2 3)) :=
  bijective_cubicClass3Map_galoisField (by decide : Odd 3)

/-- Concrete bijectivity check for Class 4 on $\mathbb{F}_8^3$ (`GaloisField 2 3`). -/
theorem bijective_cubicClass4Map_galoisField_three :
    Function.Bijective (cubicClass4Map (GaloisField 2 3)) :=
  bijective_cubicClass4Map_galoisField (by decide : Odd 3)

/-- Concrete bijectivity check for Class 5 on $\mathbb{F}_8^3$ (`GaloisField 2 3`). -/
theorem bijective_cubicClass5Map_galoisField_three :
    Function.Bijective (cubicClass5Map (GaloisField 2 3)) :=
  bijective_cubicClass5Map_galoisField (by decide : Odd 3)

/-- Concrete vector-space bijectivity check for Classes 3, 4, and 5 on `Fin 3 → GaloisField 2 3`. -/
theorem bijective_cubicClass345VecMap_galoisField_three :
    Function.Bijective (cubicClass3VecMap 3) ∧
      Function.Bijective (cubicClass4VecMap 3) ∧
      Function.Bijective (cubicClass5VecMap 3) :=
  ⟨bijective_cubicClass3VecMap_galoisField (by decide : Odd 3),
    bijective_cubicClass4VecMap_galoisField (by decide : Odd 3),
    bijective_cubicClass5VecMap_galoisField (by decide : Odd 3)⟩

/-- Concrete evaluation sanity check for Classes 3, 4, and 5 on $\mathbb{F}_8^3$ at $(1, 1, 0)$. -/
theorem cubicClass345Map_galoisField_three_eval :
    cubicClass3Map (GaloisField 2 3) (1, 1, 0) = (1, 1, 0) ∧
      cubicClass4Map (GaloisField 2 3) (1, 1, 0) = (1, 0, 0) ∧
      cubicClass5Map (GaloisField 2 3) (1, 1, 0) = (1, 1, 0) := by
  simp only [cubicClass3Map_apply, cubicClass3Component_def,
    cubicClass4Map_apply, cubicClass4Component_def,
    cubicClass5Map_apply, cubicClass5Component_def]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_),
    Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    grind [CharTwo.two_eq_zero]

end ConcreteChecks

end Papers.arxiv_2401_17094
