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

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2401_17094.Defs

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second Infinite Class of 3-Homogeneous Rotatable Permutations

This module formalizes the second infinite class of $3$-homogeneous rotatable permutations of
$\mathbb{F}_{2^m}^3$ for odd $m$ from Section 3 of Chi, Li, and Qu (`arXiv:2401.17094v1`), proved
under standard Lean axioms following the difference-system, resultant-elimination, and
exponential-sum argument.

Given a semiring $F$, define the $3$-homogeneous polynomial function
$$f(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + y z^2$$
and its rotatable map $F(x, y, z) = (f(x, y, z), f(y, z, x), f(z, x, y))$. Over any finite
field of characteristic $2$ and odd degree over $\mathbb{F}_2$ (and in particular over
$\mathbb{F}_{2^m} = \mathrm{GaloisField}\ 2\ m$ for odd $m$), $F$ is bijective.

## Main declarations

* `cubicClass2Component`, `cubicClass2Component_smul`: the component function $f(x, y, z)$ and
  its $3$-homogeneity.
* `cubicClass2Map`, `cubicClass2VecMap`, `isRotatable_cubicClass2VecMap`: the rotatable maps on
  $F^3$ and $\mathrm{Fin}\ 3 \to \mathbb{F}_{2^m}$.
* `cubicClass2_diff_sum`, `cubicClass2Q1Poly`, `cubicClass2Q2Poly`, `cubicClass2Resultant`,
  `sylvesterResultant_cubicClass2Q1Poly_Q2Poly`, `cubicClass2Resultant_eq_comb`: the summed
  difference equation and the characteristic-$2$ Sylvester resultant $R_x(Q_1, Q_2)$
  eliminating $x$.
* `cubicClass2D`, `cubicClass2M1`, `cubicClass2M2`, `mem_cubicClass2Kernel_iff`: the reduced
  polynomial $D_t(Y, Z)$, trace-dual coefficients $M_1(\omega), M_2(\omega)$, and kernel
  characterization $I = \{0, ((1 + t)^2 (1 + t + t^2)^2)^{-1}\}$.
* `expSum_cubicClass2D_eq_zero`, `card_roots_cubicClass2D_eq_zero`, `cubicClass2D_ne_zero`: the
  integer character-sum identity $S = 0$ and vanishing of solutions to $D_t(Y, Z) = 0$.
* `bijective_cubicClass2Map_of_odd_finrank`, `bijective_cubicClass2Map_of_charP_two`,
  `bijective_cubicClass2Map_galoisField`, `bijective_cubicClass2VecMap_galoisField`:
  bijectivity over odd-degree finite fields of characteristic $2$ and $\mathbb{F}_{2^m}^3$.

## Source correspondence

* `main.tex`, Section 3 (`arXiv:2401.17094v1`):
  * Second infinite class theorem and its proof via Eqs. (`\ref{1.1}`),
    (`\ref{v-eq1}`), (`\ref{v-eq2}`), (`\ref{eq16}`), (`\ref{1.5}`), and (`\ref{1.7}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_17094

open Finset Polynomial

private theorem charP_two_of_algebra {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-! ### Component function and rotatable maps -/

/-- The component polynomial
$f(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + y z^2$
defining the second infinite class of $3$-homogeneous rotatable permutations. -/
def cubicClass2Component {F : Type*} [Semiring F] (x y z : F) : F :=
  x ^ 3 + x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + y * z ^ 2

/-- Unfolding identity for `cubicClass2Component`. -/
@[simp]
theorem cubicClass2Component_def {F : Type*} [Semiring F] (x y z : F) :
    cubicClass2Component x y z = x ^ 3 + x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + y * z ^ 2 :=
  rfl

/-- The component function `cubicClass2Component` is $3$-homogeneous over any commutative
semiring. -/
theorem cubicClass2Component_smul {F : Type*} [CommSemiring F] (c x y z : F) :
    cubicClass2Component (c * x) (c * y) (c * z) = c ^ 3 * cubicClass2Component x y z := by
  simp only [cubicClass2Component_def]
  ring

/-- The rotatable map $F(x, y, z) = (f(x, y, z), f(y, z, x), f(z, x, y))$ on $F^3$. -/
def cubicClass2Map (F : Type*) [Semiring F] : F × F × F → F × F × F :=
  fun p ↦ (cubicClass2Component p.1 p.2.1 p.2.2,
    cubicClass2Component p.2.1 p.2.2 p.1,
    cubicClass2Component p.2.2 p.1 p.2.1)

/-- Pointwise evaluation of `cubicClass2Map`. -/
@[simp]
theorem cubicClass2Map_apply {F : Type*} [Semiring F] (x y z : F) :
    cubicClass2Map F (x, y, z) =
      (cubicClass2Component x y z, cubicClass2Component y z x, cubicClass2Component z x y) :=
  rfl

/-- Unfolding identity for `cubicClass2Map`. -/
theorem cubicClass2Map_def {F : Type*} [Semiring F] (p : F × F × F) :
    cubicClass2Map F p =
      (cubicClass2Component p.1 p.2.1 p.2.2,
        cubicClass2Component p.2.1 p.2.2 p.1,
        cubicClass2Component p.2.2 p.1 p.2.1) :=
  rfl

/-- Cyclic shift equivariance of `cubicClass2Map`. -/
theorem cubicClass2Map_rotate {F : Type*} [Semiring F] (x y z : F) :
    cubicClass2Map F (y, z, x) =
      let r := cubicClass2Map F (x, y, z)
      (r.2.1, r.2.2, r.1) :=
  rfl

/-- The rotatable map on the vector space $\mathrm{Fin}\ 3 \to \mathbb{F}_{2^m}$. -/
noncomputable def cubicClass2VecMap (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    Fin 3 → GaloisField 2 m :=
  ![cubicClass2Component (v 0) (v 1) (v 2),
    cubicClass2Component (v 1) (v 2) (v 0),
    cubicClass2Component (v 2) (v 0) (v 1)]

/-- Pointwise evaluation of `cubicClass2VecMap`. -/
@[simp]
theorem cubicClass2VecMap_apply (m : ℕ) (v : Fin 3 → GaloisField 2 m) :
    cubicClass2VecMap m v =
      ![cubicClass2Component (v 0) (v 1) (v 2),
        cubicClass2Component (v 1) (v 2) (v 0),
        cubicClass2Component (v 2) (v 0) (v 1)] :=
  rfl

private theorem cubicClass2VecMap_eq_conj (m : ℕ) :
    cubicClass2VecMap m =
      (finThreeEquivProd (GaloisField 2 m)).symm ∘
        cubicClass2Map (GaloisField 2 m) ∘ finThreeEquivProd (GaloisField 2 m) := by
  ext v i
  fin_cases i <;> rfl

/-- `cubicClass2VecMap m` is rotatable on `Fin 3 → GaloisField 2 m`. -/
theorem isRotatable_cubicClass2VecMap (m : ℕ) : IsRotatable (cubicClass2VecMap m) := by
  rw [cubicClass2VecMap_eq_conj m]
  exact isRotatable_rotatableTriple (cubicClass2Component (F := GaloisField 2 m))

/-! ### Difference system and resultant elimination in characteristic 2 -/

/-- First difference equation in characteristic $2$:
$f(x+a, y+b, z+c) + f(x, y, z)$ expressed in $(x, y, z)$ and $(a, b, c)$. -/
theorem cubicClass2Component_add_diff {F : Type*} [CommRing F] [CharP F 2]
    (x y z a b c : F) :
    cubicClass2Component (x + a) (y + b) (z + c) + cubicClass2Component x y z =
      (a + b + c) * x ^ 2 + (a + b) ^ 2 * x + a * y ^ 2 + (a + c) ^ 2 * y +
        b * z ^ 2 + a ^ 2 * z + cubicClass2Component a b c := by
  simp only [cubicClass2Component_def]
  rw [← sub_eq_zero]
  ring_nf
  simp [CharTwo.ofNat_eq_mod]

/-- Summing all three difference equations in characteristic $2$ yields
$(a + b + c)(x + y + z)(x + y + z + a + b + c) + (a + b + c)^3$. -/
theorem cubicClass2_diff_sum {F : Type*} [CommRing F] [CharP F 2] (x y z a b c : F) :
    (cubicClass2Component (x + a) (y + b) (z + c) + cubicClass2Component x y z) +
        (cubicClass2Component (y + b) (z + c) (x + a) + cubicClass2Component y z x) +
        (cubicClass2Component (z + c) (x + a) (y + b) + cubicClass2Component z x y) =
      (a + b + c) * (x + y + z) * (x + y + z + a + b + c) + (a + b + c) ^ 3 := by
  rw [cubicClass2Component_add_diff x y z a b c,
    cubicClass2Component_add_diff y z x b c a,
    cubicClass2Component_add_diff z x y c a b]
  simp only [cubicClass2Component_def]
  rw [← sub_eq_zero]
  ring_nf
  simp [CharTwo.ofNat_eq_mod, CharTwo.neg_eq]

/-- The quadratic $Q_1(x)$ obtained from the second difference equation when $a + b + c = 0$. -/
def cubicClass2Q1 {F : Type*} [CommRing F] (a b x y z : F) : F :=
  (a + b) * x ^ 2 + b ^ 2 * x + a ^ 2 * y + b * z ^ 2 + (a + b) ^ 2 * z + a ^ 3 + b ^ 3

/-- The quadratic $Q_2(x)$ obtained from the third difference equation when $a + b + c = 0$. -/
def cubicClass2Q2 {F : Type*} [CommRing F] (a b x y z : F) : F :=
  (a + b) * x ^ 2 + a ^ 2 * x + a * y ^ 2 + (a + b) ^ 2 * y + b ^ 2 * z + (a + b) ^ 3 + b ^ 3

/-- Univariate polynomial $Q_1(X) \in F[X]$ in the variable $x$ for Case 2 ($a + b + c = 0$). -/
noncomputable def cubicClass2Q1Poly {F : Type*} [CommRing F] (a b y z : F) : F[X] :=
  C (a + b) * X ^ 2 + C (b ^ 2) * X +
    C (a ^ 2 * y + b * z ^ 2 + (a + b) ^ 2 * z + a ^ 3 + b ^ 3)

/-- Univariate polynomial $Q_2(X) \in F[X]$ in the variable $x$ for Case 2 ($a + b + c = 0$). -/
noncomputable def cubicClass2Q2Poly {F : Type*} [CommRing F] (a b y z : F) : F[X] :=
  C (a + b) * X ^ 2 + C (a ^ 2) * X +
    C (a * y ^ 2 + (a + b) ^ 2 * y + b ^ 2 * z + (a + b) ^ 3 + b ^ 3)

/-- Evaluating `cubicClass2Q1Poly a b y z` at `x` recovers `cubicClass2Q1 a b x y z`. -/
@[simp]
theorem eval_cubicClass2Q1Poly {F : Type*} [CommRing F] (a b x y z : F) :
    (cubicClass2Q1Poly a b y z).eval x = cubicClass2Q1 a b x y z := by
  simp only [cubicClass2Q1Poly, cubicClass2Q1, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- Evaluating `cubicClass2Q2Poly a b y z` at `x` recovers `cubicClass2Q2 a b x y z`. -/
@[simp]
theorem eval_cubicClass2Q2Poly {F : Type*} [CommRing F] (a b x y z : F) :
    (cubicClass2Q2Poly a b y z).eval x = cubicClass2Q2 a b x y z := by
  simp only [cubicClass2Q2Poly, cubicClass2Q2, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- When $a + b + c = 0$ in characteristic $2$, the second and third difference equations coincide
with `cubicClass2Q1` and `cubicClass2Q2`. -/
theorem cubicClass2_diff_eq_Q1_Q2 {F : Type*} [CommRing F] [CharP F 2]
    {x y z a b c : F} (hsum : a + b + c = 0) :
    cubicClass2Component (y + b) (z + c) (x + a) + cubicClass2Component y z x =
        cubicClass2Q1 a b x y z ∧
      cubicClass2Component (z + c) (x + a) (y + b) + cubicClass2Component z x y =
        cubicClass2Q2 a b x y z := by
  have hc : c = a + b := by
    have := congrArg (· + c) hsum
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
  subst hc
  constructor
  · rw [cubicClass2Component_add_diff y z x b (a + b) a]
    simp only [cubicClass2Component_def, cubicClass2Q1]
    rw [← sub_eq_zero]
    ring_nf
    simp [CharTwo.ofNat_eq_mod]
  · rw [cubicClass2Component_add_diff z x y (a + b) a b]
    simp only [cubicClass2Component_def, cubicClass2Q2]
    rw [← sub_eq_zero]
    ring_nf
    simp [CharTwo.ofNat_eq_mod]

/-- The resultant factor $E_{a,b}(y, z)$ eliminating $x$ between $Q_1$ and $Q_2$. -/
def cubicClass2Resultant {F : Type*} [CommRing F] (a b y z : F) : F :=
  a ^ 2 * y ^ 4 + b ^ 2 * (a ^ 2 + a * b + b ^ 2) * y ^ 2 +
    (a + b) * (a ^ 2 + a * b + b ^ 2) ^ 2 * y +
    b ^ 2 * z ^ 4 + a ^ 2 * (a ^ 2 + a * b + b ^ 2) * z ^ 2 +
    (a + b) * (a ^ 2 + a * b + b ^ 2) ^ 2 * z +
    (a ^ 2 + a * b + b ^ 2) ^ 3

private def sylvQuadTwo {F : Type*} [CommRing F] (c₂ b₁ b₀ d₁ d₀ : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![c₂, b₁, b₀, 0], ![0, c₂, b₁, b₀], ![c₂, d₁, d₀, 0], ![0, c₂, d₁, d₀]]

private theorem sylvesterMatrix_quad_quad {F : Type*} [CommRing F] (c₂ b₁ b₀ d₁ d₀ : F) :
    sylvesterMatrix 2 2 (C c₂ * X ^ 2 + C b₁ * X + C b₀) (C c₂ * X ^ 2 + C d₁ * X + C d₀) =
      sylvQuadTwo c₂ b₁ b₀ d₁ d₀ := by
  have hc0 : (Fin.castAdd 2 (0 : Fin 2) : Fin 4) = 0 := rfl
  have hc1 : (Fin.castAdd 2 (1 : Fin 2) : Fin 4) = 1 := rfl
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₀ ↦ ?_) i
  · rw [sylvesterMatrix_castAdd]
    fin_cases i₀ <;> fin_cases j <;> simp [sylvQuadTwo, hc0, hc1]
  · rw [sylvesterMatrix_natAdd]
    fin_cases i₀ <;> fin_cases j <;> simp [sylvQuadTwo]

/-- Exact Sylvester resultant identity (`Eq. (16)`): in characteristic $2$, the formal-degree
$(2, 2)$ Sylvester resultant $R_x(Q_1, Q_2)$ equals $(a + b)^2 E_{a,b}(y, z)$. -/
theorem sylvesterResultant_cubicClass2Q1Poly_Q2Poly {F : Type*} [CommRing F] [CharP F 2]
    (a b y z : F) :
    sylvesterResultant 2 2 (cubicClass2Q1Poly a b y z) (cubicClass2Q2Poly a b y z) =
      (a + b) ^ 2 * cubicClass2Resultant a b y z := by
  let b₀ : F := a ^ 2 * y + b * z ^ 2 + (a + b) ^ 2 * z + a ^ 3 + b ^ 3
  let d₀ : F := a * y ^ 2 + (a + b) ^ 2 * y + b ^ 2 * z + (a + b) ^ 3 + b ^ 3
  have hmat : sylvesterMatrix 2 2 (cubicClass2Q1Poly a b y z) (cubicClass2Q2Poly a b y z) =
      sylvQuadTwo (a + b) (b ^ 2) b₀ (a ^ 2) d₀ :=
    sylvesterMatrix_quad_quad (a + b) (b ^ 2) b₀ (a ^ 2) d₀
  rw [sylvesterResultant_def, hmat, Matrix.det_succ_row_zero, Fin.sum_univ_four, ← sub_eq_zero]
  simp [sylvQuadTwo, Matrix.det_fin_three, Fin.succAbove, cubicClass2Resultant, b₀, d₀]
  ring_nf
  simp [CharTwo.ofNat_eq_mod, CharTwo.neg_eq]

/-- In characteristic $2$, $E_{a,b}(y, z)$ lies in the ideal generated by $Q_1$ and $Q_2$. -/
theorem cubicClass2Resultant_eq_comb {F : Type*} [CommRing F] [CharP F 2]
    (a b x y z : F) :
    cubicClass2Resultant a b y z =
      (cubicClass2Q1 a b x y z + cubicClass2Q2 a b x y z) ^ 2 +
        b ^ 2 * (a + b) * (cubicClass2Q1 a b x y z + cubicClass2Q2 a b x y z) +
        (a + b) ^ 3 * cubicClass2Q1 a b x y z := by
  simp only [cubicClass2Resultant, cubicClass2Q1, cubicClass2Q2]
  rw [← sub_eq_zero]
  ring_nf
  simp [CharTwo.ofNat_eq_mod, CharTwo.neg_eq]

/-- Any solution of $Q_1 = Q_2 = 0$ satisfies $E_{a,b}(y, z) = 0$. -/
theorem cubicClass2Resultant_eq_zero {F : Type*} [CommRing F] [CharP F 2]
    {a b x y z : F} (h1 : cubicClass2Q1 a b x y z = 0)
    (h2 : cubicClass2Q2 a b x y z = 0) :
    cubicClass2Resultant a b y z = 0 := by
  rw [cubicClass2Resultant_eq_comb a b x y z, h1, h2]
  simp

/-- The normalized two-variable polynomial $D_t(Y, Z)$ obtained by dividing $E_{a,b}(y, z)$
by $a^6$, with $t = a^{-1} b$, $Y = a^{-1} y$, $Z = a^{-1} z$. -/
def cubicClass2D {F : Type*} [CommRing F] (t Y Z : F) : F :=
  Y ^ 4 + t ^ 2 * (1 + t + t ^ 2) * Y ^ 2 + (1 + t) * (1 + t + t ^ 2) ^ 2 * Y +
    t ^ 2 * Z ^ 4 + (1 + t + t ^ 2) * Z ^ 2 + (1 + t) * (1 + t + t ^ 2) ^ 2 * Z +
    (1 + t + t ^ 2) ^ 3

/-- Homogeneity scaling relating $E_{a,b}(y, z)$ to $D_t(Y, Z)$ when $a \neq 0$. -/
theorem cubicClass2Resultant_scaling {F : Type*} [Field F] {a b y z : F} (ha : a ≠ 0) :
    cubicClass2Resultant a b y z =
      a ^ 6 * cubicClass2D (a⁻¹ * b) (a⁻¹ * y) (a⁻¹ * z) := by
  simp only [cubicClass2Resultant, cubicClass2D]
  field_simp [ha]

/-! ### Trace and quadratic non-solvability over odd-degree finite fields of char 2 -/

private theorem zmod_two_cast_odd {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [Nat.cast_add, Nat.cast_mul]
  simp [CharTwo.two_eq_zero]

private theorem trace_sq_eq_self {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] (u : F) :
    Algebra.trace (ZMod 2) F (u ^ 2) = Algebra.trace (ZMod 2) F u := by
  have : CharP F 2 := charP_two_of_algebra
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod]
  have hpow : (∑ i ∈ Finset.range (Module.finrank (ZMod 2) F), u ^ 2 ^ i) ^ 2 =
      ∑ i ∈ Finset.range (Module.finrank (ZMod 2) F), u ^ 2 ^ i := by
    have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F u
    rw [Nat.card_zmod] at htr
    rw [← htr, ← map_pow, ZMod.pow_card]
  rw [CharTwo.sum_sq] at hpow
  convert hpow using 2 with i _
  rw [← pow_mul, mul_comm 2, pow_mul]

private theorem trace_one_eq_one_of_odd_finrank {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Algebra.trace (ZMod 2) F 1 = 1 := by
  have h1 : (1 : F) = algebraMap (ZMod 2) F 1 := (map_one _).symm
  rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  exact zmod_two_cast_odd hm

private theorem sq_add_self_add_one_ne_zero_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) (u : F) :
    u ^ 2 + u + 1 ≠ 0 := by
  intro hu
  have htr := congrArg (Algebra.trace (ZMod 2) F) hu
  rw [map_add, map_add, map_zero, trace_sq_eq_self] at htr
  have hadd : Algebra.trace (ZMod 2) F u + Algebra.trace (ZMod 2) F u = 0 :=
    CharTwo.add_self_eq_zero _
  rw [hadd, zero_add, trace_one_eq_one_of_odd_finrank hm] at htr
  exact one_ne_zero htr

private theorem neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem sum_neg_one_pow_trace_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (α : F) :
    ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val =
      if α = 0 then (Fintype.card F : ℤ) else 0 := by
  split_ifs with hα
  · subst hα
    simp
  · have ⟨b, hb⟩ : ∃ b : F, Algebra.trace (ZMod 2) F (α * b) ≠ 0 := by
      have hnd := (traceForm_nondegenerate (ZMod 2) F).1 α
      simp_rw [Algebra.traceForm_apply] at hnd
      by_contra! hf
      exact hα (hnd hf)
    have hb1 : Algebra.trace (ZMod 2) F (α * b) = 1 := by
      have hlt : (Algebra.trace (ZMod 2) F (α * b)).val < 2 :=
        (Algebra.trace (ZMod 2) F (α * b)).isLt
      have hne0 : (Algebra.trace (ZMod 2) F (α * b)).val ≠ 0 := by
        intro hz
        exact hb (Fin.ext hz)
      have hval1 : (Algebra.trace (ZMod 2) F (α * b)).val = 1 := by omega
      exact Fin.ext hval1
    set S : ℤ := ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val
    have hshift : S = -S := by
      calc
        S = ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * (ω + b))).val := by
          simpa [S] using (Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ ↦ rfl).symm
        _ = ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (α * ω)).val * (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [mul_add, map_add, neg_one_pow_zmod_two_add, hb1]
          rfl
        _ = -S := by
          rw [← Finset.sum_mul]
          ring
    omega

/-! ### Exponential sum evaluation for $D_t(Y, Z)$ -/

/-- The trace-dual coefficient $M_1(\omega)$ for $Y^4$ in the exponential sum for $D_t(Y, Z)$. -/
def cubicClass2M1 {F : Type*} [CommRing F] (t ω : F) : F :=
  ω + ω ^ 2 * t ^ 4 * (1 + t + t ^ 2) ^ 2 + ω ^ 4 * (1 + t) ^ 4 * (1 + t + t ^ 2) ^ 8

/-- The trace-dual coefficient $M_2(\omega)$ for $Z^4$ in the exponential sum for $D_t(Y, Z)$. -/
def cubicClass2M2 {F : Type*} [CommRing F] (t ω : F) : F :=
  ω * t ^ 2 + ω ^ 2 * (1 + t + t ^ 2) ^ 2 + ω ^ 4 * (1 + t) ^ 4 * (1 + t + t ^ 2) ^ 8

/-- The kernel set $I = \{\omega \in F \mid M_1(\omega) = M_2(\omega) = 0\}$. -/
def cubicClass2Kernel {F : Type*} [CommRing F] [DecidableEq F] [Fintype F] (t : F) : Finset F :=
  Finset.univ.filter fun ω ↦ cubicClass2M1 t ω = 0 ∧ cubicClass2M2 t ω = 0

/-- Membership characterization $I = \{0, ((1 + t)^2 (1 + t + t^2)^2)^{-1}\}$ when
$1 + t \neq 0$ and $1 + t + t^2 \neq 0$ in characteristic $2$. -/
theorem mem_cubicClass2Kernel_iff {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    [CharP F 2] {t : F} (ht1 : 1 + t ≠ 0) (ht2 : 1 + t + t ^ 2 ≠ 0) (ω : F) :
    ω ∈ cubicClass2Kernel t ↔ ω = 0 ∨ ω = ((1 + t) ^ 2 * (1 + t + t ^ 2) ^ 2)⁻¹ := by
  simp only [cubicClass2Kernel, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm1, hm2⟩
    have hsum : (1 + t) ^ 2 * ω + (1 + t) ^ 4 * (1 + t + t ^ 2) ^ 2 * ω ^ 2 = 0 := by
      have hm12 : cubicClass2M1 t ω + cubicClass2M2 t ω = 0 := by rw [hm1, hm2, add_zero]
      simp only [cubicClass2M1, cubicClass2M2] at hm12
      rw [← hm12, ← sub_eq_zero]
      ring_nf
      simp [CharTwo.ofNat_eq_mod]
    have hfac : ω * (1 + t) ^ 2 * (1 + ω * (1 + t) ^ 2 * (1 + t + t ^ 2) ^ 2) = 0 := by
      linear_combination hsum
    rcases mul_eq_zero.mp hfac with hωu | hωinv
    · rcases mul_eq_zero.mp hωu with hω | hu
      · exact Or.inl hω
      · exact absurd (eq_zero_of_pow_eq_zero hu) ht1
    · right
      have hωmul : ω * ((1 + t) ^ 2 * (1 + t + t ^ 2) ^ 2) = 1 := by
        have := eq_neg_of_add_eq_zero_right hωinv
        rw [CharTwo.neg_eq] at this
        linear_combination this
      exact eq_inv_of_mul_eq_one_left hωmul
  · rintro (rfl | rfl)
    · simp [cubicClass2M1, cubicClass2M2]
    · constructor
      · simp only [cubicClass2M1]
        field_simp [ht1, ht2]
        ring_nf
        simp [CharTwo.ofNat_eq_mod]
      · simp only [cubicClass2M2]
        field_simp [ht1, ht2]
        ring_nf
        simp [CharTwo.ofNat_eq_mod]

/-- Trace reduction of $D_t(Y, Z) \cdot \omega$ into $Y^4$ and $Z^4$ components. -/
theorem trace_cubicClass2D_mul {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (t Y Z ω : F) :
    Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω) =
      Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω) +
        Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4) +
        Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4) := by
  have hsq : ∀ c u : F,
      Algebra.trace (ZMod 2) F (c * u ^ 2) = Algebra.trace (ZMod 2) F (c ^ 2 * u ^ 4) := by
    intro c u
    rw [← trace_sq_eq_self (c * u ^ 2)]
    ring_nf
  have hlin : ∀ c u : F,
      Algebra.trace (ZMod 2) F (c * u) = Algebra.trace (ZMod 2) F (c ^ 4 * u ^ 4) := by
    intro c u
    rw [← trace_sq_eq_self (c * u), ← trace_sq_eq_self ((c * u) ^ 2)]
    ring_nf
  have hsplit : cubicClass2D t Y Z * ω =
      (1 + t + t ^ 2) ^ 3 * ω +
        (ω * Y ^ 4 + (ω * t ^ 2 * (1 + t + t ^ 2)) * Y ^ 2 +
          (ω * (1 + t) * (1 + t + t ^ 2) ^ 2) * Y) +
        (ω * t ^ 2 * Z ^ 4 + (ω * (1 + t + t ^ 2)) * Z ^ 2 +
          (ω * (1 + t) * (1 + t + t ^ 2) ^ 2) * Z) := by
    simp only [cubicClass2D]
    ring
  rw [hsplit, map_add, map_add, map_add, map_add, map_add, map_add]
  rw [hsq (ω * t ^ 2 * (1 + t + t ^ 2)) Y, hlin (ω * (1 + t) * (1 + t + t ^ 2) ^ 2) Y]
  rw [hsq (ω * (1 + t + t ^ 2)) Z, hlin (ω * (1 + t) * (1 + t + t ^ 2) ^ 2) Z]
  have hm1 : Algebra.trace (ZMod 2) F (ω * Y ^ 4) +
      Algebra.trace (ZMod 2) F ((ω * t ^ 2 * (1 + t + t ^ 2)) ^ 2 * Y ^ 4) +
      Algebra.trace (ZMod 2) F ((ω * (1 + t) * (1 + t + t ^ 2) ^ 2) ^ 4 * Y ^ 4) =
      Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4) := by
    rw [← map_add, ← map_add]
    congr 1
    simp only [cubicClass2M1]
    ring
  have hm2 : Algebra.trace (ZMod 2) F (ω * t ^ 2 * Z ^ 4) +
      Algebra.trace (ZMod 2) F ((ω * (1 + t + t ^ 2)) ^ 2 * Z ^ 4) +
      Algebra.trace (ZMod 2) F ((ω * (1 + t) * (1 + t + t ^ 2) ^ 2) ^ 4 * Z ^ 4) =
      Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4) := by
    rw [← map_add, ← map_add]
    congr 1
    simp only [cubicClass2M2]
    ring
  rw [← hm1, ← hm2]

private theorem pow_four_bijective {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Bijective (fun x : F ↦ x ^ 4) := by
  have h2 : Function.Bijective (frobeniusEquiv F 2) := (frobeniusEquiv F 2).bijective
  have hcomp : (fun x : F ↦ x ^ 4) = ⇑(frobeniusEquiv F 2) ∘ ⇑(frobeniusEquiv F 2) := by
    ext x
    simp only [Function.comp_apply, frobeniusEquiv_def]
    ring
  rw [hcomp]
  exact h2.comp h2

/-- Expressing the triple exponential sum $S$ in terms of the number of roots of $D_t(Y, Z)$. -/
theorem expSum_cubicClass2D_eq_card_mul_filter {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (t : F) :
    (∑ Y : F, ∑ Z : F, ∑ ω : F,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val) =
      (Fintype.card F : ℤ) *
        (((Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦
          cubicClass2D t p.1 p.2 = 0).card : ℤ) := by
  have hinner : ∀ Y Z : F,
      (∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val) =
        if cubicClass2D t Y Z = 0 then (Fintype.card F : ℤ) else 0 :=
    fun Y Z ↦ sum_neg_one_pow_trace_mul (cubicClass2D t Y Z)
  simp_rw [hinner, ← Finset.sum_product']
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]

/-- Expressing the triple exponential sum $S$ as $(|F|)^2$ times the character sum over the
kernel $I = \mathrm{cubicClass2Kernel}\ t$. -/
theorem expSum_cubicClass2D_eq_sq_mul_kernel {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (t : F) :
    (∑ Y : F, ∑ Z : F, ∑ ω : F,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val) =
      (Fintype.card F : ℤ) ^ 2 *
        ∑ ω ∈ cubicClass2Kernel t,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω)).val := by
  have : CharP F 2 := charP_two_of_algebra
  have hbij : Function.Bijective (fun x : F ↦ x ^ 4) := pow_four_bijective
  have hswap :
      (∑ Y : F, ∑ Z : F, ∑ ω : F,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val) =
        ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω)).val *
          (∑ Y : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4)).val) *
          (∑ Z : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4)).val) := by
    rw [Finset.sum_comm]
    calc
      (∑ Z : F, ∑ Y : F, ∑ ω : F,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val)
        = ∑ Z : F, ∑ ω : F, ∑ Y : F,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ω : F, ∑ Z : F, ∑ Y : F,
            (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val := Finset.sum_comm
      _ = ∑ ω : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω)).val *
            (∑ Y : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4)).val) *
            (∑ Z : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4)).val) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hterm : ∀ Y Z : F,
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val =
                (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω)).val *
                  (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4)).val *
                  (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4)).val := by
            intro Y Z
            rw [trace_cubicClass2D_mul, neg_one_pow_zmod_two_add, neg_one_pow_zmod_two_add]
          simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  have hY : ∀ ω : F,
      (∑ Y : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * Y ^ 4)).val) =
        if cubicClass2M1 t ω = 0 then (Fintype.card F : ℤ) else 0 := by
    intro ω
    rw [Fintype.sum_bijective (fun x : F ↦ x ^ 4) hbij _
      (fun u : F ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M1 t ω * u)).val)
      (fun _ ↦ rfl)]
    exact sum_neg_one_pow_trace_mul (cubicClass2M1 t ω)
  have hZ : ∀ ω : F,
      (∑ Z : F, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * Z ^ 4)).val) =
        if cubicClass2M2 t ω = 0 then (Fintype.card F : ℤ) else 0 := by
    intro ω
    rw [Fintype.sum_bijective (fun x : F ↦ x ^ 4) hbij _
      (fun u : F ↦ (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2M2 t ω * u)).val)
      (fun _ ↦ rfl)]
    exact sum_neg_one_pow_trace_mul (cubicClass2M2 t ω)
  simp_rw [hY, hZ]
  rw [cubicClass2Kernel, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hm1 : cubicClass2M1 t ω = 0 <;> by_cases hm2 : cubicClass2M2 t ω = 0 <;>
    simp [hm1, hm2, mul_assoc, mul_left_comm, mul_comm, sq]

/-- Vanishing of the exponential sum $S = 0$ for $D_t(Y, Z)$ when $1 + t \neq 0$ and
$[F : \mathbb{F}_2]$ is odd. -/
theorem expSum_cubicClass2D_eq_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {t : F} (ht1 : 1 + t ≠ 0) :
    (∑ Y : F, ∑ Z : F, ∑ ω : F,
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F (cubicClass2D t Y Z * ω)).val) = 0 := by
  classical
  have : CharP F 2 := charP_two_of_algebra
  have ht2 : 1 + t + t ^ 2 ≠ 0 := by
    have heq : 1 + t + t ^ 2 = t ^ 2 + t + 1 := by ring
    rw [heq]
    exact sq_add_self_add_one_ne_zero_of_odd_finrank hm t
  rw [expSum_cubicClass2D_eq_sq_mul_kernel]
  set ω₀ : F := ((1 + t) ^ 2 * (1 + t + t ^ 2) ^ 2)⁻¹
  have hω₀_ne : ω₀ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 ht1) (pow_ne_zero 2 ht2))
  have hker : cubicClass2Kernel t = {0, ω₀} := by
    ext ω
    rw [mem_cubicClass2Kernel_iff ht1 ht2 ω, Finset.mem_insert, Finset.mem_singleton]
  rw [hker, Finset.sum_pair hω₀_ne.symm]
  have htr0 : (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * 0)).val = 1 := by
    simp
  have hsplit : (1 + t + t ^ 2) ^ 3 * ω₀ = 1 + (1 + t)⁻¹ + ((1 + t)⁻¹) ^ 2 := by
    dsimp [ω₀]
    field_simp [ht1, ht2]
    ring_nf
    simp [CharTwo.ofNat_eq_mod]
  have htrω₀ : Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω₀) = 1 := by
    rw [hsplit, map_add, map_add, trace_sq_eq_self, trace_one_eq_one_of_odd_finrank hm]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have htermω₀ : (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F ((1 + t + t ^ 2) ^ 3 * ω₀)).val = -1 := by
    rw [htrω₀]
    rfl
  rw [htr0, htermω₀]
  ring

/-- The number of $\mathbb{F}_{2^m}^2$-roots of $D_t(Y, Z)$ is zero when $1 + t \neq 0$ and
$[F : \mathbb{F}_2]$ is odd. -/
theorem card_roots_cubicClass2D_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) {t : F} (ht1 : 1 + t ≠ 0) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦ cubicClass2D t p.1 p.2 = 0).card = 0 := by
  have hS := expSum_cubicClass2D_eq_zero hm ht1
  rw [expSum_cubicClass2D_eq_card_mul_filter] at hS
  have hcard : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmul : (((Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦
      cubicClass2D t p.1 p.2 = 0).card : ℤ) = 0 :=
    (mul_eq_zero.mp hS).resolve_left hcard
  exact_mod_cast hmul

/-- Non-vanishing of $D_t(Y, Z)$ over odd-degree finite fields of characteristic $2$ whenever
$1 + t \neq 0$. -/
theorem cubicClass2D_ne_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hm : Odd (Module.finrank (ZMod 2) F)) {t : F} (ht1 : 1 + t ≠ 0) (Y Z : F) :
    cubicClass2D t Y Z ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F
  intro hD
  have hmem : (Y, Z) ∈ (Finset.univ ×ˢ Finset.univ).filter
      fun p : F × F ↦ cubicClass2D t p.1 p.2 = 0 := by
    simp [hD]
  have hpos : 0 < ((Finset.univ ×ˢ Finset.univ).filter
      fun p : F × F ↦ cubicClass2D t p.1 p.2 = 0).card :=
    Finset.card_pos.mpr ⟨(Y, Z), hmem⟩
  rw [card_roots_cubicClass2D_eq_zero hm ht1] at hpos
  exact Nat.lt_irrefl 0 hpos

/-! ### Main bijectivity theorems and concrete sanity checks -/

/-- Bijectivity of `cubicClass2Map F` for any finite field `F` of odd degree over $\mathbb{F}_2$. -/
theorem bijective_cubicClass2Map_of_odd_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (hm : Odd (Module.finrank (ZMod 2) F)) :
    Function.Bijective (cubicClass2Map F) := by
  have : CharP F 2 := charP_two_of_algebra
  let _ := Fintype.ofFinite F
  refine (Finite.injective_iff_bijective.mp ?_)
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ heq
  by_contra hne
  set x : F := x₁
  set y : F := y₁
  set z : F := z₁
  set a : F := x₁ + x₂
  set b : F := y₁ + y₂
  set c : F := z₁ + z₂
  have hx₂ : x₂ = x + a := by
    dsimp [x, a]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hy₂ : y₂ = y + b := by
    dsimp [y, b]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hz₂ : z₂ = z + c := by
    dsimp [z, c]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have habc_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨ha0, hb0, hc0⟩
    apply hne
    ext <;> simp [hx₂, hy₂, hz₂, ha0, hb0, hc0]
  rw [hx₂, hy₂, hz₂] at heq
  simp only [cubicClass2Map_apply, Prod.mk.injEq] at heq
  rcases heq with ⟨hd1, hd2, hd3⟩
  have h1 : cubicClass2Component (x + a) (y + b) (z + c) + cubicClass2Component x y z = 0 := by
    rw [hd1, CharTwo.add_self_eq_zero]
  have h2 : cubicClass2Component (y + b) (z + c) (x + a) + cubicClass2Component y z x = 0 := by
    rw [hd2, CharTwo.add_self_eq_zero]
  have h3 : cubicClass2Component (z + c) (x + a) (y + b) + cubicClass2Component z x y = 0 := by
    rw [hd3, CharTwo.add_self_eq_zero]
  by_cases hsum : a + b + c = 0
  · obtain ⟨hq1, hq2⟩ := cubicClass2_diff_eq_Q1_Q2 (x := x) (y := y) (z := z) hsum
    have hQ1 : cubicClass2Q1 a b x y z = 0 := hq1.symm.trans h2
    have hQ2 : cubicClass2Q2 a b x y z = 0 := hq2.symm.trans h3
    by_cases hab : a + b = 0
    · have hb_eq : b = a := by
        have := congrArg (· + b) hab
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
      have hc0 : c = 0 := by
        rw [hab, zero_add] at hsum
        exact hsum
      have ha0 : a ≠ 0 := by
        rcases habc_ne with ha | hb | hc
        · exact ha
        · rwa [hb_eq] at hb
        · exact absurd hc0 hc
      have hQsum : cubicClass2Q1 a b x y z + cubicClass2Q2 a b x y z = 0 := by
        rw [hQ1, hQ2, add_zero]
      have hquad : a ^ 3 * ((a⁻¹ * y + a⁻¹ * z) ^ 2 + (a⁻¹ * y + a⁻¹ * z) + 1) = 0 := by
        rw [← hQsum, hb_eq]
        simp only [cubicClass2Q1, cubicClass2Q2]
        field_simp [ha0]
        ring_nf
        simp [CharTwo.ofNat_eq_mod]
      rcases mul_eq_zero.mp hquad with ha3 | hu
      · exact ha0 (eq_zero_of_pow_eq_zero ha3)
      · exact sq_add_self_add_one_ne_zero_of_odd_finrank hm (a⁻¹ * y + a⁻¹ * z) hu
    · have hE : cubicClass2Resultant a b y z = 0 := cubicClass2Resultant_eq_zero hQ1 hQ2
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := by
          intro hb
          apply hab
          rw [ha0, hb, add_zero]
        have hquad : b ^ 6 * ((b⁻¹ * y + (b⁻¹ * z) ^ 2 + b⁻¹ * z) ^ 2 +
            (b⁻¹ * y + (b⁻¹ * z) ^ 2 + b⁻¹ * z) + 1) = 0 := by
          rw [← hE, ha0]
          simp only [cubicClass2Resultant]
          field_simp [hb0]
          ring_nf
          simp [CharTwo.ofNat_eq_mod]
        rcases mul_eq_zero.mp hquad with hb6 | hu
        · exact hb0 (eq_zero_of_pow_eq_zero hb6)
        · exact sq_add_self_add_one_ne_zero_of_odd_finrank hm (b⁻¹ * y + (b⁻¹ * z) ^ 2 + b⁻¹ * z) hu
      · have ht1 : 1 + a⁻¹ * b ≠ 0 := by
          intro ht
          apply hab
          have := congrArg (a * ·) ht
          field_simp [ha0] at this
          simpa [mul_zero] using this
        have hD : cubicClass2D (a⁻¹ * b) (a⁻¹ * y) (a⁻¹ * z) = 0 := by
          rw [cubicClass2Resultant_scaling ha0] at hE
          exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero 6 ha0)
        exact cubicClass2D_ne_zero hm ht1 (a⁻¹ * y) (a⁻¹ * z) hD
  · have hdiffsum := cubicClass2_diff_sum x y z a b c
    rw [h1, h2, h3, zero_add, zero_add] at hdiffsum
    have hquad : (a + b + c) ^ 3 *
        (((x + y + z) / (a + b + c)) ^ 2 + ((x + y + z) / (a + b + c)) + 1) = 0 := by
      rw [hdiffsum]
      field_simp [hsum]
      ring
    rcases mul_eq_zero.mp hquad with hcube | hu
    · exact hsum (eq_zero_of_pow_eq_zero hcube)
    · exact sq_add_self_add_one_ne_zero_of_odd_finrank hm ((x + y + z) / (a + b + c)) hu

/-- Bijectivity of `cubicClass2Map F` for any finite field `F` of characteristic $2$ and
cardinality $2^m$ with $m$ odd. -/
theorem bijective_cubicClass2Map_of_charP_two {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hm : Odd m) (hcard : Nat.card F = 2 ^ m) :
    Function.Bijective (cubicClass2Map F) := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfin : Module.finrank (ZMod 2) F = m := by
    have hpow : 2 ^ Module.finrank (ZMod 2) F = 2 ^ m := by
      rw [FiniteField.pow_finrank_eq_natCard 2 F, hcard]
    exact Nat.pow_right_injective (by norm_num) hpow
  exact bijective_cubicClass2Map_of_odd_finrank (hfin ▸ hm)

/-- For odd $m$, the rotatable map $F(x, y, z) = (f(x, y, z), f(y, z, x), f(z, x, y))$ is a
permutation of $\mathbb{F}_{2^m}^3$. -/
theorem bijective_cubicClass2Map_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass2Map (GaloisField 2 m)) := by
  have hm_ne : m ≠ 0 := hm.pos.ne'
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) = m := GaloisField.finrank 2 hm_ne
  exact bijective_cubicClass2Map_of_odd_finrank (cast (congrArg Odd hfin.symm) hm)

/-- Vector-space formulation: for odd $m$, `cubicClass2VecMap m` is a permutation of
$\mathrm{Fin}\ 3 \to \mathbb{F}_{2^m}$. -/
theorem bijective_cubicClass2VecMap_galoisField {m : ℕ} (hm : Odd m) :
    Function.Bijective (cubicClass2VecMap m) := by
  rw [cubicClass2VecMap_eq_conj m]
  exact (finThreeEquivProd (GaloisField 2 m)).symm.bijective.comp
    ((bijective_cubicClass2Map_galoisField hm).comp
      (finThreeEquivProd (GaloisField 2 m)).bijective)

/-! ### Concrete intended-domain sanity checks on $\mathbb{F}_{2^3}^3$ -/

/-- Concrete bijectivity check on $\mathbb{F}_8^3 = (\mathrm{GaloisField}\ 2\ 3)^3$. -/
theorem bijective_cubicClass2Map_galoisField_three :
    Function.Bijective (cubicClass2Map (GaloisField 2 3)) :=
  bijective_cubicClass2Map_galoisField (by decide : Odd 3)

/-- Concrete vector-space bijectivity check on $\mathrm{Fin}\ 3 \to \mathbb{F}_8$. -/
theorem bijective_cubicClass2VecMap_galoisField_three :
    Function.Bijective (cubicClass2VecMap 3) :=
  bijective_cubicClass2VecMap_galoisField (by decide : Odd 3)

/-- Concrete evaluation check on $\mathbb{F}_8^3$ at $(1, 1, 0)$. -/
theorem cubicClass2Map_galoisField_three_eval :
    cubicClass2Map (GaloisField 2 3) (1, 1, 0) = (1, 0, 1) := by
  simp only [cubicClass2Map_apply, cubicClass2Component_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ring_nf
    simp [CharTwo.ofNat_eq_mod]
  · ring_nf
    simp [CharTwo.ofNat_eq_mod]
  · ring_nf

end Papers.arxiv_2401_17094

