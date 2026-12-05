module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles, Mahmood Kamil Shihab,
   "Cauchy--Schwarz-type inequalities for additive functions", arXiv:2402.08587 (v1),
   https://arxiv.org/abs/2402.08587v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Direct Cauchy–Schwarz-Type Inequalities for Additive Functions

This module develops the Cauchy-additivity interface `IsAdditive` and formalizes Section 2 of
Zsolt Páles and Mahmood Kamil Shihab, *Cauchy--Schwarz-type inequalities for additive functions*
(`arXiv:2402.08587`), under standard Lean axioms.

Given a magma `(G, *)` (termed a groupoid in the source paper), any real-valued map `A : G → ℝ`
admitting a symmetric Levi–Civita decomposition `A (x * y) = ∑ i, f i x * f i y` satisfies the
multiplicative Cauchy–Schwarz-type inequality `A (x * y) ^ 2 ≤ A (x * x) * A (y * y)`. When
`(R, +, ·)` is a (not necessarily unital) commutative ring and `A : R → ℝ` is Cauchy-additive,
nonnegativity or nonpositivity of `A` on squares (or vanishing of `A`) implies
`A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` for all `x, y : R`. When `R` is a commutative ring with
unity, this three-way disjunction completely characterizes Cauchy-additive solutions of
`A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)`.

## Main declarations

- `Papers.arxiv_2402_08587.IsAdditive`: Cauchy-additivity predicate `∀ x y, f (x + y) = f x + f y`
  together with algebraic preservation, `AddMonoidHom` bundling (`IsAdditive.toAddMonoidHom`), and
  `ℕ`/`ℤ`/`ℚ`-linearity lemmas (`IsAdditive.map_nsmul`, `IsAdditive.map_zsmul`,
  `IsAdditive.map_ratCast_of_ring`).
- `Papers.arxiv_2402_08587.sq_le_mul_of_nonneg_quad_rat`: real discriminant bound `b ^ 2 ≤ a * c`
  for quadratic polynomials `a + 2 r b + r ^ 2 c` nonnegative at all rational `r : ℚ`.
- `Papers.arxiv_2402_08587.sq_apply_mul_le_of_exists_sum_mul_self` and
  `Papers.arxiv_2402_08587.sq_apply_mul_le_of_eq_sum_mul_self`: the direct inequality
  `A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` from symmetric Levi–Civita decompositions on `[Mul G]`.
- `Papers.arxiv_2402_08587.sq_apply_mul_le_of_isAdditive_nonUnital`: sufficient condition on any
  `[NonUnitalCommRing R]` for a Cauchy-additive function `A : R → ℝ` to satisfy
  `A (x * y) ^ 2 ≤ A (x * x) * A (y * y)`.
- `Papers.arxiv_2402_08587.eq_zero_or_nonneg_sq_or_nonpos_sq_of_sq_apply_mul_le`: converse
  three-way sign dichotomy on any unital `[CommRing R]`.
- `Papers.arxiv_2402_08587.sq_apply_mul_le_iff`: complete equivalence characterizing
  `∀ x y, A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)` for Cauchy-additive `A : R → ℝ` on `[CommRing R]`.
- `Papers.arxiv_2402_08587.exists_isAdditive_prod_real_sq_apply_mul_le` and
  `Papers.arxiv_2402_08587.exists_isAdditive_prod_real_not_sq_apply_mul_le`: non-vacuity and
  sign-dichotomy sharpness witnesses on the non-field commutative ring `ℝ × ℝ`.

## Source correspondence

- Section 2, Theorem 2.1 (`\label{T1+}`, equations `\label{E1*=}` and `\label{E1*<}`):
  `sq_apply_mul_le_of_exists_sum_mul_self` and `sq_apply_mul_le_of_eq_sum_mul_self`.
- Section 2, rational-to-real quadratic discriminant step in the proof of Theorem 2.2 (lines
  180–187): `sq_le_mul_of_nonneg_quad_rat`.
- Section 2, Theorem 2.2 (`\label{T1}`, equation `\label{E1<}`, lines 154–200):
  `sq_apply_mul_le_of_isAdditive_nonUnital` (forward implication on `[NonUnitalCommRing R]`),
  `eq_zero_or_nonneg_sq_or_nonpos_sq_of_sq_apply_mul_le` (converse implication on `[CommRing R]`),
  and `sq_apply_mul_le_iff` (full characterization on `[CommRing R]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08587

/-! ### Cauchy-additivity predicate and algebraic API -/

/-- A function between types equipped with addition is Cauchy-additive if it preserves binary sums:
`f (x + y) = f x + f y` for all `x` and `y`. -/
def IsAdditive {α β : Type*} [Add α] [Add β] (f : α → β) : Prop :=
  ∀ x y : α, f (x + y) = f x + f y

theorem isAdditive_def {α β : Type*} [Add α] [Add β] (f : α → β) :
    IsAdditive f = ∀ x y : α, f (x + y) = f x + f y := by
  rfl

@[grind =]
theorem isAdditive_iff {α β : Type*} [Add α] [Add β] {f : α → β} :
    IsAdditive f ↔ ∀ x y : α, f (x + y) = f x + f y := by
  rfl

@[simp]
theorem isAdditive_zero {α β : Type*} [Add α] [AddZeroClass β] :
    IsAdditive (0 : α → β) :=
  fun _ _ ↦ (zero_add 0).symm

@[simp]
theorem isAdditive_addMonoidHom {α β : Type*} [AddZeroClass α] [AddZeroClass β] (f : α →+ β) :
    IsAdditive f :=
  f.map_add

/-- Pointwise negation preserves Cauchy-additivity into an additive commutative group. -/
theorem IsAdditive.neg {α β : Type*} [Add α] [AddCommGroup β] {f : α → β} (hf : IsAdditive f) :
    IsAdditive (-f) := by
  intro x y
  simp only [Pi.neg_apply, hf x y, neg_add_rev, add_comm]

/-- Lambda-form pointwise negation preserves Cauchy-additivity into an additive commutative
group. -/
theorem IsAdditive.fun_neg {α β : Type*} [Add α] [AddCommGroup β] {f : α → β}
    (hf : IsAdditive f) :
    IsAdditive (fun x ↦ -f x) :=
  hf.neg

/-- Pointwise addition of Cauchy-additive maps into an additive commutative semigroup is
Cauchy-additive. -/
theorem IsAdditive.add {α β : Type*} [Add α] [AddCommSemigroup β] {f g : α → β}
    (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (f + g) := by
  intro x y
  simp only [Pi.add_apply, hf x y, hg x y, add_add_add_comm]

/-- Lambda-form pointwise addition of Cauchy-additive maps into an additive commutative semigroup
is Cauchy-additive. -/
theorem IsAdditive.fun_add {α β : Type*} [Add α] [AddCommSemigroup β] {f g : α → β}
    (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (fun x ↦ f x + g x) :=
  hf.add hg

/-- Pointwise subtraction of Cauchy-additive maps into an additive commutative group is
Cauchy-additive. -/
theorem IsAdditive.sub {α β : Type*} [Add α] [AddCommGroup β] {f g : α → β}
    (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (f - g) := by
  intro x y
  simp only [Pi.sub_apply, hf x y, hg x y, add_sub_add_comm]

/-- Lambda-form pointwise subtraction of Cauchy-additive maps into an additive commutative group is
Cauchy-additive. -/
theorem IsAdditive.fun_sub {α β : Type*} [Add α] [AddCommGroup β] {f g : α → β}
    (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (fun x ↦ f x - g x) :=
  hf.sub hg

/-- Right multiplication by a real constant preserves Cauchy-additivity of real-valued maps. -/
theorem IsAdditive.mul_const {α : Type*} [Add α] {f : α → ℝ} (hf : IsAdditive f) (c : ℝ) :
    IsAdditive (fun x ↦ f x * c) := by
  intro x y
  simp only [hf x y, add_mul]

/-- Left multiplication by a real constant preserves Cauchy-additivity of real-valued maps. -/
theorem IsAdditive.const_mul {α : Type*} [Add α] {f : α → ℝ} (hf : IsAdditive f) (c : ℝ) :
    IsAdditive (fun x ↦ c * f x) := by
  intro x y
  simp only [hf x y, mul_add]

/-- Division by a real constant preserves Cauchy-additivity of real-valued maps. -/
theorem IsAdditive.div_const {α : Type*} [Add α] {f : α → ℝ} (hf : IsAdditive f) (c : ℝ) :
    IsAdditive (fun x ↦ f x / c) := by
  intro x y
  simp only [hf x y, add_div]

/-- Every Cauchy-additive map from a type with zero into a left-cancellative additive monoid sends
`0` to `0`. -/
theorem IsAdditive.map_zero {α β : Type*} [AddZeroClass α] [AddLeftCancelMonoid β] {f : α → β}
    (hf : IsAdditive f) :
    f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← hf 0 0, add_zero, add_zero]

/-- Bundle a Cauchy-additive map into an additive group as an `AddMonoidHom`. -/
def IsAdditive.toAddMonoidHom {α β : Type*} [AddZeroClass α] [AddGroup β] {f : α → β}
    (hf : IsAdditive f) :
    α →+ β where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf

@[simp, grind =]
theorem IsAdditive.toAddMonoidHom_apply {α β : Type*} [AddZeroClass α] [AddGroup β] {f : α → β}
    (hf : IsAdditive f) (x : α) :
    hf.toAddMonoidHom x = f x := by
  rfl

/-- Every Cauchy-additive map between additive groups preserves negation. -/
theorem IsAdditive.map_neg {α β : Type*} [AddGroup α] [AddGroup β] {f : α → β}
    (hf : IsAdditive f) (x : α) :
    f (-x) = -f x :=
  hf.toAddMonoidHom.map_neg x

/-- Every Cauchy-additive map between additive groups preserves subtraction. -/
theorem IsAdditive.map_sub {α β : Type*} [AddGroup α] [AddGroup β] {f : α → β}
    (hf : IsAdditive f) (x y : α) :
    f (x - y) = f x - f y :=
  hf.toAddMonoidHom.map_sub x y

/-- Every real-valued Cauchy-additive map on an additive monoid is `ℕ`-homogeneous. -/
theorem IsAdditive.map_nsmul {α : Type*} [AddMonoid α] {f : α → ℝ}
    (hf : IsAdditive f) (n : ℕ) (x : α) :
    f (n • x) = (n : ℝ) * f x := by
  simpa only [IsAdditive.toAddMonoidHom_apply, nsmul_eq_mul] using
    _root_.map_nsmul hf.toAddMonoidHom n x

/-- Every real-valued Cauchy-additive map on an additive group is `ℤ`-homogeneous. -/
theorem IsAdditive.map_zsmul {α : Type*} [AddGroup α] {f : α → ℝ}
    (hf : IsAdditive f) (n : ℤ) (x : α) :
    f (n • x) = (n : ℝ) * f x := by
  simpa only [IsAdditive.toAddMonoidHom_apply, zsmul_eq_mul] using
    _root_.map_zsmul hf.toAddMonoidHom n x

/-- Every real-valued Cauchy-additive map on a characteristic-zero division ring satisfies
`f q = q * f 1` for all rational numbers `q : ℚ`. -/
theorem IsAdditive.map_ratCast_of_ring {R : Type*} [DivisionRing R] [CharZero R] {f : R → ℝ}
    (hf : IsAdditive f) (q : ℚ) :
    f (q : R) = (q : ℝ) * f 1 := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q.den • (q : R) = q.num • (1 : R) := by
    have hrat : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
    have hcast := congrArg ((↑) : ℚ → R) hrat
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at hcast
    rwa [nsmul_eq_mul, zsmul_one]
  have hf_eq := congrArg f hq
  rw [hf.map_nsmul, hf.map_zsmul] at hf_eq
  calc
    f (q : R) = ((q.den : ℝ) * f (q : R)) / (q.den : ℝ) := by
      rw [mul_div_cancel_left₀ _ hden_ne]
    _ = ((q.num : ℝ) * f 1) / (q.den : ℝ) := by rw [hf_eq]
    _ = ((q.num : ℝ) / (q.den : ℝ)) * f 1 := by ring
    _ = (q : ℝ) * f 1 := by rw [Rat.cast_def]

/-! ### Quadratic discriminant inequality from rational nonnegativity -/

/-- If a real quadratic polynomial `a + 2 * r * b + r ^ 2 * c` is nonnegative at every rational
number `r : ℚ`, then by density of `ℚ` in `ℝ` it is nonnegative on `ℝ` and its reduced discriminant
is nonpositive: `b ^ 2 ≤ a * c`. -/
theorem sq_le_mul_of_nonneg_quad_rat {a b c : ℝ}
    (h : ∀ r : ℚ, 0 ≤ a + 2 * (r : ℝ) * b + (r : ℝ) ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have hreal : ∀ r : ℝ, 0 ≤ a + 2 * r * b + r ^ 2 * c := fun r ↦
    Rat.denseRange_cast.induction (fun _ ⟨q, hq⟩ ↦ hq ▸ h q)
      (isClosed_le continuous_const (by fun_prop)) r
  have ha : 0 ≤ a := by simpa using hreal 0
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exfalso
    have hnc : 0 < -c := neg_pos.mpr hc
    let t : ℝ := 1 + (a + 1) / (-c)
    have ht_gt : 1 < t := by
      dsimp [t]
      linarith [div_pos (by linarith : 0 < a + 1) hnc]
    have ht_mul : t * (-c) = -c + a + 1 := by
      dsimp [t]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hnc.ne']
      ring
    have ht_sq : t * (-c) ≤ t ^ 2 * (-c) := by
      have hdiff : 0 ≤ (t ^ 2 - t) * (-c) := by
        have ht_sub : 0 ≤ t ^ 2 - t := by nlinarith
        positivity
      linarith
    have hpos := hreal t
    have hneg := hreal (-t)
    linarith
  · by_cases hb : b = 0
    · simp [hb]
    · exfalso
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
      have hval := hreal (-(a + 1) / (2 * b))
      have hsimp : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
        field_simp
      linarith
  · have hval := hreal (-b / c)
    have hmul : 0 ≤ c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) :=
      mul_nonneg hc.le hval
    have hident : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      have hc_ne : c ≠ 0 := hc.ne'
      field_simp
      ring
    linarith

/-! ### Direct multiplicative Cauchy–Schwarz-type inequalities -/

/-- Indexed symmetric Levi–Civita inequality on a magma: if `A (x * y) = ∑ i, f i x * f i y` for
all `x, y : G`, then `A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` for all `x, y : G`. -/
theorem sq_apply_mul_le_of_eq_sum_mul_self {G : Type*} [Mul G] {A : G → ℝ} {n : ℕ}
    (f : Fin n → G → ℝ) (h : ∀ x y : G, A (x * y) = ∑ i, f i x * f i y) (x y : G) :
    A (x * y) ^ 2 ≤ A (x * x) * A (y * y) := by
  calc
    A (x * y) ^ 2 = (∑ i, f i x * f i y) ^ 2 := by rw [h x y]
    _ ≤ (∑ i, f i x ^ 2) * ∑ i, f i y ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ f i x) (fun i ↦ f i y)
    _ = A (x * x) * A (y * y) := by simp only [h x x, h y y, sq]

/-- Existential symmetric Levi–Civita inequality on a magma: if there exist `n : ℕ` and component
functions `f : Fin n → G → ℝ` such that `A (x * y) = ∑ i, f i x * f i y` for all `x, y : G`, then
`A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` for all `x, y : G`. -/
theorem sq_apply_mul_le_of_exists_sum_mul_self {G : Type*} [Mul G] {A : G → ℝ}
    (h : ∃ (n : ℕ) (f : Fin n → G → ℝ), ∀ x y : G, A (x * y) = ∑ i, f i x * f i y)
    (x y : G) :
    A (x * y) ^ 2 ≤ A (x * x) * A (y * y) := by
  obtain ⟨_, f, hf⟩ := h
  exact sq_apply_mul_le_of_eq_sum_mul_self f hf x y

private lemma sq_apply_mul_le_of_nonneg_sq_nonUnital {R : Type*} [NonUnitalCommRing R]
    {A : R → ℝ} (hA : IsAdditive A) (hpos : ∀ x : R, 0 ≤ A (x * x)) (x y : R) :
    A (x * y) ^ 2 ≤ A (x * x) * A (y * y) := by
  apply sq_le_mul_of_nonneg_quad_rat
  intro r
  let n : ℤ := r.den
  let k : ℤ := r.num
  have hn_ne : (n : ℝ) ≠ 0 := by
    dsimp only [n]
    exact_mod_cast r.den_nz
  have hn_sq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hn_ne
  have hexpand :
      (n • x + k • y) * (n • x + k • y) =
        (n * n) • (x * x) + (2 * n * k) • (x * y) + (k * k) • (y * y) := by
    have hsmul : ∀ (a b : ℤ) (u v : R), (a • u) * (b • v) = (a * b) • (u * v) :=
      fun a b u v ↦ by
        rw [smul_mul_assoc, mul_comm u (b • v), smul_mul_assoc, mul_comm v u, smul_smul]
    rw [mul_add, add_mul, add_mul, hsmul, hsmul, hsmul, hsmul, mul_comm y x, mul_comm k n]
    rw [add_assoc ((n * n) • (x * x)), ← add_assoc ((n * k) • (x * y)), ← add_smul, ← two_mul,
      ← mul_assoc 2 n k, ← add_assoc]
  have hquad_int :
      0 ≤ (n : ℝ) ^ 2 * A (x * x) + 2 * (n : ℝ) * (k : ℝ) * A (x * y) +
        (k : ℝ) ^ 2 * A (y * y) := by
    have hz := hpos (n • x + k • y)
    rw [hexpand, hA, hA, hA.map_zsmul, hA.map_zsmul, hA.map_zsmul] at hz
    push_cast at hz
    linarith
  have hr : (r : ℝ) = (k : ℝ) / (n : ℝ) := by
    dsimp only [n, k]
    rw [Rat.cast_def, Int.cast_natCast]
  have hprod :
      (n : ℝ) ^ 2 * (A (x * x) + 2 * (r : ℝ) * A (x * y) + (r : ℝ) ^ 2 * A (y * y)) =
        (n : ℝ) ^ 2 * A (x * x) + 2 * (n : ℝ) * (k : ℝ) * A (x * y) + (k : ℝ) ^ 2 * A (y * y) := by
    rw [hr]
    field_simp
  exact nonneg_of_mul_nonneg_right (hprod.symm ▸ hquad_int) hn_sq_pos

/-- Over any (not necessarily unital) commutative ring `R`, if `A : R → ℝ` is Cauchy-additive and
either vanishes identically, is nonnegative on all squares `x * x`, or is nonpositive on all squares
`x * x`, then `A (x * y) ^ 2 ≤ A (x * x) * A (y * y)` holds for all `x, y : R`. -/
theorem sq_apply_mul_le_of_isAdditive_nonUnital {R : Type*} [NonUnitalCommRing R]
    {A : R → ℝ} (hA : IsAdditive A)
    (h : A = 0 ∨ (∀ x : R, 0 ≤ A (x * x)) ∨ (∀ x : R, A (x * x) ≤ 0))
    (x y : R) :
    A (x * y) ^ 2 ≤ A (x * x) * A (y * y) := by
  rcases h with rfl | hpos | hneg
  · simp
  · exact sq_apply_mul_le_of_nonneg_sq_nonUnital hA hpos x y
  · have hneg' : ∀ z : R, 0 ≤ (-A) (z * z) := fun z ↦ neg_nonneg.mpr (hneg z)
    have hineq := sq_apply_mul_le_of_nonneg_sq_nonUnital hA.neg hneg' x y
    simpa only [Pi.neg_apply, neg_sq, neg_mul_neg] using hineq

/-- Over a commutative ring `R` with unity, any function `A : R → ℝ` satisfying
`A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)` for all `x, y : R` either vanishes identically, is
nonnegative on all squares, or is nonpositive on all squares. -/
theorem eq_zero_or_nonneg_sq_or_nonpos_sq_of_sq_apply_mul_le {R : Type*} [CommRing R]
    {A : R → ℝ}
    (h : ∀ x y : R, A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)) :
    A = 0 ∨ (∀ x : R, 0 ≤ A (x ^ 2)) ∨ (∀ x : R, A (x ^ 2) ≤ 0) := by
  have h1 : ∀ x : R, A x ^ 2 ≤ A (x ^ 2) * A 1 := fun x ↦ by
    simpa only [mul_one, one_pow] using h x 1
  rcases lt_trichotomy (A 1) 0 with hlt | h0 | hgt
  · right
    right
    intro x
    have hx := h1 x
    have hsq : 0 ≤ A x ^ 2 := sq_nonneg (A x)
    nlinarith
  · left
    ext x
    have hx := h1 x
    rw [h0, mul_zero] at hx
    exact sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg (A x)))
  · right
    left
    intro x
    have hx := h1 x
    have hsq : 0 ≤ A x ^ 2 := sq_nonneg (A x)
    nlinarith

/-- Over a commutative ring `R` with unity, a Cauchy-additive function `A : R → ℝ` satisfies
`A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)` for all `x, y : R` if and only if `A = 0`, `A` is
nonnegative on all squares, or `A` is nonpositive on all squares. -/
theorem sq_apply_mul_le_iff {R : Type*} [CommRing R] {A : R → ℝ}
    (hA : IsAdditive A) :
    (∀ x y : R, A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)) ↔
      A = 0 ∨ (∀ x : R, 0 ≤ A (x ^ 2)) ∨ (∀ x : R, A (x ^ 2) ≤ 0) where
  mp := eq_zero_or_nonneg_sq_or_nonpos_sq_of_sq_apply_mul_le
  mpr h x y := by
    rw [sq x, sq y]
    exact sq_apply_mul_le_of_isAdditive_nonUnital hA (by simpa only [sq] using h) x y

/-! ### Non-vacuity and sharpness benchmarks on a non-field commutative ring -/

/-- Non-vacuity witness on the non-field commutative ring `ℝ × ℝ`: the weighted trace
`p ↦ 2 * p.1 + 3 * p.2` is a nonzero Cauchy-additive map that is nonnegative on all squares and
satisfies `A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2)` globally while `ℝ × ℝ` possesses nontrivial zero
divisors. -/
theorem exists_isAdditive_prod_real_sq_apply_mul_le :
    ∃ A : ℝ × ℝ → ℝ,
      IsAdditive A ∧
      A ≠ 0 ∧
      (∀ p : ℝ × ℝ, 0 ≤ A (p ^ 2)) ∧
      (∃ x y : ℝ × ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      ∀ x y : ℝ × ℝ, A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2) := by
  let A : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + 3 * p.2
  have hA : IsAdditive A := by
    intro x y
    dsimp [A]
    ring
  have hne : A ≠ 0 := by
    intro h0
    have hval : A (1, 0) = 0 := congrFun h0 (1, 0)
    dsimp [A] at hval
    linarith
  have hpos : ∀ p : ℝ × ℝ, 0 ≤ A (p ^ 2) := by
    intro p
    change 0 ≤ 2 * (p.1 ^ 2) + 3 * (p.2 ^ 2)
    positivity
  have hzd : ∃ x y : ℝ × ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
    refine ⟨(1, 0), (0, 1), ?_, ?_, ?_⟩
    · intro h
      have : (1 : ℝ) = 0 := congrArg Prod.fst h
      linarith
    · intro h
      have : (1 : ℝ) = 0 := congrArg Prod.snd h
      linarith
    · ext <;> simp
  exact ⟨A, hA, hne, hpos, hzd, (sq_apply_mul_le_iff hA).mpr (Or.inr (Or.inl hpos))⟩

/-- Sign-dichotomy sharpness witness on `ℝ × ℝ`: the indefinite Cauchy-additive map
`p ↦ p.1 - p.2` takes both positive and negative values on squares, so it violates the direct
Cauchy–Schwarz-type multiplicative inequality. -/
theorem exists_isAdditive_prod_real_not_sq_apply_mul_le :
    ∃ A : ℝ × ℝ → ℝ,
      IsAdditive A ∧
      (∃ p : ℝ × ℝ, 0 < A (p ^ 2)) ∧
      (∃ q : ℝ × ℝ, A (q ^ 2) < 0) ∧
      ¬ ∀ x y : ℝ × ℝ, A (x * y) ^ 2 ≤ A (x ^ 2) * A (y ^ 2) := by
  let A : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
  have hA : IsAdditive A := by
    intro x y
    dsimp [A]
    ring
  have hp : 0 < A ((1, 0) ^ 2) := by
    change (0 : ℝ) < 1 ^ 2 - 0 ^ 2
    linarith
  have hq : A ((0, 1) ^ 2) < 0 := by
    change (0 : ℝ) ^ 2 - 1 ^ 2 < 0
    linarith
  refine ⟨A, hA, ⟨(1, 0), hp⟩, ⟨(0, 1), hq⟩, ?_⟩
  rw [sq_apply_mul_le_iff hA]
  rintro (h0 | hnonneg | hnonpos)
  · rw [h0] at hp
    exact lt_irrefl 0 hp
  · exact not_lt_of_ge (hnonneg (0, 1)) hq
  · exact not_lt_of_ge (hnonpos (1, 0)) hp

end Papers.arxiv_2402_08587
