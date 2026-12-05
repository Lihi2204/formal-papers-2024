module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00518.AdditiveFunctions

import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# First-Order Quadratic Moment Functions and the Spadesuit Equation

This module formalizes the characterization of quadratic first-order moment functions
`q : F → K` satisfying `q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x` for two field
homomorphisms `φ₁, φ₂ : F → K` in characteristic zero via additive solutions `a : F → K` of the
spadesuit equation `SatisfiesSpadesuit φ₁ φ₂ a`, the diagonal specialization `φ₁ = φ₂` to
second-order derivations (including its image-condition and automorphism repairs and an explicit
characteristic-zero counterexample over `RatFunc ℚ`), and the open problem solution space together
with its vector-space structure and derivation families, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.SatisfiesSpadesuit`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_def`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_iff`,
  `Papers.arxiv_2403_00518.SatisfiesSpadesuit.symm`,
  `Papers.arxiv_2403_00518.SatisfiesSpadesuit.map_one`,
  `Papers.arxiv_2403_00518.SatisfiesSpadesuit.map_one_of_nonUnital`:
  predicate for the trilinear spadesuit functional equation and its basic properties.
- `Papers.arxiv_2403_00518.isQuadraticFun_two_mul_add_sub_sq`,
  `Papers.arxiv_2403_00518.moment1_of_satisfiesSpadesuit`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_moment1_of_satisfiesSpadesuit`,
  `Papers.arxiv_2403_00518.exists_satisfiesSpadesuit_of_isQuadraticFun_sq`,
  `Papers.arxiv_2403_00518.exists_satisfiesSpadesuit_of_isQuadraticFun_moment1`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_moment1_iff`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_nonUnitalMoment1_iff`,
  `Papers.arxiv_2403_00518.isQuadraticFun_moment1_iff_sq`:
  both directions of the first-order moment characterization for unital and non-unital
  homomorphisms and equivalence with the squaring equation `q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x`.
- `Papers.arxiv_2403_00518.SatisfiesSpadesuit.cubic_of_eq`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_subtype_iff_cubic`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_subtype_iff_isHigherDerivation_two`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_diag_iff_cubic`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_diag_iff_exists_higherDerivation_range`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_diag_range_subset_iff`,
  `Papers.arxiv_2403_00518.satisfiesSpadesuit_ringEquiv_diag_iff`,
  `Papers.arxiv_2403_00518.exists_counterexample_spadesuit_diag_range`,
  `Papers.arxiv_2403_00518.exists_counterexample_spadesuit_diag_higherDerivation`:
  diagonal `φ₁ = φ₂` reduction to `𝒟₂(φ(F), K)`, image-condition and automorphism repairs, and
  explicit `RatFunc ℚ` counterexample.
- `Papers.arxiv_2403_00518.OpenProblemSpadesuitSolutions`,
  `Papers.arxiv_2403_00518.openProblemSpadesuitSolutions_def`,
  `Papers.arxiv_2403_00518.mem_openProblemSpadesuitSolutions`,
  `Papers.arxiv_2403_00518.mem_openProblemSpadesuitSolutions_iff_of_charZero`,
  `Papers.arxiv_2403_00518.zero_mem_openProblemSpadesuitSolutions`,
  `Papers.arxiv_2403_00518.add_mem_openProblemSpadesuitSolutions`,
  `Papers.arxiv_2403_00518.smul_mem_openProblemSpadesuitSolutions`,
  `Papers.arxiv_2403_00518.openProblemSpadesuitSubmodule`,
  `Papers.arxiv_2403_00518.mem_openProblemSpadesuitSolutions_of_homDerivation_left`,
  `Papers.arxiv_2403_00518.moment1_formula_of_homDerivation_left`,
  `Papers.arxiv_2403_00518.mem_openProblemSpadesuitSolutions_of_homDerivation_right`,
  `Papers.arxiv_2403_00518.moment1_formula_of_homDerivation_right`,
  `Papers.arxiv_2403_00518.openProblemSpadesuitSolutions_diag`:
  the open-problem solution space, its `K`-linear structure, and known solution families.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.00518v1`, Section 2,
lines 1176–1386):
- Proposition 1 (`\label{prop_moment1}`, `main.tex:1187–1338`):
  `SatisfiesSpadesuit`, `isQuadraticFun_two_mul_add_sub_sq`, `moment1_of_satisfiesSpadesuit`,
  `isQuadraticFun_and_moment1_of_satisfiesSpadesuit`,
  `exists_satisfiesSpadesuit_of_isQuadraticFun_sq`,
  `exists_satisfiesSpadesuit_of_isQuadraticFun_moment1`, `isQuadraticFun_and_moment1_iff`,
  `isQuadraticFun_and_nonUnitalMoment1_iff`, `isQuadraticFun_moment1_iff_sq`.
- Remark 7 (`main.tex:1341–1371`):
  `SatisfiesSpadesuit.cubic_of_eq`, `satisfiesSpadesuit_subtype_iff_cubic`,
  `satisfiesSpadesuit_subtype_iff_isHigherDerivation_two`, `satisfiesSpadesuit_diag_iff_cubic`,
  `satisfiesSpadesuit_diag_iff_exists_higherDerivation_range`,
  `satisfiesSpadesuit_diag_range_subset_iff`, `satisfiesSpadesuit_ringEquiv_diag_iff`,
  `exists_counterexample_spadesuit_diag_range`,
  `exists_counterexample_spadesuit_diag_higherDerivation` (see also
  `cubic_typo_counterexample` in `Papers/arxiv_2403_00518/KissLaczkovich.lean`).
- Open Problem (`main.tex:1373–1386`):
  `OpenProblemSpadesuitSolutions`, `openProblemSpadesuitSubmodule`,
  `mem_openProblemSpadesuitSolutions_of_homDerivation_left`,
  `mem_openProblemSpadesuitSolutions_of_homDerivation_right`,
  `openProblemSpadesuitSolutions_diag`.

## Formalization Notes

In `main.tex:1341–1371` (Remark 7):
1. The displayed cubic equation prints `-6 x a(x²)` (and `-6 φ(x) a(x²)`) where the actual
   specialization of `(\spadesuit)` at `x = y = z` and `φ₁ = φ₂` yields
   `2 a(x³) - 6 φ(x) a(x²) + 6 φ(x)² a(x) = 0`, i.e., `a(x³) - 3 φ(x) a(x²) + 3 φ(x)² a(x) = 0`;
   see `cubic_typo_counterexample` in `KissLaczkovich.lean`.
2. In the case `φ₁ = φ₂ = φ`, defining `d(x) = φ⁻¹(a(x))` to write `a = φ ∘ d` requires
   `Set.range a ⊆ Set.range φ` (or `φ` to be an automorphism of `K`): without surjectivity or an
   image assumption, the unconditional characterization uses a second-order derivation
   `d ∈ 𝒟₂(φ(F), K)` on `φ.fieldRange`, and `exists_counterexample_spadesuit_diag_range` exhibits
   a solution on `K = RatFunc ℚ`, `F = ⊤`, `φ(f(X)) = f(X²)`, `a(f) = (d/dX)(φ(f))` whose value
   `a(X) = 2 X` leaves `Set.range φ`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_00518

/-! ### 1. The spadesuit equation and first-order quadratic moments -/

section Spadesuit

variable {K : Type*} [Field K]

/-- The trilinear spadesuit functional equation for a map `a : F → K` with respect to two maps
`φ₁, φ₂ : F → K`. -/
def SatisfiesSpadesuit {F : Subfield K} (φ₁ φ₂ a : F → K) : Prop :=
  ∀ x y z : F,
    2 * a (x * y * z) -
      (φ₁ x + φ₂ x) * a (y * z) -
      (φ₁ y + φ₂ y) * a (x * z) -
      (φ₁ z + φ₂ z) * a (x * y) +
      (φ₁ x * φ₂ y + φ₂ x * φ₁ y) * a z +
      (φ₁ x * φ₂ z + φ₂ x * φ₁ z) * a y +
      (φ₁ y * φ₂ z + φ₂ y * φ₁ z) * a x = 0

/-- Definitional expansion of `SatisfiesSpadesuit`. -/
theorem satisfiesSpadesuit_def {F : Subfield K} :
    @SatisfiesSpadesuit K _ F = fun φ₁ φ₂ a ↦
      ∀ x y z : F,
        2 * a (x * y * z) -
          (φ₁ x + φ₂ x) * a (y * z) -
          (φ₁ y + φ₂ y) * a (x * z) -
          (φ₁ z + φ₂ z) * a (x * y) +
          (φ₁ x * φ₂ y + φ₂ x * φ₁ y) * a z +
          (φ₁ x * φ₂ z + φ₂ x * φ₁ z) * a y +
          (φ₁ y * φ₂ z + φ₂ y * φ₁ z) * a x = 0 := by
  rfl

/-- Characterization of `SatisfiesSpadesuit φ₁ φ₂ a` by its defining identity on triples. -/
@[simp]
theorem satisfiesSpadesuit_iff {F : Subfield K} {φ₁ φ₂ a : F → K} :
    SatisfiesSpadesuit φ₁ φ₂ a ↔
      ∀ x y z : F,
        2 * a (x * y * z) -
          (φ₁ x + φ₂ x) * a (y * z) -
          (φ₁ y + φ₂ y) * a (x * z) -
          (φ₁ z + φ₂ z) * a (x * y) +
          (φ₁ x * φ₂ y + φ₂ x * φ₁ y) * a z +
          (φ₁ x * φ₂ z + φ₂ x * φ₁ z) * a y +
          (φ₁ y * φ₂ z + φ₂ y * φ₁ z) * a x = 0 := by
  rfl

/-- Symmetry of `SatisfiesSpadesuit` in the two maps `φ₁` and `φ₂`. -/
theorem SatisfiesSpadesuit.symm {F : Subfield K} {φ₁ φ₂ a : F → K}
    (h : SatisfiesSpadesuit φ₁ φ₂ a) : SatisfiesSpadesuit φ₂ φ₁ a := by
  rw [satisfiesSpadesuit_iff] at h ⊢
  intro x y z
  linear_combination h x y z

/-- In characteristic zero, any solution `a` of the spadesuit equation for unital ring
homomorphisms `φ₁, φ₂ : F →+* K` vanishes at `1`. -/
theorem SatisfiesSpadesuit.map_one [CharZero K] {F : Subfield K} {φ₁ φ₂ : F →+* K} {a : F → K}
    (h : SatisfiesSpadesuit φ₁ φ₂ a) : a 1 = 0 := by
  have h1 := satisfiesSpadesuit_iff.mp h 1 1 1
  simp only [mul_one, RingHom.map_one] at h1
  have h2 : (2 : K) * a 1 = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- In characteristic zero, any solution `a` of the spadesuit equation for arbitrary non-unital
ring homomorphisms `φ₁, φ₂ : F →ₙ+* K` vanishes at `1`. -/
theorem SatisfiesSpadesuit.map_one_of_nonUnital [CharZero K] {F : Subfield K}
    {φ₁ φ₂ : F →ₙ+* K} {a : F → K} (h : SatisfiesSpadesuit φ₁ φ₂ a) : a 1 = 0 := by
  have h1 := satisfiesSpadesuit_iff.mp h 1 1 1
  simp only [mul_one] at h1
  have hidem : ∀ φ : F →ₙ+* K, φ 1 = 0 ∨ φ 1 = 1 := fun φ ↦ by
    have hm : φ 1 * φ 1 = φ 1 := by rw [← map_mul, mul_one]
    have hfac : φ 1 * (φ 1 - 1) = 0 := by linear_combination hm
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  rcases hidem φ₁ with hφ1 | hφ1 <;> rcases hidem φ₂ with hφ2 | hφ2
  · rw [hφ1, hφ2] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : K) * a 1 = 0)).resolve_left
      (by norm_num)
  · rw [hφ1, hφ2] at h1
    linear_combination -h1
  · rw [hφ1, hφ2] at h1
    linear_combination -h1
  · rw [hφ1, hφ2] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : K) * a 1 = 0)).resolve_left
      (by norm_num)

/-- For any additive maps `φ₁, φ₂ : F →ₙ+* K` and any additive `a : F → K`, the function
`x ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)` is quadratic. -/
theorem isQuadraticFun_two_mul_add_sub_sq {F : Subfield K} (φ₁ φ₂ : F →ₙ+* K) {a : F → K}
    (ha : ∀ x y : F, a (x + y) = a x + a y) :
    IsQuadraticFun (fun x : F ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)) := by
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨fun x y ↦ (φ₁ x + φ₂ x) * a y + (φ₁ y + φ₂ y) * a x - a (x * y),
    fun x y ↦ by dsimp only; rw [mul_comm x y]; ring,
    fun x y z ↦ by dsimp only; simp only [map_add, add_mul, ha]; ring,
    fun x y z ↦ by dsimp only; simp only [map_add, mul_add, ha]; ring,
    fun x ↦ by dsimp only; rw [sq]; ring⟩

/-- Converse algebraic identity: in characteristic zero, if `a : F → K` satisfies the spadesuit
equation for non-unital ring homomorphisms `φ₁, φ₂ : F →ₙ+* K`, then
`q x := 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)` satisfies
`q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x` for all `x, y : F`. -/
theorem moment1_of_satisfiesSpadesuit [CharZero K] {F : Subfield K} (φ₁ φ₂ : F →ₙ+* K)
    {a : F → K} (hsp : SatisfiesSpadesuit φ₁ φ₂ a) :
    let q : F → K := fun x ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)
    ∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x := by
  intro q x y
  have h1 := satisfiesSpadesuit_iff.mp hsp x x (y ^ 2)
  have h2 := satisfiesSpadesuit_iff.mp hsp x y (x * y)
  have h3 := satisfiesSpadesuit_iff.mp hsp x x y
  have hsq1y : φ₁ (y ^ 2) = φ₁ y ^ 2 := by rw [sq, map_mul, sq]
  have hsq2y : φ₂ (y ^ 2) = φ₂ y ^ 2 := by rw [sq, map_mul, sq]
  have heq1 : x * x * y ^ 2 = (x * y) ^ 2 := by ring
  have heq2 : x * y * (x * y) = (x * y) ^ 2 := by ring
  have heq3 : x * x = x ^ 2 := (sq x).symm
  have heq4 : x * (x * y) = x ^ 2 * y := by ring
  have heq5 : y * (x * y) = x * y ^ 2 := by ring
  rw [heq1, heq3, hsq1y, hsq2y] at h1
  rw [heq2, heq4, heq5, map_mul, map_mul] at h2
  rw [heq3] at h3
  have hdiff : (2 : K) * (q (x * y) - (φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x)) = 0 := by
    simp only [q, map_mul]
    linear_combination h1 - 2 * h2 - (φ₁ y + φ₂ y) * h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

/-- Converse direction of the first-order moment characterization: for non-unital ring
homomorphisms `φ₁, φ₂ : F →ₙ+* K` in characteristic zero, any additive solution `a : F → K` of
the spadesuit equation induces a quadratic first-order moment function
`q x := 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)`. -/
theorem isQuadraticFun_and_moment1_of_satisfiesSpadesuit [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →ₙ+* K) {a : F → K} (ha : ∀ x y : F, a (x + y) = a x + a y)
    (hsp : SatisfiesSpadesuit φ₁ φ₂ a) :
    let q : F → K := fun x ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)
    IsQuadraticFun q ∧ ∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x :=
  ⟨isQuadraticFun_two_mul_add_sub_sq φ₁ φ₂ ha, moment1_of_satisfiesSpadesuit φ₁ φ₂ hsp⟩

private theorem isSymmetric_of_swap_local {G S : Type*} {n : ℕ} {A : (Fin n → G) → S}
    (hswap : ∀ (i j : Fin n) (x : Fin n → G), A (x ∘ Equiv.swap i j) = A x) :
    IsSymmetric n A := by
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f i j _ ih =>
    intro x
    have hcomp : x ∘ (Equiv.swap i j * f) = (x ∘ Equiv.swap i j) ∘ f := rfl
    rw [hcomp, ih (x ∘ Equiv.swap i j), hswap i j x]

private theorem isMultiAdditive_of_isSymmetric_zero {G S : Type*} [Add G] [Add S] {n : ℕ}
    {A : (Fin (n + 1) → G) → S} (hS : IsSymmetric (n + 1) A)
    (h0 : ∀ (v : Fin (n + 1) → G) (u w : G),
      A (Function.update v 0 (u + w)) = A (Function.update v 0 u) + A (Function.update v 0 w)) :
    IsMultiAdditive (n + 1) A := by
  intro v i u w
  have hcomp : ∀ z : G,
      Function.update (v ∘ Equiv.swap 0 i) 0 z = Function.update v i z ∘ Equiv.swap 0 i := by
    intro z; ext j
    simp only [Function.update_apply, Function.comp_apply, Equiv.swap_apply_def]
    by_cases hj : j = 0
    · subst hj; simp
    · by_cases hji : j = i
      · subst hji; simp [hj, Ne.symm hj]
      · simp [hj, hji]
  rw [← hS (Equiv.swap 0 i) (Function.update v i (u + w)),
    ← hS (Equiv.swap 0 i) (Function.update v i u),
    ← hS (Equiv.swap 0 i) (Function.update v i w),
    ← hcomp, ← hcomp, ← hcomp]
  exact h0 (v ∘ Equiv.swap 0 i) u w

private theorem factorial_four_injective [CharZero K] :
    Function.Injective (fun s : K ↦ (4 : ℕ).factorial • s) := fun _ _ h ↦
  mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)) (by simpa using h)

private theorem polar_moment1_quartic_eq_zero [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hsq : ∀ x : F, q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x) :
    ∀ v : Fin 4 → F,
      2 * (polarForm q (v 0 * v 3) (v 1 * v 2) + polarForm q (v 0 * v 2) (v 1 * v 3) +
        polarForm q (v 0 * v 1) (v 2 * v 3)) -
      (φ₁ (v 0) * φ₂ (v 1) + φ₂ (v 0) * φ₁ (v 1)) * polarForm q (v 2) (v 3) -
      (φ₁ (v 0) * φ₂ (v 2) + φ₂ (v 0) * φ₁ (v 2)) * polarForm q (v 1) (v 3) -
      (φ₁ (v 0) * φ₂ (v 3) + φ₂ (v 0) * φ₁ (v 3)) * polarForm q (v 1) (v 2) -
      (φ₁ (v 1) * φ₂ (v 2) + φ₂ (v 1) * φ₁ (v 2)) * polarForm q (v 0) (v 3) -
      (φ₁ (v 1) * φ₂ (v 3) + φ₂ (v 1) * φ₁ (v 3)) * polarForm q (v 0) (v 2) -
      (φ₁ (v 2) * φ₂ (v 3) + φ₂ (v 2) * φ₁ (v 3)) * polarForm q (v 0) (v 1) = 0 := by
  let B := polarForm q
  let B4 : (Fin 4 → F) → K := fun v ↦
    2 * (B (v 0 * v 3) (v 1 * v 2) + B (v 0 * v 2) (v 1 * v 3) + B (v 0 * v 1) (v 2 * v 3)) -
      (φ₁ (v 0) * φ₂ (v 1) + φ₂ (v 0) * φ₁ (v 1)) * B (v 2) (v 3) -
      (φ₁ (v 0) * φ₂ (v 2) + φ₂ (v 0) * φ₁ (v 2)) * B (v 1) (v 3) -
      (φ₁ (v 0) * φ₂ (v 3) + φ₂ (v 0) * φ₁ (v 3)) * B (v 1) (v 2) -
      (φ₁ (v 1) * φ₂ (v 2) + φ₂ (v 1) * φ₁ (v 2)) * B (v 0) (v 3) -
      (φ₁ (v 1) * φ₂ (v 3) + φ₂ (v 1) * φ₁ (v 3)) * B (v 0) (v 2) -
      (φ₁ (v 2) * φ₂ (v 3) + φ₂ (v 2) * φ₁ (v 3)) * B (v 0) (v 1)
  have hS : IsSymmetric 4 B4 := by
    refine isSymmetric_of_swap_local fun i j v ↦ ?_
    have hcomm : ∀ a b : F, B a b = B b a := polarForm_comm q
    have h01 := hcomm (v 1) (v 0)
    have h02 := hcomm (v 2) (v 0)
    have h03 := hcomm (v 3) (v 0)
    have h12 := hcomm (v 2) (v 1)
    have h13 := hcomm (v 3) (v 1)
    have h23 := hcomm (v 3) (v 2)
    have hp1 := hcomm (v 1 * v 2) (v 0 * v 3)
    have hp2 := hcomm (v 1 * v 3) (v 0 * v 2)
    have hp3 := hcomm (v 2 * v 3) (v 0 * v 1)
    fin_cases i <;> fin_cases j <;>
      simp [B4, Equiv.swap_apply_def, mul_comm (v 1) (v 0), mul_comm (v 2) (v 0),
        mul_comm (v 3) (v 0), mul_comm (v 2) (v 1), mul_comm (v 3) (v 1), mul_comm (v 3) (v 2),
        h01, h02, h03, h12, h13, h23, hp1, hp2, hp3] <;>
      ring
  have hA : IsMultiAdditive 4 B4 := by
    refine isMultiAdditive_of_isSymmetric_zero hS fun v u w ↦ ?_
    have hl := hq.polarForm_add_left
    simp only [B4, B, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), add_mul, map_add, hl]
    ring
  have hdiag : diag B4 = 0 := by
    ext x
    simp only [diag_apply, Pi.zero_apply, B4, B, hq.polarForm_self, ← sq, hsq x]
    ring
  exact fun v ↦ congr_fun (eq_zero_of_diag_eq_zero (Or.inr factorial_four_injective) hS hA hdiag) v

private theorem spadesuit_of_quartic_eq [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {a : F → K} (ha : ∀ x y : F, a (x + y) = a x + a y) (ha1 : a 1 = 0)
    (hquart : ∀ x : F,
      a (x ^ 4) - 2 * (φ₁ x ^ 2 + φ₁ x * φ₂ x + φ₂ x ^ 2) * a (x ^ 2) +
        4 * φ₁ x * φ₂ x * (φ₁ x + φ₂ x) * a x = 0) :
    SatisfiesSpadesuit φ₁ φ₂ a := by
  let w₂ : F → F → K := fun u v ↦
    2 * φ₁ u * φ₁ v + φ₁ u * φ₂ v + φ₂ u * φ₁ v + 2 * φ₂ u * φ₂ v
  let w₃ : F → F → F → K := fun u v w ↦
    φ₁ u * φ₁ v * φ₂ w + φ₁ u * φ₂ v * φ₁ w + φ₂ u * φ₁ v * φ₁ w +
      φ₂ u * φ₂ v * φ₁ w + φ₂ u * φ₁ v * φ₂ w + φ₁ u * φ₂ v * φ₂ w
  let M4 : (Fin 4 → F) → K := fun v ↦
    6 * a (v 0 * v 1 * v 2 * v 3) -
      w₂ (v 0) (v 1) * a (v 2 * v 3) - w₂ (v 0) (v 2) * a (v 1 * v 3) -
      w₂ (v 0) (v 3) * a (v 1 * v 2) - w₂ (v 1) (v 2) * a (v 0 * v 3) -
      w₂ (v 1) (v 3) * a (v 0 * v 2) - w₂ (v 2) (v 3) * a (v 0 * v 1) +
      2 * (w₃ (v 1) (v 2) (v 3) * a (v 0) + w₃ (v 0) (v 2) (v 3) * a (v 1) +
        w₃ (v 0) (v 1) (v 3) * a (v 2) + w₃ (v 0) (v 1) (v 2) * a (v 3))
  have hS : IsSymmetric 4 M4 := by
    refine isSymmetric_of_swap_local fun i j v ↦ ?_
    have h4 : v (Equiv.swap i j 0) * v (Equiv.swap i j 1) *
        v (Equiv.swap i j 2) * v (Equiv.swap i j 3) = v 0 * v 1 * v 2 * v 3 := by
      simpa [Fin.prod_univ_four, mul_assoc] using Equiv.prod_comp (Equiv.swap i j) v
    simp only [M4, Function.comp_apply, h4]
    fin_cases i <;> fin_cases j <;>
      simp [Equiv.swap_apply_def, w₂, w₃, mul_comm (v 1) (v 0), mul_comm (v 2) (v 0),
        mul_comm (v 3) (v 0), mul_comm (v 2) (v 1), mul_comm (v 3) (v 1),
        mul_comm (v 3) (v 2)] <;>
      ring
  have hA : IsMultiAdditive 4 M4 := by
    refine isMultiAdditive_of_isSymmetric_zero hS fun v u w ↦ ?_
    simp only [M4, w₂, w₃, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), add_mul, map_add, ha]
    ring
  have hdiag : diag M4 = 0 := by
    ext x
    simp only [diag_apply, Pi.zero_apply, M4, w₂, w₃]
    rw [show x * x * x * x = x ^ 4 from by ring, show x * x = x ^ 2 from (sq x).symm]
    linear_combination 6 * hquart x
  have hM0 : M4 = 0 := eq_zero_of_diag_eq_zero (Or.inr factorial_four_injective) hS hA hdiag
  rw [satisfiesSpadesuit_iff]
  intro x y z
  have hxyz := congr_fun hM0 ![x, y, z, 1]
  simp only [Pi.zero_apply, M4, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, map_one, ha1] at hxyz
  have h3 : (3 : K) * (2 * a (x * y * z) -
      (φ₁ x + φ₂ x) * a (y * z) - (φ₁ y + φ₂ y) * a (x * z) - (φ₁ z + φ₂ z) * a (x * y) +
      (φ₁ x * φ₂ y + φ₂ x * φ₁ y) * a z + (φ₁ x * φ₂ z + φ₂ x * φ₁ z) * a y +
      (φ₁ y * φ₂ z + φ₂ y * φ₁ z) * a x) = 0 := by
    linear_combination hxyz
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Forward direction from the squaring equation: in characteristic zero, any quadratic function
`q : F → K` satisfying `q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x` for unital ring homomorphisms
`φ₁, φ₂ : F →+* K` is represented as `q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2)` by an additive
function `a : F → K` satisfying the spadesuit equation. -/
theorem exists_satisfiesSpadesuit_of_isQuadraticFun_sq [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hsq : ∀ x : F, q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x) :
    ∃ a : F → K,
      (∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ₁ φ₂ a ∧
      ∀ x : F, q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) := by
  have hB4 := polar_moment1_quartic_eq_zero φ₁ φ₂ hq hsq
  let B := polarForm q
  have hB11 : B 1 1 = 0 := by
    have h1 := hB4 ![1, 1, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, map_one] at h1
    have h6 : (6 : K) * B 1 1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  let a : F → K := fun x ↦ B x 1
  have ha_add : ∀ x y : F, a (x + y) = a x + a y := fun x y ↦ hq.polarForm_add_left x y 1
  have hq_eq : ∀ x : F, q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) := by
    intro x
    have hxx := hB4 ![x, x, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
      map_one] at hxx
    rw [show polarForm q 1 1 = 0 from hB11, hq.polarForm_self x, ← sq] at hxx
    have h2 : (2 : K) * (q x - (2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2))) = 0 := by
      change (2 : K) * (q x - (2 * (φ₁ x + φ₂ x) * polarForm q x 1 - polarForm q (x ^ 2) 1)) = 0
      linear_combination hxx
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hquart : ∀ x : F,
      a (x ^ 4) - 2 * (φ₁ x ^ 2 + φ₁ x * φ₂ x + φ₂ x ^ 2) * a (x ^ 2) +
        4 * φ₁ x * φ₂ x * (φ₁ x + φ₂ x) * a x = 0 := by
    intro x
    have hx := hsq x
    rw [hq_eq (x ^ 2), hq_eq x, map_pow, map_pow, show (x ^ 2) ^ 2 = x ^ 4 from by ring] at hx
    linear_combination -hx
  exact ⟨a, ha_add, spadesuit_of_quartic_eq φ₁ φ₂ ha_add hB11 hquart, hq_eq⟩

/-- Forward direction from the first-order moment equation for unital ring homomorphisms
`φ₁, φ₂ : F →+* K`. -/
theorem exists_satisfiesSpadesuit_of_isQuadraticFun_moment1 [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hmom : ∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x) :
    ∃ a : F → K,
      (∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ₁ φ₂ a ∧
      ∀ x : F, q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) :=
  exists_satisfiesSpadesuit_of_isQuadraticFun_sq φ₁ φ₂ hq fun x ↦ by
    have hx := hmom x x
    rw [← sq] at hx
    linear_combination hx

/-- Full characterization of quadratic first-order moment functions for unital ring homomorphisms
`φ₁, φ₂ : F →+* K` in characteristic zero. -/
theorem isQuadraticFun_and_moment1_iff [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {q : F → K} :
    (IsQuadraticFun q ∧
      ∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x) ↔
    ∃ a : F → K,
      (∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ₁ φ₂ a ∧
      ∀ x : F, q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) := by
  constructor
  · rintro ⟨hq, hmom⟩
    exact exists_satisfiesSpadesuit_of_isQuadraticFun_moment1 φ₁ φ₂ hq hmom
  · rintro ⟨a, ha, hsp, hqa⟩
    rw [show q = fun x ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) from funext hqa]
    exact isQuadraticFun_and_moment1_of_satisfiesSpadesuit
      φ₁.toNonUnitalRingHom φ₂.toNonUnitalRingHom ha hsp

/-- Full characterization of quadratic first-order moment functions for arbitrary non-unital ring
homomorphisms `φ₁, φ₂ : F →ₙ+* K` in characteristic zero, including the degenerate case where
either homomorphism is identically zero. -/
theorem isQuadraticFun_and_nonUnitalMoment1_iff [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →ₙ+* K) {q : F → K} :
    (IsQuadraticFun q ∧
      ∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x) ↔
    ∃ a : F → K,
      (∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ₁ φ₂ a ∧
      ∀ x : F, q x = 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) := by
  constructor
  · rintro ⟨hq, hmom⟩
    by_cases h1 : φ₁ = 0
    · refine ⟨0, fun _ _ ↦ by simp, by simp [satisfiesSpadesuit_iff], fun x ↦ ?_⟩
      have hx := hmom x 1
      rw [mul_one, h1] at hx
      simpa using hx
    · by_cases h2 : φ₂ = 0
      · refine ⟨0, fun _ _ ↦ by simp, by simp [satisfiesSpadesuit_iff], fun x ↦ ?_⟩
        have hx := hmom x 1
        rw [mul_one, h2] at hx
        simpa using hx
      · exact exists_satisfiesSpadesuit_of_isQuadraticFun_moment1
          (NonUnitalRingHom.toRingHomOfNeZero φ₁ h1)
          (NonUnitalRingHom.toRingHomOfNeZero φ₂ h2) hq hmom
  · rintro ⟨a, ha, hsp, hqa⟩
    rw [show q = fun x ↦ 2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) from funext hqa]
    exact isQuadraticFun_and_moment1_of_satisfiesSpadesuit φ₁ φ₂ ha hsp

/-- For a quadratic function `q : F → K` and unital ring homomorphisms `φ₁, φ₂ : F →+* K` in
characteristic zero, the full first-order moment equation is equivalent to its diagonal
specialization `q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x`. -/
theorem isQuadraticFun_moment1_iff_sq [CharZero K] {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {q : F → K} (hq : IsQuadraticFun q) :
    (∀ x y : F, q (x * y) = φ₁ x * φ₂ x * q y + φ₁ y * φ₂ y * q x) ↔
      ∀ x : F, q (x ^ 2) = 2 * φ₁ x * φ₂ x * q x := by
  constructor
  · intro hmom x
    have hx := hmom x x
    rw [← sq] at hx
    linear_combination hx
  · intro hsq
    obtain ⟨a, ha, hsp, hqa⟩ := exists_satisfiesSpadesuit_of_isQuadraticFun_sq φ₁ φ₂ hq hsq
    exact ((isQuadraticFun_and_moment1_iff φ₁ φ₂).mpr ⟨a, ha, hsp, hqa⟩).2

end Spadesuit

/-! ### 2. Diagonal specialization `φ₁ = φ₂` to second-order derivations -/

section DiagonalSpadesuit

variable {K : Type*} [Field K]

/-- On the diagonal `φ₁ = φ₂ = φ`, evaluating the spadesuit equation at `x = y = z` yields the
cubic identity `a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x = 0` in characteristic zero. -/
theorem SatisfiesSpadesuit.cubic_of_eq [CharZero K] {F : Subfield K} {φ a : F → K}
    (hsp : SatisfiesSpadesuit φ φ a) (x : F) :
    a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x = 0 := by
  have hx := satisfiesSpadesuit_iff.mp hsp x x x
  rw [show x * x * x = x ^ 3 from by ring, show x * x = x ^ 2 from (sq x).symm] at hx
  have h2 : (2 : K) * (a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x) = 0 := by
    linear_combination hx
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For the inclusion `φ₁ = φ₂ = F.subtype` in characteristic zero, an additive function `a : F → K`
satisfies the spadesuit equation if and only if `a` is a second-order derivation in `𝒟₂(F, K)`. -/
theorem satisfiesSpadesuit_subtype_iff_isHigherDerivation_two [CharZero K] {F : Subfield K}
    {a : F → K} :
    ((∀ x y : F, a (x + y) = a x + a y) ∧ SatisfiesSpadesuit F.subtype F.subtype a) ↔
      IsHigherDerivation F 2 a := by
  constructor
  · rintro ⟨ha, hsp⟩
    exact (isHigherDerivation_two_iff_cubic F).mpr ⟨ha, hsp.cubic_of_eq⟩
  · intro hd
    refine ⟨hd.map_add, satisfiesSpadesuit_iff.mpr fun x y z ↦ ?_⟩
    have h0 := congr_fun (isHigherDerivation_zero_iff.mp ((hd.leibnizDefect z).leibnizDefect y)) x
    simp only [Pi.zero_apply, leibnizDefect_apply, Subfield.coe_mul] at h0
    change 2 * a (x * y * z) -
      ((x : K) + (x : K)) * a (y * z) - ((y : K) + (y : K)) * a (x * z) -
      ((z : K) + (z : K)) * a (x * y) +
      ((x : K) * (y : K) + (x : K) * (y : K)) * a z +
      ((x : K) * (z : K) + (x : K) * (z : K)) * a y +
      ((y : K) * (z : K) + (y : K) * (z : K)) * a x = 0
    linear_combination 2 * h0

/-- For the inclusion `φ₁ = φ₂ = F.subtype` in characteristic zero, an additive function `a : F → K`
satisfies the spadesuit equation if and only if it satisfies the cubic identity
`a (x ^ 3) - 3 * x * a (x ^ 2) + 3 * x ^ 2 * a x = 0`. -/
theorem satisfiesSpadesuit_subtype_iff_cubic [CharZero K] {F : Subfield K} {a : F → K}
    (ha : ∀ x y : F, a (x + y) = a x + a y) :
    SatisfiesSpadesuit F.subtype F.subtype a ↔
      ∀ x : F, a (x ^ 3) - 3 * (x : K) * a (x ^ 2) + 3 * (x : K) ^ 2 * a x = 0 := by
  constructor
  · exact fun hsp ↦ hsp.cubic_of_eq
  · intro hcub
    exact (satisfiesSpadesuit_subtype_iff_isHigherDerivation_two.mpr
      ((isHigherDerivation_two_iff_cubic F).mpr ⟨ha, hcub⟩)).2

private noncomputable def rangeEquiv {F : Subfield K} (φ : F →+* K) : F ≃+* φ.fieldRange :=
  RingEquiv.ofBijective
    (φ.codRestrict φ.fieldRange.toSubring fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

private theorem rangeEquiv_symm_val {F : Subfield K} (φ : F →+* K) (u : φ.fieldRange) :
    φ ((rangeEquiv φ).symm u) = (u : K) :=
  congrArg Subtype.val ((rangeEquiv φ).apply_symm_apply u)

/-- Unconditional characterization of diagonal spadesuit solutions (`φ₁ = φ₂ = φ`) for a unital
ring homomorphism `φ : F →+* K` in characteristic zero: `a` is additive and satisfies
`SatisfiesSpadesuit φ φ a` if and only if `a` factors through a second-order derivation on
`φ.fieldRange`. -/
theorem satisfiesSpadesuit_diag_iff_exists_higherDerivation_range [CharZero K] {F : Subfield K}
    (φ : F →+* K) {a : F → K} :
    ((∀ x y : F, a (x + y) = a x + a y) ∧ SatisfiesSpadesuit φ φ a) ↔
      ∃ d : φ.fieldRange → K,
        IsHigherDerivation φ.fieldRange 2 d ∧ ∀ x : F, a x = d ⟨φ x, ⟨x, rfl⟩⟩ := by
  let e := rangeEquiv φ
  constructor
  · rintro ⟨ha, hsp⟩
    let d : φ.fieldRange → K := a ∘ e.symm
    have hd_add : ∀ u v : φ.fieldRange, d (u + v) = d u + d v := fun u v ↦ by
      change a (e.symm (u + v)) = a (e.symm u) + a (e.symm v)
      rw [map_add, ha]
    have hd_sp : SatisfiesSpadesuit φ.fieldRange.subtype φ.fieldRange.subtype d := by
      rw [satisfiesSpadesuit_iff]
      intro u v w
      have h := satisfiesSpadesuit_iff.mp hsp (e.symm u) (e.symm v) (e.symm w)
      have hv : ∀ t : φ.fieldRange, φ (e.symm t) = (t : K) := rangeEquiv_symm_val φ
      simp only [hv] at h
      simpa only [d, Function.comp_apply, map_mul, Subfield.coe_subtype] using h
    refine ⟨d, satisfiesSpadesuit_subtype_iff_isHigherDerivation_two.mp ⟨hd_add, hd_sp⟩, fun x ↦ ?_⟩
    change a x = a (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨d, hd, had⟩
    have hcomp : a = d ∘ e := funext had
    have hds := satisfiesSpadesuit_subtype_iff_isHigherDerivation_two.mpr hd
    refine ⟨fun x y ↦ by rw [hcomp]; dsimp only [Function.comp_apply]; rw [map_add, hds.1], ?_⟩
    rw [satisfiesSpadesuit_iff]
    intro x y z
    have h := satisfiesSpadesuit_iff.mp hds.2 (e x) (e y) (e z)
    have hcoe : ∀ t : F, ((e t : φ.fieldRange) : K) = φ t := fun _ ↦ rfl
    simpa only [hcomp, Function.comp_apply, map_mul, Subfield.coe_subtype, hcoe] using h

/-- For any unital ring homomorphism `φ : F →+* K` in characteristic zero, an additive function
`a : F → K` satisfies `SatisfiesSpadesuit φ φ a` if and only if it satisfies the `φ`-twisted
cubic identity `a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x = 0`. -/
theorem satisfiesSpadesuit_diag_iff_cubic [CharZero K] {F : Subfield K} (φ : F →+* K) {a : F → K}
    (ha : ∀ x y : F, a (x + y) = a x + a y) :
    SatisfiesSpadesuit φ φ a ↔
      ∀ x : F, a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x = 0 := by
  constructor
  · exact fun hsp ↦ hsp.cubic_of_eq
  · intro hcub
    let e := rangeEquiv φ
    let d : φ.fieldRange → K := a ∘ e.symm
    have hd_add : ∀ u v : φ.fieldRange, d (u + v) = d u + d v := fun u v ↦ by
      change a (e.symm (u + v)) = a (e.symm u) + a (e.symm v)
      rw [map_add, ha]
    have hd_cub : ∀ u : φ.fieldRange,
        d (u ^ 3) - 3 * (u : K) * d (u ^ 2) + 3 * (u : K) ^ 2 * d u = 0 := fun u ↦ by
      have hu := hcub (e.symm u)
      rw [rangeEquiv_symm_val] at hu
      simpa only [d, Function.comp_apply, map_pow] using hu
    have hd : IsHigherDerivation φ.fieldRange 2 d :=
      (isHigherDerivation_two_iff_cubic φ.fieldRange).mpr ⟨hd_add, hd_cub⟩
    exact ((satisfiesSpadesuit_diag_iff_exists_higherDerivation_range φ).mpr
      ⟨d, hd, fun x ↦ by change a x = a (e.symm (e x)); rw [e.symm_apply_apply]⟩).2

/-- Image-condition repair for the diagonal spadesuit equation: an additive map `a : F → K`
satisfies `SatisfiesSpadesuit φ φ a` and `Set.range a ⊆ Set.range φ` if and only if
`a x = φ (d ⟨x, trivial⟩)` for a second-order derivation `d ∈ 𝒟₂(⊤, F)`. -/
theorem satisfiesSpadesuit_diag_range_subset_iff [CharZero K] {F : Subfield K} (φ : F →+* K)
    {a : F → K} :
    ((∀ x y : F, a (x + y) = a x + a y) ∧ SatisfiesSpadesuit φ φ a ∧
      Set.range a ⊆ Set.range φ) ↔
    ∃ d : (⊤ : Subfield F) → F,
      IsHigherDerivation (⊤ : Subfield F) 2 d ∧ ∀ x : F, a x = φ (d ⟨x, trivial⟩) := by
  constructor
  · rintro ⟨ha, hsp, himg⟩
    let d : (⊤ : Subfield F) → F := fun u ↦ Classical.choose (himg ⟨u.1, rfl⟩)
    have hd_spec : ∀ u : (⊤ : Subfield F), φ (d u) = a u.1 :=
      fun u ↦ Classical.choose_spec (himg ⟨u.1, rfl⟩)
    have hd_add : ∀ u v : (⊤ : Subfield F), d (u + v) = d u + d v := fun u v ↦
      φ.injective (by rw [map_add, hd_spec, hd_spec, hd_spec]; exact ha u.1 v.1)
    have hd_cub : ∀ u : (⊤ : Subfield F),
        d (u ^ 3) - 3 * (u : F) * d (u ^ 2) + 3 * (u : F) ^ 2 * d u = 0 := fun u ↦ by
      apply φ.injective
      rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat,
        hd_spec, hd_spec, hd_spec]
      exact hsp.cubic_of_eq u.1
    exact ⟨d, (isHigherDerivation_two_iff_cubic (⊤ : Subfield F)).mpr ⟨hd_add, hd_cub⟩,
      fun x ↦ (hd_spec ⟨x, trivial⟩).symm⟩
  · rintro ⟨d, hd, had⟩
    have hadd : ∀ x y : F, a (x + y) = a x + a y := fun x y ↦ by
      rw [had (x + y), had x, had y, ← map_add]
      exact congrArg φ (hd.map_add ⟨x, trivial⟩ ⟨y, trivial⟩)
    have hcub : ∀ x : F, a (x ^ 3) - 3 * φ x * a (x ^ 2) + 3 * φ x ^ 2 * a x = 0 := fun x ↦ by
      have h0 := ((isHigherDerivation_two_iff_cubic (⊤ : Subfield F)).mp hd).2 ⟨x, trivial⟩
      have hφ := congrArg φ h0
      rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat] at hφ
      rw [had (x ^ 3), had (x ^ 2), had x]
      exact hφ
    refine ⟨hadd, (satisfiesSpadesuit_diag_iff_cubic φ hadd).mpr hcub, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨d ⟨x, trivial⟩, (had x).symm⟩

/-- Automorphism repair for the diagonal spadesuit equation: when `φ : K ≃+* K` is an automorphism,
an additive map `a : F → K` satisfies the diagonal spadesuit equation for `φ|_F` if and only if
`a = φ ∘ d` for a second-order derivation `d ∈ 𝒟₂(F, K)`. -/
theorem satisfiesSpadesuit_ringEquiv_diag_iff [CharZero K] {F : Subfield K} (φ : K ≃+* K)
    {a : F → K} :
    ((∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit (φ.toRingHom.comp F.subtype) (φ.toRingHom.comp F.subtype) a) ↔
    ∃ d : F → K, IsHigherDerivation F 2 d ∧ ∀ x : F, a x = φ (d x) := by
  let ψ : F →+* K := φ.toRingHom.comp F.subtype
  constructor
  · rintro ⟨ha, hsp⟩
    let d : F → K := fun x ↦ φ.symm (a x)
    have hd_add : ∀ x y : F, d (x + y) = d x + d y := fun x y ↦ by
      change φ.symm (a (x + y)) = φ.symm (a x) + φ.symm (a y)
      rw [ha, map_add]
    have hd_cub : ∀ x : F, d (x ^ 3) - 3 * (x : K) * d (x ^ 2) + 3 * (x : K) ^ 2 * d x = 0 := by
      intro x
      have h0 := congrArg φ.symm (hsp.cubic_of_eq x)
      rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat] at h0
      have hψ : φ.symm (ψ x) = (x : K) := φ.symm_apply_apply (x : K)
      rw [hψ] at h0
      exact h0
    exact ⟨d, (isHigherDerivation_two_iff_cubic F).mpr ⟨hd_add, hd_cub⟩,
      fun x ↦ (φ.apply_symm_apply (a x)).symm⟩
  · rintro ⟨d, hd, had⟩
    have hadd : ∀ x y : F, a (x + y) = a x + a y := fun x y ↦ by
      rw [had (x + y), had x, had y, hd.map_add, map_add]
    have hcub : ∀ x : F, a (x ^ 3) - 3 * ψ x * a (x ^ 2) + 3 * ψ x ^ 2 * a x = 0 := fun x ↦ by
      have h0 := congrArg φ (((isHigherDerivation_two_iff_cubic F).mp hd).2 x)
      rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat] at h0
      rw [had (x ^ 3), had (x ^ 2), had x]
      exact h0
    exact ⟨hadd, (satisfiesSpadesuit_diag_iff_cubic ψ hadd).mpr hcub⟩

/-! #### Explicit counterexample over `RatFunc ℚ` -/

private noncomputable def ratFuncSqPolyHom : ℚ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2))

private theorem ratFuncSqPolyHom_injective : Function.Injective ratFuncSqPolyHom := by
  have hcomp : Function.Injective (Polynomial.eval₂RingHom (Polynomial.C (R := ℚ))
      (Polynomial.X ^ 2)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : p.comp (Polynomial.X ^ 2) = 0 := hp
    rcases (Polynomial.comp_eq_zero_iff.mp hp') with rfl | ⟨_, hzero⟩
    · rfl
    · exfalso
      have hX2 : (Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have hC : (Polynomial.C ((Polynomial.X ^ 2 : ℚ[X]).coeff 0)).natDegree = 0 :=
        Polynomial.natDegree_C _
      rw [hzero] at hX2
      omega
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp hcomp

private noncomputable def ratFuncNegPolyHom : ℚ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X))

private theorem ratFuncNegPolyHom_injective : Function.Injective ratFuncNegPolyHom := by
  have hcomp : Function.Injective (Polynomial.eval₂RingHom (Polynomial.C (R := ℚ))
      (-Polynomial.X)) := by
    refine Function.LeftInverse.injective (g := fun p : ℚ[X] ↦ p.comp (-Polynomial.X)) fun p ↦ ?_
    change (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp hcomp

private noncomputable def ratFuncSqEnd : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift ratFuncSqPolyHom_injective

private noncomputable def ratFuncNegEnd : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift ratFuncNegPolyHom_injective

private theorem ratFuncNegEnd_comp_sqEnd : ratFuncNegEnd.comp ratFuncSqEnd = ratFuncSqEnd := by
  symm
  refine IsFractionRing.lift_unique ratFuncSqPolyHom_injective ?_
  intro p
  change ratFuncNegEnd (ratFuncSqEnd (algebraMap ℚ[X] (RatFunc ℚ) p)) = _
  rw [ratFuncSqEnd, IsFractionRing.lift_algebraMap]
  change ratFuncNegEnd (algebraMap ℚ[X] (RatFunc ℚ) (p.comp (Polynomial.X ^ 2))) =
    algebraMap ℚ[X] (RatFunc ℚ) (p.comp (Polynomial.X ^ 2))
  rw [ratFuncNegEnd, IsFractionRing.lift_algebraMap]
  change algebraMap ℚ[X] (RatFunc ℚ) ((p.comp (Polynomial.X ^ 2)).comp (-Polynomial.X)) = _
  rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, neg_sq]

private theorem ratFuncSqEnd_X : ratFuncSqEnd (RatFunc.X : RatFunc ℚ) = RatFunc.X ^ 2 := by
  rw [← RatFunc.algebraMap_X, ratFuncSqEnd, IsFractionRing.lift_algebraMap]
  simp [ratFuncSqPolyHom, map_pow, RatFunc.algebraMap_X]

private theorem ratFuncNegEnd_X : ratFuncNegEnd (RatFunc.X : RatFunc ℚ) = -RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncNegEnd, IsFractionRing.lift_algebraMap]
  simp [ratFuncNegPolyHom, map_neg, RatFunc.algebraMap_X]

private theorem ratFunc_derivation_mul {L : Type*} [Field L] (f g : RatFunc L) :
    RatFunc.derivation L (f * g) = f * RatFunc.derivation L g + RatFunc.derivation L f * g := by
  rw [(RatFunc.derivation L).leibniz f g, smul_eq_mul, smul_eq_mul, mul_comm g]

private theorem ratFunc_counterexample_spadesuit_core :
    ∃ (φ : (⊤ : Subfield (RatFunc ℚ)) →+* RatFunc ℚ)
      (a : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ),
      (∀ x y : (⊤ : Subfield (RatFunc ℚ)), a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ φ a ∧
      ¬ ∃ d : (⊤ : Subfield (RatFunc ℚ)) → (⊤ : Subfield (RatFunc ℚ)),
        ∀ x : (⊤ : Subfield (RatFunc ℚ)), a x = φ (d x) := by
  let φ : (⊤ : Subfield (RatFunc ℚ)) →+* RatFunc ℚ :=
    ratFuncSqEnd.comp (⊤ : Subfield (RatFunc ℚ)).subtype
  let a : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ :=
    fun x ↦ RatFunc.derivation ℚ (φ x)
  refine ⟨φ, a, fun x y ↦ by simp only [a, map_add], ?_, ?_⟩
  · rw [satisfiesSpadesuit_iff]
    intro x y z
    simp only [a, map_mul, ratFunc_derivation_mul]
    ring
  · rintro ⟨d, hd⟩
    let x₀ : (⊤ : Subfield (RatFunc ℚ)) := ⟨RatFunc.X, trivial⟩
    have hax : a x₀ = 2 * (RatFunc.X : RatFunc ℚ) := by
      have hφx : φ x₀ = RatFunc.X ^ 2 := ratFuncSqEnd_X
      simp only [a, hφx, RatFunc.derivation_pow, RatFunc.derivation_X, mul_one]
      ring
    have hfix : ratFuncNegEnd (a x₀) = a x₀ := by
      rw [hd x₀]
      exact DFunLike.congr_fun ratFuncNegEnd_comp_sqEnd (d x₀ : RatFunc ℚ)
    have hneg : ratFuncNegEnd (a x₀) = -a x₀ := by
      rw [hax, map_mul, map_ofNat, ratFuncNegEnd_X]
      ring
    have hzero : (4 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) = 0 := by
      have h2a : (2 : RatFunc ℚ) * a x₀ = 0 := by linear_combination hneg - hfix
      rw [hax] at h2a
      linear_combination h2a
    exact mul_ne_zero (by norm_num : (4 : RatFunc ℚ) ≠ 0) RatFunc.X_ne_zero hzero

/-- Counterexample showing that an additive solution `a : F → K` of `SatisfiesSpadesuit φ φ a`
for a non-surjective homomorphism `φ : F →+* K` need not factor through `φ`: on `K = RatFunc ℚ`,
`F = ⊤`, `φ(f(X)) = f(X²)`, `a(f) = (d/dX)(φ(f))`, the value `a(X) = 2 X` leaves `Set.range φ`. -/
theorem exists_counterexample_spadesuit_diag_range :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (F : Subfield K)
      (φ : F →+* K) (a : F → K),
      (∀ x y : F, a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ φ a ∧
      ¬ ∃ d : F → F, ∀ x : F, a x = φ (d x) := by
  obtain ⟨φ, a, ha, hsp, hno⟩ := ratFunc_counterexample_spadesuit_core
  exact ⟨RatFunc ℚ, inferInstance, inferInstance, ⊤, φ, a, ha, hsp, hno⟩

/-- Direct corollary of `exists_counterexample_spadesuit_diag_range` showing that on `F = ⊤`, an
additive solution `a` of `SatisfiesSpadesuit φ φ a` need not admit a second-order derivation
`d ∈ 𝒟₂(⊤, K)` with `a x = φ ⟨d x, trivial⟩`. -/
theorem exists_counterexample_spadesuit_diag_higherDerivation :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (φ : (⊤ : Subfield K) →+* K) (a : (⊤ : Subfield K) → K),
      (∀ x y : (⊤ : Subfield K), a (x + y) = a x + a y) ∧
      SatisfiesSpadesuit φ φ a ∧
      ¬ ∃ d : (⊤ : Subfield K) → K,
        IsHigherDerivation (⊤ : Subfield K) 2 d ∧
          ∀ x : (⊤ : Subfield K), a x = φ ⟨d x, trivial⟩ := by
  obtain ⟨φ, a, ha, hsp, hno⟩ := ratFunc_counterexample_spadesuit_core
  refine ⟨RatFunc ℚ, inferInstance, inferInstance, φ, a, ha, hsp, ?_⟩
  rintro ⟨d, _, had⟩
  exact hno ⟨fun x ↦ ⟨d x, trivial⟩, had⟩

end DiagonalSpadesuit

/-! ### 3. Open problem solution space and known solution families -/

section OpenProblem

variable {K : Type*} [Field K]

/-- The set of additive functions `a : F → K` vanishing at `1` and satisfying the spadesuit
equation for unital ring homomorphisms `φ₁, φ₂ : F →+* K`. -/
def OpenProblemSpadesuitSolutions (F : Subfield K) (φ₁ φ₂ : F →+* K) : Set (F → K) :=
  {a | (∀ x y : F, a (x + y) = a x + a y) ∧ a 1 = 0 ∧ SatisfiesSpadesuit φ₁ φ₂ a}

/-- Definitional expansion of `OpenProblemSpadesuitSolutions`. -/
theorem openProblemSpadesuitSolutions_def :
    @OpenProblemSpadesuitSolutions K _ = fun (F : Subfield K) (φ₁ φ₂ : F →+* K) ↦
      {a | (∀ x y : F, a (x + y) = a x + a y) ∧ a 1 = 0 ∧ SatisfiesSpadesuit φ₁ φ₂ a} := by
  rfl

/-- Membership characterization for `OpenProblemSpadesuitSolutions`. -/
@[simp]
theorem mem_openProblemSpadesuitSolutions {F : Subfield K} {φ₁ φ₂ : F →+* K} {a : F → K} :
    a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ ↔
      (∀ x y : F, a (x + y) = a x + a y) ∧ a 1 = 0 ∧ SatisfiesSpadesuit φ₁ φ₂ a := by
  rfl

/-- In characteristic zero, the condition `a 1 = 0` is automatic from the spadesuit equation. -/
theorem mem_openProblemSpadesuitSolutions_iff_of_charZero [CharZero K] {F : Subfield K}
    {φ₁ φ₂ : F →+* K} {a : F → K} :
    a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ ↔
      (∀ x y : F, a (x + y) = a x + a y) ∧ SatisfiesSpadesuit φ₁ φ₂ a :=
  ⟨fun ⟨ha, _, hsp⟩ ↦ ⟨ha, hsp⟩, fun ⟨ha, hsp⟩ ↦ ⟨ha, hsp.map_one, hsp⟩⟩

/-- The zero function belongs to `OpenProblemSpadesuitSolutions F φ₁ φ₂`. -/
theorem zero_mem_openProblemSpadesuitSolutions (F : Subfield K) (φ₁ φ₂ : F →+* K) :
    (0 : F → K) ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  refine ⟨fun _ _ ↦ by simp, rfl, satisfiesSpadesuit_iff.mpr fun _ _ _ ↦ by simp⟩

/-- `OpenProblemSpadesuitSolutions F φ₁ φ₂` is closed under pointwise addition. -/
theorem add_mem_openProblemSpadesuitSolutions {F : Subfield K} {φ₁ φ₂ : F →+* K} {a b : F → K}
    (ha : a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂)
    (hb : b ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂) :
    a + b ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  rcases ha with ⟨ha_add, ha1, ha_sp⟩
  rcases hb with ⟨hb_add, hb1, hb_sp⟩
  refine ⟨fun x y ↦ by simp only [Pi.add_apply, ha_add, hb_add]; ring,
    by simp [ha1, hb1], satisfiesSpadesuit_iff.mpr fun x y z ↦ ?_⟩
  simp only [Pi.add_apply]
  linear_combination satisfiesSpadesuit_iff.mp ha_sp x y z +
    satisfiesSpadesuit_iff.mp hb_sp x y z

/-- `OpenProblemSpadesuitSolutions F φ₁ φ₂` is closed under `K`-scalar multiplication. -/
theorem smul_mem_openProblemSpadesuitSolutions {F : Subfield K} {φ₁ φ₂ : F →+* K} (c : K)
    {a : F → K} (ha : a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂) :
    c • a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  rcases ha with ⟨ha_add, ha1, ha_sp⟩
  refine ⟨fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, ha_add]; ring,
    by simp [ha1], satisfiesSpadesuit_iff.mpr fun x y z ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * satisfiesSpadesuit_iff.mp ha_sp x y z

/-- The `K`-linear subspace of solutions to the open problem for `φ₁, φ₂ : F →+* K`. -/
def openProblemSpadesuitSubmodule (F : Subfield K) (φ₁ φ₂ : F →+* K) : Submodule K (F → K) where
  carrier := OpenProblemSpadesuitSolutions F φ₁ φ₂
  zero_mem' := zero_mem_openProblemSpadesuitSolutions F φ₁ φ₂
  add_mem' := add_mem_openProblemSpadesuitSolutions
  smul_mem' := smul_mem_openProblemSpadesuitSolutions

/-- Membership in `openProblemSpadesuitSubmodule` agrees with `OpenProblemSpadesuitSolutions`. -/
@[simp]
theorem mem_openProblemSpadesuitSubmodule {F : Subfield K} {φ₁ φ₂ : F →+* K} {a : F → K} :
    a ∈ openProblemSpadesuitSubmodule F φ₁ φ₂ ↔ a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  rfl

/-- Every `φ₁`-derivation `a : F → K` belongs to `OpenProblemSpadesuitSolutions F φ₁ φ₂`. -/
theorem mem_openProblemSpadesuitSolutions_of_homDerivation_left {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {a : F → K} (ha : ∀ x y : F, a (x + y) = a x + a y)
    (hleib : ∀ x y : F, a (x * y) = φ₁ x * a y + φ₁ y * a x) :
    a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  have ha1 : a 1 = 0 := by
    have h1 := hleib 1 1
    simp only [mul_one, map_one, one_mul] at h1
    linear_combination -h1
  refine ⟨ha, ha1, satisfiesSpadesuit_iff.mpr fun x y z ↦ ?_⟩
  rw [hleib (x * y) z, hleib x y, hleib y z, hleib x z, map_mul]
  ring

/-- For a `φ₁`-derivation `a : F → K`, the associated quadratic first-order moment function
simplifies to `q x = 2 * φ₂ x * a x`. -/
theorem moment1_formula_of_homDerivation_left {F : Subfield K} (φ₁ φ₂ : F →+* K) {a : F → K}
    (hleib : ∀ x y : F, a (x * y) = φ₁ x * a y + φ₁ y * a x) (x : F) :
    2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) = 2 * φ₂ x * a x := by
  rw [sq, hleib x x]
  ring

/-- Every `φ₂`-derivation `a : F → K` belongs to `OpenProblemSpadesuitSolutions F φ₁ φ₂`. -/
theorem mem_openProblemSpadesuitSolutions_of_homDerivation_right {F : Subfield K}
    (φ₁ φ₂ : F →+* K) {a : F → K} (ha : ∀ x y : F, a (x + y) = a x + a y)
    (hleib : ∀ x y : F, a (x * y) = φ₂ x * a y + φ₂ y * a x) :
    a ∈ OpenProblemSpadesuitSolutions F φ₁ φ₂ := by
  have hmem := mem_openProblemSpadesuitSolutions_of_homDerivation_left φ₂ φ₁ ha hleib
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.symm⟩

/-- For a `φ₂`-derivation `a : F → K`, the associated quadratic first-order moment function
simplifies to `q x = 2 * φ₁ x * a x`. -/
theorem moment1_formula_of_homDerivation_right {F : Subfield K} (φ₁ φ₂ : F →+* K) {a : F → K}
    (hleib : ∀ x y : F, a (x * y) = φ₂ x * a y + φ₂ y * a x) (x : F) :
    2 * (φ₁ x + φ₂ x) * a x - a (x ^ 2) = 2 * φ₁ x * a x := by
  rw [sq, hleib x x]
  ring

/-- On the diagonal `φ₁ = φ₂ = φ` in characteristic zero, `OpenProblemSpadesuitSolutions F φ φ`
consists precisely of pullbacks `x ↦ d ⟨φ x, _⟩` of second-order derivations
`d ∈ 𝒟₂(φ(F), K)`. -/
theorem openProblemSpadesuitSolutions_diag [CharZero K] (F : Subfield K) (φ : F →+* K) :
    OpenProblemSpadesuitSolutions F φ φ =
      {a | ∃ d : φ.fieldRange → K,
        IsHigherDerivation φ.fieldRange 2 d ∧ ∀ x : F, a x = d ⟨φ x, ⟨x, rfl⟩⟩} := by
  ext a
  rw [mem_openProblemSpadesuitSolutions_iff_of_charZero,
    satisfiesSpadesuit_diag_iff_exists_higherDerivation_range φ]
  rfl

end OpenProblem

end Papers.arxiv_2403_00518
