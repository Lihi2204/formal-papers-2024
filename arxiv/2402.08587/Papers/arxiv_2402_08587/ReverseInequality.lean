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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2402_08587.DirectInequality

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Reverse Cauchy–Schwarz-Type Inequalities for Additive Functions

This module formalizes Section 3 of Zsolt Páles and Mahmood Kamil Shihab,
*Cauchy--Schwarz-type inequalities for additive functions* (`arXiv:2402.08587`), in Lean with
standard axioms.

Given a magma `(G, *)` (termed a groupoid in the source paper), any real-valued map `A : G → ℝ`
admitting a difference-of-products Levi–Civita decomposition `A (x * y) = f x * f y - g x * g y` or
a symmetrized-product decomposition `A (x * y) = f x * g y + g x * f y` satisfies the reverse
multiplicative Cauchy–Schwarz-type inequality `A (x * x) * A (y * y) ≤ A (x * y) ^ 2`. In
particular, every real map satisfying the Leibniz rule `A (x * y) = x * A y + A x * y` — and hence
every `R`-derivation `D : Derivation R ℝ ℝ` — satisfies `A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2`.

When `(R, +, ·)` is a commutative ring with unity `1` and `A : R → ℝ` is Cauchy-additive with
`A 1 ≠ 0`, the reverse inequality `A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2` holds for all `x` and `y`
in the subset `R_A = {x : R | 0 ≤ A (x ^ 2) * A 1}` if and only if `A (x ^ 2) * A 1 ≤ A x ^ 2` for
all `x ∈ R_A`. Finally, two explicit real counterexamples (`perturbedId` and `absSubOne`) show that
neither the additivity assumption nor the normalization hypothesis `A 1 ≠ 0` can be dropped.

## Main declarations

- `Papers.arxiv_2402_08587.mul_apply_sq_le_of_eq_sub_mul_self` and
  `Papers.arxiv_2402_08587.mul_apply_sq_le_of_exists_sub_mul_self`: reverse inequality
  `A (x * x) * A (y * y) ≤ A (x * y) ^ 2` from `A (x * y) = f x * f y - g x * g y`.
- `Papers.arxiv_2402_08587.mul_apply_sq_le_of_eq_symm_mul` and
  `Papers.arxiv_2402_08587.mul_apply_sq_le_of_exists_symm_mul`: reverse inequality
  `A (x * x) * A (y * y) ≤ A (x * y) ^ 2` from `A (x * y) = f x * g y + g x * f y`.
- `Papers.arxiv_2402_08587.mul_apply_sq_le_of_leibniz`,
  `Papers.arxiv_2402_08587.derivation_apply_sq_mul_le`, and
  `Papers.arxiv_2402_08587.exists_nonzero_leibniz_real`: reverse inequality for real maps
  satisfying the Leibniz rule, specialization to Mathlib's `Derivation R ℝ ℝ`, and nonzero
  logarithmic Leibniz witness `x ↦ x * Real.log x`.
- `Papers.arxiv_2402_08587.nonnegUnitSqSet`,
  `Papers.arxiv_2402_08587.mul_apply_sq_le_on_nonnegUnitSqSet_iff`,
  `Papers.arxiv_2402_08587.one_mem_and_mul_apply_sq_le_on_nonnegUnitSqSet_iff`, and
  `Papers.arxiv_2402_08587.exists_isAdditive_complex_nonnegUnitSqSet_nontrivial`: the subset
  `R_A = {x : R | 0 ≤ A (x ^ 2) * A 1}`, complete characterization of the reverse inequality on
  `R_A` for Cauchy-additive `A : R → ℝ` with `A 1 ≠ 0`, and nontrivial intended-domain verification
  on `ℂ` with `Complex.re`.
- `Papers.arxiv_2402_08587.perturbedId` and
  `Papers.arxiv_2402_08587.perturbedId_counterexample`: non-additive counterexample with
  `perturbedId q 1 = q ∈ (0, 1)` showing additivity cannot be omitted.
- `Papers.arxiv_2402_08587.absSubOne` and
  `Papers.arxiv_2402_08587.absSubOne_counterexample`: continuous non-additive counterexample
  `x ↦ |x - 1|` with `absSubOne 1 = 0`.

## Source correspondence

- Section 3, Theorem 3.1 (`\label{T3}`, equations `\label{E3=}` and `\label{E3<}`, lines 208–228):
  `mul_apply_sq_le_of_eq_sub_mul_self` and `mul_apply_sq_le_of_exists_sub_mul_self`.
- Section 3, Theorem 3.2 (`\label{T4}`, equation `\label{E4=}`, lines 230–245):
  `mul_apply_sq_le_of_eq_symm_mul` and `mul_apply_sq_le_of_exists_symm_mul`.
- Section 3, Corollary 3.3 and derivation remark (`\label{C4}`, equation `\label{EC4<}`, lines
  247–261): `mul_apply_sq_le_of_leibniz`, `derivation_apply_sq_mul_le`, and
  `exists_nonzero_leibniz_real`.
- Section 3, Theorem 3.4 (`\label{T2}`, equations `\label{E2<}` and `\label{E2xe}`, lines 265–375):
  `nonnegUnitSqSet`, `one_mem_nonnegUnitSqSet`, `mul_apply_sq_le_on_nonnegUnitSqSet_iff`, and
  `one_mem_and_mul_apply_sq_le_on_nonnegUnitSqSet_iff`.
- Section 3, Example 3.5 (`\label{ea}`, lines 378–400): `perturbedId` and
  `perturbedId_counterexample`.
- Section 3, Example 3.6 (`\label{eco}`, lines 404–414): `absSubOne` and
  `absSubOne_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08587

/-! ### Levi–Civita decompositions implying the reverse inequality -/

/-- Difference-of-products Levi–Civita inequality on a magma: if
`A (x * y) = f x * f y - g x * g y` for all `x, y : G`, then
`A (x * x) * A (y * y) ≤ A (x * y) ^ 2` for all `x, y : G`. -/
theorem mul_apply_sq_le_of_eq_sub_mul_self {G : Type*} [Mul G] {A : G → ℝ}
    (f g : G → ℝ) (h : ∀ x y : G, A (x * y) = f x * f y - g x * g y) (x y : G) :
    A (x * x) * A (y * y) ≤ A (x * y) ^ 2 := by
  rw [h x x, h y y, h x y]
  have hsq : 0 ≤ (g x * f y - f x * g y) ^ 2 := sq_nonneg _
  linarith

/-- Existential difference-of-products Levi–Civita inequality on a magma: if there exist
`f, g : G → ℝ` such that `A (x * y) = f x * f y - g x * g y` for all `x, y : G`, then
`A (x * x) * A (y * y) ≤ A (x * y) ^ 2` for all `x, y : G`. -/
theorem mul_apply_sq_le_of_exists_sub_mul_self {G : Type*} [Mul G] {A : G → ℝ}
    (h : ∃ f g : G → ℝ, ∀ x y : G, A (x * y) = f x * f y - g x * g y) (x y : G) :
    A (x * x) * A (y * y) ≤ A (x * y) ^ 2 := by
  obtain ⟨f, g, hfg⟩ := h
  exact mul_apply_sq_le_of_eq_sub_mul_self f g hfg x y

/-- Symmetrized-product Levi–Civita inequality on a magma: if
`A (x * y) = f x * g y + g x * f y` for all `x, y : G`, then
`A (x * x) * A (y * y) ≤ A (x * y) ^ 2` for all `x, y : G`. -/
theorem mul_apply_sq_le_of_eq_symm_mul {G : Type*} [Mul G] {A : G → ℝ}
    (f g : G → ℝ) (h : ∀ x y : G, A (x * y) = f x * g y + g x * f y) (x y : G) :
    A (x * x) * A (y * y) ≤ A (x * y) ^ 2 := by
  rw [h x x, h y y, h x y]
  have hsq : 0 ≤ (g x * f y - f x * g y) ^ 2 := sq_nonneg _
  linarith

/-- Existential symmetrized-product Levi–Civita inequality on a magma: if there exist
`f, g : G → ℝ` such that `A (x * y) = f x * g y + g x * f y` for all `x, y : G`, then
`A (x * x) * A (y * y) ≤ A (x * y) ^ 2` for all `x, y : G`. -/
theorem mul_apply_sq_le_of_exists_symm_mul {G : Type*} [Mul G] {A : G → ℝ}
    (h : ∃ f g : G → ℝ, ∀ x y : G, A (x * y) = f x * g y + g x * f y) (x y : G) :
    A (x * x) * A (y * y) ≤ A (x * y) ^ 2 := by
  obtain ⟨f, g, hfg⟩ := h
  exact mul_apply_sq_le_of_eq_symm_mul f g hfg x y

/-! ### Consequence for the Leibniz rule and derivations -/

/-- Any function `A : ℝ → ℝ` satisfying the Leibniz rule `A (x * y) = x * A y + A x * y` for all
`x, y : ℝ` satisfies the reverse Cauchy–Schwarz-type inequality
`A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2` for all `x, y : ℝ`. -/
theorem mul_apply_sq_le_of_leibniz {A : ℝ → ℝ}
    (hA : ∀ x y : ℝ, A (x * y) = x * A y + A x * y) (x y : ℝ) :
    A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2 := by
  simpa only [sq] using
    mul_apply_sq_le_of_eq_symm_mul id A
      (fun u v ↦ by simpa only [id_eq, mul_comm v (A u)] using hA u v) x y

/-- Every `R`-derivation `D : Derivation R ℝ ℝ` satisfies the reverse Cauchy–Schwarz-type
inequality `D (x ^ 2) * D (y ^ 2) ≤ D (x * y) ^ 2` for all `x, y : ℝ`. -/
theorem derivation_apply_sq_mul_le {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (D : Derivation R ℝ ℝ) (x y : ℝ) :
    D (x ^ 2) * D (y ^ 2) ≤ D (x * y) ^ 2 := by
  apply mul_apply_sq_le_of_leibniz
  intro u v
  simpa only [smul_eq_mul, mul_comm v (D u)] using D.leibniz u v

/-- Non-vacuity witness for real functions satisfying the Leibniz rule: the map
`x ↦ x * Real.log x` is nonzero, satisfies `A (x * y) = x * A y + A x * y` globally on `ℝ`, and
therefore fulfills `A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2` for all `x, y : ℝ`. -/
theorem exists_nonzero_leibniz_real :
    ∃ A : ℝ → ℝ,
      A ≠ 0 ∧
      (∀ x y : ℝ, A (x * y) = x * A y + A x * y) ∧
      ∀ x y : ℝ, A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2 := by
  let A : ℝ → ℝ := fun x ↦ x * Real.log x
  have hne : A ≠ 0 := by
    intro h0
    have hval : A (Real.exp 1) = 0 := congrFun h0 (Real.exp 1)
    dsimp [A] at hval
    rw [Real.log_exp, mul_one] at hval
    exact (Real.exp_ne_zero 1) hval
  have hleib : ∀ x y : ℝ, A (x * y) = x * A y + A x * y := by
    intro x y
    dsimp [A]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · rw [Real.log_mul hx hy]
        ring
  exact ⟨A, hne, hleib, mul_apply_sq_le_of_leibniz hleib⟩

/-! ### Characterization on the subset `R_A` for Cauchy-additive functions -/

/-- For a map `A : R → ℝ` on a commutative ring `R` with unity, `nonnegUnitSqSet A` is the subset
`R_A = {x : R | 0 ≤ A (x ^ 2) * A 1}` where `A (x ^ 2)` and `A 1` share the same weak sign. -/
def nonnegUnitSqSet {R : Type*} [CommRing R] (A : R → ℝ) : Set R :=
  {x : R | 0 ≤ A (x ^ 2) * A 1}

theorem nonnegUnitSqSet_def {R : Type*} [CommRing R] (A : R → ℝ) :
    nonnegUnitSqSet A = {x : R | 0 ≤ A (x ^ 2) * A 1} := by
  rfl

@[simp, grind =]
theorem mem_nonnegUnitSqSet_iff {R : Type*} [CommRing R] {A : R → ℝ} {x : R} :
    x ∈ nonnegUnitSqSet A ↔ 0 ≤ A (x ^ 2) * A 1 := by
  rfl

/-- The multiplicative identity `1` always belongs to `nonnegUnitSqSet A`. -/
theorem one_mem_nonnegUnitSqSet {R : Type*} [CommRing R] (A : R → ℝ) :
    (1 : R) ∈ nonnegUnitSqSet A := by
  rw [mem_nonnegUnitSqSet_iff, one_pow, ← sq]
  exact sq_nonneg (A 1)

private lemma expand_zsmul_add_sq {R : Type*} [CommRing R] (n k : ℤ) (x y : R) :
    (n • x + k • y) ^ 2 = (n * n) • x ^ 2 + (2 * n * k) • (x * y) + (k * k) • y ^ 2 := by
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- Over a commutative ring `R` with unity, a Cauchy-additive function `A : R → ℝ` with `A 1 ≠ 0`
satisfies `A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2` for all `x, y ∈ nonnegUnitSqSet A` if and only
if `A (x ^ 2) * A 1 ≤ A x ^ 2` for all `x ∈ nonnegUnitSqSet A`. -/
theorem mul_apply_sq_le_on_nonnegUnitSqSet_iff {R : Type*} [CommRing R] {A : R → ℝ}
    (hA : IsAdditive A) (hA1 : A 1 ≠ 0) :
    (∀ x ∈ nonnegUnitSqSet A, ∀ y ∈ nonnegUnitSqSet A,
      A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2) ↔
      ∀ x ∈ nonnegUnitSqSet A, A (x ^ 2) * A 1 ≤ A x ^ 2 := by
  constructor
  · intro h x hx
    simpa only [one_pow, mul_one] using h x hx 1 (one_mem_nonnegUnitSqSet A)
  · intro h x hx y hy
    have h_all : ∀ u : R, A (u ^ 2) * A 1 ≤ A u ^ 2 := by
      intro u
      by_cases hu : u ∈ nonnegUnitSqSet A
      · exact h u hu
      · rw [mem_nonnegUnitSqSet_iff, not_le] at hu
        exact le_trans hu.le (sq_nonneg (A u))
    let A0 : R → ℝ := fun u ↦ A u / A 1
    have hA0 : IsAdditive A0 := hA.div_const (A 1)
    have hA1_sq_pos : 0 < A 1 ^ 2 := sq_pos_of_ne_zero hA1
    have h2x1 : ∀ u : R, A0 (u ^ 2) ≤ A0 u ^ 2 := by
      intro u
      have hu := h_all u
      dsimp only [A0]
      have hdiv : A (u ^ 2) / A 1 ≤ A u ^ 2 / A 1 ^ 2 := by
        have hmul : (A (u ^ 2) / A 1) * A 1 ^ 2 = A (u ^ 2) * A 1 := by
          field_simp
        have hmul2 : (A u ^ 2 / A 1 ^ 2) * A 1 ^ 2 = A u ^ 2 :=
          div_mul_cancel₀ _ hA1_sq_pos.ne'
        exact le_of_mul_le_mul_right (by linarith) hA1_sq_pos
      simpa only [div_pow] using hdiv
    have hsub_nonneg : ∀ u : R, 0 ≤ A0 u ^ 2 - A0 (u ^ 2) :=
      fun u ↦ sub_nonneg.mpr (h2x1 u)
    have hdisc :
        (A0 x * A0 y - A0 (x * y)) ^ 2 ≤
          (A0 x ^ 2 - A0 (x ^ 2)) * (A0 y ^ 2 - A0 (y ^ 2)) := by
      apply sq_le_mul_of_nonneg_quad_rat
      intro r
      let n : ℤ := r.den
      let k : ℤ := r.num
      have hn_ne : (n : ℝ) ≠ 0 := by
        dsimp only [n]
        exact_mod_cast r.den_nz
      have hn_sq_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hn_ne
      have hcomb := h2x1 (n • x + k • y)
      have h_lhs :
          A0 ((n • x + k • y) ^ 2) =
            (n : ℝ) ^ 2 * A0 (x ^ 2) + 2 * (n : ℝ) * (k : ℝ) * A0 (x * y) +
              (k : ℝ) ^ 2 * A0 (y ^ 2) := by
        rw [expand_zsmul_add_sq, isAdditive_iff.mp hA0, isAdditive_iff.mp hA0,
          hA0.map_zsmul, hA0.map_zsmul, hA0.map_zsmul]
        push_cast
        ring
      have h_rhs :
          A0 (n • x + k • y) ^ 2 =
            ((n : ℝ) * A0 x + (k : ℝ) * A0 y) ^ 2 := by
        rw [isAdditive_iff.mp hA0, hA0.map_zsmul, hA0.map_zsmul]
      rw [h_lhs, h_rhs] at hcomb
      have hquad_int :
          0 ≤ (n : ℝ) ^ 2 * (A0 x ^ 2 - A0 (x ^ 2)) +
            2 * (n : ℝ) * (k : ℝ) * (A0 x * A0 y - A0 (x * y)) +
            (k : ℝ) ^ 2 * (A0 y ^ 2 - A0 (y ^ 2)) := by
        linarith
      have hr : (r : ℝ) = (k : ℝ) / (n : ℝ) := by
        dsimp only [n, k]
        rw [Rat.cast_def, Int.cast_natCast]
      have hprod :
          (n : ℝ) ^ 2 *
              ((A0 x ^ 2 - A0 (x ^ 2)) +
                2 * (r : ℝ) * (A0 x * A0 y - A0 (x * y)) +
                (r : ℝ) ^ 2 * (A0 y ^ 2 - A0 (y ^ 2))) =
            (n : ℝ) ^ 2 * (A0 x ^ 2 - A0 (x ^ 2)) +
              2 * (n : ℝ) * (k : ℝ) * (A0 x * A0 y - A0 (x * y)) +
              (k : ℝ) ^ 2 * (A0 y ^ 2 - A0 (y ^ 2)) := by
        rw [hr]
        field_simp
      exact nonneg_of_mul_nonneg_right (hprod.symm ▸ hquad_int) hn_sq_pos
    let Q : R → ℝ := fun u ↦ Real.sqrt (A0 u ^ 2 - A0 (u ^ 2))
    have hQ_nonneg : ∀ u : R, 0 ≤ Q u := fun u ↦ Real.sqrt_nonneg _
    have hA7 : ∀ u : R, A0 u ^ 2 = Q u ^ 2 + A0 (u ^ 2) := by
      intro u
      dsimp only [Q]
      rw [Real.sq_sqrt (hsub_nonneg u)]
      ring
    have habs_diff : |A0 x * A0 y - A0 (x * y)| ≤ Q x * Q y := by
      have hle := Real.abs_le_sqrt hdisc
      rwa [Real.sqrt_mul (hsub_nonneg x)] at hle
    have hA0_lower : |A0 x * A0 y| - Q x * Q y ≤ |A0 (x * y)| := by
      have htri : |A0 x * A0 y| - |A0 (x * y)| ≤ |A0 x * A0 y - A0 (x * y)| :=
        abs_sub_abs_le_abs_sub (A0 x * A0 y) (A0 (x * y))
      linarith
    have hA0_x_nonneg : 0 ≤ A0 (x ^ 2) := by
      rw [mem_nonnegUnitSqSet_iff] at hx
      dsimp only [A0]
      have hdiv : 0 ≤ (A (x ^ 2) * A 1) / A 1 ^ 2 := div_nonneg hx hA1_sq_pos.le
      have heq : (A (x ^ 2) * A 1) / A 1 ^ 2 = A (x ^ 2) / A 1 := by
        field_simp
      rwa [heq] at hdiv
    have hA0_y_nonneg : 0 ≤ A0 (y ^ 2) := by
      rw [mem_nonnegUnitSqSet_iff] at hy
      dsimp only [A0]
      have hdiv : 0 ≤ (A (y ^ 2) * A 1) / A 1 ^ 2 := div_nonneg hy hA1_sq_pos.le
      have heq : (A (y ^ 2) * A 1) / A 1 ^ 2 = A (y ^ 2) / A 1 := by
        field_simp
      rwa [heq] at hdiv
    have hQx_sq : Q x ^ 2 ≤ A0 x ^ 2 := by linarith [hA7 x]
    have hQy_sq : Q y ^ 2 ≤ A0 y ^ 2 := by linarith [hA7 y]
    have hA4 : Q x * Q y ≤ |A0 x * A0 y| := by
      have hA2 : (Q x * Q y) ^ 2 ≤ |A0 x * A0 y| ^ 2 := by
        rw [mul_pow, sq_abs, mul_pow]
        exact mul_le_mul hQx_sq hQy_sq (sq_nonneg _) (sq_nonneg _)
      have hle := Real.abs_le_sqrt hA2
      rw [Real.sqrt_sq (abs_nonneg _),
        abs_of_nonneg (mul_nonneg (hQ_nonneg x) (hQ_nonneg y))] at hle
      exact hle
    have hA6 : 2 * |A0 x * A0 y| * (Q x * Q y) ≤ A0 x ^ 2 * Q y ^ 2 + A0 y ^ 2 * Q x ^ 2 := by
      have hsq : 0 ≤ (|A0 x| * Q y - |A0 y| * Q x) ^ 2 := sq_nonneg _
      have hexp :
          (|A0 x| * Q y - |A0 y| * Q x) ^ 2 =
            A0 x ^ 2 * Q y ^ 2 + A0 y ^ 2 * Q x ^ 2 - 2 * |A0 x * A0 y| * (Q x * Q y) := by
        rw [abs_mul]
        calc
          (|A0 x| * Q y - |A0 y| * Q x) ^ 2 =
              |A0 x| ^ 2 * Q y ^ 2 + |A0 y| ^ 2 * Q x ^ 2 -
                2 * (|A0 x| * |A0 y|) * (Q x * Q y) := by ring
          _ = A0 x ^ 2 * Q y ^ 2 + A0 y ^ 2 * Q x ^ 2 -
                2 * (|A0 x| * |A0 y|) * (Q x * Q y) := by
            rw [sq_abs, sq_abs]
      linarith
    have hA3 : A0 (x ^ 2) * A0 (y ^ 2) ≤ (|A0 x * A0 y| - Q x * Q y) ^ 2 := by
      have hx_eq : A0 (x ^ 2) = A0 x ^ 2 - Q x ^ 2 := by linarith [hA7 x]
      have hy_eq : A0 (y ^ 2) = A0 y ^ 2 - Q y ^ 2 := by linarith [hA7 y]
      calc
        A0 (x ^ 2) * A0 (y ^ 2) =
            A0 x ^ 2 * A0 y ^ 2 - (A0 x ^ 2 * Q y ^ 2 + A0 y ^ 2 * Q x ^ 2) +
              Q x ^ 2 * Q y ^ 2 := by
          rw [hx_eq, hy_eq]
          ring
        _ ≤ A0 x ^ 2 * A0 y ^ 2 - 2 * |A0 x * A0 y| * (Q x * Q y) + Q x ^ 2 * Q y ^ 2 := by
          linarith
        _ = (|A0 x * A0 y| - Q x * Q y) ^ 2 := by
          have habs_sq : |A0 x * A0 y| ^ 2 = A0 x ^ 2 * A0 y ^ 2 := by
            rw [sq_abs, mul_pow]
          have hsq_id :
              (|A0 x * A0 y| - Q x * Q y) ^ 2 =
                |A0 x * A0 y| ^ 2 - 2 * |A0 x * A0 y| * (Q x * Q y) + Q x ^ 2 * Q y ^ 2 := by
            ring
          linarith
    have hdiff_nonneg : 0 ≤ |A0 x * A0 y| - Q x * Q y := sub_nonneg.mpr hA4
    have hsq_le : (|A0 x * A0 y| - Q x * Q y) ^ 2 ≤ A0 (x * y) ^ 2 := by
      have hmul := mul_le_mul hA0_lower hA0_lower hdiff_nonneg (abs_nonneg _)
      simpa only [sq, abs_mul_abs_self] using hmul
    have hA8 : A0 (x ^ 2) * A0 (y ^ 2) ≤ A0 (x * y) ^ 2 := le_trans hA3 hsq_le
    have hscale := mul_le_mul_of_nonneg_right hA8 hA1_sq_pos.le
    have hlhs : A0 (x ^ 2) * A0 (y ^ 2) * A 1 ^ 2 = A (x ^ 2) * A (y ^ 2) := by
      dsimp only [A0]
      field_simp
    have hrhs : A0 (x * y) ^ 2 * A 1 ^ 2 = A (x * y) ^ 2 := by
      dsimp only [A0]
      field_simp
    linarith

/-- Combined membership and equivalence on `nonnegUnitSqSet A`: for a Cauchy-additive function
`A : R → ℝ` on a commutative ring `R` with unity satisfying `A 1 ≠ 0`, `1 ∈ nonnegUnitSqSet A` and
`A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2` holds for all `x, y ∈ nonnegUnitSqSet A` if and only if
`A (x ^ 2) * A 1 ≤ A x ^ 2` holds for all `x ∈ nonnegUnitSqSet A`. -/
theorem one_mem_and_mul_apply_sq_le_on_nonnegUnitSqSet_iff {R : Type*} [CommRing R] {A : R → ℝ}
    (hA : IsAdditive A) (hA1 : A 1 ≠ 0) :
    (1 : R) ∈ nonnegUnitSqSet A ∧
      ((∀ x ∈ nonnegUnitSqSet A, ∀ y ∈ nonnegUnitSqSet A,
          A (x ^ 2) * A (y ^ 2) ≤ A (x * y) ^ 2) ↔
        ∀ x ∈ nonnegUnitSqSet A, A (x ^ 2) * A 1 ≤ A x ^ 2) :=
  ⟨one_mem_nonnegUnitSqSet A, mul_apply_sq_le_on_nonnegUnitSqSet_iff hA hA1⟩

/-- Intended-domain non-vacuity check on `ℂ`: the real-part functional `Complex.re : ℂ → ℝ` is
Cauchy-additive with `Complex.re 1 ≠ 0`, its sign-agreement locus `nonnegUnitSqSet Complex.re` is a
proper subset containing non-real elements such as `2 + Complex.I` where the strict inequality
`Complex.re (z ^ 2) * Complex.re 1 < (Complex.re z) ^ 2` holds, and `Complex.re` satisfies the
reverse Cauchy–Schwarz-type inequality on `nonnegUnitSqSet Complex.re`. -/
theorem exists_isAdditive_complex_nonnegUnitSqSet_nontrivial :
    IsAdditive Complex.re ∧
      Complex.re 1 ≠ 0 ∧
      Complex.I ∉ nonnegUnitSqSet Complex.re ∧
      nonnegUnitSqSet Complex.re ≠ Set.univ ∧
      (2 + Complex.I) ∈ nonnegUnitSqSet Complex.re ∧
      Complex.re ((2 + Complex.I) ^ 2) * Complex.re 1 < (Complex.re (2 + Complex.I)) ^ 2 ∧
      ∀ x ∈ nonnegUnitSqSet Complex.re, ∀ y ∈ nonnegUnitSqSet Complex.re,
        Complex.re (x ^ 2) * Complex.re (y ^ 2) ≤ (Complex.re (x * y)) ^ 2 := by
  have hAdd : IsAdditive Complex.re := isAdditive_iff.mpr fun x y ↦ Complex.add_re x y
  have hRe1 : Complex.re 1 ≠ 0 := by simp
  have hI_not_mem : Complex.I ∉ nonnegUnitSqSet Complex.re := by
    rw [mem_nonnegUnitSqSet_iff]
    simp
  have hNeUniv : nonnegUnitSqSet Complex.re ≠ Set.univ := by
    intro huniv
    apply hI_not_mem
    rw [huniv]
    exact Set.mem_univ _
  have h2I_re_sq : Complex.re ((2 + Complex.I) ^ 2) = 3 := by
    rw [sq, Complex.mul_re]
    norm_num
  have h2I_mem : (2 + Complex.I) ∈ nonnegUnitSqSet Complex.re := by
    rw [mem_nonnegUnitSqSet_iff, h2I_re_sq]
    norm_num
  have h2I_strict :
      Complex.re ((2 + Complex.I) ^ 2) * Complex.re 1 < (Complex.re (2 + Complex.I)) ^ 2 := by
    rw [h2I_re_sq]
    norm_num
  have hCond :
      ∀ z ∈ nonnegUnitSqSet Complex.re, Complex.re (z ^ 2) * Complex.re 1 ≤ (Complex.re z) ^ 2 := by
    intro z _
    rw [sq z, Complex.mul_re, Complex.one_re, mul_one]
    have him : 0 ≤ z.im ^ 2 := sq_nonneg z.im
    have hdiff : z.re * z.re - z.im * z.im = z.re ^ 2 - z.im ^ 2 := by ring
    linarith
  exact ⟨hAdd, hRe1, hI_not_mem, hNeUniv, h2I_mem, h2I_strict,
    (mul_apply_sq_le_on_nonnegUnitSqSet_iff hAdd hRe1).mpr hCond⟩

/-! ### Counterexamples when additivity or `A 1 ≠ 0` is omitted -/

/-- Perturbed identity function on `ℝ` taking the value `q` at `1` and `x` elsewhere, showing that
additivity is indispensable in the characterization on `nonnegUnitSqSet`. -/
noncomputable def perturbedId (q x : ℝ) : ℝ :=
  if x = 1 then q else x

theorem perturbedId_def (q x : ℝ) :
    perturbedId q x = if x = 1 then q else x := by
  rfl

@[simp, grind =]
theorem perturbedId_one (q : ℝ) : perturbedId q 1 = q := by
  simp [perturbedId]

theorem perturbedId_of_ne_one (q : ℝ) {x : ℝ} (hx : x ≠ 1) :
    perturbedId q x = x := by
  simp [perturbedId, hx]

/-- For `q < 1`, `perturbedId q` is not Cauchy-additive. -/
theorem not_isAdditive_perturbedId {q : ℝ} (hq1 : q < 1) :
    ¬ IsAdditive (perturbedId q) := by
  intro hAdd
  have h := isAdditive_iff.mp hAdd 1 1
  have h2 : (1 : ℝ) + 1 ≠ 1 := by norm_num
  rw [perturbedId_one, perturbedId_of_ne_one q h2] at h
  linarith

/-- For `0 < q`, `perturbedId q 1` is nonzero. -/
theorem perturbedId_one_ne_zero {q : ℝ} (hq0 : 0 < q) :
    perturbedId q 1 ≠ 0 := by
  rw [perturbedId_one]
  exact hq0.ne'

/-- For `0 < q`, `nonnegUnitSqSet (perturbedId q)` is all of `ℝ`. -/
theorem nonnegUnitSqSet_perturbedId {q : ℝ} (hq0 : 0 < q) :
    nonnegUnitSqSet (perturbedId q) = Set.univ := by
  ext x
  simp only [mem_nonnegUnitSqSet_iff, perturbedId_one, Set.mem_univ, iff_true]
  unfold perturbedId
  split_ifs
  · positivity
  · positivity

/-- For `q ∈ (0, 1)`, `perturbedId q (x ^ 2) * perturbedId q 1 ≤ (perturbedId q x) ^ 2` holds for
every `x : ℝ`. -/
theorem perturbedId_apply_sq_mul_one_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    perturbedId q (x ^ 2) * perturbedId q 1 ≤ (perturbedId q x) ^ 2 := by
  rw [perturbedId_one]
  by_cases hx1 : x = 1
  · subst hx1
    simp [sq]
  · rw [perturbedId_of_ne_one q hx1]
    by_cases hxm1 : x = -1
    · subst hxm1
      norm_num [perturbedId_one]
      nlinarith
    · have hxsq : x ^ 2 ≠ 1 := by
        intro hsq
        rcases sq_eq_one_iff.mp hsq with rfl | rfl
        · exact hx1 rfl
        · exact hxm1 rfl
      rw [perturbedId_of_ne_one q hxsq]
      nlinarith [sq_nonneg x]

/-- For `q ∈ (0, 1)` and `x, y ∈ ℝ \ {1, -1}` with `x * y = 1`, `perturbedId q` strictly violates
the reverse Cauchy–Schwarz-type inequality:
`(perturbedId q (x * y)) ^ 2 < perturbedId q (x ^ 2) * perturbedId q (y ^ 2)`. -/
theorem perturbedId_sq_lt_mul_apply_sq_of_mul_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x y : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) (hy1 : y ≠ 1) (hym1 : y ≠ -1) (hxy : x * y = 1) :
    (perturbedId q (x * y)) ^ 2 < perturbedId q (x ^ 2) * perturbedId q (y ^ 2) := by
  have hxsq : x ^ 2 ≠ 1 := by
    intro hsq
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hx1 rfl
    · exact hxm1 rfl
  have hysq : y ^ 2 ≠ 1 := by
    intro hsq
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hy1 rfl
    · exact hym1 rfl
  rw [hxy, perturbedId_one, perturbedId_of_ne_one q hxsq, perturbedId_of_ne_one q hysq]
  have hprod : x ^ 2 * y ^ 2 = 1 := by
    calc
      x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
      _ = 1 := by rw [hxy, one_pow]
  rw [hprod]
  nlinarith

/-- Complete sharpness summary for `perturbedId q` (`0 < q < 1`): `perturbedId q` is non-additive
with `perturbedId q 1 ≠ 0`, satisfies the single-variable bound on all of
`nonnegUnitSqSet (perturbedId q)`, yet fails the two-variable reverse inequality on
`nonnegUnitSqSet (perturbedId q)`. -/
theorem perturbedId_counterexample {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsAdditive (perturbedId q) ∧
      perturbedId q 1 ≠ 0 ∧
      (∀ x ∈ nonnegUnitSqSet (perturbedId q),
        perturbedId q (x ^ 2) * perturbedId q 1 ≤ (perturbedId q x) ^ 2) ∧
      ¬ ∀ x ∈ nonnegUnitSqSet (perturbedId q), ∀ y ∈ nonnegUnitSqSet (perturbedId q),
          perturbedId q (x ^ 2) * perturbedId q (y ^ 2) ≤ (perturbedId q (x * y)) ^ 2 := by
  refine ⟨not_isAdditive_perturbedId hq1, perturbedId_one_ne_zero hq0, ?_, ?_⟩
  · intro x _
    exact perturbedId_apply_sq_mul_one_le hq0 hq1 x
  · intro hall
    rw [nonnegUnitSqSet_perturbedId hq0] at hall
    have hlt :=
      perturbedId_sq_lt_mul_apply_sq_of_mul_eq_one hq0 hq1
        (x := 2) (y := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact not_lt_of_ge (hall 2 (Set.mem_univ _) (1 / 2) (Set.mem_univ _)) hlt

/-- The continuous non-additive real function `x ↦ |x - 1|`, showing that when `A 1 = 0` and
additivity is omitted, the single-variable bound does not imply the reverse Cauchy–Schwarz-type
inequality. -/
def absSubOne (x : ℝ) : ℝ :=
  |x - 1|

theorem absSubOne_def (x : ℝ) : absSubOne x = |x - 1| := by
  rfl

@[simp, grind =]
theorem absSubOne_apply (x : ℝ) : absSubOne x = |x - 1| := by
  rfl

/-- `absSubOne` is continuous on `ℝ`. -/
theorem continuous_absSubOne : Continuous absSubOne := by
  unfold absSubOne
  fun_prop

/-- `absSubOne` is not Cauchy-additive. -/
theorem not_isAdditive_absSubOne : ¬ IsAdditive absSubOne := by
  intro hAdd
  have h := isAdditive_iff.mp hAdd 0 0
  simp only [add_zero, absSubOne_apply] at h
  norm_num at h

/-- `absSubOne` vanishes at `1`. -/
theorem absSubOne_one : absSubOne 1 = 0 := by
  simp

/-- Because `absSubOne 1 = 0`, `nonnegUnitSqSet absSubOne` equals `Set.univ`. -/
theorem nonnegUnitSqSet_absSubOne : nonnegUnitSqSet absSubOne = Set.univ := by
  ext x
  simp

/-- For every `x : ℝ`, `absSubOne (x ^ 2) * absSubOne 1 ≤ (absSubOne x) ^ 2`. -/
theorem absSubOne_apply_sq_mul_one_le (x : ℝ) :
    absSubOne (x ^ 2) * absSubOne 1 ≤ (absSubOne x) ^ 2 := by
  rw [absSubOne_one, mul_zero]
  exact sq_nonneg _

/-- Explicit evaluation at `x = 2` and `y = 1 / 2`:
`absSubOne (2 ^ 2) * absSubOne ((1 / 2) ^ 2) = 9 / 4` whereas `(absSubOne (2 * (1 / 2))) ^ 2 = 0`.
-/
theorem absSubOne_two_and_inv_two :
    absSubOne (2 ^ 2) * absSubOne ((1 / 2 : ℝ) ^ 2) = 9 / 4 ∧
      (absSubOne (2 * (1 / 2 : ℝ))) ^ 2 = 0 := by
  simp only [absSubOne_apply]
  constructor <;> norm_num

/-- Complete counterexample summary for `absSubOne`: `absSubOne` is continuous, non-additive,
vanishes at `1`, satisfies `absSubOne (x ^ 2) * absSubOne 1 ≤ (absSubOne x) ^ 2` on all of
`nonnegUnitSqSet absSubOne`, yet violates the two-variable reverse inequality on
`nonnegUnitSqSet absSubOne`. -/
theorem absSubOne_counterexample :
    Continuous absSubOne ∧
      ¬ IsAdditive absSubOne ∧
      absSubOne 1 = 0 ∧
      (∀ x ∈ nonnegUnitSqSet absSubOne,
        absSubOne (x ^ 2) * absSubOne 1 ≤ (absSubOne x) ^ 2) ∧
      ¬ ∀ x ∈ nonnegUnitSqSet absSubOne, ∀ y ∈ nonnegUnitSqSet absSubOne,
          absSubOne (x ^ 2) * absSubOne (y ^ 2) ≤ (absSubOne (x * y)) ^ 2 := by
  refine ⟨continuous_absSubOne, not_isAdditive_absSubOne, absSubOne_one, ?_, ?_⟩
  · intro x _
    exact absSubOne_apply_sq_mul_one_le x
  · intro hall
    rw [nonnegUnitSqSet_absSubOne] at hall
    obtain ⟨hlhs, hrhs⟩ := absSubOne_two_and_inv_two
    have hle := hall 2 (Set.mem_univ _) (1 / 2) (Set.mem_univ _)
    linarith

end Papers.arxiv_2402_08587
