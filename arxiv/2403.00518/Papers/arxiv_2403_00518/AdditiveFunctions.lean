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

public import Papers.arxiv_2403_00518.KissLaczkovich
public import Papers.arxiv_2403_00518.MultiplicativeFunctions

import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Functions Additive on the Multiplicative Group

This module formalizes the characterization of quadratic functions `q : F → K` whose normalized
ratio `q / π₂` is additive on the multiplicative group `Fˣ` via second-order derivations
`d ∈ 𝒟₂(F, K)`, the analysis of solutions arising from compositions of two derivations beyond
first-order derivations `x ↦ d(x²)`, the homomorphism-twisted multiplicative-additivity
characterization and its exact image-condition and automorphism repairs, and an explicit
characteristic-zero counterexample over `RatFunc ℚ` showing that the homomorphism-image condition
cannot be omitted, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.mulAdditive_div_sq_iff`:
  equivalence between the quotient additivity equation `q(xy)/(xy)² = q(x)/x² + q(y)/y²` on `Fˣ`
  and the polynomial form `q(xy) = q(x) y² + x² q(y)`.
- `Papers.arxiv_2403_00518.exists_higherDerivation_two_of_isQuadraticFun_sq`,
  `Papers.arxiv_2403_00518.exists_higherDerivation_two_of_isQuadraticFun_mulAdditive`,
  `Papers.arxiv_2403_00518.isQuadraticFun_four_mul_sub_sq`,
  `Papers.arxiv_2403_00518.polarForm_four_mul_sub_sq`,
  `Papers.arxiv_2403_00518.four_mul_sub_sq_mul`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_mulAdditive_of_isHigherDerivation_two`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_mulAdditive_iff`,
  `Papers.arxiv_2403_00518.isQuadraticFun_mulAdditive_iff_sq`:
  full characterization `q(x) = 4 x d(x) - d(x²)` (`d ∈ 𝒟₂(F, K)`) and equivalence with
  `q(x²) = 2 x² q(x)`.
- `Papers.arxiv_2403_00518.derivation_sq_eq_four_mul_sub_sq`,
  `Papers.arxiv_2403_00518.comp_two_derivations_solution_not_example_two`:
  inclusion of first-order derivation squares `x ↦ d(x²)` and strictness via compositions of two
  non-vanishing derivations.
- `exists_higherDerivation_two_range_of_isQuadraticFun_homMulAdditive`,
  `isQuadraticFun_and_homMulAdditive_iff_range`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_iff_range`,
  `exists_higherDerivation_two_of_isQuadraticFun_nonUnitalHomMulAdditive_of_range_subset`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_of_isHigherDerivation_two_top`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_range_subset_iff`,
  `exists_higherDerivation_two_of_isQuadraticFun_ringEquivMulAdditive`,
  `isQuadraticFun_and_endHomMulAdditive_of_isHigherDerivation_two`,
  `isQuadraticFun_and_ringEquivMulAdditive_iff`:
  unconditional `φ.fieldRange` characterization and sharp image-condition / automorphism repairs
  for `q(xy) = φ(x)² q(y) + q(x) φ(y)²`.
- `Papers.arxiv_2403_00518.exists_counterexample_cor_homMulAdditive`,
  `Papers.arxiv_2403_00518.exists_counterexample_cor_homMulAdditive_higherDerivation`:
  counterexample on `K = RatFunc ℚ`, `F = ⊤`, `φ(f(X)) = f(X²)`, `q(f) = (d/dX)(φ(f)²)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.00518v1`, Section 2,
lines 954–1174):
- Theorem 7 (`\label{thm_add}`, `main.tex:956–1065`): `mulAdditive_div_sq_iff`,
  `exists_higherDerivation_two_of_isQuadraticFun_sq`,
  `exists_higherDerivation_two_of_isQuadraticFun_mulAdditive`,
  `isQuadraticFun_and_mulAdditive_of_isHigherDerivation_two`,
  `isQuadraticFun_and_mulAdditive_iff`.
- Remark 6 (`main.tex:1068–1117`): `derivation_sq_eq_four_mul_sub_sq`,
  `comp_two_derivations_solution_not_example_two`, `isQuadraticFun_mulAdditive_iff_sq`.
- Corollary 2 (`main.tex:1129–1173`):
  `exists_higherDerivation_two_range_of_isQuadraticFun_homMulAdditive`,
  `isQuadraticFun_and_homMulAdditive_iff_range`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_iff_range`,
  `exists_higherDerivation_two_of_isQuadraticFun_nonUnitalHomMulAdditive_of_range_subset`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_of_isHigherDerivation_two_top`,
  `isQuadraticFun_and_nonUnitalHomMulAdditive_range_subset_iff`,
  `exists_higherDerivation_two_of_isQuadraticFun_ringEquivMulAdditive`,
  `isQuadraticFun_and_endHomMulAdditive_of_isHigherDerivation_two`,
  `isQuadraticFun_and_ringEquivMulAdditive_iff`,
  `exists_counterexample_cor_homMulAdditive`,
  `exists_counterexample_cor_homMulAdditive_higherDerivation`.

## Formalization Notes

In `main.tex:1129–1173` (Corollary 2), the stated representation `q(x) = φ(4 x d(x) - d(x²))`
with `d ∈ 𝒟₂(F, K)` requires `q` to take values in the image of `φ` (or `φ` to be an
automorphism of `K`): in the proof (`main.tex:1153–1159`), `φ⁻¹` is defined only on `φ(F)` and
need not be defined at `q(x)`. Without surjectivity or an image assumption, the unconditional
characterization uses a second-order derivation `d ∈ 𝒟₂(φ(F), K)` on the subfield `φ.fieldRange`,
and `exists_counterexample_cor_homMulAdditive` (`K = RatFunc ℚ`, `F = ⊤`, `φ(f(X)) = f(X²)`)
exhibits a solution whose values leave `Set.range φ`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_00518

/-! ### 1. Quadratic functions additive on `Fˣ` -/

section AdditiveQuadratic

variable {K : Type*} [Field K]

/-- On the multiplicative group `Fˣ`, additivity of `x ↦ q x / x ^ 2` is equivalent to the
polynomial identity `q (x * y) = q x * y ^ 2 + x ^ 2 * q y`. -/
theorem mulAdditive_div_sq_iff {F : Subfield K} {q : F → K} :
    (∀ x y : Fˣ,
      q ((x * y : Fˣ) : F) / (((x * y : Fˣ) : F) : K) ^ 2 =
        q (x : F) / ((x : F) : K) ^ 2 + q (y : F) / ((y : F) : K) ^ 2) ↔
    ∀ x y : Fˣ,
      q ((x * y : Fˣ) : F) =
        q (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * q (y : F) := by
  constructor <;> intro h x y
  · have hx : ((x : F) : K) ≠ 0 := by exact_mod_cast x.ne_zero
    have hy : ((y : F) : K) ≠ 0 := by exact_mod_cast y.ne_zero
    have hxy := h x y
    have hcoe : (((x * y : Fˣ) : F) : K) = ((x : F) : K) * ((y : F) : K) := by
      change (((x : F) * (y : F) : F) : K) = _
      exact Subfield.coe_mul F (x : F) (y : F)
    rw [hcoe, mul_pow] at hxy
    field_simp [hx, hy] at hxy
    linear_combination hxy
  · have hx : ((x : F) : K) ≠ 0 := by exact_mod_cast x.ne_zero
    have hy : ((y : F) : K) ≠ 0 := by exact_mod_cast y.ne_zero
    have hcoe : (((x * y : Fˣ) : F) : K) = ((x : F) : K) * ((y : F) : K) := by
      change (((x : F) * (y : F) : F) : K) = _
      exact Subfield.coe_mul F (x : F) (y : F)
    rw [h x y, hcoe, mul_pow]
    field_simp [hx, hy]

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

private theorem mulAdditive_all_of_units {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q)
    (hadd : ∀ x y : Fˣ,
      q ((x * y : Fˣ) : F) =
        q (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * q (y : F)) :
    ∀ x y : F, q (x * y) = q x * (y : K) ^ 2 + (x : K) ^ 2 * q y := by
  intro x y
  by_cases hx : x = 0
  · subst hx; simp [hq.map_zero]
  · by_cases hy : y = 0
    · subst hy; simp [hq.map_zero]
    · exact hadd (Units.mk0 x hx) (Units.mk0 y hy)

private theorem polar_additive_quartic_eq_zero [CharZero K] {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q) (hsq : ∀ x : F, q (x ^ 2) = 2 * (x : K) ^ 2 * q x) :
    ∀ v : Fin 4 → F,
      polarForm q (v 0 * v 3) (v 1 * v 2) + polarForm q (v 0 * v 2) (v 1 * v 3) +
        polarForm q (v 0 * v 1) (v 2 * v 3) -
      (v 0 : K) * (v 1 : K) * polarForm q (v 2) (v 3) -
      (v 0 : K) * (v 2 : K) * polarForm q (v 1) (v 3) -
      (v 0 : K) * (v 3 : K) * polarForm q (v 1) (v 2) -
      (v 1 : K) * (v 2 : K) * polarForm q (v 0) (v 3) -
      (v 1 : K) * (v 3 : K) * polarForm q (v 0) (v 2) -
      (v 2 : K) * (v 3 : K) * polarForm q (v 0) (v 1) = 0 := by
  let B := polarForm q
  let B4 : (Fin 4 → F) → K := fun v ↦
    B (v 0 * v 3) (v 1 * v 2) + B (v 0 * v 2) (v 1 * v 3) + B (v 0 * v 1) (v 2 * v 3) -
    (v 0 : K) * (v 1 : K) * B (v 2) (v 3) - (v 0 : K) * (v 2 : K) * B (v 1) (v 3) -
    (v 0 : K) * (v 3 : K) * B (v 1) (v 2) - (v 1 : K) * (v 2 : K) * B (v 0) (v 3) -
    (v 1 : K) * (v 3 : K) * B (v 0) (v 2) - (v 2 : K) * (v 3 : K) * B (v 0) (v 1)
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
    intro v i u w
    have hl := hq.polarForm_add_left
    have hr := hq.polarForm_add_right
    fin_cases i <;>
      simp [B4, B, add_mul, mul_add, hl, hr, Subfield.coe_add] <;>
      ring
  have hdiag : diag B4 = 0 := by
    ext x
    simp only [diag_apply, Pi.zero_apply, B4, B, hq.polarForm_self, ← sq, hsq x]
    ring
  have hdiv : Function.Surjective
      (pnatSMul (⟨(4 : ℕ).factorial, Nat.factorial_pos 4⟩ : ℕ+) : F → F) ∨
      Function.Injective (fun s : K ↦ (4 : ℕ).factorial • s) := by
    refine Or.inr fun s₁ s₂ hs ↦ ?_
    have hfac : ((4 : ℕ).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos 4).ne'
    simp only [nsmul_eq_mul] at hs
    exact mul_left_cancel₀ hfac hs
  have hzero : B4 = 0 := eq_zero_of_diag_eq_zero hdiv hS hA hdiag
  exact fun v ↦ congr_fun hzero v

/-- Any quadratic function `q : F → K` in characteristic zero satisfying
`q (x ^ 2) = 2 * x ^ 2 * q x` for all `x : F` is represented as `q x = 4 * x * d x - d (x ^ 2)`
by a second-order derivation `d ∈ 𝒟₂(F, K)`. -/
theorem exists_higherDerivation_two_of_isQuadraticFun_sq [CharZero K] {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q) (hsq : ∀ x : F, q (x ^ 2) = 2 * (x : K) ^ 2 * q x) :
    ∃ d : F → K, IsHigherDerivation F 2 d ∧ ∀ x : F, q x = 4 * (x : K) * d x - d (x ^ 2) := by
  have hB4 := polar_additive_quartic_eq_zero hq hsq
  let B := polarForm q
  have hB11 : B 1 1 = 0 := by
    have h1 := hB4 ![1, 1, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
      OneMemClass.coe_one] at h1
    have h3 : (3 : K) * B 1 1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  let a : F → K := fun x ↦ B x 1
  have ha_add : ∀ x y : F, a (x + y) = a x + a y := fun x y ↦ hq.polarForm_add_left x y 1
  have hB_eq : ∀ x y : F, B x y = 2 * (x : K) * a y + 2 * (y : K) * a x - a (x * y) := by
    intro x y
    have hxy := hB4 ![x, y, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one,
      OneMemClass.coe_one] at hxy
    change B x y + B x y + a (x * y) - (x : K) * (y : K) * B 1 1 - (x : K) * a y -
      (x : K) * a y - (y : K) * a x - (y : K) * a x - 1 * B x y = 0 at hxy
    rw [hB11] at hxy
    linear_combination hxy
  have hq_eq : ∀ x : F, q x = 4 * (x : K) * a x - a (x ^ 2) := by
    intro x
    rw [← hq.polarForm_self x, show polarForm q x x = B x x from rfl, hB_eq x x, sq]
    ring
  have ha_quart :
      ∀ x : F, a (x ^ 4) - 6 * (x : K) ^ 2 * a (x ^ 2) + 8 * (x : K) ^ 3 * a x = 0 := by
    intro x
    have hs := hsq x
    rw [hq_eq (x ^ 2), hq_eq x, SubmonoidClass.coe_pow,
      show (x ^ 2) ^ 2 = x ^ 4 from by ring] at hs
    linear_combination -hs
  exact ⟨a, isHigherDerivation_two_of_quartic_eq F ha_add ha_quart, hq_eq⟩

/-- Every quadratic function `q : F → K` in characteristic zero whose normalized map `q / π₂` is
additive on `Fˣ` admits a second-order derivation `d ∈ 𝒟₂(F, K)` such that
`q x = 4 * x * d x - d (x ^ 2)` for all `x : F`. -/
theorem exists_higherDerivation_two_of_isQuadraticFun_mulAdditive [CharZero K] {F : Subfield K}
    {q : F → K} (hq : IsQuadraticFun q)
    (hadd : ∀ x y : Fˣ,
      q ((x * y : Fˣ) : F) =
        q (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * q (y : F)) :
    ∃ d : F → K, IsHigherDerivation F 2 d ∧ ∀ x : F, q x = 4 * (x : K) * d x - d (x ^ 2) := by
  have hall := mulAdditive_all_of_units hq hadd
  refine exists_higherDerivation_two_of_isQuadraticFun_sq hq fun x ↦ ?_
  rw [sq, hall x x]
  ring

/-- For any second-order derivation `d ∈ 𝒟₂(F, K)`, the function `x ↦ 4 * x * d x - d (x ^ 2)` is
quadratic. -/
theorem isQuadraticFun_four_mul_sub_sq {F : Subfield K} {d : F → K}
    (hd : IsHigherDerivation F 2 d) :
    IsQuadraticFun (fun x : F ↦ 4 * (x : K) * d x - d (x ^ 2)) := by
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨fun x y ↦ 2 * (x : K) * d y + 2 * (y : K) * d x - d (x * y),
    fun x y ↦ by dsimp only; rw [mul_comm x y]; ring,
    fun x y z ↦ by dsimp only; simp only [add_mul, hd.map_add, Subfield.coe_add]; ring,
    fun x y z ↦ by dsimp only; simp only [mul_add, hd.map_add, Subfield.coe_add]; ring,
    fun x ↦ by dsimp only; rw [sq]; ring⟩

/-- In characteristic zero, the polar form of `x ↦ 4 * x * d x - d (x ^ 2)` for `d ∈ 𝒟₂(F, K)` is
`(x, y) ↦ 2 * x * d y + 2 * y * d x - d (x * y)`. -/
theorem polarForm_four_mul_sub_sq [CharZero K] {F : Subfield K} {d : F → K}
    (hd : IsHigherDerivation F 2 d) (x y : F) :
    polarForm (fun z : F ↦ 4 * (z : K) * d z - d (z ^ 2)) x y =
      2 * (x : K) * d y + 2 * (y : K) * d x - d (x * y) :=
  polarForm_eq_of_biadditive
    (B := fun (a b : F) ↦ 2 * (a : K) * d b + 2 * (b : K) * d a - d (a * b))
    (fun a b ↦ by rw [mul_comm a b]; ring)
    (fun a b c ↦ by simp only [add_mul, hd.map_add, Subfield.coe_add]; ring)
    (fun a b c ↦ by simp only [mul_add, hd.map_add, Subfield.coe_add]; ring)
    (fun a ↦ by rw [sq]; ring) x y

/-- For any second-order derivation `d ∈ 𝒟₂(F, K)`, the function `q x := 4 * x * d x - d (x ^ 2)`
satisfies the multiplicative additivity identity `q (x * y) = q x * y ^ 2 + x ^ 2 * q y` on all of
`F`. -/
theorem four_mul_sub_sq_mul {F : Subfield K} {d : F → K}
    (hd : IsHigherDerivation F 2 d) (x y : F) :
    4 * ((x * y : F) : K) * d (x * y) - d ((x * y) ^ 2) =
      (4 * (x : K) * d x - d (x ^ 2)) * (y : K) ^ 2 +
        (x : K) ^ 2 * (4 * (y : K) * d y - d (y ^ 2)) := by
  have hsq_def : ∀ z u : F,
      leibnizDefect F d z (u ^ 2) = 2 * (u : K) * leibnizDefect F d z u := by
    intro z u
    have hmul := (isHigherDerivation_one_iff.mp (hd.leibnizDefect z)).2 u u
    rw [← sq] at hmul
    linear_combination hmul
  have hstep :
      leibnizDefect F d (x ^ 2) (y ^ 2) = 4 * (x : K) * (y : K) * leibnizDefect F d y x := by
    rw [hsq_def (x ^ 2) y, ← leibnizDefect_comm F d (x ^ 2) y, hsq_def y x]
    ring
  simp only [leibnizDefect_apply, SubmonoidClass.coe_pow] at hstep
  rw [show y ^ 2 * x ^ 2 = (x * y) ^ 2 from by ring] at hstep
  rw [Subfield.coe_mul]
  linear_combination -hstep

/-- Converse of the representation theorem: for any `d ∈ 𝒟₂(F, K)` in characteristic zero,
`q x := 4 * x * d x - d (x ^ 2)` is quadratic with polar form
`2 * x * d y + 2 * y * d x - d (x * y)` and satisfies
`q (x * y) = q x * y ^ 2 + x ^ 2 * q y` for all `x, y : F`. -/
theorem isQuadraticFun_and_mulAdditive_of_isHigherDerivation_two [CharZero K] {F : Subfield K}
    {d : F → K} (hd : IsHigherDerivation F 2 d) :
    let q : F → K := fun x ↦ 4 * (x : K) * d x - d (x ^ 2)
    IsQuadraticFun q ∧
      (∀ x y : F, polarForm q x y = 2 * (x : K) * d y + 2 * (y : K) * d x - d (x * y)) ∧
      ∀ x y : F, q (x * y) = q x * (y : K) ^ 2 + (x : K) ^ 2 * q y :=
  ⟨isQuadraticFun_four_mul_sub_sq hd, polarForm_four_mul_sub_sq hd, four_mul_sub_sq_mul hd⟩

/-- Complete characterization of quadratic functions `q : F → K` in characteristic zero whose
normalized ratio `q / π₂` is additive on `Fˣ`. -/
theorem isQuadraticFun_and_mulAdditive_iff [CharZero K] {F : Subfield K} {q : F → K} :
    (IsQuadraticFun q ∧
      ∀ x y : Fˣ,
        q ((x * y : Fˣ) : F) =
          q (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * q (y : F)) ↔
    ∃ d : F → K, IsHigherDerivation F 2 d ∧ ∀ x : F, q x = 4 * (x : K) * d x - d (x ^ 2) := by
  constructor
  · rintro ⟨hq, hadd⟩
    exact exists_higherDerivation_two_of_isQuadraticFun_mulAdditive hq hadd
  · rintro ⟨d, hd, hq⟩
    have hfun : q = fun x : F ↦ 4 * (x : K) * d x - d (x ^ 2) := funext hq
    rw [hfun]
    refine ⟨isQuadraticFun_four_mul_sub_sq hd, fun x y ↦ ?_⟩
    exact four_mul_sub_sq_mul hd (x : F) (y : F)

/-- For a quadratic function `q : F → K` in characteristic zero, the two-variable equation
`q (x * y) = q x * y ^ 2 + x ^ 2 * q y` is equivalent to its diagonal specialization
`q (x ^ 2) = 2 * x ^ 2 * q x`. -/
theorem isQuadraticFun_mulAdditive_iff_sq [CharZero K] {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q) :
    (∀ x y : F, q (x * y) = q x * (y : K) ^ 2 + (x : K) ^ 2 * q y) ↔
      ∀ x : F, q (x ^ 2) = 2 * (x : K) ^ 2 * q x := by
  constructor
  · intro hall x
    rw [sq, hall x x]
    ring
  · intro hsq
    obtain ⟨d, hd, hqd⟩ := exists_higherDerivation_two_of_isQuadraticFun_sq hq hsq
    intro x y
    rw [hqd (x * y), hqd x, hqd y]
    exact four_mul_sub_sq_mul hd x y

end AdditiveQuadratic

/-! ### 2. First-order derivation squares versus genuine second-order derivation solutions -/

section SecondOrderStrictness

variable {K : Type*} [Field K]

/-- For any first-order derivation `d : Derivation ℤ F K`, the second-order representation formula
collapses to `4 * x * d x - d (x ^ 2) = d (x ^ 2)`. -/
theorem derivation_sq_eq_four_mul_sub_sq {F : Subfield K} (d : Derivation ℤ F K) (x : F) :
    4 * (x : K) * d x - d (x ^ 2) = d (x ^ 2) := by
  have hsq : d (x ^ 2) = 2 * (x : K) * d x := by
    rw [sq, d.leibniz x x]
    change (x : F) • d x + (x : F) • d x = _
    simp only [Subfield.smul_def]
    ring
  linear_combination -2 * hsq

/-- Given two derivations `d₁, d₂ : Derivation ℤ K K` that do not vanish identically on `F`, their
composition `d := d₁ ∘ d₂` yields a quadratic solution `q x := 4 * x * d x - d (x ^ 2)` to
`q (x * y) = x ^ 2 * q y + y ^ 2 * q x` that cannot be expressed as `x ↦ d₀ (x ^ 2)` for any
first-order derivation `d₀ : Derivation ℤ F K`. -/
theorem comp_two_derivations_solution_not_example_two [CharZero K] {F : Subfield K}
    (d₁ d₂ : Derivation ℤ K K) (hd₁ : ∃ x : F, d₁ (x : K) ≠ 0)
    (hd₂ : ∃ x : F, d₂ (x : K) ≠ 0) :
    let d : F → K := compDerivationsOn F [d₁, d₂]
    let q : F → K := fun x ↦ 4 * (x : K) * d x - d (x ^ 2)
    IsQuadraticFun q ∧
      (∀ x y : F, q (x * y) = (x : K) ^ 2 * q y + (y : K) ^ 2 * q x) ∧
      ¬ ∃ d₀ : Derivation ℤ F K, ∀ x : F, q x = d₀ (x ^ 2) := by
  dsimp only
  have hd : IsHigherDerivation F 2 (compDerivationsOn F [d₁, d₂]) :=
    compDerivationsOn_isHigherDerivation F (ds := [d₁, d₂]) (by simp)
  have hconv := isQuadraticFun_and_mulAdditive_of_isHigherDerivation_two hd
  dsimp only at hconv
  refine ⟨hconv.1, fun x y ↦ by rw [hconv.2.2 x y]; ring, ?_⟩
  rintro ⟨d₀, hd₀⟩
  have hfun : (fun x : F ↦ 4 * (x : K) * compDerivationsOn F [d₁, d₂] x -
      compDerivationsOn F [d₁, d₂] (x ^ 2)) = fun x : F ↦ d₀ (x ^ 2) := funext hd₀
  have heq : ∀ x : F, compDerivationsOn F [d₁, d₂] x = d₀ x := by
    intro x
    have hpol1 := hconv.2.1 x 1
    rw [hd.map_one, OneMemClass.coe_one, mul_one, mul_one] at hpol1
    have hpol2 : polarForm (fun z : F ↦ 4 * (z : K) * compDerivationsOn F [d₁, d₂] z -
        compDerivationsOn F [d₁, d₂] (z ^ 2)) x 1 = d₀ x := by
      rw [hfun, derivation_sq_polarForm d₀ x 1, mul_one]
    linear_combination hpol2 - hpol1
  have hd_one : IsHigherDerivation F 1 (compDerivationsOn F [d₁, d₂]) :=
    isHigherDerivation_one_iff_exists_derivation.mpr ⟨d₀, heq⟩
  have hnot : ¬ IsHigherDerivation F 1 (compDerivationsOn F [d₁, d₂]) :=
    compDerivationsOn_not_isHigherDerivation_pred F (ds := [d₁, d₂]) (by simp) fun d' hd' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl
      · exact hd₁
      · exact hd₂
  exact hnot hd_one

end SecondOrderStrictness

/-! ### 3. Homomorphism-twisted multiplicative additivity and counterexample -/

section HomMulAdditive

variable {K : Type*} [Field K]

private noncomputable def rangeEquiv {F : Subfield K} (φ : F →+* K) : F ≃+* φ.fieldRange :=
  RingEquiv.ofBijective
    (φ.codRestrict φ.fieldRange.toSubring fun x ↦ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ φ.injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

private theorem rangeEquiv_apply {F : Subfield K} (φ : F →+* K) (x : F) :
    rangeEquiv φ x = ⟨φ x, ⟨x, rfl⟩⟩ :=
  rfl

private theorem rangeEquiv_symm_val {F : Subfield K} (φ : F →+* K) (u : φ.fieldRange) :
    φ ((rangeEquiv φ).symm u) = (u : K) :=
  congrArg Subtype.val ((rangeEquiv φ).apply_symm_apply u)

/-- Unconditional characterization of quadratic solutions to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for a unital ring homomorphism `φ : F →+* K`:
there exists a second-order derivation `d ∈ 𝒟₂(φ(F), K)` on the image subfield `φ.fieldRange`
representing `q`. -/
theorem exists_higherDerivation_two_range_of_isQuadraticFun_homMulAdditive [CharZero K]
    {F : Subfield K} (φ : F →+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hadd : ∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) :
    ∃ d : φ.fieldRange → K,
      IsHigherDerivation φ.fieldRange 2 d ∧
        ∀ x : F, q x = 4 * φ x * d ⟨φ x, ⟨x, rfl⟩⟩ - d ⟨φ (x ^ 2), ⟨x ^ 2, rfl⟩⟩ := by
  let e := rangeEquiv φ
  let q' : φ.fieldRange → K := q ∘ e.symm
  have hq' : IsQuadraticFun q' := hq.comp_addMonoidHom e.symm.toAddMonoidHom
  have hadd' : ∀ u v : φ.fieldRangeˣ,
      q' ((u * v : φ.fieldRangeˣ) : φ.fieldRange) =
        q' (u : φ.fieldRange) * ((v : φ.fieldRange) : K) ^ 2 +
          ((u : φ.fieldRange) : K) ^ 2 * q' (v : φ.fieldRange) := by
    intro u v
    have hmul : e.symm ((u * v : φ.fieldRangeˣ) : φ.fieldRange) =
        e.symm (u : φ.fieldRange) * e.symm (v : φ.fieldRange) := map_mul e.symm _ _
    change q (e.symm ((u * v : φ.fieldRangeˣ) : φ.fieldRange)) = _
    rw [hmul, hadd, rangeEquiv_symm_val, rangeEquiv_symm_val]
    change _ = q (e.symm (u : φ.fieldRange)) * ((v : φ.fieldRange) : K) ^ 2 +
      ((u : φ.fieldRange) : K) ^ 2 * q (e.symm (v : φ.fieldRange))
    ring
  obtain ⟨d, hd, hqd⟩ := exists_higherDerivation_two_of_isQuadraticFun_mulAdditive hq' hadd'
  refine ⟨d, hd, fun x ↦ ?_⟩
  have hx := hqd (e x)
  have hsq_eq : (e x) ^ 2 = ⟨φ (x ^ 2), ⟨x ^ 2, rfl⟩⟩ := by
    ext
    change φ x ^ 2 = φ (x ^ 2)
    exact (map_pow φ x 2).symm
  change q (e.symm (e x)) = 4 * ((e x : φ.fieldRange) : K) * d (e x) - d ((e x) ^ 2) at hx
  rw [e.symm_apply_apply, hsq_eq] at hx
  exact hx

/-- Complete unconditional equivalence characterizing quadratic solutions to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for a unital ring homomorphism `φ : F →+* K` via
second-order derivations on `φ.fieldRange`. -/
theorem isQuadraticFun_and_homMulAdditive_iff_range [CharZero K] {F : Subfield K}
    (φ : F →+* K) {q : F → K} :
    (IsQuadraticFun q ∧ ∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ↔
      ∃ d : φ.fieldRange → K,
        IsHigherDerivation φ.fieldRange 2 d ∧
          ∀ x : F, q x = 4 * φ x * d ⟨φ x, ⟨x, rfl⟩⟩ - d ⟨φ (x ^ 2), ⟨x ^ 2, rfl⟩⟩ := by
  constructor
  · rintro ⟨hq, hadd⟩
    exact exists_higherDerivation_two_range_of_isQuadraticFun_homMulAdditive φ hq hadd
  · rintro ⟨d, hd, hqd⟩
    let e := rangeEquiv φ
    let q' : φ.fieldRange → K := fun u ↦ 4 * (u : K) * d u - d (u ^ 2)
    have hcomp : q = q' ∘ e := by
      ext x
      rw [hqd x]
      have hsq_eq : (e x) ^ 2 = ⟨φ (x ^ 2), ⟨x ^ 2, rfl⟩⟩ := by
        ext
        change φ x ^ 2 = φ (x ^ 2)
        exact (map_pow φ x 2).symm
      change _ = 4 * ((e x : φ.fieldRange) : K) * d (e x) - d ((e x) ^ 2)
      rw [hsq_eq]
      rfl
    rw [hcomp]
    refine ⟨(isQuadraticFun_four_mul_sub_sq hd).comp_addMonoidHom e.toAddMonoidHom, fun x y ↦ ?_⟩
    change q' (e (x * y)) = φ x ^ 2 * q' (e y) + q' (e x) * φ y ^ 2
    rw [map_mul]
    dsimp only [q']
    rw [four_mul_sub_sq_mul hd (e x) (e y)]
    change q' (e x) * φ y ^ 2 + φ x ^ 2 * q' (e y) = _
    ring

/-- Unconditional equivalence characterizing quadratic solutions to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for an arbitrary non-unital ring homomorphism
`φ : F →ₙ+* K`, separating the zero homomorphism (`q = 0`) from the nonzero case. -/
theorem isQuadraticFun_and_nonUnitalHomMulAdditive_iff_range [CharZero K] {F : Subfield K}
    (φ : F →ₙ+* K) {q : F → K} :
    (IsQuadraticFun q ∧ ∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ↔
      (φ = 0 ∧ ∀ x : F, q x = 0) ∨
        ∃ (hφ : φ ≠ 0) (d : (NonUnitalRingHom.toRingHomOfNeZero φ hφ).fieldRange → K),
          IsHigherDerivation (NonUnitalRingHom.toRingHomOfNeZero φ hφ).fieldRange 2 d ∧
            ∀ x : F, q x = 4 * φ x * d ⟨φ x, ⟨x, rfl⟩⟩ - d ⟨φ (x ^ 2), ⟨x ^ 2, rfl⟩⟩ := by
  constructor
  · rintro ⟨hq, hadd⟩
    by_cases hφ : φ = 0
    · refine Or.inl ⟨hφ, fun x ↦ ?_⟩
      have hx := hadd x 1
      rw [mul_one, hφ] at hx
      simpa using hx
    · refine Or.inr ⟨hφ, ?_⟩
      let φ' := NonUnitalRingHom.toRingHomOfNeZero φ hφ
      exact exists_higherDerivation_two_range_of_isQuadraticFun_homMulAdditive φ' hq hadd
  · rintro (⟨rfl, hq0⟩ | ⟨hφ, d, hd, hqd⟩)
    · refine ⟨by rw [show q = 0 from funext hq0]; exact IsGenMonomial.zero 2, fun x y ↦ ?_⟩
      simp [hq0]
    · let φ' := NonUnitalRingHom.toRingHomOfNeZero φ hφ
      exact (isQuadraticFun_and_homMulAdditive_iff_range φ').mpr ⟨d, hd, hqd⟩

private theorem isQuadraticFun_comp_nonUnitalRingHom {R S T : Type*}
    [AddCommGroup R] [NonUnitalRing S] [NonUnitalRing T]
    {q : R → S} (hq : IsQuadraticFun q) (φ : S →ₙ+* T) :
    IsQuadraticFun (fun x : R ↦ φ (q x)) := by
  obtain ⟨B, hsymm, hl, hr, hdiag⟩ := isQuadraticFun_iff_exists_biadditive.mp hq
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨fun x y ↦ φ (B x y), fun x y ↦ congrArg φ (hsymm x y),
    fun x y z ↦ by dsimp only; rw [hl, map_add],
    fun x y z ↦ by dsimp only; rw [hr, map_add],
    fun x ↦ congrArg φ (hdiag x)⟩

/-- Under the image condition `Set.range q ⊆ Set.range φ`, any quadratic solution `q : F → K` to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for a non-unital ring homomorphism `φ : F →ₙ+* K`
admits a second-order derivation `d ∈ 𝒟₂(⊤, F)` such that
`q x = φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩)` for all `x : F`. -/
theorem exists_higherDerivation_two_of_isQuadraticFun_nonUnitalHomMulAdditive_of_range_subset
    [CharZero K] {F : Subfield K} (φ : F →ₙ+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hadd : ∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2)
    (himg : Set.range q ⊆ Set.range φ) :
    ∃ d : (⊤ : Subfield F) → F,
      IsHigherDerivation (⊤ : Subfield F) 2 d ∧
        ∀ x : F, q x = φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩) := by
  by_cases hφ : φ = 0
  · refine ⟨0, IsHigherDerivation.zero (⊤ : Subfield F) 2, fun x ↦ ?_⟩
    have hx := hadd x 1
    rw [mul_one, hφ] at hx
    simpa [hφ] using hx
  · have hinj : Function.Injective φ := NonUnitalRingHom.injective_of_ne_zero hφ
    let qtilde : (⊤ : Subfield F) → F := fun u ↦ Classical.choose (himg ⟨u.1, rfl⟩)
    have hqtilde_spec : ∀ u : (⊤ : Subfield F), φ (qtilde u) = q u.1 :=
      fun u ↦ Classical.choose_spec (himg ⟨u.1, rfl⟩)
    have hqtilde_quad : IsQuadraticFun qtilde := by
      rw [isQuadraticFun_iff_parallelogram]
      intro u v
      apply hinj
      have hpar := isQuadraticFun_iff_parallelogram.mp hq u.1 v.1
      have hmap2 : ∀ z : F, φ (2 * z) = 2 * φ z := fun z ↦ by
        rw [two_mul, map_add, two_mul]
      rw [map_add, hqtilde_spec (u + v), hqtilde_spec (u - v), map_add, hmap2, hmap2,
        hqtilde_spec u, hqtilde_spec v]
      exact hpar
    have hqtilde_mul : ∀ u v : (⊤ : Subfield F)ˣ,
        qtilde ((u * v : (⊤ : Subfield F)ˣ) : (⊤ : Subfield F)) =
          qtilde (u : (⊤ : Subfield F)) * (((v : (⊤ : Subfield F)) : F)) ^ 2 +
            (((u : (⊤ : Subfield F)) : F)) ^ 2 * qtilde (v : (⊤ : Subfield F)) := by
      intro u v
      apply hinj
      have hmul : φ (qtilde ((u * v : (⊤ : Subfield F)ˣ) : (⊤ : Subfield F))) =
          q (((u : (⊤ : Subfield F)) : F) * ((v : (⊤ : Subfield F)) : F)) :=
        hqtilde_spec _
      rw [hmul, hadd, map_add, map_mul, map_mul, hqtilde_spec, hqtilde_spec,
        NonUnitalRingHom.map_pow_of_pos φ (by decide),
        NonUnitalRingHom.map_pow_of_pos φ (by decide)]
      ring
    obtain ⟨d, hd, hqd⟩ :=
      exists_higherDerivation_two_of_isQuadraticFun_mulAdditive hqtilde_quad hqtilde_mul
    refine ⟨d, hd, fun x ↦ ?_⟩
    rw [← hqtilde_spec ⟨x, trivial⟩, hqd ⟨x, trivial⟩]
    rfl

/-- Converse for the image-form representation: for any non-unital ring homomorphism `φ : F →ₙ+* K`
and any second-order derivation `d ∈ 𝒟₂(⊤, F)`, the function
`q x := φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩)` is quadratic and satisfies
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for all `x, y : F`. -/
theorem isQuadraticFun_and_nonUnitalHomMulAdditive_of_isHigherDerivation_two_top
    {F : Subfield K} (φ : F →ₙ+* K) {d : (⊤ : Subfield F) → F}
    (hd : IsHigherDerivation (⊤ : Subfield F) 2 d) :
    let q : F → K := fun x ↦ φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩)
    IsQuadraticFun q ∧ ∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2 := by
  dsimp only
  let qtilde : (⊤ : Subfield F) → F := fun u ↦ 4 * (u : F) * d u - d (u ^ 2)
  have hqtilde : IsQuadraticFun qtilde := isQuadraticFun_four_mul_sub_sq hd
  let incl : F →+ (⊤ : Subfield F) :=
    { toFun := fun x ↦ ⟨x, trivial⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ⟨isQuadraticFun_comp_nonUnitalRingHom (hqtilde.comp_addMonoidHom incl) φ, fun x y ↦ ?_⟩
  have hmul := four_mul_sub_sq_mul hd ⟨x, trivial⟩ ⟨y, trivial⟩
  have harg := congrArg φ hmul
  change φ (4 * (x * y) * d ⟨x * y, trivial⟩ - d ⟨(x * y) ^ 2, trivial⟩) =
    φ ((4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩) * y ^ 2 +
      x ^ 2 * (4 * y * d ⟨y, trivial⟩ - d ⟨y ^ 2, trivial⟩)) at harg
  rw [harg, map_add, map_mul, map_mul, NonUnitalRingHom.map_pow_of_pos φ (by decide),
    NonUnitalRingHom.map_pow_of_pos φ (by decide)]
  ring

/-- Complete equivalence for the `φ`-image representation of solutions to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for `φ : F →ₙ+* K`. -/
theorem isQuadraticFun_and_nonUnitalHomMulAdditive_range_subset_iff [CharZero K]
    {F : Subfield K} (φ : F →ₙ+* K) {q : F → K} :
    (IsQuadraticFun q ∧
      (∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ∧
      Set.range q ⊆ Set.range φ) ↔
    ∃ d : (⊤ : Subfield F) → F,
      IsHigherDerivation (⊤ : Subfield F) 2 d ∧
        ∀ x : F, q x = φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩) := by
  constructor
  · rintro ⟨hq, hadd, himg⟩
    exact exists_higherDerivation_two_of_isQuadraticFun_nonUnitalHomMulAdditive_of_range_subset
      φ hq hadd himg
  · rintro ⟨d, hd, hqd⟩
    have hfun : q = fun x ↦ φ (4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩) := funext hqd
    rw [hfun]
    have hconv := isQuadraticFun_and_nonUnitalHomMulAdditive_of_isHigherDerivation_two_top φ hd
    refine ⟨hconv.1, hconv.2, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨4 * x * d ⟨x, trivial⟩ - d ⟨x ^ 2, trivial⟩, rfl⟩

/-- When `φ : K ≃+* K` is an automorphism of `K`, every quadratic solution `q : F → K` to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` is represented by a second-order derivation
`d ∈ 𝒟₂(F, K)` via `q x = φ (4 * x * d x - d (x ^ 2))`. -/
theorem exists_higherDerivation_two_of_isQuadraticFun_ringEquivMulAdditive [CharZero K]
    {F : Subfield K} (φ : K ≃+* K) {q : F → K} (hq : IsQuadraticFun q)
    (hadd : ∀ x y : F, q (x * y) = φ (x : K) ^ 2 * q y + q x * φ (y : K) ^ 2) :
    ∃ d : F → K, IsHigherDerivation F 2 d ∧
      ∀ x : F, q x = φ (4 * (x : K) * d x - d (x ^ 2)) := by
  let qtilde : F → K := fun x ↦ φ.symm (q x)
  have hqtilde : IsQuadraticFun qtilde :=
    isQuadraticFun_comp_nonUnitalRingHom hq φ.symm.toRingHom.toNonUnitalRingHom
  have hadd_tilde : ∀ x y : Fˣ,
      qtilde ((x * y : Fˣ) : F) =
        qtilde (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * qtilde (y : F) := by
    intro x y
    change φ.symm (q ((x : F) * (y : F))) = _
    rw [hadd (x : F) (y : F), map_add, map_mul, map_mul, map_pow, map_pow,
      φ.symm_apply_apply, φ.symm_apply_apply]
    change _ = φ.symm (q (x : F)) * ((y : F) : K) ^ 2 +
      ((x : F) : K) ^ 2 * φ.symm (q (y : F))
    ring
  obtain ⟨d, hd, hqd⟩ :=
    exists_higherDerivation_two_of_isQuadraticFun_mulAdditive hqtilde hadd_tilde
  refine ⟨d, hd, fun x ↦ ?_⟩
  have hx := congrArg φ (hqd x)
  rw [φ.apply_symm_apply] at hx
  exact hx

/-- Converse for any ambient non-unital ring endomorphism `φ : K →ₙ+* K`: if `d ∈ 𝒟₂(F, K)`, then
`q x := φ (4 * x * d x - d (x ^ 2))` is quadratic and satisfies
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for all `x, y : F`. -/
theorem isQuadraticFun_and_endHomMulAdditive_of_isHigherDerivation_two
    {F : Subfield K} (φ : K →ₙ+* K) {d : F → K} (hd : IsHigherDerivation F 2 d) :
    let q : F → K := fun x ↦ φ (4 * (x : K) * d x - d (x ^ 2))
    IsQuadraticFun q ∧
      ∀ x y : F, q (x * y) = φ (x : K) ^ 2 * q y + q x * φ (y : K) ^ 2 := by
  dsimp only
  refine ⟨isQuadraticFun_comp_nonUnitalRingHom (isQuadraticFun_four_mul_sub_sq hd) φ, fun x y ↦ ?_⟩
  have hmul := congrArg φ (four_mul_sub_sq_mul hd x y)
  rw [hmul, map_add, map_mul, map_mul, NonUnitalRingHom.map_pow_of_pos φ (by decide),
    NonUnitalRingHom.map_pow_of_pos φ (by decide)]
  ring

/-- Complete equivalence characterizing quadratic solutions to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` when `φ : K ≃+* K` is a field automorphism. -/
theorem isQuadraticFun_and_ringEquivMulAdditive_iff [CharZero K] {F : Subfield K}
    (φ : K ≃+* K) {q : F → K} :
    (IsQuadraticFun q ∧
      ∀ x y : F, q (x * y) = φ (x : K) ^ 2 * q y + q x * φ (y : K) ^ 2) ↔
    ∃ d : F → K, IsHigherDerivation F 2 d ∧
      ∀ x : F, q x = φ (4 * (x : K) * d x - d (x ^ 2)) := by
  constructor
  · rintro ⟨hq, hadd⟩
    exact exists_higherDerivation_two_of_isQuadraticFun_ringEquivMulAdditive φ hq hadd
  · rintro ⟨d, hd, hqd⟩
    have hfun : q = fun x : F ↦ φ (4 * (x : K) * d x - d (x ^ 2)) := funext hqd
    rw [hfun]
    exact isQuadraticFun_and_endHomMulAdditive_of_isHigherDerivation_two
      φ.toRingHom.toNonUnitalRingHom hd

/-! #### Explicit counterexample over `RatFunc ℚ` -/

private noncomputable def ratFuncSqPolyHom : ℚ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2))

private theorem ratFuncSqPolyHom_injective : Function.Injective ratFuncSqPolyHom := by
  have hcomp : Function.Injective (Polynomial.eval₂RingHom (Polynomial.C (R := ℚ))
      (Polynomial.X ^ 2)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : p.comp (Polynomial.X ^ 2) = 0 := hp
    have hdeg : (Polynomial.X ^ 2 : ℚ[X]).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_pow]; norm_num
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

private theorem ratFunc_counterexample_core :
    ∃ (φ : (⊤ : Subfield (RatFunc ℚ)) →+* RatFunc ℚ)
      (q : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ),
      IsQuadraticFun q ∧
      (∀ x y : (⊤ : Subfield (RatFunc ℚ)),
        q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ∧
      ¬ ∃ h : (⊤ : Subfield (RatFunc ℚ)) → (⊤ : Subfield (RatFunc ℚ)),
        ∀ x : (⊤ : Subfield (RatFunc ℚ)), q x = φ (h x) := by
  let φ : (⊤ : Subfield (RatFunc ℚ)) →+* RatFunc ℚ :=
    ratFuncSqEnd.comp (⊤ : Subfield (RatFunc ℚ)).subtype
  let q : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ :=
    fun x ↦ RatFunc.derivation ℚ (φ x ^ 2)
  refine ⟨φ, q, ?_, ?_, ?_⟩
  · rw [isQuadraticFun_iff_exists_biadditive]
    refine ⟨fun x y ↦ RatFunc.derivation ℚ (φ x * φ y),
      fun x y ↦ by dsimp only; rw [mul_comm],
      fun x y z ↦ by dsimp only; simp only [map_add, add_mul],
      fun x y z ↦ by dsimp only; simp only [map_add, mul_add],
      fun x ↦ by simp only [q, sq]⟩
  · intro x y
    simp only [q, map_mul, mul_pow]
    exact ratFunc_derivation_mul (φ x ^ 2) (φ y ^ 2)
  · rintro ⟨h, hh⟩
    let x₀ : (⊤ : Subfield (RatFunc ℚ)) := ⟨RatFunc.X, trivial⟩
    have hqx : q x₀ = 4 * (RatFunc.X : RatFunc ℚ) ^ 3 := by
      have hφx : φ x₀ = RatFunc.X ^ 2 := ratFuncSqEnd_X
      simp only [q, hφx, RatFunc.derivation_pow, RatFunc.derivation_X, mul_one]
      ring
    have hfix : ratFuncNegEnd (q x₀) = q x₀ := by
      rw [hh x₀]
      exact DFunLike.congr_fun ratFuncNegEnd_comp_sqEnd (h x₀ : RatFunc ℚ)
    have hneg : ratFuncNegEnd (q x₀) = -q x₀ := by
      rw [hqx, map_mul, map_ofNat, map_pow, ratFuncNegEnd_X]
      ring
    have hzero : (8 : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ 3 = 0 := by
      have h2q : (2 : RatFunc ℚ) * q x₀ = 0 := by linear_combination hneg - hfix
      rw [hqx] at h2q
      linear_combination h2q
    have h8 : (8 : RatFunc ℚ) ≠ 0 := by norm_num
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    exact mul_ne_zero h8 (pow_ne_zero 3 hX) hzero

/-- Counterexample showing that a quadratic solution `q : F → K` to
`q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` for a ring homomorphism `φ : F →+* K` need not factor
through `φ` when `φ` is not surjective: on `K = RatFunc ℚ`, `F = ⊤`, `φ(f(X)) = f(X²)`, and
`q(f) = (d/dX)(φ(f)²)`, the value `q(X) = 4 X³` does not lie in `Set.range φ`. -/
theorem exists_counterexample_cor_homMulAdditive :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (F : Subfield K)
      (φ : F →+* K) (q : F → K),
      IsQuadraticFun q ∧
      (∀ x y : F, q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ∧
      ¬ ∃ h : F → F, ∀ x : F, q x = φ (h x) := by
  obtain ⟨φ, q, hq, hadd, hno⟩ := ratFunc_counterexample_core
  exact ⟨RatFunc ℚ, inferInstance, inferInstance, ⊤, φ, q, hq, hadd, hno⟩

/-- Direct corollary of `exists_counterexample_cor_homMulAdditive` showing that on `F = ⊤`, a
quadratic solution to `q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2` need not admit a second-order
derivation `d ∈ 𝒟₂(⊤, K)` with `q x = φ ⟨4 * x * d x - d (x ^ 2), trivial⟩`. -/
theorem exists_counterexample_cor_homMulAdditive_higherDerivation :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (φ : (⊤ : Subfield K) →+* K) (q : (⊤ : Subfield K) → K),
      IsQuadraticFun q ∧
      (∀ x y : (⊤ : Subfield K), q (x * y) = φ x ^ 2 * q y + q x * φ y ^ 2) ∧
      ¬ ∃ d : (⊤ : Subfield K) → K,
        IsHigherDerivation (⊤ : Subfield K) 2 d ∧
          ∀ x : (⊤ : Subfield K), q x = φ ⟨4 * (x : K) * d x - d (x ^ 2), trivial⟩ := by
  obtain ⟨φ, q, hq, hadd, hno⟩ := ratFunc_counterexample_core
  refine ⟨RatFunc ℚ, inferInstance, inferInstance, φ, q, hq, hadd, ?_⟩
  rintro ⟨d, _, hqd⟩
  exact hno ⟨fun x ↦ ⟨4 * (x : RatFunc ℚ) * d x - d (x ^ 2), trivial⟩, hqd⟩

end HomMulAdditive

end Papers.arxiv_2403_00518
