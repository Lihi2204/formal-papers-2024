module

/- Source paper attribution (adapted work):
   Adapted from: Cristina Flaut and Andreea Baias, "The number of k-potent elements in the
   quaternion algebra HZp", arXiv:2412.02652 (v1), https://arxiv.org/abs/2412.02652.
   Copyright (c) 2024 Cristina Flaut and Andreea Baias. Licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0: https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode); provided without
   warranties (CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated
   Lean 4 formalization adapted from the arXiv preprint; no endorsement by the original
   authors or licensors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Parity

import PaperLib.Algebra.QuadraticAlgebra.FiniteField
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Sums of Two and Three Squares over Prime Fields `ZMod p`

This module formalizes the binary and ternary sum-of-squares solution counts over prime fields
`ZMod p` for odd primes `p` from Section 1 and Section 2 of Cristina Flaut and Andreea Baias,
*The number of $k$-potent elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$*
(`arXiv:2412.02652v1`), proved under standard Lean axioms.

Modeling the binary quadratic form $x^2 + y^2$ as the norm of the Gaussian quadratic algebra
`QuadraticAlgebra (ZMod p) (-1) 0`, the inert/split dichotomy modulo `4` yields both the zero-fiber
count $\mathcal{N}_0$ (`ZMod.twoSqZeroCount`) and the uniform nonzero-fiber count
$p - \sin(p\pi / 2)$ (`ZMod.twoSqNonzeroCount`). Slicing ternary fibers $x^2 + y^2 + z^2 = g$ by the
last coordinate then gives the exact solution counts for nonsquare targets, nonzero square targets,
the zero fiber $p^2$, and negated nonzero squares $-a^2$
(including $1 + x_1^2 + x_2^2 + x_3^2 = 0$).

## Main declarations

- `ZMod.twoSqZeroCount`, `ZMod.twoSqNonzeroCount`: closed-form solution counts $\mathcal{N}_0$ and
  $p \mp 1$ for binary sums of squares modulo `p`, together with modulo-`4` evaluation lemmas
  (`ZMod.twoSqZeroCount_def`, `ZMod.twoSqNonzeroCount_def`,
  `ZMod.twoSqZeroCount_of_mod_four_eq_one`, `ZMod.twoSqZeroCount_of_mod_four_ne_one`,
  `ZMod.twoSqZeroCount_of_mod_four_eq_three`, `ZMod.twoSqNonzeroCount_of_mod_four_eq_one`,
  `ZMod.twoSqNonzeroCount_of_mod_four_ne_one`, `ZMod.twoSqNonzeroCount_of_mod_four_eq_three`),
  `ZMod.odd_prime_mod_four`, `ZMod.exists_four_mul_add_one_iff_mod_four_eq_one`, and
  `ZMod.exists_four_mul_add_three_iff_mod_four_eq_three`.
- `ZMod.sin_mul_pi_div_two_of_exists_four_mul_add_one`,
  `ZMod.sin_mul_pi_div_two_of_mod_four_eq_one`,
  `ZMod.sin_mul_pi_div_two_of_exists_four_mul_add_three`,
  `ZMod.sin_mul_pi_div_two_of_mod_four_eq_three`,
  `ZMod.coe_twoSqNonzeroCount_eq_sub_sin`: trigonometric identities relating $\sin(p\pi / 2)$ and
  `ZMod.twoSqNonzeroCount p`.
- `ZMod.card_sq_add_sq_eq_of_ne_zero`, `ZMod.card_sq_add_sq_eq_real_of_ne_zero`: exact count of
  solutions to $x^2 + y^2 = g$ for $g \neq 0$ in `ZMod p`.
- `ZMod.card_sq_add_sq_eq_zero`, `ZMod.card_sq_add_sq_eq_zero_of_exists_four_mul_add_one`,
  `ZMod.card_sq_add_sq_eq_zero_of_mod_four_eq_one`,
  `ZMod.card_sq_add_sq_eq_zero_of_exists_four_mul_add_three`,
  `ZMod.card_sq_add_sq_eq_zero_of_mod_four_eq_three`: exact count $\mathcal{N}_0$ of solutions to
  $x^2 + y^2 = 0$ in `ZMod p`.
- `ZMod.card_three_sq_eq_of_not_isSquare`, `ZMod.card_three_sq_eq_real_of_not_isSquare`: exact count
  of solutions to $x^2 + y^2 + z^2 = g$ when $g$ is not a square in `ZMod p`.
- `ZMod.card_ne_zero_and_isSquare`, `ZMod.card_three_sq_eq_of_isSquare`,
  `ZMod.card_three_sq_eq_real_of_isSquare`,
  `ZMod.two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount`: count $(p - 1) / 2$ of nonzero
  squares in `ZMod p` and exact count of solutions to $x^2 + y^2 + z^2 = g$ for nonzero squares $g$.
- `ZMod.card_three_sq_eq_zero`, `ZMod.card_three_sq_eq_neg_sq_of_ne_zero`,
  `ZMod.card_sq_add_three_sq_eq_zero_of_ne_zero`, `ZMod.card_three_sq_eq_neg_one`,
  `ZMod.card_one_add_three_sq_eq_zero`: exact solution counts $p^2$ for $x_1^2 + x_2^2 + x_3^2 = 0$
  and $p(p + 1)$ for $x_1^2 + x_2^2 + x_3^2 = -a^2$ ($a \neq 0$) and
  $1 + x_1^2 + x_2^2 + x_3^2 = 0$.

## Source correspondence

- `main.tex`, Section 1 (Proposition 5, lines 183--188):
  `ZMod.card_three_sq_eq_zero`.
- `main.tex`, Section 1 (Proposition 8, lines 237--240):
  `ZMod.twoSqNonzeroCount`, `ZMod.card_sq_add_sq_eq_of_ne_zero`,
  `ZMod.card_sq_add_sq_eq_real_of_ne_zero`.
- `main.tex`, Section 1 (Proposition 9, lines 242--253):
  `ZMod.card_three_sq_eq_of_not_isSquare`, `ZMod.card_three_sq_eq_real_of_not_isSquare`
  (note that $g \neq 0$ follows automatically from $\neg\,\mathrm{IsSquare}\,g$ since $0 = 0^2$).
- `main.tex`, Section 1 (Proposition 10, lines 255--259):
  `ZMod.twoSqZeroCount`, `ZMod.card_sq_add_sq_eq_zero`,
  `ZMod.card_sq_add_sq_eq_zero_of_exists_four_mul_add_one`,
  `ZMod.card_sq_add_sq_eq_zero_of_mod_four_eq_one`,
  `ZMod.card_sq_add_sq_eq_zero_of_exists_four_mul_add_three`,
  `ZMod.card_sq_add_sq_eq_zero_of_mod_four_eq_three`.
- `main.tex`, Section 1 (Proposition 11 and proof, lines 261--279):
  `ZMod.card_ne_zero_and_isSquare`, `ZMod.card_three_sq_eq_of_isSquare`,
  `ZMod.card_three_sq_eq_real_of_isSquare`,
  `ZMod.two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount`.
- `main.tex`, Section 1 (Remark 12, lines 281--283):
  `ZMod.odd_prime_mod_four`, `ZMod.exists_four_mul_add_one_iff_mod_four_eq_one`,
  `ZMod.exists_four_mul_add_three_iff_mod_four_eq_three`,
  `ZMod.sin_mul_pi_div_two_of_exists_four_mul_add_one`,
  `ZMod.sin_mul_pi_div_two_of_mod_four_eq_one`,
  `ZMod.sin_mul_pi_div_two_of_exists_four_mul_add_three`,
  `ZMod.sin_mul_pi_div_two_of_mod_four_eq_three`,
  `ZMod.coe_twoSqNonzeroCount_eq_sub_sin`.
- `main.tex`, Section 2 (Equation (2), line 338):
  `ZMod.card_three_sq_eq_neg_sq_of_ne_zero`, `ZMod.card_sq_add_three_sq_eq_zero_of_ne_zero`,
  `ZMod.card_three_sq_eq_neg_one`, `ZMod.card_one_add_three_sq_eq_zero`.
-/

public section

namespace Papers.arxiv_2412_02652

namespace ZMod

/-! ### 1. Binary sum-of-squares count functions and residue classes modulo `4` -/

section CountDefs

/-- Closed-form count $\mathcal{N}_0$ of solutions to $x^2 + y^2 = 0$ over `ZMod p` for an odd
prime `p`: `2 * p - 1` when `p % 4 = 1`, and `1` otherwise. -/
def twoSqZeroCount (p : ℕ) : ℕ :=
  if p % 4 = 1 then 2 * p - 1 else 1

/-- Closed-form count of solutions to $x^2 + y^2 = g$ ($g \neq 0$) over `ZMod p` for an odd prime
`p`: `p - 1` when `p % 4 = 1`, and `p + 1` otherwise. -/
def twoSqNonzeroCount (p : ℕ) : ℕ :=
  if p % 4 = 1 then p - 1 else p + 1

/-- Definitional formula for `ZMod.twoSqZeroCount`. -/
theorem twoSqZeroCount_def (p : ℕ) :
    twoSqZeroCount p = if p % 4 = 1 then 2 * p - 1 else 1 := by
  rfl

/-- Definitional formula for `ZMod.twoSqNonzeroCount`. -/
theorem twoSqNonzeroCount_def (p : ℕ) :
    twoSqNonzeroCount p = if p % 4 = 1 then p - 1 else p + 1 := by
  rfl

@[simp, grind =]
theorem twoSqZeroCount_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) :
    twoSqZeroCount p = 2 * p - 1 := by
  rw [twoSqZeroCount_def]
  simp only [h, ↓reduceIte]

@[simp, grind =]
theorem twoSqZeroCount_of_mod_four_ne_one {p : ℕ} (h : p % 4 ≠ 1) :
    twoSqZeroCount p = 1 := by
  rw [twoSqZeroCount_def]
  simp only [h, ↓reduceIte]

/-- When `p % 4 = 3`, `ZMod.twoSqZeroCount p` evaluates to `1`. -/
@[grind =]
theorem twoSqZeroCount_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) :
    twoSqZeroCount p = 1 :=
  twoSqZeroCount_of_mod_four_ne_one (by rw [h]; decide)

@[simp, grind =]
theorem twoSqNonzeroCount_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) :
    twoSqNonzeroCount p = p - 1 := by
  rw [twoSqNonzeroCount_def]
  simp only [h, ↓reduceIte]

@[simp, grind =]
theorem twoSqNonzeroCount_of_mod_four_ne_one {p : ℕ} (h : p % 4 ≠ 1) :
    twoSqNonzeroCount p = p + 1 := by
  rw [twoSqNonzeroCount_def]
  simp only [h, ↓reduceIte]

/-- When `p % 4 = 3`, `ZMod.twoSqNonzeroCount p` evaluates to `p + 1`. -/
@[grind =]
theorem twoSqNonzeroCount_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) :
    twoSqNonzeroCount p = p + 1 :=
  twoSqNonzeroCount_of_mod_four_ne_one (by rw [h]; decide)

/-- Every odd prime `p` satisfies `p % 4 = 1` or `p % 4 = 3`. -/
theorem odd_prime_mod_four {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hp
  omega

/-- A natural number `p` has the integer form `4 * l + 1` if and only if `p % 4 = 1`. -/
theorem exists_four_mul_add_one_iff_mod_four_eq_one {p : ℕ} :
    (∃ l : ℤ, (p : ℤ) = 4 * l + 1) ↔ p % 4 = 1 := by
  refine ⟨fun ⟨l, hl⟩ ↦ by omega, fun h ↦ ⟨(p / 4 : ℕ), by omega⟩⟩

/-- A natural number `p` has the integer form `4 * l + 3` if and only if `p % 4 = 3`. -/
theorem exists_four_mul_add_three_iff_mod_four_eq_three {p : ℕ} :
    (∃ l : ℤ, (p : ℤ) = 4 * l + 3) ↔ p % 4 = 3 := by
  refine ⟨fun ⟨l, hl⟩ ↦ by omega, fun h ↦ ⟨(p / 4 : ℕ), by omega⟩⟩

end CountDefs

/-! ### 2. Trigonometric representation via $\sin(p\pi / 2)$ -/

section TrigFormulas

/-- If `p : ℕ` has the form `4 * l + 1` (`l : ℤ`), then `Real.sin (p * Real.pi / 2) = 1`. -/
theorem sin_mul_pi_div_two_of_exists_four_mul_add_one {p : ℕ}
    (h : ∃ l : ℤ, (p : ℤ) = 4 * l + 1) :
    Real.sin ((p : ℝ) * Real.pi / 2) = 1 := by
  obtain ⟨l, hl⟩ := h
  have hp : (p : ℝ) = 4 * (l : ℝ) + 1 := by exact_mod_cast hl
  have harg : (p : ℝ) * Real.pi / 2 = Real.pi / 2 + (l : ℝ) * (2 * Real.pi) := by
    rw [hp]
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

/-- If `p % 4 = 1`, then `Real.sin (p * Real.pi / 2) = 1`. -/
theorem sin_mul_pi_div_two_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) :
    Real.sin ((p : ℝ) * Real.pi / 2) = 1 :=
  sin_mul_pi_div_two_of_exists_four_mul_add_one
    (exists_four_mul_add_one_iff_mod_four_eq_one.mpr h)

/-- If `p : ℕ` has the form `4 * l + 3` (`l : ℤ`), then `Real.sin (p * Real.pi / 2) = -1`. -/
theorem sin_mul_pi_div_two_of_exists_four_mul_add_three {p : ℕ}
    (h : ∃ l : ℤ, (p : ℤ) = 4 * l + 3) :
    Real.sin ((p : ℝ) * Real.pi / 2) = -1 := by
  obtain ⟨l, hl⟩ := h
  have hp : (p : ℝ) = 4 * (l : ℝ) + 3 := by exact_mod_cast hl
  have harg : (p : ℝ) * Real.pi / 2 = -(Real.pi / 2) + ((l + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hp]
    push_cast
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

/-- If `p % 4 = 3`, then `Real.sin (p * Real.pi / 2) = -1`. -/
theorem sin_mul_pi_div_two_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) :
    Real.sin ((p : ℝ) * Real.pi / 2) = -1 :=
  sin_mul_pi_div_two_of_exists_four_mul_add_three
    (exists_four_mul_add_three_iff_mod_four_eq_three.mpr h)

/-- For any odd prime `p`, `twoSqNonzeroCount p` equals `p - Real.sin (p * Real.pi / 2)` in `ℝ`. -/
theorem coe_twoSqNonzeroCount_eq_sub_sin (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (twoSqNonzeroCount p : ℝ) = (p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases odd_prime_mod_four hp with h4 | h4
  · rw [twoSqNonzeroCount_of_mod_four_eq_one h4, Nat.cast_sub hp1, Nat.cast_one,
      sin_mul_pi_div_two_of_mod_four_eq_one h4]
  · rw [twoSqNonzeroCount_of_mod_four_eq_three h4, Nat.cast_add, Nat.cast_one,
      sin_mul_pi_div_two_of_mod_four_eq_three h4, sub_neg_eq_add]

end TrigFormulas

/-! ### 3. Binary sums of two squares via `QuadraticAlgebra (ZMod p) (-1) 0` -/

private lemma two_ne_zero_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨k, hk⟩ := hp
  omega

private lemma norm_gaussian_mk {p : ℕ} (x y : ZMod p) :
    QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = x ^ 2 + y ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private lemma gaussian_split_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : Odd p)
    (h4 : p % 4 = 1) :
    Nonempty (QuadraticAlgebra (ZMod p) (-1) 0 ≃ₐ[ZMod p] ZMod p × ZMod p) := by
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hi
    exact neg_ne_zero.mpr one_ne_zero hi
  have hne : i ≠ -i := by
    intro heq
    have h2i : (2 : ZMod p) * i = 0 := by linear_combination heq
    exact (mul_ne_zero (two_ne_zero_of_odd_prime hp) hi0) h2i
  exact QuadraticAlgebra.nonempty_algEquiv_prod_iff_exists_distinct_roots.mpr
    ⟨i, -i, hne, by linear_combination hi, by ring⟩

private lemma gaussian_isField_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 3) :
    IsField (QuadraticAlgebra (ZMod p) (-1) 0) := by
  refine QuadraticAlgebra.isField_iff_forall_sq_ne.mpr fun r hr ↦ ?_
  have hsq : IsSquare (-1 : ZMod p) := ⟨r, by linear_combination -hr⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq h4

private def twoSqFiberEquivUnitsFiber {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) :
    {xy : ZMod p × ZMod p // xy.1 ^ 2 + xy.2 ^ 2 = g} ≃
      {u : (QuadraticAlgebra (ZMod p) (-1) 0)ˣ //
        Units.map (QuadraticAlgebra.norm : QuadraticAlgebra (ZMod p) (-1) 0 →* ZMod p) u =
          Units.mk0 g hg} where
  toFun xy :=
    ⟨QuadraticAlgebra.unitOfNormUnit ⟨xy.1.1, xy.1.2⟩ (Units.mk0 g hg)
        (by rw [Units.val_mk0, norm_gaussian_mk, xy.2]),
      QuadraticAlgebra.map_norm_unitOfNormUnit _ _ _⟩
  invFun u :=
    ⟨((u.1 : QuadraticAlgebra (ZMod p) (-1) 0).re, (u.1 : QuadraticAlgebra (ZMod p) (-1) 0).im), by
      have hn : QuadraticAlgebra.norm (u.1 : QuadraticAlgebra (ZMod p) (-1) 0) = g := by
        simpa using congrArg Units.val u.2
      rw [← norm_gaussian_mk]
      exact hn⟩
  left_inv xy := by
    ext <;> simp
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext <;> simp

private def kerEquivMonoidHomFiber {G H : Type*} [Group G] [Group H] (φ : G →* H) {v : H}
    {u₀ : G} (hu₀ : φ u₀ = v) :
    φ.ker ≃ {u : G // φ u = v} where
  toFun k := ⟨u₀ * k.1, by rw [map_mul, hu₀, MonoidHom.mem_ker.mp k.2, mul_one]⟩
  invFun u := ⟨u₀⁻¹ * u.1, by rw [MonoidHom.mem_ker, map_mul, map_inv, hu₀, u.2, inv_mul_cancel]⟩
  left_inv k := Subtype.ext (inv_mul_cancel_left u₀ k.1)
  right_inv u := Subtype.ext (mul_inv_cancel_left u₀ u.1)

private lemma card_sq_add_sq_eq_natCard_unitary_of_surjective {p : ℕ} [Fact p.Prime]
    (hsurj : Function.Surjective
      (Units.map (QuadraticAlgebra.norm : QuadraticAlgebra (ZMod p) (-1) 0 →* ZMod p)))
    {g : ZMod p} (hg : g ≠ 0) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g).card =
      Nat.card (unitary (QuadraticAlgebra (ZMod p) (-1) 0)) := by
  classical
  let φ := Units.map (QuadraticAlgebra.norm : QuadraticAlgebra (ZMod p) (-1) 0 →* ZMod p)
  obtain ⟨u₀, hu₀⟩ := hsurj (Units.mk0 g hg)
  have hcard_sub :
      (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g).card =
        Nat.card {xy : ZMod p × ZMod p // xy.1 ^ 2 + xy.2 ^ 2 = g} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_sub, Nat.card_congr (twoSqFiberEquivUnitsFiber hg),
    ← Nat.card_congr (kerEquivMonoidHomFiber φ hu₀),
    ← Nat.card_congr (QuadraticAlgebra.unitaryMulEquivKerNorm (-1 : ZMod p) 0).toEquiv]

private def twoSqNeZeroEquivUnits (p : ℕ) [Fact p.Prime] :
    {xy : ZMod p × ZMod p // xy.1 ^ 2 + xy.2 ^ 2 ≠ 0} ≃
      (QuadraticAlgebra (ZMod p) (-1) 0)ˣ where
  toFun xy :=
    QuadraticAlgebra.unitOfNormUnit ⟨xy.1.1, xy.1.2⟩ (Units.mk0 _ xy.2)
      (by rw [Units.val_mk0, norm_gaussian_mk])
  invFun u :=
    ⟨((u : QuadraticAlgebra (ZMod p) (-1) 0).re, (u : QuadraticAlgebra (ZMod p) (-1) 0).im), by
      rw [← norm_gaussian_mk]
      exact IsUnit.ne_zero (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit)⟩
  left_inv xy := by
    ext <;> simp
  right_inv u := by
    apply Units.ext
    ext <;> simp

private lemma card_sq_add_sq_eq_zero_add_natCard_units (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card +
      Nat.card (QuadraticAlgebra (ZMod p) (-1) 0)ˣ = p ^ 2 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p × ZMod p)))
    (fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0)
  have hne :
      (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ ¬ xy.1 ^ 2 + xy.2 ^ 2 = 0).card =
        Nat.card (QuadraticAlgebra (ZMod p) (-1) 0)ˣ := by
    rw [← Nat.card_congr (twoSqNeZeroEquivUnits p), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have huniv : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
  omega

section BinarySumSquares

/-- For an odd prime `p` and any nonzero `g : ZMod p`, the equation `x ^ 2 + y ^ 2 = g` has exactly
`twoSqNonzeroCount p` solutions `(x, y)` in `ZMod p × ZMod p`. -/
theorem card_sq_add_sq_eq_of_ne_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hg : g ≠ 0) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g).card =
      twoSqNonzeroCount p := by
  rcases odd_prime_mod_four hp with h4 | h4
  · have hsplit := gaussian_split_of_mod_four_eq_one hp h4
    rw [card_sq_add_sq_eq_natCard_unitary_of_surjective
        (QuadraticAlgebra.norm_units_surjective_of_algEquiv_prod hsplit) hg,
      QuadraticAlgebra.card_unitary_of_algEquiv_prod hsplit, Nat.card_zmod,
      twoSqNonzeroCount_of_mod_four_eq_one h4]
  · have hf := gaussian_isField_of_mod_four_eq_three h4
    rw [card_sq_add_sq_eq_natCard_unitary_of_surjective
        (QuadraticAlgebra.norm_units_surjective_of_isField hf) hg,
      QuadraticAlgebra.card_unitary_of_isField hf, Nat.card_zmod,
      twoSqNonzeroCount_of_mod_four_eq_three h4]

/-- Real-valued trigonometric formula for the number of solutions to `x ^ 2 + y ^ 2 = g` (`g ≠ 0`)
over `ZMod p` for an odd prime `p`: `p - Real.sin (p * Real.pi / 2)`. -/
theorem card_sq_add_sq_eq_real_of_ne_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hg : g ≠ 0) :
    ((Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g).card : ℝ) =
      (p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2) := by
  rw [card_sq_add_sq_eq_of_ne_zero hp hg, coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- For an odd prime `p`, the equation `x ^ 2 + y ^ 2 = 0` in `ZMod p × ZMod p` has exactly
`twoSqZeroCount p` solutions. -/
theorem card_sq_add_sq_eq_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card =
      twoSqZeroCount p := by
  have hsum := card_sq_add_sq_eq_zero_add_natCard_units p
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases odd_prime_mod_four hp with h4 | h4
  · have hsplit := gaussian_split_of_mod_four_eq_one hp h4
    rw [QuadraticAlgebra.card_units_of_algEquiv_prod hsplit, Nat.card_zmod] at hsum
    rw [twoSqZeroCount_of_mod_four_eq_one h4]
    have h2p : 1 ≤ 2 * p := by omega
    have hident : (2 * p - 1) + (p - 1) ^ 2 = p ^ 2 := by
      zify [hp1, h2p]
      ring
    omega
  · have hf := gaussian_isField_of_mod_four_eq_three h4
    rw [QuadraticAlgebra.card_units_of_isField hf, Nat.card_zmod] at hsum
    rw [twoSqZeroCount_of_mod_four_eq_three h4]
    have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
    omega

/-- If `p` is a prime with `p % 4 = 1`, then `x ^ 2 + y ^ 2 = 0` in `ZMod p × ZMod p` has
`2 * p - 1` solutions. -/
theorem card_sq_add_sq_eq_zero_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (h : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card = 2 * p - 1 := by
  have hp : Odd p := ⟨p / 2, by omega⟩
  rw [card_sq_add_sq_eq_zero hp, twoSqZeroCount_of_mod_four_eq_one h]

/-- If `p` is a prime of the form `4 * l + 1` (`l : ℤ`), then `x ^ 2 + y ^ 2 = 0` in
`ZMod p × ZMod p` has `2 * p - 1` solutions. -/
theorem card_sq_add_sq_eq_zero_of_exists_four_mul_add_one {p : ℕ} [Fact p.Prime]
    (h : ∃ l : ℤ, (p : ℤ) = 4 * l + 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card = 2 * p - 1 :=
  card_sq_add_sq_eq_zero_of_mod_four_eq_one (exists_four_mul_add_one_iff_mod_four_eq_one.mp h)

/-- If `p` is a prime with `p % 4 = 3`, then `x ^ 2 + y ^ 2 = 0` in `ZMod p × ZMod p` has `1`
solution. -/
theorem card_sq_add_sq_eq_zero_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (h : p % 4 = 3) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card = 1 := by
  have hp : Odd p := ⟨p / 2, by omega⟩
  rw [card_sq_add_sq_eq_zero hp, twoSqZeroCount_of_mod_four_eq_three h]

/-- If `p` is a prime of the form `4 * l + 3` (`l : ℤ`), then `x ^ 2 + y ^ 2 = 0` in
`ZMod p × ZMod p` has `1` solution. -/
theorem card_sq_add_sq_eq_zero_of_exists_four_mul_add_three {p : ℕ} [Fact p.Prime]
    (h : ∃ l : ℤ, (p : ℤ) = 4 * l + 3) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = 0).card = 1 :=
  card_sq_add_sq_eq_zero_of_mod_four_eq_three
    (exists_four_mul_add_three_iff_mod_four_eq_three.mp h)

end BinarySumSquares

/-! ### 4. Ternary sums of three squares over `ZMod p` -/

private lemma card_three_sq_eq_sum_fibers (p : ℕ) [Fact p.Prime] (g : ZMod p) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card =
      ∑ z : ZMod p,
        (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g - z ^ 2).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_equiv
    { toFun := fun xyz ↦ ⟨xyz.2.2, (xyz.1, xyz.2.1)⟩
      invFun := fun s ↦ (s.2.1, (s.2.2, s.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    fun xyz ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

section TernaryNonsquare

/-- For an odd prime `p` and any non-square `g : ZMod p`, the equation
`x ^ 2 + y ^ 2 + z ^ 2 = g` has `p * twoSqNonzeroCount p` solutions in
`ZMod p × ZMod p × ZMod p`. -/
theorem card_three_sq_eq_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hnsq : ¬ IsSquare g) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card =
      p * twoSqNonzeroCount p := by
  rw [card_three_sq_eq_sum_fibers]
  have hfib : ∀ z : ZMod p,
      (Finset.univ.filter fun xy : ZMod p × ZMod p ↦ xy.1 ^ 2 + xy.2 ^ 2 = g - z ^ 2).card =
        twoSqNonzeroCount p := by
    intro z
    refine card_sq_add_sq_eq_of_ne_zero hp (sub_ne_zero.mpr fun hgz ↦ hnsq ?_)
    exact ⟨z, by linear_combination hgz⟩
  simp only [hfib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Real-valued trigonometric formula for the number of solutions to `x ^ 2 + y ^ 2 + z ^ 2 = g`
when `g : ZMod p` is not a square and `p` is an odd prime:
`p * (p - Real.sin (p * Real.pi / 2))`. -/
theorem card_three_sq_eq_real_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hnsq : ¬ IsSquare g) :
    ((Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card : ℝ) =
      (p : ℝ) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)) := by
  rw [card_three_sq_eq_of_not_isSquare hp hnsq, Nat.cast_mul,
    coe_twoSqNonzeroCount_eq_sub_sin p hp]

end TernaryNonsquare

section TernarySquare

/-- For an odd prime `p`, there are exactly `(p - 1) / 2` nonzero squares in `ZMod p`. -/
theorem card_ne_zero_and_isSquare (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun g : ZMod p ↦ g ≠ 0 ∧ IsSquare g).card = (p - 1) / 2 := by
  classical
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp
  have hneg_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro heq
    have hv : (-1 : ZMod p) = 1 := congrArg Units.val heq
    exact h2 (by linear_combination -hv)
  have hker_mem : ∀ u : (ZMod p)ˣ, u ∈ sqHom.ker ↔ u = 1 ∨ u = -1 := by
    intro u
    simp only [sqHom, MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff,
      Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg, sq_eq_one_iff]
  have hker_card : Nat.card sqHom.ker = 2 := by
    rw [Nat.card_eq_two_iff' (1 : sqHom.ker)]
    refine ⟨⟨-1, (hker_mem (-1)).mpr (Or.inr rfl)⟩, ?_, fun ⟨u, hu⟩ h1 ↦ ?_⟩
    · intro heq
      exact hneg_ne (congrArg Subtype.val heq)
    · rcases (hker_mem u).mp hu with rfl | rfl
      · exact False.elim (h1 rfl)
      · rfl
  have hmul : Nat.card sqHom.range * 2 = p - 1 := by
    calc Nat.card sqHom.range * 2
        = sqHom.ker.index * Nat.card sqHom.ker := by
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv, hker_card]
      _ = Nat.card (ZMod p)ˣ := by rw [mul_comm, Subgroup.card_mul_index]
      _ = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
  have hequiv : {g : ZMod p // g ≠ 0 ∧ IsSquare g} ≃ sqHom.range :=
    { toFun := fun g ↦
        ⟨Units.mk0 g.1 g.2.1, by
          obtain ⟨r, hr⟩ := g.2.2
          have hr0 : r ≠ 0 := fun h0 ↦ g.2.1 (by rw [hr, h0, mul_zero])
          exact ⟨Units.mk0 r hr0, Units.ext (by simp [sqHom, sq, hr])⟩⟩
      invFun := fun u ↦
        ⟨(u.1 : ZMod p), u.1.ne_zero, by
          obtain ⟨v, hv⟩ := u.2
          exact ⟨(v : ZMod p), by
            have hv' := congrArg Units.val hv
            simpa [sqHom, sq] using hv'.symm⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  have hcard :
      (Finset.univ.filter fun g : ZMod p ↦ g ≠ 0 ∧ IsSquare g).card = Nat.card sqHom.range := by
    rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- For an odd prime `p` and any nonzero square `g : ZMod p`, the equation
`x ^ 2 + y ^ 2 + z ^ 2 = g` has `2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p` solutions in
`ZMod p × ZMod p × ZMod p`. -/
theorem card_three_sq_eq_of_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hg : g ≠ 0) (hsq : IsSquare g) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card =
      2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p := by
  classical
  obtain ⟨r, rfl⟩ := (isSquare_iff_exists_sq g).mp hsq
  have hr0 : r ≠ 0 := fun h0 ↦ hg (by rw [h0, sq, mul_zero])
  have hr_ne_neg : r ≠ -r := fun heq ↦
    mul_ne_zero (two_ne_zero_of_odd_prime hp) hr0 (by linear_combination heq)
  rw [card_three_sq_eq_sum_fibers]
  let pair : Finset (ZMod p) := {r, -r}
  have hpair_sub : pair ⊆ Finset.univ := Finset.subset_univ pair
  have hpair_card : pair.card = 2 := Finset.card_pair hr_ne_neg
  rw [← Finset.sum_sdiff hpair_sub]
  have hsum_pair :
      (∑ z ∈ pair,
          (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = r ^ 2 - z ^ 2).card) =
        2 * twoSqZeroCount p := by
    have hzero : ∀ z ∈ pair,
        (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = r ^ 2 - z ^ 2).card =
          twoSqZeroCount p := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [sub_self, card_sq_add_sq_eq_zero hp]
      · rw [Finset.mem_singleton.mp hz', neg_sq, sub_self, card_sq_add_sq_eq_zero hp]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const, hpair_card, smul_eq_mul]
  have hsum_compl :
      (∑ z ∈ Finset.univ \ pair,
          (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = r ^ 2 - z ^ 2).card) =
        (p - 2) * twoSqNonzeroCount p := by
    have hnz : ∀ z ∈ Finset.univ \ pair,
        (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = r ^ 2 - z ^ 2).card =
          twoSqNonzeroCount p := by
      intro z hz
      have hnotmem : z ∉ pair := (Finset.mem_sdiff.mp hz).2
      refine card_sq_add_sq_eq_of_ne_zero hp (sub_ne_zero.mpr fun hrz ↦ hnotmem ?_)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrz.symm with rfl | rfl <;> simp [pair]
    rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card, hpair_card, smul_eq_mul]
  rw [hsum_pair, hsum_compl, add_comm]

/-- Real-valued trigonometric formula for the number of solutions to `x ^ 2 + y ^ 2 + z ^ 2 = g`
for a nonzero square `g : ZMod p` (`p` an odd prime):
`2 * twoSqZeroCount p + (p - 2) * (p - Real.sin (p * Real.pi / 2))`. -/
theorem card_three_sq_eq_real_of_isSquare {p : ℕ} [Fact p.Prime] (hp : Odd p) {g : ZMod p}
    (hg : g ≠ 0) (hsq : IsSquare g) :
    ((Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = g).card : ℝ) =
      2 * (twoSqZeroCount p : ℝ) +
        ((p : ℝ) - 2) * ((p : ℝ) - Real.sin ((p : ℝ) * Real.pi / 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [card_three_sq_eq_of_isSquare hp hg hsq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp2, Nat.cast_ofNat, coe_twoSqNonzeroCount_eq_sub_sin p hp]

/-- Closed-form simplification of `2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p` for an odd
prime `p`: `p * (p + 1)` when `p % 4 = 1`, and `p * (p - 1)` otherwise. -/
theorem two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount {p : ℕ} [Fact p.Prime]
    (hp : Odd p) :
    2 * twoSqZeroCount p + (p - 2) * twoSqNonzeroCount p =
      if p % 4 = 1 then p * (p + 1) else p * (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases odd_prime_mod_four hp with h4 | h4
  · rw [twoSqZeroCount_of_mod_four_eq_one h4, twoSqNonzeroCount_of_mod_four_eq_one h4]
    simp only [h4, ↓reduceIte]
    have hp1 : 1 ≤ p := by omega
    have h2p : 1 ≤ 2 * p := by omega
    zify [hp2, hp1, h2p]
    ring
  · have hne : p % 4 ≠ 1 := by rw [h4]; decide
    rw [twoSqZeroCount_of_mod_four_eq_three h4, twoSqNonzeroCount_of_mod_four_eq_three h4]
    simp only [hne, ↓reduceIte]
    have hp1 : 1 ≤ p := by omega
    zify [hp2, hp1]
    ring

end TernarySquare

/-! ### 5. Zero fiber and negated-square fibers of $x_1^2 + x_2^2 + x_3^2$ -/

section ZeroAndNegSquareFibers

/-- For an odd prime `p`, the equation `x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 0` in
`ZMod p × ZMod p × ZMod p` has exactly `p ^ 2` solutions. -/
theorem card_three_sq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = 0).card = p ^ 2 := by
  classical
  rw [card_three_sq_eq_sum_fibers]
  have hsub : ({0} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub, Finset.sum_singleton, sq, mul_zero, sub_zero,
    card_sq_add_sq_eq_zero hp]
  have hcompl :
      (∑ z ∈ Finset.univ \ ({0} : Finset (ZMod p)),
          (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = 0 - z ^ 2).card) =
        (p - 1) * twoSqNonzeroCount p := by
    have hnz : ∀ z ∈ Finset.univ \ ({0} : Finset (ZMod p)),
        (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            xy.1 ^ 2 + xy.2 ^ 2 = 0 - z ^ 2).card =
          twoSqNonzeroCount p := by
      intro z hz
      have hz0 : z ≠ 0 := by simpa using (Finset.mem_sdiff.mp hz).2
      refine card_sq_add_sq_eq_of_ne_zero hp ?_
      rw [zero_sub, neg_ne_zero]
      exact pow_ne_zero 2 hz0
    rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card, Finset.card_singleton, smul_eq_mul]
  rw [hcompl]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases odd_prime_mod_four hp with h4 | h4
  · rw [twoSqZeroCount_of_mod_four_eq_one h4, twoSqNonzeroCount_of_mod_four_eq_one h4]
    have h2p : 1 ≤ 2 * p := by omega
    zify [hp1, h2p]
    ring
  · rw [twoSqZeroCount_of_mod_four_eq_three h4, twoSqNonzeroCount_of_mod_four_eq_three h4]
    zify [hp1]
    ring

/-- For an odd prime `p` and any nonzero `a : ZMod p`, the equation
`x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = -(a ^ 2)` has `p * (p + 1)` solutions in
`ZMod p × ZMod p × ZMod p` (regardless of `p % 4`). -/
theorem card_three_sq_eq_neg_sq_of_ne_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) {a : ZMod p}
    (ha : a ≠ 0) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = -(a ^ 2)).card =
      p * (p + 1) := by
  have hg : -(a ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  rcases odd_prime_mod_four hp with h4 | h4
  · obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by rw [h4]; decide)
    have hsq : IsSquare (-(a ^ 2)) := ⟨i * a, by linear_combination a ^ 2 * hi⟩
    rw [card_three_sq_eq_of_isSquare hp hg hsq,
      two_mul_twoSqZeroCount_add_sub_two_mul_twoSqNonzeroCount hp]
    simp only [h4, ↓reduceIte]
  · have hnsq : ¬ IsSquare (-(a ^ 2)) := by
      rintro ⟨b, hb⟩
      have hsq_neg_one : IsSquare (-1 : ZMod p) := ⟨b / a, by
        field_simp [ha]
        linear_combination hb⟩
      exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq_neg_one h4
    rw [card_three_sq_eq_of_not_isSquare hp hnsq, twoSqNonzeroCount_of_mod_four_eq_three h4]

/-- For an odd prime `p` and any nonzero `a : ZMod p`, the equation
`a ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 0` has `p * (p + 1)` solutions in
`ZMod p × ZMod p × ZMod p`. -/
theorem card_sq_add_three_sq_eq_zero_of_ne_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) {a : ZMod p}
    (ha : a ≠ 0) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        a ^ 2 + xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = 0).card =
      p * (p + 1) := by
  have hfilter :
      (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
          a ^ 2 + xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = 0) =
        Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
          xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = -(a ^ 2) := by
    ext xyz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hfilter, card_three_sq_eq_neg_sq_of_ne_zero hp ha]

/-- For an odd prime `p`, the equation `x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = -1` in
`ZMod p × ZMod p × ZMod p` has `p * (p + 1)` solutions. -/
theorem card_three_sq_eq_neg_one (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = -1).card =
      p * (p + 1) := by
  simpa only [one_pow] using card_three_sq_eq_neg_sq_of_ne_zero hp (one_ne_zero (α := ZMod p))

/-- For an odd prime `p`, the equation `1 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 0` in
`ZMod p × ZMod p × ZMod p` has `p * (p + 1)` solutions. -/
theorem card_one_add_three_sq_eq_zero (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (Finset.univ.filter fun xyz : ZMod p × ZMod p × ZMod p ↦
        1 + xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 = 0).card =
      p * (p + 1) := by
  simpa only [one_pow] using card_sq_add_three_sq_eq_zero_of_ne_zero hp (one_ne_zero (α := ZMod p))

end ZeroAndNegSquareFibers

end ZMod

end Papers.arxiv_2412_02652

end
