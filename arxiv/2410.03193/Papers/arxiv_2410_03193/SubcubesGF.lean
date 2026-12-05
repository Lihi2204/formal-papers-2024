module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Subcubes
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic

/-!
# Cube Polynomials, Generating Functions, and Cube Numbers of Horadam Cubes

This module formalizes the generating-function identities, cube numbers, cube polynomials, and
Table 3 computations from Section 7 of Luka Podrug, *"Horadam cubes"* (`arXiv:2410.03193v1`),
under standard Lean axioms (continuing `Subcubes.lean`):

* **Cube polynomials and Corollary 2**: base cases `horadamCubePolynomial_zero` and
  `horadamCubePolynomial_one` (with integer-coefficient form `horadamCubePolynomial_int_one`) and
  the polynomial recurrence `horadamCubePolynomial_add_two` / `horadamCubePolynomial_int_add_two`
  for `1 ≤ a`;
* **Bivariate cube-coefficient generating function (Theorem 11)**: `horadamCubeGF`, denominator
  `horadamCubeGFDenom`, denominator identity `denom_mul_horadamCubeGF`, `PowerSeries.invOfUnit`
  form `horadamCubeGF_eq_invOfUnit`, and rational generating function `horadamCubeGFRatFunc_eq_inv`
  for $A(x, y) = (1 - a x - b x^2 - (a - 1) x y - b x^2 y)^{-1}$;
* **Cube numbers (Corollary 1)**: base cases `horadamCubeNumber_zero` and `horadamCubeNumber_one`,
  recurrence `horadamCubeNumber_add_two`, and ordinary generating function
  `denom_mul_horadamCubeNumGF`, `horadamCubeNumGF_eq_invOfUnit`, and `horadamCubeNumGFRat_eq_inv`
  for $A(x) = (1 - (2a - 1)x - 2bx^2)^{-1}$;
* **Table 3**: exact cube polynomials `table3_one_two` and `table3_three_two` over `0 ≤ n ≤ 5`.

## Main declarations

* `Papers.arxiv_2410_03193.horadamCubePolynomial_zero`,
  `Papers.arxiv_2410_03193.horadamCubePolynomial_one`,
  `Papers.arxiv_2410_03193.horadamCubePolynomial_int_one`,
  `Papers.arxiv_2410_03193.horadamCubePolynomial_add_two`,
  `Papers.arxiv_2410_03193.horadamCubePolynomial_int_add_two`
* `Papers.arxiv_2410_03193.horadamCubeGF`, `Papers.arxiv_2410_03193.horadamCubeGFDenom`,
  `Papers.arxiv_2410_03193.denom_mul_horadamCubeGF`,
  `Papers.arxiv_2410_03193.horadamCubeGF_eq_invOfUnit`,
  `Papers.arxiv_2410_03193.cubePolyIntToRatFunc`,
  `Papers.arxiv_2410_03193.horadamCubeGFRatFunc`,
  `Papers.arxiv_2410_03193.horadamCubeGFRatFunc_eq_inv`
* `Papers.arxiv_2410_03193.horadamCubeNumber_zero`,
  `Papers.arxiv_2410_03193.horadamCubeNumber_one`,
  `Papers.arxiv_2410_03193.horadamCubeNumber_int_one`,
  `Papers.arxiv_2410_03193.horadamCubeNumber_add_two`,
  `Papers.arxiv_2410_03193.horadamCubeNumGF`,
  `Papers.arxiv_2410_03193.denom_mul_horadamCubeNumGF`,
  `Papers.arxiv_2410_03193.horadamCubeNumGF_eq_invOfUnit`,
  `Papers.arxiv_2410_03193.horadamCubeNumGFRat_eq_inv`
* `Papers.arxiv_2410_03193.table3_one_two`, `Papers.arxiv_2410_03193.table3_three_two`

## Source correspondence

Corresponds to Section 7 (lines 971–1008) of `main.tex` (`arXiv:2410.03193v1`), including the
generating function of Theorem 11, Corollary 1, Corollary 2, and Table 3.

## Formalization notes

1. Theorem 11 and Corollaries 1–2 inherit Section 2's $a, b \ge 0$, yet require $1 \le a$: at
   $a = 0$, $c_1(\Pi^{0,b}_1) = 0 \ne -1$, $c(\Pi^{0,b}_1) = 0 \ne -1$, and
   $C(\Pi^{0,b}_1, x) = 0 \ne -x$. Accordingly `1 ≤ a` is stated explicitly on all recursive and
   $n = 1$ integer-valued formulas (`Subcubes.lean` records the underlying coefficient note).
2. Table 3 (`main.tex` line 997) writes lowercase $c(\Pi^{1,2}_n, x)$ and $c(\Pi^{3,2}_n, x)$ in
   place of $C(\Pi^{a,b}_n, x)$.
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Cube polynomials and Corollary 2 -/

/-- Base cube polynomial at `n = 0`: $C(\Pi^{a,b}_0, x) = 1$. -/
theorem horadamCubePolynomial_zero (a b : ℕ) :
    (horadamCube a b 0).cubePolynomial ℕ = 1 := by
  ext k
  rw [coeff_cubePolynomial, horadamCubeCoeff_base_zero, Nat.cast_id, Polynomial.coeff_one]

/-- Base cube polynomial at `n = 1`: $C(\Pi^{a,b}_1, x) = a + (a - 1) x$ (as a `Polynomial ℕ`,
which agrees with `(a : ℤ) + ((a : ℤ) - 1) x` when `1 ≤ a`). -/
theorem horadamCubePolynomial_one (a b : ℕ) :
    (horadamCube a b 1).cubePolynomial ℕ =
      Polynomial.C a + Polynomial.C (a - 1) * Polynomial.X := by
  ext k
  rw [coeff_cubePolynomial, Nat.cast_id]
  rcases k with _ | _ | m
  · rw [horadamCubeCoeff_base_one_zero]; simp
  · rw [horadamCubeCoeff_base_one_one]; simp
  · rw [horadamCubeCoeff_base_one_of_two_le a b (by omega)]
    simp

/-- **Corollary 2** (natural-number polynomial recurrence): for `1 ≤ a`,
$C(\Pi^{a,b}_{n+2}, x) = (a + (a - 1)x) C(\Pi^{a,b}_{n+1}, x) +
(b + bx) C(\Pi^{a,b}_n, x)$. -/
theorem horadamCubePolynomial_add_two {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamCube a b (n + 2)).cubePolynomial ℕ =
      (Polynomial.C a + Polynomial.C (a - 1) * Polynomial.X) *
          (horadamCube a b (n + 1)).cubePolynomial ℕ +
        (Polynomial.C b + Polynomial.C b * Polynomial.X) *
          (horadamCube a b n).cubePolynomial ℕ := by
  ext k
  rw [coeff_cubePolynomial, Nat.cast_id, horadamCubeCoeff_add_two ha b n k]
  have hexp :
      (Polynomial.C a + Polynomial.C (a - 1) * Polynomial.X) *
            (horadamCube a b (n + 1)).cubePolynomial ℕ +
          (Polynomial.C b + Polynomial.C b * Polynomial.X) *
            (horadamCube a b n).cubePolynomial ℕ =
        Polynomial.C a * (horadamCube a b (n + 1)).cubePolynomial ℕ +
          Polynomial.C b * (horadamCube a b n).cubePolynomial ℕ +
          (Polynomial.C (a - 1) * (Polynomial.X * (horadamCube a b (n + 1)).cubePolynomial ℕ) +
            Polynomial.C b * (Polynomial.X * (horadamCube a b n).cubePolynomial ℕ)) := by
    ring
  rw [hexp]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_cubePolynomial,
      Nat.cast_id]

private lemma natCastRingHom_int_apply (n : ℕ) : Nat.castRingHom ℤ n = (n : ℤ) := rfl

/-- Integer-coefficient base cube polynomial at `n = 1` for `1 ≤ a`:
$C(\Pi^{a,b}_1, x) = a + (a - 1) x$ in `Polynomial ℤ`. -/
theorem horadamCubePolynomial_int_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((horadamCube a b 1).cubePolynomial ℕ).map (Nat.castRingHom ℤ) =
      (a : Polynomial ℤ) + ((a : Polynomial ℤ) - 1) * Polynomial.X := by
  rw [horadamCubePolynomial_one]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    natCastRingHom_int_apply, Nat.cast_sub ha, Nat.cast_one, map_sub, map_one,
    Polynomial.C_eq_natCast]

/-- **Corollary 2** (integer-coefficient polynomial recurrence): for `1 ≤ a`,
$C(\Pi^{a,b}_{n+2}, x) = (a + (a - 1)x) C(\Pi^{a,b}_{n+1}, x) +
(b + bx) C(\Pi^{a,b}_n, x)$ in `Polynomial ℤ`. -/
theorem horadamCubePolynomial_int_add_two {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    ((horadamCube a b (n + 2)).cubePolynomial ℕ).map (Nat.castRingHom ℤ) =
      ((a : Polynomial ℤ) + ((a : Polynomial ℤ) - 1) * Polynomial.X) *
          ((horadamCube a b (n + 1)).cubePolynomial ℕ).map (Nat.castRingHom ℤ) +
        ((b : Polynomial ℤ) + (b : Polynomial ℤ) * Polynomial.X) *
          ((horadamCube a b n).cubePolynomial ℕ).map (Nat.castRingHom ℤ) := by
  have h := congrArg (Polynomial.map (Nat.castRingHom ℤ)) (horadamCubePolynomial_add_two ha b n)
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    natCastRingHom_int_apply, Nat.cast_sub ha, Nat.cast_one, map_sub, map_one,
    Polynomial.C_eq_natCast] using h

/-! ### 2. Bivariate cube-coefficient generating function (Theorem 11) -/

/-- Bivariate cube-coefficient generating function
$A(x, y) = \sum_{n \ge 0, k \ge 0} c_k(\Pi^{a,b}_n) y^k x^n$ in `PowerSeries (Polynomial ℤ)`,
where `Polynomial.X` represents $y$ and `PowerSeries.X` represents $x$. -/
noncomputable def horadamCubeGF (a b : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ((horadamCube a b n).cubePolynomial ℕ).map (Nat.castRingHom ℤ)

/-- Definitional unfolding of `horadamCubeGF`. -/
theorem horadamCubeGF_def (a b : ℕ) :
    horadamCubeGF a b =
      PowerSeries.mk fun n ↦ ((horadamCube a b n).cubePolynomial ℕ).map (Nat.castRingHom ℤ) := by
  rfl

/-- The `n`-th `x`-coefficient of `horadamCubeGF a b` is `C(Π^{a,b}_n, y)` in `Polynomial ℤ`. -/
@[simp, grind =]
theorem coeff_horadamCubeGF (a b n : ℕ) :
    PowerSeries.coeff n (horadamCubeGF a b) =
      ((horadamCube a b n).cubePolynomial ℕ).map (Nat.castRingHom ℤ) := by
  rw [horadamCubeGF_def, PowerSeries.coeff_mk]

/-- Denominator power series for Theorem 11:
$1 - ax - bx^2 - (a - 1)xy - bx^2 y$ in `PowerSeries (Polynomial ℤ)`. -/
noncomputable def horadamCubeGFDenom (a b : ℕ) : PowerSeries (Polynomial ℤ) :=
  1 - PowerSeries.C (a : Polynomial ℤ) * PowerSeries.X -
    PowerSeries.C (b : Polynomial ℤ) * PowerSeries.X ^ 2 -
    PowerSeries.C (((a : Polynomial ℤ) - 1) * Polynomial.X) * PowerSeries.X -
    PowerSeries.C ((b : Polynomial ℤ) * Polynomial.X) * PowerSeries.X ^ 2

/-- Definitional unfolding of `horadamCubeGFDenom`. -/
theorem horadamCubeGFDenom_def (a b : ℕ) :
    horadamCubeGFDenom a b =
      1 - PowerSeries.C (a : Polynomial ℤ) * PowerSeries.X -
        PowerSeries.C (b : Polynomial ℤ) * PowerSeries.X ^ 2 -
        PowerSeries.C (((a : Polynomial ℤ) - 1) * Polynomial.X) * PowerSeries.X -
        PowerSeries.C ((b : Polynomial ℤ) * Polynomial.X) * PowerSeries.X ^ 2 := by
  rfl

/-- The constant coefficient in `x` of `horadamCubeGFDenom a b` is `1`. -/
@[simp, grind =]
theorem constantCoeff_horadamCubeGFDenom (a b : ℕ) :
    PowerSeries.constantCoeff (horadamCubeGFDenom a b) = 1 := by
  rw [horadamCubeGFDenom_def]
  simp

/-- **Theorem 11** (bivariate generating-function denominator identity in
`PowerSeries (Polynomial ℤ)`): for `1 ≤ a`,
$(1 - ax - bx^2 - (a - 1)xy - bx^2y) A(x, y) = 1$. -/
theorem denom_mul_horadamCubeGF {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamCubeGFDenom a b * horadamCubeGF a b = 1 := by
  have hexp :
      horadamCubeGFDenom a b * horadamCubeGF a b =
        horadamCubeGF a b -
          PowerSeries.C ((a : Polynomial ℤ) + ((a : Polynomial ℤ) - 1) * Polynomial.X) *
            (PowerSeries.X * horadamCubeGF a b) -
          PowerSeries.C ((b : Polynomial ℤ) + (b : Polynomial ℤ) * Polynomial.X) *
            (PowerSeries.X * (PowerSeries.X * horadamCubeGF a b)) := by
    rw [horadamCubeGFDenom_def]
    simp only [map_add, map_sub, map_mul, map_natCast, map_one]
    ring
  ext n
  rw [hexp]
  simp only [LinearMap.map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases n with _ | _ | m
  · simp [horadamCubePolynomial_zero]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      horadamCubePolynomial_zero, horadamCubePolynomial_int_one ha]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      PowerSeries.coeff_succ_X_mul, coeff_horadamCubeGF]
    rw [show m + 1 + 1 = m + 2 from rfl, horadamCubePolynomial_int_add_two ha b m]
    ring_nf

/-- **Theorem 11** (bivariate generating function via `PowerSeries.invOfUnit`): for `1 ≤ a`,
`horadamCubeGF a b = PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1`. -/
theorem horadamCubeGF_eq_invOfUnit {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamCubeGF a b = PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1 := by
  have hinv : PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1 * horadamCubeGFDenom a b = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (constantCoeff_horadamCubeGFDenom a b)
  calc
    horadamCubeGF a b = 1 * horadamCubeGF a b := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1 * horadamCubeGFDenom a b) *
          horadamCubeGF a b := by rw [hinv]
    _ = PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1 *
          (horadamCubeGFDenom a b * horadamCubeGF a b) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit (horadamCubeGFDenom a b) 1 := by
      rw [denom_mul_horadamCubeGF ha b, mul_one]

/-- Ring homomorphism embedding `Polynomial ℤ` into `RatFunc ℚ` for cube generating functions. -/
noncomputable def cubePolyIntToRatFunc : Polynomial ℤ →+* RatFunc ℚ :=
  (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- Definitional unfolding of `cubePolyIntToRatFunc`. -/
theorem cubePolyIntToRatFunc_def :
    cubePolyIntToRatFunc =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  rfl

private lemma cubePolyIntToRatFunc_X : cubePolyIntToRatFunc Polynomial.X = RatFunc.X := by
  change algebraMap (Polynomial ℚ) (RatFunc ℚ)
    (Polynomial.map (Int.castRingHom ℚ) Polynomial.X) = RatFunc.X
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

/-- Bivariate cube-coefficient generating function viewed in `PowerSeries (RatFunc ℚ)`. -/
noncomputable def horadamCubeGFRatFunc (a b : ℕ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.map cubePolyIntToRatFunc (horadamCubeGF a b)

/-- Definitional unfolding of `horadamCubeGFRatFunc`. -/
theorem horadamCubeGFRatFunc_def (a b : ℕ) :
    horadamCubeGFRatFunc a b = PowerSeries.map cubePolyIntToRatFunc (horadamCubeGF a b) := by
  rfl

/-- **Theorem 11** (bivariate generating function in `PowerSeries (RatFunc ℚ)` with literal `⁻¹`):
for `1 ≤ a`, $A(x, y) = (1 - ax - bx^2 - (a - 1)xy - bx^2y)^{-1}$. -/
theorem horadamCubeGFRatFunc_eq_inv {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamCubeGFRatFunc a b =
      (1 - PowerSeries.C (a : RatFunc ℚ) * PowerSeries.X -
        PowerSeries.C (b : RatFunc ℚ) * PowerSeries.X ^ 2 -
        PowerSeries.C (((a : RatFunc ℚ) - 1) * RatFunc.X) * PowerSeries.X -
        PowerSeries.C ((b : RatFunc ℚ) * RatFunc.X) * PowerSeries.X ^ 2)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [mul_comm]
    have hmap := congrArg (PowerSeries.map cubePolyIntToRatFunc) (denom_mul_horadamCubeGF ha b)
    rw [map_mul, horadamCubeGFDenom_def] at hmap
    simp only [map_sub, map_mul, map_pow, map_one, map_natCast,
      PowerSeries.map_C, PowerSeries.map_X, cubePolyIntToRatFunc_X] at hmap ⊢
    exact hmap

/-! ### 3. Cube numbers and Corollary 1 -/

/-- **Corollary 1** base value at `n = 0`: $c(\Pi^{a,b}_0) = 1$. -/
theorem horadamCubeNumber_zero (a b : ℕ) :
    (horadamCube a b 0).cubeNumber = 1 := by
  rw [← eval_one_cubePolynomial_nat, horadamCubePolynomial_zero, Polynomial.eval_one]

/-- **Corollary 1** base value at `n = 1`: $c(\Pi^{a,b}_1) = 2a - 1$. -/
theorem horadamCubeNumber_one (a b : ℕ) :
    (horadamCube a b 1).cubeNumber = 2 * a - 1 := by
  rw [← eval_one_cubePolynomial_nat, horadamCubePolynomial_one]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_one]
  omega

/-- Integer base cube number at `n = 1` for `1 ≤ a`: $c(\Pi^{a,b}_1) = 2a - 1$. -/
theorem horadamCubeNumber_int_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((horadamCube a b 1).cubeNumber : ℤ) = 2 * (a : ℤ) - 1 := by
  rw [horadamCubeNumber_one]
  omega

/-- **Corollary 1** (cube number recurrence): for `1 ≤ a`,
$c(\Pi^{a,b}_{n+2}) = (2a - 1) c(\Pi^{a,b}_{n+1}) + 2b c(\Pi^{a,b}_n)$. -/
theorem horadamCubeNumber_add_two {a : ℕ} (ha : 1 ≤ a) (b n : ℕ) :
    (horadamCube a b (n + 2)).cubeNumber =
      (2 * a - 1) * (horadamCube a b (n + 1)).cubeNumber +
        2 * b * (horadamCube a b n).cubeNumber := by
  rw [← eval_one_cubePolynomial_nat, horadamCubePolynomial_add_two ha b n]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_one, eval_one_cubePolynomial_nat]
  have ha1 : a + (a - 1) = 2 * a - 1 := by omega
  rw [ha1]
  ring

/-- Ordinary generating function $A(x) = \sum_{n \ge 0} c(\Pi^{a,b}_n) x^n$ in `PowerSeries ℤ`. -/
noncomputable def horadamCubeNumGF (a b : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((horadamCube a b n).cubeNumber : ℤ)

/-- Definitional unfolding of `horadamCubeNumGF`. -/
theorem horadamCubeNumGF_def (a b : ℕ) :
    horadamCubeNumGF a b = PowerSeries.mk fun n ↦ ((horadamCube a b n).cubeNumber : ℤ) := by
  rfl

/-- The `n`-th coefficient of `horadamCubeNumGF a b` is `(horadamCube a b n).cubeNumber`. -/
@[simp, grind =]
theorem coeff_horadamCubeNumGF (a b n : ℕ) :
    PowerSeries.coeff n (horadamCubeNumGF a b) = ((horadamCube a b n).cubeNumber : ℤ) := by
  rw [horadamCubeNumGF_def, PowerSeries.coeff_mk]

/-- **Corollary 1** (ordinary generating-function denominator identity in `PowerSeries ℤ`): for
`1 ≤ a`, $(1 - (2a - 1)x - 2bx^2) A(x) = 1$. -/
theorem denom_mul_horadamCubeNumGF {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (1 - PowerSeries.C (2 * (a : ℤ) - 1) * PowerSeries.X -
        PowerSeries.C (2 * (b : ℤ)) * PowerSeries.X ^ 2) *
      horadamCubeNumGF a b = 1 := by
  have hexp :
      (1 - PowerSeries.C (2 * (a : ℤ) - 1) * PowerSeries.X -
          PowerSeries.C (2 * (b : ℤ)) * PowerSeries.X ^ 2) *
        horadamCubeNumGF a b =
      horadamCubeNumGF a b -
        PowerSeries.C (2 * (a : ℤ) - 1) * (PowerSeries.X * horadamCubeNumGF a b) -
        PowerSeries.C (2 * (b : ℤ)) *
          (PowerSeries.X * (PowerSeries.X * horadamCubeNumGF a b)) := by
    ring
  ext n
  rw [hexp]
  simp only [LinearMap.map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases n with _ | _ | m
  · simp [horadamCubeNumber_zero]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      horadamCubeNumber_zero, horadamCubeNumber_int_one ha]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      PowerSeries.coeff_succ_X_mul, coeff_horadamCubeNumGF]
    rw [show m + 1 + 1 = m + 2 from rfl, horadamCubeNumber_add_two ha b m]
    have h2a : ((2 * a - 1 : ℕ) : ℤ) = 2 * (a : ℤ) - 1 := by omega
    push_cast
    rw [h2a]
    ring

/-- **Corollary 1** (generating function via `PowerSeries.invOfUnit`): for `1 ≤ a`,
`horadamCubeNumGF a b = PowerSeries.invOfUnit (1 - C (2*a - 1) * X - C (2*b) * X^2) 1`. -/
theorem horadamCubeNumGF_eq_invOfUnit {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    horadamCubeNumGF a b =
      PowerSeries.invOfUnit
        (1 - PowerSeries.C (2 * (a : ℤ) - 1) * PowerSeries.X -
          PowerSeries.C (2 * (b : ℤ)) * PowerSeries.X ^ 2) 1 := by
  set D : PowerSeries ℤ :=
    1 - PowerSeries.C (2 * (a : ℤ) - 1) * PowerSeries.X -
      PowerSeries.C (2 * (b : ℤ)) * PowerSeries.X ^ 2
  have hcc : PowerSeries.constantCoeff D = 1 := by simp [D]
  have hinv := PowerSeries.invOfUnit_mul D 1 hcc
  calc
    horadamCubeNumGF a b = 1 * horadamCubeNumGF a b := (one_mul _).symm
    _ = (PowerSeries.invOfUnit D 1 * D) * horadamCubeNumGF a b := by rw [hinv]
    _ = PowerSeries.invOfUnit D 1 * (D * horadamCubeNumGF a b) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit D 1 := by rw [denom_mul_horadamCubeNumGF ha b, mul_one]

/-- **Corollary 1** (ordinary generating function in `PowerSeries ℚ` with literal `⁻¹`): for
`1 ≤ a`, $A(x) = (1 - (2a - 1)x - 2bx^2)^{-1}$. -/
theorem horadamCubeNumGFRat_eq_inv {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    PowerSeries.mk (fun n ↦ ((horadamCube a b n).cubeNumber : ℚ)) =
      (1 - PowerSeries.C (2 * (a : ℚ) - 1) * PowerSeries.X -
        PowerSeries.C (2 * (b : ℚ)) * PowerSeries.X ^ 2)⁻¹ := by
  have hmap_lhs :
      PowerSeries.mk (fun n ↦ ((horadamCube a b n).cubeNumber : ℚ)) =
        PowerSeries.map (Int.castRingHom ℚ) (horadamCubeNumGF a b) := by
    ext n; simp
  rw [hmap_lhs]
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · simp only [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [mul_comm]
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (denom_mul_horadamCubeNumGF ha b)
    simpa only [map_mul, map_sub, map_one, map_ofNat, map_natCast, map_pow,
      PowerSeries.map_C, PowerSeries.map_X] using hmap

/-! ### 4. Table 3 -/

/-- **Table 3** (`\label{table: Horadam_cube_poly}`, column `(a, b) = (1, 2)`): exact cube
polynomials $C(\Pi^{1,2}_n, x)$ for `0 ≤ n ≤ 5`. -/
theorem table3_one_two :
    (horadamCube 1 2 0).cubePolynomial ℕ = 1 ∧
      (horadamCube 1 2 1).cubePolynomial ℕ = 1 ∧
      (horadamCube 1 2 2).cubePolynomial ℕ = 2 * Polynomial.X + 3 ∧
      (horadamCube 1 2 3).cubePolynomial ℕ = 4 * Polynomial.X + 5 ∧
      (horadamCube 1 2 4).cubePolynomial ℕ = 4 * Polynomial.X ^ 2 + 14 * Polynomial.X + 11 ∧
      (horadamCube 1 2 5).cubePolynomial ℕ = 12 * Polynomial.X ^ 2 + 32 * Polynomial.X + 21 := by
  have h0 : (horadamCube 1 2 0).cubePolynomial ℕ = 1 := horadamCubePolynomial_zero 1 2
  have h1 : (horadamCube 1 2 1).cubePolynomial ℕ = 1 := by
    rw [horadamCubePolynomial_one]; norm_num
  have h2 : (horadamCube 1 2 2).cubePolynomial ℕ = 2 * Polynomial.X + 3 := by
    rw [horadamCubePolynomial_add_two (a := 1) le_rfl 2 0, h0, h1]
    norm_num; ring
  have h3 : (horadamCube 1 2 3).cubePolynomial ℕ = 4 * Polynomial.X + 5 := by
    rw [horadamCubePolynomial_add_two (a := 1) le_rfl 2 1, h1, h2]
    norm_num; ring
  have h4 : (horadamCube 1 2 4).cubePolynomial ℕ =
    4 * Polynomial.X ^ 2 + 14 * Polynomial.X + 11 := by
    rw [horadamCubePolynomial_add_two (a := 1) le_rfl 2 2, h2, h3]
    norm_num; ring
  have h5 : (horadamCube 1 2 5).cubePolynomial ℕ =
      12 * Polynomial.X ^ 2 + 32 * Polynomial.X + 21 := by
    rw [horadamCubePolynomial_add_two (a := 1) le_rfl 2 3, h3, h4]
    norm_num; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- **Table 3** (`\label{table: Horadam_cube_poly}`, column `(a, b) = (3, 2)`): exact cube
polynomials $C(\Pi^{3,2}_n, x)$ for `0 ≤ n ≤ 5`. -/
theorem table3_three_two :
    (horadamCube 3 2 0).cubePolynomial ℕ = 1 ∧
      (horadamCube 3 2 1).cubePolynomial ℕ = 2 * Polynomial.X + 3 ∧
      (horadamCube 3 2 2).cubePolynomial ℕ = 4 * Polynomial.X ^ 2 + 14 * Polynomial.X + 11 ∧
      (horadamCube 3 2 3).cubePolynomial ℕ =
        8 * Polynomial.X ^ 3 + 44 * Polynomial.X ^ 2 + 74 * Polynomial.X + 39 ∧
      (horadamCube 3 2 4).cubePolynomial ℕ =
        16 * Polynomial.X ^ 4 + 120 * Polynomial.X ^ 3 + 316 * Polynomial.X ^ 2 +
          350 * Polynomial.X + 139 ∧
      (horadamCube 3 2 5).cubePolynomial ℕ =
        32 * Polynomial.X ^ 5 + 304 * Polynomial.X ^ 4 + 1096 * Polynomial.X ^ 3 +
          1884 * Polynomial.X ^ 2 + 1554 * Polynomial.X + 495 := by
  have h0 : (horadamCube 3 2 0).cubePolynomial ℕ = 1 := horadamCubePolynomial_zero 3 2
  have h1 : (horadamCube 3 2 1).cubePolynomial ℕ = 2 * Polynomial.X + 3 := by
    rw [horadamCubePolynomial_one]; norm_num; ring
  have h2 : (horadamCube 3 2 2).cubePolynomial ℕ =
    4 * Polynomial.X ^ 2 + 14 * Polynomial.X + 11 := by
    rw [horadamCubePolynomial_add_two (a := 3) (by decide) 2 0, h0, h1]
    norm_num; ring
  have h3 : (horadamCube 3 2 3).cubePolynomial ℕ =
      8 * Polynomial.X ^ 3 + 44 * Polynomial.X ^ 2 + 74 * Polynomial.X + 39 := by
    rw [horadamCubePolynomial_add_two (a := 3) (by decide) 2 1, h1, h2]
    norm_num; ring
  have h4 : (horadamCube 3 2 4).cubePolynomial ℕ =
      16 * Polynomial.X ^ 4 + 120 * Polynomial.X ^ 3 + 316 * Polynomial.X ^ 2 +
        350 * Polynomial.X + 139 := by
    rw [horadamCubePolynomial_add_two (a := 3) (by decide) 2 2, h2, h3]
    norm_num; ring
  have h5 : (horadamCube 3 2 5).cubePolynomial ℕ =
      32 * Polynomial.X ^ 5 + 304 * Polynomial.X ^ 4 + 1096 * Polynomial.X ^ 3 +
        1884 * Polynomial.X ^ 2 + 1554 * Polynomial.X + 495 := by
    rw [horadamCubePolynomial_add_two (a := 3) (by decide) 2 3, h3, h4]
    norm_num; ring
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2410_03193
