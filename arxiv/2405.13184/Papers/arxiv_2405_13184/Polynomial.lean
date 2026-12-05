module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Murat
   Tosun, "Generalized Tribonacci Hyperbolic Spinors", arXiv:2405.13184 (v1),
   https://arxiv.org/abs/2405.13184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13184.Defs

import Mathlib.Tactic.FinCases

/-!
# Generalized Tribonacci Polynomial Hyperbolic Spinors

This module formalizes Section 4 (*A New Further Research: Generalized Tribonacci Polynomial
Hyperbolic Spinors*, `main.tex:1390–1414`) of *Generalized Tribonacci Hyperbolic Spinors*
(`arXiv:2405.13184v1`) over polynomial rings `R[X]`, under standard Lean axioms:

1. **Definitions over `R[X]` (`main.tex:1394–1402`)**: defines the generalized Tribonacci
   polynomial sequence `genTribPolySeq` (`V_n(x)`), split-quaternion sequence
   `genTribPolySplitQuat`, and polynomial hyperbolic spinor sequence `genTribPolySpinor`
   (`ψ̃_n(x)`), together with initial values, algebraic operations, and recurrence identities.
2. **Evaluation compatibility**: proves compatibility of polynomial evaluation at `x : R` with
   `genTribPolySeq`, `genTribPolySplitQuat` (via `evalSplitQuat` and coordinatewise `.eval x`),
   and `genTribPolySpinor` (via `evalSplitComplex`, coordinatewise `.re`/`.im`, and
   `QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x)`).
3. **Linearity, injectivity, and non-surjectivity (`main.tex:1403`)**: verifies `R[X]`-linearity,
   injectivity, and surjectivity of `splitQuatToSpinor` on `SplitQuaternion R[X]`, constructs
   the restricted linear transformation `genTribPolyTransform` on the recurrence submodule
   `genTribPolySubmodule`, proves the linear recurrence constraint satisfied by every spinor in
   the image, and proves non-surjectivity (`![⟨0, 1⟩, 0] ∉ Set.range (genTribPolySpinor ...)`)
   over every nontrivial commutative ring `R`.
4. **Recurrence theorem (`main.tex:1406–1411`)**: proves the recurrence identities
   `genTribPolySpinor_add_three` (`n + 3`) and `genTribPolySpinor_recurrence_ge_three` (`3 ≤ n`),
   together with linear-recurrence solution membership `isSolution_genTribPolySpinor_comp` and
   `isCFinite_genTribPolySpinor_comp`.

## Main declarations

* `Papers.arxiv_2405_13184.genTribPolySeq`, `Papers.arxiv_2405_13184.genTribPolySplitQuat`,
  `Papers.arxiv_2405_13184.genTribPolySpinor`: generalized Tribonacci polynomial sequences,
  split quaternions, and hyperbolic spinors over `R[X]`.
* `Papers.arxiv_2405_13184.evalSplitQuat`, `Papers.arxiv_2405_13184.evalSplitComplex`,
  `Papers.arxiv_2405_13184.eval_genTribPolySeq`,
  `Papers.arxiv_2405_13184.eval_genTribPolySpinor`: evaluation homomorphisms at `x : R` and
  compatibility theorems (including `QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x)`).
* `Papers.arxiv_2405_13184.genTribPolySubmodule`,
  `Papers.arxiv_2405_13184.genTribPolyTransform`,
  `Papers.arxiv_2405_13184.genTribPolySpinor_constraint`,
  `Papers.arxiv_2405_13184.not_mem_range_genTribPolySpinor`: recurrence constraint and
  linearity/injectivity/non-surjectivity results (`main.tex:1403`).
* `Papers.arxiv_2405_13184.genTribPolySpinor_add_three`,
  `Papers.arxiv_2405_13184.genTribPolySpinor_recurrence_ge_three`,
  `Papers.arxiv_2405_13184.isSolution_genTribPolySpinor_comp`: Section 4 recurrence
  theorem (Theorem 4.1, `n ≥ 3`).

## Source correspondence

* Section 4, Definition 4.1 (`main.tex:1394–1404`): `genTribPolySeq`, `genTribPolySplitQuat`,
  `genTribPolySpinor`, `genTribPolySubmodule`, `genTribPolyTransform`,
  `genTribPolySpinor_constraint`, `not_mem_range_genTribPolySpinor`.
* Section 4, Theorem 4.1 (**Recurrence Relation**, `main.tex:1406–1411`):
  `genTribPolySpinor_add_three`, `genTribPolySpinor_recurrence_ge_three`,
  `isSolution_genTribPolySpinor_comp`, `isCFinite_genTribPolySpinor_comp`.
-/

public section

namespace Papers.arxiv_2405_13184

open Polynomial
open scoped QuadraticAlgebra

section PolynomialDefs

variable {R : Type*} [CommRing R]

/-- The generalized Tribonacci polynomial sequence `V_n(x)` over `R[X]` with recurrence
coefficients `r, s, t : R[X]` and initial polynomials `a, b, c : R[X]` (`main.tex:1394`). -/
noncomputable def genTribPolySeq (r s t a b c : R[X]) : ℕ → R[X] :=
  genTribSeq r s t a b c

/-- Definitional expansion of `genTribPolySeq`. -/
theorem genTribPolySeq_def (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c = genTribSeq r s t a b c := by rfl

/-- Initial value `V₀(x) = a` of `genTribPolySeq`. -/
@[simp, grind =]
theorem genTribPolySeq_zero (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 0 = a := by
  simp [genTribPolySeq_def]

/-- Initial value `V₁(x) = b` of `genTribPolySeq`. -/
@[simp, grind =]
theorem genTribPolySeq_one (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 1 = b := by
  simp [genTribPolySeq_def]

/-- Initial value `V₂(x) = c` of `genTribPolySeq`. -/
@[simp, grind =]
theorem genTribPolySeq_two (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 2 = c := by
  simp [genTribPolySeq_def]

/-- Shifted recurrence relation `V_{n+3}(x) = r V_{n+2}(x) + s V_{n+1}(x) + t V_n(x)` for
`genTribPolySeq`. -/
theorem genTribPolySeq_add_three (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySeq r s t a b c (n + 3) =
      r * genTribPolySeq r s t a b c (n + 2) +
        s * genTribPolySeq r s t a b c (n + 1) +
        t * genTribPolySeq r s t a b c n :=
  genTribSeq_add_three r s t a b c n

/-- Index-`≥ 3` recurrence relation for `genTribPolySeq`. -/
theorem genTribPolySeq_of_ge_three (r s t a b c : R[X]) {n : ℕ} (hn : 3 ≤ n) :
    genTribPolySeq r s t a b c n =
      r * genTribPolySeq r s t a b c (n - 1) +
        s * genTribPolySeq r s t a b c (n - 2) +
        t * genTribPolySeq r s t a b c (n - 3) :=
  genTribSeq_of_ge_three r s t a b c hn

/-- `genTribPolySeq r s t a b c` solves the linear recurrence `genTribRec r s t`. -/
theorem isSolution_genTribPolySeq (r s t a b c : R[X]) :
    (genTribRec r s t).IsSolution (genTribPolySeq r s t a b c) :=
  isSolution_genTribSeq r s t a b c

/-- Value `V₃(x)` of `genTribPolySeq`. -/
theorem genTribPolySeq_three (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 3 = r * c + s * b + t * a :=
  genTribSeq_three r s t a b c

/-- Value `V₄(x)` of `genTribPolySeq`. -/
theorem genTribPolySeq_four (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 4 =
      (r ^ 2 + s) * c + (r * s + t) * b + r * t * a :=
  genTribSeq_four r s t a b c

/-- Value `V₅(x)` of `genTribPolySeq`. -/
theorem genTribPolySeq_five (r s t a b c : R[X]) :
    genTribPolySeq r s t a b c 5 =
      (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
        (r ^ 2 * t + s * t) * a :=
  genTribSeq_five r s t a b c

/-- The `n`-th generalized Tribonacci polynomial split quaternion over `R[X]`. -/
noncomputable def genTribPolySplitQuat (r s t a b c : R[X]) (n : ℕ) : SplitQuaternion R[X] :=
  genTribSplitQuat r s t a b c n

/-- Definitional expansion of `genTribPolySplitQuat`. -/
theorem genTribPolySplitQuat_def (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySplitQuat r s t a b c n = genTribSplitQuat r s t a b c n := by rfl

/-- Scalar part of `genTribPolySplitQuat`. -/
@[simp, grind =]
theorem re_genTribPolySplitQuat (r s t a b c : R[X]) (n : ℕ) :
    (genTribPolySplitQuat r s t a b c n).re = genTribPolySeq r s t a b c n := by
  rw [genTribPolySplitQuat_def, genTribPolySeq_def, re_genTribSplitQuat]

/-- `i`-component of `genTribPolySplitQuat`. -/
@[simp, grind =]
theorem imI_genTribPolySplitQuat (r s t a b c : R[X]) (n : ℕ) :
    (genTribPolySplitQuat r s t a b c n).imI = genTribPolySeq r s t a b c (n + 1) := by
  rw [genTribPolySplitQuat_def, genTribPolySeq_def, imI_genTribSplitQuat]

/-- `j`-component of `genTribPolySplitQuat`. -/
@[simp, grind =]
theorem imJ_genTribPolySplitQuat (r s t a b c : R[X]) (n : ℕ) :
    (genTribPolySplitQuat r s t a b c n).imJ = genTribPolySeq r s t a b c (n + 2) := by
  rw [genTribPolySplitQuat_def, genTribPolySeq_def, imJ_genTribSplitQuat]

/-- `k`-component of `genTribPolySplitQuat`. -/
@[simp, grind =]
theorem imK_genTribPolySplitQuat (r s t a b c : R[X]) (n : ℕ) :
    (genTribPolySplitQuat r s t a b c n).imK = genTribPolySeq r s t a b c (n + 3) := by
  rw [genTribPolySplitQuat_def, genTribPolySeq_def, imK_genTribSplitQuat]

/-- Initial value `genTribPolySplitQuat` at `n = 0`. -/
theorem genTribPolySplitQuat_zero (r s t a b c : R[X]) :
    genTribPolySplitQuat r s t a b c 0 = ⟨a, b, c, r * c + s * b + t * a⟩ :=
  genTribSplitQuat_zero r s t a b c

/-- Initial value `genTribPolySplitQuat` at `n = 1`. -/
theorem genTribPolySplitQuat_one (r s t a b c : R[X]) :
    genTribPolySplitQuat r s t a b c 1 =
      ⟨b, c, r * c + s * b + t * a, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩ :=
  genTribSplitQuat_one r s t a b c

/-- Initial value `genTribPolySplitQuat` at `n = 2`. -/
theorem genTribPolySplitQuat_two (r s t a b c : R[X]) :
    genTribPolySplitQuat r s t a b c 2 =
      ⟨c, r * c + s * b + t * a, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a,
        (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
          (r ^ 2 * t + s * t) * a⟩ :=
  genTribSplitQuat_two r s t a b c

/-- Shifted recurrence relation for `genTribPolySplitQuat`. -/
theorem genTribPolySplitQuat_add_three (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySplitQuat r s t a b c (n + 3) =
      r • genTribPolySplitQuat r s t a b c (n + 2) +
        s • genTribPolySplitQuat r s t a b c (n + 1) +
        t • genTribPolySplitQuat r s t a b c n :=
  genTribSplitQuat_add_three r s t a b c n

/-- Index-`≥ 3` recurrence relation for `genTribPolySplitQuat`. -/
theorem genTribPolySplitQuat_of_ge_three (r s t a b c : R[X]) {n : ℕ} (hn : 3 ≤ n) :
    genTribPolySplitQuat r s t a b c n =
      r • genTribPolySplitQuat r s t a b c (n - 1) +
        s • genTribPolySplitQuat r s t a b c (n - 2) +
        t • genTribPolySplitQuat r s t a b c (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa using genTribPolySplitQuat_add_three r s t a b c m

/-- **Definition (`main.tex:1395–1404`)**: the `n`-th generalized Tribonacci polynomial
hyperbolic spinor
`ψ̃_n(x) = [V_n(x) + V_{n+3}(x) j, -V_{n+1}(x) + V_{n+2}(x) j] : Fin 2 → SplitComplex R[X]`. -/
noncomputable def genTribPolySpinor (r s t a b c : R[X]) (n : ℕ) : Fin 2 → SplitComplex R[X] :=
  genTribSpinor r s t a b c n

/-- Definitional expansion of `genTribPolySpinor`. -/
theorem genTribPolySpinor_def (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySpinor r s t a b c n = genTribSpinor r s t a b c n := by rfl

/-- Expression of `genTribPolySpinor` as the image of `genTribPolySplitQuat` under
`splitQuatToSpinor`. -/
theorem genTribPolySpinor_eq_splitQuatToSpinor (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySpinor r s t a b c n =
      splitQuatToSpinor (genTribPolySplitQuat r s t a b c n) := by
  rw [genTribPolySpinor_def, genTribPolySplitQuat_def, genTribSpinor_def]

/-- First spinor component `(ψ̃_n(x))₀ = V_n(x) + V_{n+3}(x) j`. -/
@[simp, grind =]
theorem genTribPolySpinor_zero_comp (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySpinor r s t a b c n 0 =
      ⟨genTribPolySeq r s t a b c n, genTribPolySeq r s t a b c (n + 3)⟩ := by
  rw [genTribPolySpinor_def, genTribSpinor_zero_comp, genTribPolySeq_def]

/-- Second spinor component `(ψ̃_n(x))₁ = -V_{n+1}(x) + V_{n+2}(x) j`. -/
@[simp, grind =]
theorem genTribPolySpinor_one_comp (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySpinor r s t a b c n 1 =
      ⟨-genTribPolySeq r s t a b c (n + 1), genTribPolySeq r s t a b c (n + 2)⟩ := by
  rw [genTribPolySpinor_def, genTribSpinor_one_comp, genTribPolySeq_def]

/-- Initial value `ψ̃₀(x)` of `genTribPolySpinor`. -/
theorem genTribPolySpinor_zero (r s t a b c : R[X]) :
    genTribPolySpinor r s t a b c 0 = ![⟨a, r * c + s * b + t * a⟩, ⟨-b, c⟩] :=
  genTribSpinor_zero r s t a b c

/-- Initial value `ψ̃₁(x)` of `genTribPolySpinor`. -/
theorem genTribPolySpinor_one (r s t a b c : R[X]) :
    genTribPolySpinor r s t a b c 1 =
      ![⟨b, (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩,
        ⟨-c, r * c + s * b + t * a⟩] :=
  genTribSpinor_one r s t a b c

/-- Initial value `ψ̃₂(x)` of `genTribPolySpinor`. -/
theorem genTribPolySpinor_two (r s t a b c : R[X]) :
    genTribPolySpinor r s t a b c 2 =
      ![⟨c, (r ^ 3 + 2 * r * s + t) * c + (r ^ 2 * s + s ^ 2 + r * t) * b +
          (r ^ 2 * t + s * t) * a⟩,
        ⟨-(r * c + s * b + t * a), (r ^ 2 + s) * c + (r * s + t) * b + r * t * a⟩] :=
  genTribSpinor_two r s t a b c

end PolynomialDefs

section EvaluationCompatibility

variable {R : Type*} [CommRing R]

/-- Evaluation at `x : R` commutes with the generalized Tribonacci recurrence sequence:
`(genTribPolySeq r s t a b c n).eval x` equals the scalar `genTribSeq` at the evaluated
parameters. -/
@[simp]
theorem eval_genTribPolySeq (r s t a b c : R[X]) (x : R) (n : ℕ) :
    (genTribPolySeq r s t a b c n).eval x =
      genTribSeq (r.eval x) (s.eval x) (t.eval x) (a.eval x) (b.eval x) (c.eval x) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | n + 3 =>
      rw [genTribPolySeq_add_three, genTribSeq_add_three]
      simp only [eval_add, eval_mul]
      rw [ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]

/-- Evaluation ring homomorphism `SplitQuaternion R[X] →+* SplitQuaternion R` at `x : R`. -/
def evalSplitQuat (x : R) : SplitQuaternion R[X] →+* SplitQuaternion R where
  toFun q := ⟨q.re.eval x, q.imI.eval x, q.imJ.eval x, q.imK.eval x⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

/-- Definitional expansion of `evalSplitQuat`. -/
theorem evalSplitQuat_def (x : R) (q : SplitQuaternion R[X]) :
    evalSplitQuat x q = ⟨q.re.eval x, q.imI.eval x, q.imJ.eval x, q.imK.eval x⟩ := by rfl

/-- Real part of `evalSplitQuat`. -/
@[simp, grind =]
theorem re_evalSplitQuat (x : R) (q : SplitQuaternion R[X]) :
    (evalSplitQuat x q).re = q.re.eval x := by rfl

/-- `i`-part of `evalSplitQuat`. -/
@[simp, grind =]
theorem imI_evalSplitQuat (x : R) (q : SplitQuaternion R[X]) :
    (evalSplitQuat x q).imI = q.imI.eval x := by rfl

/-- `j`-part of `evalSplitQuat`. -/
@[simp, grind =]
theorem imJ_evalSplitQuat (x : R) (q : SplitQuaternion R[X]) :
    (evalSplitQuat x q).imJ = q.imJ.eval x := by rfl

/-- `k`-part of `evalSplitQuat`. -/
@[simp, grind =]
theorem imK_evalSplitQuat (x : R) (q : SplitQuaternion R[X]) :
    (evalSplitQuat x q).imK = q.imK.eval x := by rfl

/-- Evaluating `genTribPolySplitQuat` at `x : R` yields `genTribSplitQuat` at the evaluated
parameters. -/
@[simp]
theorem evalSplitQuat_genTribPolySplitQuat (r s t a b c : R[X]) (x : R) (n : ℕ) :
    evalSplitQuat x (genTribPolySplitQuat r s t a b c n) =
      genTribSplitQuat (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n := by
  ext <;> simp

/-- Evaluation ring homomorphism `SplitComplex R[X] →+* SplitComplex R` at `x : R`. -/
def evalSplitComplex (x : R) : SplitComplex R[X] →+* SplitComplex R where
  toFun z := ⟨z.re.eval x, z.im.eval x⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

/-- Definitional expansion of `evalSplitComplex`. -/
theorem evalSplitComplex_def (x : R) (z : SplitComplex R[X]) :
    evalSplitComplex x z = ⟨z.re.eval x, z.im.eval x⟩ := by rfl

/-- Real part of `evalSplitComplex`. -/
@[simp, grind =]
theorem re_evalSplitComplex (x : R) (z : SplitComplex R[X]) :
    (evalSplitComplex x z).re = z.re.eval x := by rfl

/-- Split-imaginary part of `evalSplitComplex`. -/
@[simp, grind =]
theorem im_evalSplitComplex (x : R) (z : SplitComplex R[X]) :
    (evalSplitComplex x z).im = z.im.eval x := by rfl

/-- Evaluating `splitQuatToSpinor` via `evalSplitQuat` commutes with componentwise
`evalSplitComplex`. -/
theorem splitQuatToSpinor_evalSplitQuat (x : R) (q : SplitQuaternion R[X]) (k : Fin 2) :
    splitQuatToSpinor (evalSplitQuat x q) k = evalSplitComplex x (splitQuatToSpinor q k) := by
  fin_cases k <;> ext <;> simp

/-- Componentwise real-part evaluation of `genTribPolySpinor` at `x : R`. -/
@[simp]
theorem eval_re_genTribPolySpinor (r s t a b c : R[X]) (x : R) (n : ℕ) (k : Fin 2) :
    (genTribPolySpinor r s t a b c n k).re.eval x =
      (genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k).re := by
  fin_cases k <;> simp

/-- Componentwise split-imaginary-part evaluation of `genTribPolySpinor` at `x : R`. -/
@[simp]
theorem eval_im_genTribPolySpinor (r s t a b c : R[X]) (x : R) (n : ℕ) (k : Fin 2) :
    (genTribPolySpinor r s t a b c n k).im.eval x =
      (genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k).im := by
  fin_cases k <;> simp

/-- Evaluating `genTribPolySpinor` componentwise via `evalSplitComplex x` agrees with
`genTribSpinor` at the evaluated parameters. -/
@[simp]
theorem eval_genTribPolySpinor (r s t a b c : R[X]) (x : R) (n : ℕ) (k : Fin 2) :
    evalSplitComplex x (genTribPolySpinor r s t a b c n k) =
      genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k := by
  ext <;> simp

/-- Real part compatibility of `QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x)` on
`genTribPolySpinor`. -/
theorem re_mapRingHom_evalRingHom_genTribPolySpinor (r s t a b c : R[X]) (x : R) (n : ℕ)
    (k : Fin 2) :
    (QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x) 1 0
        (genTribPolySpinor r s t a b c n k)).re =
      (genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k).re := by
  rw [QuadraticAlgebra.re_mapRingHom_apply, Polynomial.coe_evalRingHom]
  exact eval_re_genTribPolySpinor r s t a b c x n k

/-- Split-imaginary part compatibility of `QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x)`
on `genTribPolySpinor`. -/
theorem im_mapRingHom_evalRingHom_genTribPolySpinor (r s t a b c : R[X]) (x : R) (n : ℕ)
    (k : Fin 2) :
    (QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x) 1 0
        (genTribPolySpinor r s t a b c n k)).im =
      (genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k).im := by
  rw [QuadraticAlgebra.im_mapRingHom_apply, Polynomial.coe_evalRingHom]
  exact eval_im_genTribPolySpinor r s t a b c x n k

/-- Equality in `SplitComplex R` via `QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x)`
followed by the canonical generator identification to `SplitComplex R`. -/
theorem changeGenerator_mapRingHom_evalRingHom_genTribPolySpinor (r s t a b c : R[X]) (x : R)
    (n : ℕ) (k : Fin 2) :
    QuadraticAlgebra.changeGenerator (1 : R) 0 1 0 (by simp) (by simp)
        (QuadraticAlgebra.mapRingHom (Polynomial.evalRingHom x) 1 0
          (genTribPolySpinor r s t a b c n k)) =
      genTribSpinor (r.eval x) (s.eval x) (t.eval x)
        (a.eval x) (b.eval x) (c.eval x) n k := by
  ext
  · rw [QuadraticAlgebra.re_changeGenerator_apply, mul_zero, add_zero]
    exact re_mapRingHom_evalRingHom_genTribPolySpinor r s t a b c x n k
  · rw [QuadraticAlgebra.im_changeGenerator_apply, mul_one]
    exact im_mapRingHom_evalRingHom_genTribPolySpinor r s t a b c x n k

end EvaluationCompatibility

section LinearityAndRange

variable {R : Type*} [CommRing R]

/-- `R[X]`-additivity of `splitQuatToSpinor` on `SplitQuaternion R[X]`. -/
theorem splitQuatToSpinor_poly_map_add (p q : SplitQuaternion R[X]) :
    splitQuatToSpinor (p + q) = splitQuatToSpinor p + splitQuatToSpinor q :=
  map_add splitQuatToSpinor p q

/-- `R[X]`-homogeneity of `splitQuatToSpinor` on `SplitQuaternion R[X]`. -/
theorem splitQuatToSpinor_poly_map_smul (c : R[X]) (q : SplitQuaternion R[X]) :
    splitQuatToSpinor (c • q) = c • splitQuatToSpinor q :=
  map_smul splitQuatToSpinor c q

/-- Injectivity of `splitQuatToSpinor` on `SplitQuaternion R[X]` (`main.tex:1403`). -/
theorem splitQuatToSpinor_poly_injective :
    Function.Injective (splitQuatToSpinor (R := R[X])) :=
  splitQuatToSpinor_injective

/-- Surjectivity of `splitQuatToSpinor` on all of `SplitQuaternion R[X]`. -/
theorem splitQuatToSpinor_poly_surjective :
    Function.Surjective (splitQuatToSpinor (R := R[X])) :=
  splitQuatToSpinor_surjective

/-- The `R[X]`-submodule of split quaternions `q = q₀ + q₁ i + q₂ j + q₃ k` whose fourth
coordinate satisfies the recurrence constraint `q₃ = r q₂ + s q₁ + t q₀`. -/
def genTribPolySubmodule (r s t : R[X]) : Submodule R[X] (SplitQuaternion R[X]) where
  carrier := {q | q.imK = r * q.imJ + s * q.imI + t * q.re}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_add, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.re_add] at hp hq ⊢
    rw [hp, hq]
    ring
  zero_mem' := by simp
  smul_mem' c {q} hq := by
    simp only [Set.mem_ofPred_eq, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.re_smul] at hq ⊢
    rw [hq]
    ring

/-- Membership characterization for `genTribPolySubmodule`. -/
@[simp, grind =]
theorem mem_genTribPolySubmodule (r s t : R[X]) (q : SplitQuaternion R[X]) :
    q ∈ genTribPolySubmodule r s t ↔ q.imK = r * q.imJ + s * q.imI + t * q.re :=
  Iff.rfl

/-- Every generalized Tribonacci polynomial split quaternion lies in `genTribPolySubmodule`. -/
theorem genTribPolySplitQuat_mem_genTribPolySubmodule (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySplitQuat r s t a b c n ∈ genTribPolySubmodule r s t := by
  rw [mem_genTribPolySubmodule]
  simpa using genTribPolySeq_add_three r s t a b c n

/-- Restriction of `splitQuatToSpinor` to `genTribPolySubmodule r s t` as an `R[X]`-linear
transformation into `Fin 2 → SplitComplex R[X]` (`main.tex:1403`). -/
noncomputable def genTribPolyTransform (r s t : R[X]) :
    genTribPolySubmodule r s t →ₗ[R[X]] (Fin 2 → SplitComplex R[X]) :=
  splitQuatToSpinor.toLinearMap.comp (genTribPolySubmodule r s t).subtype

/-- Definitional expansion of `genTribPolyTransform`. -/
theorem genTribPolyTransform_def (r s t : R[X]) :
    genTribPolyTransform r s t =
      splitQuatToSpinor.toLinearMap.comp (genTribPolySubmodule r s t).subtype := by rfl

/-- Evaluation formula for `genTribPolyTransform`. -/
@[simp, grind =]
theorem genTribPolyTransform_apply (r s t : R[X]) (q : genTribPolySubmodule r s t) :
    genTribPolyTransform r s t q = splitQuatToSpinor q.1 := by rfl

/-- Injectivity of the restricted linear map `genTribPolyTransform` (`main.tex:1403`). -/
theorem genTribPolyTransform_injective (r s t : R[X]) :
    Function.Injective (genTribPolyTransform r s t) :=
  splitQuatToSpinor_injective.comp Subtype.coe_injective

/-- Every spinor in the image of `genTribPolyTransform` satisfies the recurrence constraint
`(ψ 0).im = r * (ψ 1).im - s * (ψ 1).re + t * (ψ 0).re`. -/
theorem genTribPolyTransform_constraint (r s t : R[X]) (q : genTribPolySubmodule r s t) :
    (genTribPolyTransform r s t q 0).im =
      r * (genTribPolyTransform r s t q 1).im -
        s * (genTribPolyTransform r s t q 1).re +
        t * (genTribPolyTransform r s t q 0).re := by
  have hq := (mem_genTribPolySubmodule r s t q.1).mp q.2
  simp only [genTribPolyTransform_apply, splitQuatToSpinor_zero_comp,
    splitQuatToSpinor_one_comp]
  rw [hq]
  ring

/-- Non-surjectivity witness for `genTribPolyTransform` over any nontrivial ring `R`
(`main.tex:1403`): `![⟨0, 1⟩, 0]` is never in the range. -/
theorem not_mem_range_genTribPolyTransform [Nontrivial R] (r s t : R[X]) :
    (![⟨0, 1⟩, 0] : Fin 2 → SplitComplex R[X]) ∉ Set.range (genTribPolyTransform r s t) := by
  rintro ⟨q, hq⟩
  have hc := genTribPolyTransform_constraint r s t q
  rw [hq] at hc
  simp at hc

/-- `genTribPolyTransform` is not surjective onto `Fin 2 → SplitComplex R[X]` whenever `R` is
nontrivial (`main.tex:1403`). -/
theorem not_surjective_genTribPolyTransform [Nontrivial R] (r s t : R[X]) :
    ¬ Function.Surjective (genTribPolyTransform r s t) := fun hsurj ↦
  not_mem_range_genTribPolyTransform r s t (hsurj ![⟨0, 1⟩, 0])

/-- Recurrence constraint satisfied by every generalized Tribonacci polynomial hyperbolic spinor
`ψ̃_n(x)`: `(ψ̃_n(x) 0).im = r * (ψ̃_n(x) 1).im - s * (ψ̃_n(x) 1).re + t * (ψ̃_n(x) 0).re`. -/
theorem genTribPolySpinor_constraint (r s t a b c : R[X]) (n : ℕ) :
    (genTribPolySpinor r s t a b c n 0).im =
      r * (genTribPolySpinor r s t a b c n 1).im -
        s * (genTribPolySpinor r s t a b c n 1).re +
        t * (genTribPolySpinor r s t a b c n 0).re := by
  simpa [genTribPolySpinor_eq_splitQuatToSpinor] using
    genTribPolyTransform_constraint r s t
      ⟨genTribPolySplitQuat r s t a b c n,
        genTribPolySplitQuat_mem_genTribPolySubmodule r s t a b c n⟩

/-- Explicit non-surjectivity witness for `genTribPolySpinor` over any nontrivial commutative
ring `R` (`main.tex:1403`): `![⟨0, 1⟩, 0]` is never attained. -/
theorem not_mem_range_genTribPolySpinor [Nontrivial R] (r s t a b c : R[X]) :
    (![⟨0, 1⟩, 0] : Fin 2 → SplitComplex R[X]) ∉
      Set.range (genTribPolySpinor r s t a b c) := by
  rintro ⟨n, hn⟩
  have hc := genTribPolySpinor_constraint r s t a b c n
  rw [hn] at hc
  simp at hc

/-- The sequence `genTribPolySpinor r s t a b c : ℕ → Fin 2 → SplitComplex R[X]` is not
surjective whenever `R` is nontrivial (`main.tex:1403`). -/
theorem not_surjective_genTribPolySpinor [Nontrivial R] (r s t a b c : R[X]) :
    ¬ Function.Surjective (genTribPolySpinor r s t a b c) := fun hsurj ↦
  not_mem_range_genTribPolySpinor r s t a b c (hsurj ![⟨0, 1⟩, 0])

end LinearityAndRange

section RecurrenceTheorem

variable {R : Type*} [CommRing R]

/-- **Theorem (Recurrence Relation, `main.tex:1406–1411`, shifted to `n + 3`)**:
`ψ̃_{n+3}(x) = r(x) • ψ̃_{n+2}(x) + s(x) • ψ̃_{n+1}(x) + t(x) • ψ̃_n(x)` for all `n : ℕ`. -/
theorem genTribPolySpinor_add_three (r s t a b c : R[X]) (n : ℕ) :
    genTribPolySpinor r s t a b c (n + 3) =
      r • genTribPolySpinor r s t a b c (n + 2) +
        s • genTribPolySpinor r s t a b c (n + 1) +
        t • genTribPolySpinor r s t a b c n :=
  genTribSpinor_add_three r s t a b c n

/-- **Theorem (Recurrence Relation, `main.tex:1406–1411`, sharp `n ≥ 3` form)**:
`ψ̃_n(x) = r(x) • ψ̃_{n-1}(x) + s(x) • ψ̃_{n-2}(x) + t(x) • ψ̃_{n-3}(x)` whenever `3 ≤ n`. -/
theorem genTribPolySpinor_recurrence_ge_three (r s t a b c : R[X]) {n : ℕ} (hn : 3 ≤ n) :
    genTribPolySpinor r s t a b c n =
      r • genTribPolySpinor r s t a b c (n - 1) +
        s • genTribPolySpinor r s t a b c (n - 2) +
        t • genTribPolySpinor r s t a b c (n - 3) :=
  genTribSpinor_recurrence_ge_three r s t a b c hn

/-- Each coordinate sequence `n ↦ genTribPolySpinor r s t a b c n k` solves the pushed-forward
linear recurrence `(genTribRec r s t).map (algebraMap R[X] (SplitComplex R[X]))`
(`main.tex:1403`). -/
theorem isSolution_genTribPolySpinor_comp (r s t a b c : R[X]) (k : Fin 2) :
    ((genTribRec r s t).map (algebraMap R[X] (SplitComplex R[X]))).IsSolution
      (fun n ↦ genTribPolySpinor r s t a b c n k) :=
  isSolution_genTribSpinor_comp r s t a b c k

/-- Each coordinate sequence `n ↦ genTribPolySpinor r s t a b c n k` is C-finite over
`SplitComplex R[X]` (`main.tex:1403`). -/
theorem isCFinite_genTribPolySpinor_comp (r s t a b c : R[X]) (k : Fin 2) :
    LinearRecurrence.IsCFinite (fun n ↦ genTribPolySpinor r s t a b c n k) :=
  (isSolution_genTribPolySpinor_comp r s t a b c k).isCFinite

end RecurrenceTheorem

end Papers.arxiv_2405_13184
