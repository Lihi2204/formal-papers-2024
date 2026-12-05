module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Shpilrain and Bianca Sosnovski, "Cayley hashing with cookies", arXiv:2402.04943 (v1),
https://arxiv.org/abs/2402.04943v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2402_04943.CookieProtocol
public import Papers.arxiv_2402_04943.GrowthBounds
public import Papers.arxiv_2402_04943.MatrixGrowth

/-!
# Semigroup Freeness, Fastest Matrix Growth, Collision Resistance, and Preimage Security

This module completes the formalization of Vladimir Shpilrain and Bianca Sosnovski,
*"Cayley hashing with cookies"* (`arXiv:2402.04943v1`), combining the protocol automaton from
`Papers.arxiv_2402_04943.CookieProtocol` with the parametric matrix growth and Pell-Fibonacci
bounds from `Papers.arxiv_2402_04943.MatrixGrowth` and
`Papers.arxiv_2402_04943.GrowthBounds`:

1. **Recommended Matrices `X, Y, A, B, C` and `SL₂(ℤ)` Generators (Sections 3, 5.1)**:
   Identifies `matX R = matParamA 1`, `matY R = matParamB 1`, `matA R = matParamA 2 = (matX R)^2`,
   `matB R = matParamB 2 = (matY R)^2`, and `matC R = matX R * matY R`, with unit determinants in
   any commutative ring `R`, and lifts them to `Matrix.SpecialLinearGroup (Fin 2) ℤ`
   (`matX_SL2Z`, `matY_SL2Z`, `matA_SL2Z`, `matB_SL2Z`, `matC_SL2Z`).
2. **Proposition 1 (`\label{free}`, Section 3): Freeness in `SL₂(ℤ)` and Hash Injectivity**:
   Encodes `{A, B, C}` words into `{X, Y}` bit words via `CookieGen.toXYBits` and
   `cookieWordToXYBits`, proving that `{matX_SL2Z, matY_SL2Z}` and
   `{matA_SL2Z, matB_SL2Z, matC_SL2Z}` freely generate free subsemigroups of
   `Matrix.SpecialLinearGroup (Fin 2) ℤ` (`freeSemigroup_lift_XY_SL2Z_injective`,
   `freeSemigroup_lift_cookieGen_SL2Z_injective`, `evalCookieWord_int_injective`) and that both
   `cookieHashInt` and `standardHashTwoInt` are globally injective on bit strings
   (`cookieHashInt_injective`, `standardHashTwoInt_injective`).
3. **Problem 1 (`\label{maximum}`, Section 5.1): Universal Fibonacci Upper Bound**:
   Proves that every word `w` of length `n` in `{A, B, C}` has entries bounded above by
   `F_{2n+1} = Nat.fib (2 * n + 1)` (`maxMatrixEntry_evalCookieWord_int_le_fib`), achieved with
   equality by `C^n` (`maxMatrixEntry_evalCookieWord_replicate_C`), and hence every bit string `u`
   satisfies `maxMatrixEntry (cookieHashInt u) ≤ Nat.fib (2 * u.length + 1)`
   (`maxMatrixEntry_cookieHashInt_le_fib`).
4. **Proposition 2 (`\label{fastest}`, Section 5.1): Exact Formula for `H(1^n)`, Exact `2 ≤ n ≤ 14`
   Boundary, Literal Disproof, and Repaired Maximal-Growth Theorems**:
   Derives the exact maximum entry `6 F_{2(n-3)+1} + F_{2(n-3)}` of `H(1^n)` for `n ≥ 3`
   (`maxMatrixEntry_cookieHashInt_replicate_true`), proves the literal disproof of unqualified
   fixed-length maximality (`not_forall_maxMatrixEntry_cookieHashInt_le_replicate_true`), exhibits
   counterexamples at `n = 2` and `n = 4` (`maxMatrixEntry_cookieHashInt_two_counterexample`,
   `maxMatrixEntry_cookieHashInt_four_counterexample`), proves that `altBitWord n` avoids three
   consecutive ones (`not_hasThreeConsecutiveOnes_altBitWord`) and strictly exceeds `1^n` across
   the exact finite boundary `2 ≤ n ≤ 14`
   (`exists_maxMatrixEntry_cookieHashInt_gt_replicate_true_of_two_le_le_fourteen`), gives a
   non-vacuity witness (`hasThreeConsecutiveOnes_exampleBitString`), and proves both repaired forms:
   - `1^n` maximizes `maxMatrixEntry (cookieHashInt u)` among all cookie-activating bit strings of
     length `n` (`HasThreeConsecutiveOnes u`) for every `n ≥ 3`
     (`maxMatrixEntry_cookieHashInt_le_replicate_true_of_hasThreeConsecutiveOnes`);
   - `1^n` unconditionally maximizes `maxMatrixEntry (cookieHashInt u)` over **all** bit strings of
     length `n` for `n = 1` and for all `n ≥ 15`
     (`maxMatrixEntry_cookieHashInt_le_replicate_true_of_length_eq_one`,
     `maxMatrixEntry_cookieHashInt_le_replicate_true_of_ge_fifteen`).
5. **Collision Resistance Lower Bounds over `𝔽_p` (`ZMod p`) (Sections 2, 3, 5, 5.1, 9)**:
   - For `cookieHashMod`: establishes `cookieHashMod_apply` and collision freedom below
     `maxMatrixEntry < p`, `Nat.fib (2 * n + 1) < p`, `cookieGrowthBase ^ n < p`,
     `n < log_{(3 + √5)/2}(p)`, and sharp 256-bit (`p ≥ 2 ^ 255`,
     `cookieHashMod_ne_of_length_le_184`) and 512-bit (`p ≥ 2 ^ 511`,
     `cookieHashMod_ne_of_length_le_368`) prime thresholds.
   - For `standardHashTwoMod` (`w(A(2), B(2))`, Section 5 item 3): establishes
     `standardHashTwoMod_apply` and collision freedom below `Nat.pell (n + 1) < p`,
     `n < log_{1 + √2}(p)` (`standardHashTwoMod_ne_of_length_lt_logb`), `n ≤ 200` for `p ≥ 2 ^ 255`
     (`standardHashTwoMod_ne_of_length_le_200`), and `n ≤ 201` for `p ≥ 2 ^ 256`
     (`standardHashTwoMod_ne_of_length_le_201`).
6. **Preimage Resistance (`\label{security}`, Section 6)**:
   Proves unique greedy `L¹`-norm descent for `H₁` (`standardHashTwoInt_l1Norm_unique_descent`),
   ambiguous `L¹`-norm descent for `H₂` (`cookieHashInt_four_true_l1Norm_ambiguous_descent`), and
   preimage reduction from `H₁` to `H₂` on cookie-free strings both unconditionally (with exact
   inverter or cookie-free output) and below the Fibonacci collision threshold
   `Nat.fib (2 * n + 1) < p` without `hno_inv`
   (`standardHashTwoMod_preimage_of_cookieHashMod_finder_of_fib_lt`).
-/

public section

namespace Papers.arxiv_2402_04943

/-! ### Section 3 & Section 5.1: Relationship Between `X, Y, A, B, C` and `A(k), B(m)` -/

private lemma mul_apply_fin2 {R : Type*} [Semiring R]
    (M N : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma ext_fin2 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- The elementary matrix `X = [[1, 1], [0, 1]]` coincides with `A(1)` (`matParamA 1`). -/
theorem matX_eq_matParamA_one (R : Type*) [Semiring R] :
    matX R = matParamA (1 : R) := by
  rw [matX_def]; apply ext_fin2 <;> simp

/-- The elementary matrix `Y = [[1, 0], [1, 1]]` coincides with `B(1)` (`matParamB 1`). -/
theorem matY_eq_matParamB_one (R : Type*) [Semiring R] :
    matY R = matParamB (1 : R) := by
  rw [matY_def]; apply ext_fin2 <;> simp

/-- The recommended generator matrix `A = [[1, 2], [0, 1]]` coincides with `A(2)`
(`matParamA 2`). -/
theorem matA_eq_matParamA_two (R : Type*) [Semiring R] :
    matA R = matParamA (2 : R) := by
  rw [matA_def]; apply ext_fin2 <;> simp

/-- The recommended generator matrix `B = [[1, 0], [2, 1]]` coincides with `B(2)`
(`matParamB 2`). -/
theorem matB_eq_matParamB_two (R : Type*) [Semiring R] :
    matB R = matParamB (2 : R) := by
  rw [matB_def]; apply ext_fin2 <;> simp

/-- In any semiring `R`, `A = X^2` (Section 3, proof of Proposition 1, line 189). -/
theorem matA_eq_matX_sq (R : Type*) [Semiring R] : matA R = (matX R) ^ 2 := by
  rw [sq, matA_eq_matParamA_two, matX_eq_matParamA_one, matParamA_mul, one_add_one_eq_two]

/-- In any semiring `R`, `B = Y^2` (Section 3, proof of Proposition 1, line 189). -/
theorem matB_eq_matY_sq (R : Type*) [Semiring R] : matB R = (matY R) ^ 2 := by
  rw [sq, matB_eq_matParamB_two, matY_eq_matParamB_one, matParamB_mul, one_add_one_eq_two]

/-- In any semiring `R`, `C = X * Y` (Section 3, proof of Proposition 1, line 189). -/
theorem matC_eq_matX_mul_matY (R : Type*) [Semiring R] : matC R = matX R * matY R := by
  rw [matC_def, matX_def, matY_def]; apply ext_fin2 <;> simp [mul_apply_fin2, one_add_one_eq_two]

/-- In any semiring `R`, `C = A(1) * B(1)`. -/
theorem matC_eq_matParamA_one_mul_matParamB_one (R : Type*) [Semiring R] :
    matC R = matParamA (1 : R) * matParamB (1 : R) := by
  rw [matC_eq_matX_mul_matY, matX_eq_matParamA_one, matY_eq_matParamB_one]

/-- The matrix `X` has determinant `1`, hence belongs to `SL₂(R)`. -/
theorem det_matX (R : Type*) [CommRing R] : (matX R).det = 1 := by
  rw [matX_def, Matrix.det_fin_two]; simp

/-- The matrix `Y` has determinant `1`, hence belongs to `SL₂(R)`. -/
theorem det_matY (R : Type*) [CommRing R] : (matY R).det = 1 := by
  rw [matY_def, Matrix.det_fin_two]; simp

/-- The recommended generator matrix `A` has determinant `1`, hence belongs to `SL₂(R)`. -/
theorem det_matA (R : Type*) [CommRing R] : (matA R).det = 1 := by
  rw [matA_def, Matrix.det_fin_two]; simp

/-- The recommended generator matrix `B` has determinant `1`, hence belongs to `SL₂(R)`. -/
theorem det_matB (R : Type*) [CommRing R] : (matB R).det = 1 := by
  rw [matB_def, Matrix.det_fin_two]; simp

/-- The recommended cookie matrix `C` has determinant `1`, hence belongs to `SL₂(R)`. -/
theorem det_matC (R : Type*) [CommRing R] : (matC R).det = 1 := by
  rw [matC_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The elementary matrix `X = [[1, 1], [0, 1]]` as an element of `SL₂(ℤ)`. -/
def matX_SL2Z : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.mk (matX ℤ) (det_matX ℤ)

/-- Explicit definition of `matX_SL2Z`. -/
theorem matX_SL2Z_def :
    matX_SL2Z = Matrix.SpecialLinearGroup.mk (matX ℤ) (det_matX ℤ) := by rfl

/-- Underlying `2 × 2` integer matrix of `matX_SL2Z`. -/
@[simp] theorem coe_matX_SL2Z : (matX_SL2Z : Matrix (Fin 2) (Fin 2) ℤ) = matX ℤ := by rfl

/-- The elementary matrix `Y = [[1, 0], [1, 1]]` as an element of `SL₂(ℤ)`. -/
def matY_SL2Z : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.mk (matY ℤ) (det_matY ℤ)

/-- Explicit definition of `matY_SL2Z`. -/
theorem matY_SL2Z_def : matY_SL2Z = Matrix.SpecialLinearGroup.mk (matY ℤ) (det_matY ℤ) := by rfl

/-- Underlying `2 × 2` integer matrix of `matY_SL2Z`. -/
@[simp] theorem coe_matY_SL2Z : (matY_SL2Z : Matrix (Fin 2) (Fin 2) ℤ) = matY ℤ := by rfl

/-- The recommended generator matrix `A = [[1, 2], [0, 1]]` as an element of `SL₂(ℤ)`. -/
def matA_SL2Z : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.mk (matA ℤ) (det_matA ℤ)

/-- Explicit definition of `matA_SL2Z`. -/
theorem matA_SL2Z_def : matA_SL2Z = Matrix.SpecialLinearGroup.mk (matA ℤ) (det_matA ℤ) := by rfl

/-- Underlying `2 × 2` integer matrix of `matA_SL2Z`. -/
@[simp] theorem coe_matA_SL2Z : (matA_SL2Z : Matrix (Fin 2) (Fin 2) ℤ) = matA ℤ := by rfl

/-- The recommended generator matrix `B = [[1, 0], [2, 1]]` as an element of `SL₂(ℤ)`. -/
def matB_SL2Z : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.mk (matB ℤ) (det_matB ℤ)

/-- Explicit definition of `matB_SL2Z`. -/
theorem matB_SL2Z_def : matB_SL2Z = Matrix.SpecialLinearGroup.mk (matB ℤ) (det_matB ℤ) := by rfl

/-- Underlying `2 × 2` integer matrix of `matB_SL2Z`. -/
@[simp] theorem coe_matB_SL2Z : (matB_SL2Z : Matrix (Fin 2) (Fin 2) ℤ) = matB ℤ := by rfl

/-- The recommended cookie matrix `C = [[2, 1], [1, 1]]` as an element of `SL₂(ℤ)`. -/
def matC_SL2Z : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.mk (matC ℤ) (det_matC ℤ)

/-- Explicit definition of `matC_SL2Z`. -/
theorem matC_SL2Z_def : matC_SL2Z = Matrix.SpecialLinearGroup.mk (matC ℤ) (det_matC ℤ) := by rfl

/-- Underlying `2 × 2` integer matrix of `matC_SL2Z`. -/
@[simp] theorem coe_matC_SL2Z : (matC_SL2Z : Matrix (Fin 2) (Fin 2) ℤ) = matC ℤ := by rfl

/-! ### Section 3, Proposition 1: Freeness of `{A, B, C}` over `ℤ` -/

/-- Expansion of each generator in `{A, B, C}` as a 2-letter word over `{X, Y}` (`false` for `X`,
`true` for `Y`): `A = X^2 ↦ [false, false]`, `B = Y^2 ↦ [true, true]`, and
`C = X Y ↦ [false, true]` (Section 3, proof of Proposition 1, lines 189–195). -/
def CookieGen.toXYBits : CookieGen → List Bool
  | .A => [false, false]
  | .B => [true, true]
  | .C => [false, true]

/-- Explicit definition of `CookieGen.toXYBits`. -/
theorem CookieGen.toXYBits_def (g : CookieGen) :
    g.toXYBits = match g with | .A => [false, false] | .B => [true, true] | .C => [false, true] :=
  by rfl

@[simp] theorem CookieGen.toXYBits_A : CookieGen.A.toXYBits = [false, false] := by rfl
@[simp] theorem CookieGen.toXYBits_B : CookieGen.B.toXYBits = [true, true] := by rfl
@[simp] theorem CookieGen.toXYBits_C : CookieGen.C.toXYBits = [false, true] := by rfl
@[simp] theorem CookieGen.toXYBits_length (g : CookieGen) : g.toXYBits.length = 2 := by
  cases g <;> rfl

/-- Expansion of a generator word `w : List CookieGen` into its `{X, Y}` bit word of length
`2 * w.length` (Section 3, proof of Proposition 1). -/
def cookieWordToXYBits (w : List CookieGen) : List Bool := w.flatMap CookieGen.toXYBits

/-- Explicit definition of `cookieWordToXYBits`. -/
theorem cookieWordToXYBits_def (w : List CookieGen) :
    cookieWordToXYBits w = w.flatMap CookieGen.toXYBits := by rfl

@[simp] theorem cookieWordToXYBits_nil : cookieWordToXYBits [] = [] := by rfl

@[simp] theorem cookieWordToXYBits_cons (g : CookieGen) (w : List CookieGen) :
    cookieWordToXYBits (g :: w) = g.toXYBits ++ cookieWordToXYBits w := by rfl

@[simp] theorem cookieWordToXYBits_append (w₁ w₂ : List CookieGen) :
    cookieWordToXYBits (w₁ ++ w₂) = cookieWordToXYBits w₁ ++ cookieWordToXYBits w₂ := by
  simp [cookieWordToXYBits]

@[simp] theorem cookieWordToXYBits_length (w : List CookieGen) :
    (cookieWordToXYBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [cookieWordToXYBits_cons, List.length_append, CookieGen.toXYBits_length, ih,
      List.length_cons]; ring

private lemma toXYBits_append_injective {g₁ g₂ : CookieGen} {l₁ l₂ : List Bool}
    (h : g₁.toXYBits ++ l₁ = g₂.toXYBits ++ l₂) : g₁ = g₂ ∧ l₁ = l₂ := by
  cases g₁ <;> cases g₂ <;> simp_all

/-- The `{X, Y}` expansion `cookieWordToXYBits` is injective because `{X^2, Y^2, X Y}` is a
2-letter code with no prefix overlaps (Section 3, proof of Proposition 1, lines 193–195). -/
theorem cookieWordToXYBits_injective : Function.Injective cookieWordToXYBits := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ h; cases w₂ with | nil => rfl | cons g₂ _ => cases g₂ <;> nomatch h
  | cons g₁ w₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil => cases g₁ <;> nomatch h
    | cons g₂ w₂ =>
      simp only [cookieWordToXYBits_cons] at h
      rcases toXYBits_append_injective h with ⟨rfl, htail⟩; rw [ih htail]

private lemma evalXYWord_eq (w : List Bool) : evalXYWord w = evalParamWord (1 : ℤ) (1 : ℤ) w := rfl

/-- Over `ℤ`, each single generator `g : CookieGen` evaluates in `{matA ℤ, matB ℤ, matC ℤ}` to
`evalXYWord g.toXYBits`. -/
theorem CookieGen.eval_int_eq_evalXYWord (g : CookieGen) :
    g.eval (matA ℤ) (matB ℤ) (matC ℤ) = evalXYWord g.toXYBits := by
  rw [evalXYWord_eq]
  cases g
  · rw [CookieGen.eval_A, CookieGen.toXYBits_A, matA_eq_matParamA_two, evalParamWord_cons_false,
      evalParamWord_cons_false, evalParamWord_nil, Matrix.mul_one, matParamA_mul]; rfl
  · rw [CookieGen.eval_B, CookieGen.toXYBits_B, matB_eq_matParamB_two, evalParamWord_cons_true,
      evalParamWord_cons_true, evalParamWord_nil, Matrix.mul_one, matParamB_mul]; rfl
  · rw [CookieGen.eval_C, CookieGen.toXYBits_C, matC_eq_matParamA_one_mul_matParamB_one,
      evalParamWord_cons_false, evalParamWord_cons_true, evalParamWord_nil, Matrix.mul_one]

/-- Over `ℤ`, evaluating a word `w : List CookieGen` on `(matA ℤ, matB ℤ, matC ℤ)` coincides with
evaluating its `{X, Y}` expansion `cookieWordToXYBits w` via `evalXYWord`. -/
theorem evalCookieWord_int_eq_evalXYWord (w : List CookieGen) :
    evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w = evalXYWord (cookieWordToXYBits w) := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [evalCookieWord_cons, cookieWordToXYBits_cons, evalXYWord_eq, evalParamWord_append,
      ← evalXYWord_eq, ← evalXYWord_eq, CookieGen.eval_int_eq_evalXYWord, ih]

/-- **Proposition 1** (`\label{free}`, Section 3, lines 184–196): the matrices
`A = [[1, 2], [0, 1]]`, `B = [[1, 0], [2, 1]]`, and `C = [[2, 1], [1, 1]]` generate a free
3-generator subsemigroup of `SL₂(ℤ)`; i.e., `evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ)` is
injective on `List CookieGen`. -/
theorem evalCookieWord_int_injective :
    Function.Injective (evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ)) := by
  intro w₁ w₂ h
  rw [evalCookieWord_int_eq_evalXYWord, evalCookieWord_int_eq_evalXYWord] at h
  exact cookieWordToXYBits_injective (evalXYWord_injective h)

private lemma freeSemigroup_ext_list {α : Type*} {x y : FreeSemigroup α}
    (h : x.head :: x.tail = y.head :: y.tail) : x = y := by
  rcases x with ⟨hx, tx⟩
  rcases y with ⟨hy, ty⟩
  simp only [List.cons.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private lemma coe_freeSemigroup_lift_XY_SL2Z (x : FreeSemigroup Bool) :
    (FreeSemigroup.lift (fun b : Bool => cond b matY_SL2Z matX_SL2Z) x :
      Matrix (Fin 2) (Fin 2) ℤ) =
      evalXYWord (x.head :: x.tail) := by
  induction x using FreeSemigroup.recOnMul with
  | ih1 b =>
    rw [FreeSemigroup.lift_of]
    cases b <;>
      simp [FreeSemigroup.of, matX_eq_matParamA_one, matY_eq_matParamB_one]
  | ih2 b y _ ihy =>
    rw [FreeSemigroup.lift_of_mul, Matrix.SpecialLinearGroup.coe_mul, ihy,
      FreeSemigroup.head_mul, FreeSemigroup.tail_mul]
    cases b <;>
      simp [FreeSemigroup.of, evalXYWord_eq, matX_eq_matParamA_one, matY_eq_matParamB_one]

/-- Canonical `FreeSemigroup` formulation of Zémor/Sanov freeness in `SL₂(ℤ)`
(Section 3, proof of Proposition 1, line 193): the semigroup homomorphism
`FreeSemigroup.lift (fun b => cond b matY_SL2Z matX_SL2Z) : FreeSemigroup Bool →ₙ* SL₂(ℤ)` is
injective. -/
theorem freeSemigroup_lift_XY_SL2Z_injective :
    Function.Injective
      (FreeSemigroup.lift (fun b : Bool => cond b matY_SL2Z matX_SL2Z)) := by
  intro x y h
  have hmat :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => (M : Matrix (Fin 2) (Fin 2) ℤ)) h
  rw [coe_freeSemigroup_lift_XY_SL2Z, coe_freeSemigroup_lift_XY_SL2Z] at hmat
  exact freeSemigroup_ext_list (evalXYWord_injective hmat)

private lemma coe_freeSemigroup_lift_cookieGen_SL2Z (x : FreeSemigroup CookieGen) :
    (FreeSemigroup.lift (fun g : CookieGen => g.eval matA_SL2Z matB_SL2Z matC_SL2Z) x :
      Matrix (Fin 2) (Fin 2) ℤ) =
      evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) (x.head :: x.tail) := by
  induction x using FreeSemigroup.recOnMul with
  | ih1 g =>
    rw [FreeSemigroup.lift_of]
    cases g <;> simp [FreeSemigroup.of]
  | ih2 g y _ ihy =>
    rw [FreeSemigroup.lift_of_mul, Matrix.SpecialLinearGroup.coe_mul, ihy,
      FreeSemigroup.head_mul, FreeSemigroup.tail_mul]
    cases g <;> simp [FreeSemigroup.of]

/-- Canonical `FreeSemigroup` formulation of **Proposition 1** (`\label{free}`, Section 3,
lines 184–196): the semigroup homomorphism
`FreeSemigroup.lift (fun g => g.eval matA_SL2Z matB_SL2Z matC_SL2Z) :
FreeSemigroup CookieGen →ₙ* SL₂(ℤ)` is injective, so `{A, B, C}` generates a free 3-generator
subsemigroup of `SL₂(ℤ)`. -/
theorem freeSemigroup_lift_cookieGen_SL2Z_injective :
    Function.Injective
      (FreeSemigroup.lift (fun g : CookieGen => g.eval matA_SL2Z matB_SL2Z matC_SL2Z)) := by
  intro x y h
  have hmat :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ => (M : Matrix (Fin 2) (Fin 2) ℤ)) h
  rw [coe_freeSemigroup_lift_cookieGen_SL2Z, coe_freeSemigroup_lift_cookieGen_SL2Z] at hmat
  exact freeSemigroup_ext_list (evalCookieWord_int_injective hmat)

/-- The Section 3 cookie hash evaluated over `ℤ` with the recommended matrices
`matA ℤ, matB ℤ, matC ℤ`. -/
abbrev cookieHashInt (u : List Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  cookieHash (matA ℤ) (matB ℤ) (matC ℤ) u

/-- The Section 3 cookie hash evaluated over `ℤ/pℤ` (`ZMod p`) with the recommended matrices
`matA (ZMod p), matB (ZMod p), matC (ZMod p)`. -/
abbrev cookieHashMod (p : ℕ) (u : List Bool) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  cookieHash (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) u

/-- The standard 2-generator Cayley hash (`H₁` in Section 6) evaluated over `ℤ` with
`matA ℤ = A(2)` and `matB ℤ = B(2)`. -/
abbrev standardHashTwoInt (u : List Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  standardCayleyHash (matA ℤ) (matB ℤ) u

/-- The standard 2-generator Cayley hash (`H₁` in Section 6) evaluated over `ℤ/pℤ` (`ZMod p`) with
`matA (ZMod p)` and `matB (ZMod p)`. -/
abbrev standardHashTwoMod (p : ℕ) (u : List Bool) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  standardCayleyHash (matA (ZMod p)) (matB (ZMod p)) u

private lemma cookieHashInt_eq (u : List Bool) :
    cookieHashInt u = cookieHash (matA ℤ) (matB ℤ) (matC ℤ) u :=
  rfl

private lemma standardHashTwoInt_eq (u : List Bool) :
    standardHashTwoInt u = standardCayleyHash (matA ℤ) (matB ℤ) u :=
  rfl

private lemma standardCayleyHash_eq_evalCookieWord {M : Type*} [Monoid M] (A B C : M)
    (u : List Bool) :
    standardCayleyHash A B u = evalCookieWord A B C (u.map (fun b => cond b .B .A)) := by
  rw [standardCayleyHash_def, evalCookieWord_def, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> simp

/-- Explicit definition of `cookieHashInt` via `evalCookieWord` and `cookieWord`. -/
theorem cookieHashInt_def (u : List Bool) :
    cookieHashInt u = evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) (cookieWord u) :=
  cookieHash_def (matA ℤ) (matB ℤ) (matC ℤ) u

/-- Explicit definition of `cookieHashMod` via `evalCookieWord` and `cookieWord`. -/
theorem cookieHashMod_def (p : ℕ) (u : List Bool) :
    cookieHashMod p u =
      evalCookieWord (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) (cookieWord u) :=
  cookieHash_def (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) u

/-- Over `ℤ`, the cookie hash `cookieHashInt` is globally injective on all bit strings:
there are no collisions over `ℤ` (Section 3, Proposition 1). -/
theorem cookieHashInt_injective : Function.Injective cookieHashInt := by
  intro u v h
  rw [cookieHashInt_def, cookieHashInt_def] at h
  exact cookieWord_injective (evalCookieWord_int_injective h)

/-- Over `ℤ`, the 2-generator hash `standardHashTwoInt` (`w(A(2), B(2))`) is globally injective
on all bit strings (Section 3, Proposition 1 & Section 5 item 3). -/
theorem standardHashTwoInt_injective : Function.Injective standardHashTwoInt := by
  intro u v h
  dsimp only [standardHashTwoInt] at h
  rw [standardCayleyHash_eq_evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ),
    standardCayleyHash_eq_evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ)] at h
  have hinj : Function.Injective (fun b : Bool => cond b CookieGen.B CookieGen.A) := by
    intro a b hab
    cases a <;> cases b <;> cases hab <;> rfl
  exact List.map_injective_iff.mpr hinj (evalCookieWord_int_injective h)

/-- For any bit string `u : List Bool`, `standardHashTwoInt u` equals
`evalParamWord (2 : ℤ) (2 : ℤ) u`. -/
theorem standardHashTwoInt_eq_evalParamWord_two (u : List Bool) :
    standardHashTwoInt u = evalParamWord (2 : ℤ) (2 : ℤ) u := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [standardHashTwoInt_eq, standardCayleyHash_cons, ← standardHashTwoInt_eq, ih]
    cases b <;> simp [matA_eq_matParamA_two, matB_eq_matParamB_two]

/-! ### Section 5.1, Problem 1: Universal Fibonacci Bound for `{A, B, C}` -/

/-- Every entry of `evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w` is non-negative. -/
theorem evalCookieWord_int_entry_nonneg (w : List CookieGen) (i j : Fin 2) :
    0 ≤ evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w i j := by
  rw [evalCookieWord_int_eq_evalXYWord]
  exact evalXYWord_entry_nonneg (cookieWordToXYBits w) i j

/-- For any generator word `w : List CookieGen` of length `n`, every entry of
`evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w` is at most the odd-indexed Fibonacci number
`F_{2n+1} = Nat.fib (2 * w.length + 1)` (Section 5.1, Problem 1). -/
theorem evalCookieWord_int_entry_le_fib (w : List CookieGen) (i j : Fin 2) :
    evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w i j ≤ (Nat.fib (2 * w.length + 1) : ℤ) := by
  rw [evalCookieWord_int_eq_evalXYWord]
  have h := evalParamWord_entry_le_genPell (k := 1) (by decide) (cookieWordToXYBits w) i j
  simpa [genPell_one_eq_fib, cookieWordToXYBits_length] using h

/-- Universal Fibonacci upper bound for words in `{A, B, C}` (Section 5.1, Problem 1):
`maxMatrixEntry (evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w) ≤ Nat.fib (2 * w.length + 1)`. -/
theorem maxMatrixEntry_evalCookieWord_int_le_fib (w : List CookieGen) :
    maxMatrixEntry (evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w) ≤
      (Nat.fib (2 * w.length + 1) : ℤ) := by
  rw [maxMatrixEntry_le_iff]
  exact evalCookieWord_int_entry_le_fib w

/-- Expanding `n` copies of `.C` into `{X, Y}` bits produces the alternating bit word
`altBitWord (2 * n)` of length `2 * n`. -/
theorem cookieWordToXYBits_replicate_C (n : ℕ) :
    cookieWordToXYBits (List.replicate n .C) = altBitWord (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', cookieWordToXYBits_append, ih]
    have h1 : altBitWord (2 * (n + 1)) = altBitWord (2 * n + 1) ++ [true] := by
      change altBitWord ((2 * n + 1) + 1) = _
      rw [altBitWord_succ]
      have hmod : ((2 * n + 1) % 2 == 1) = true := by simp [Nat.add_mod]
      rw [hmod]
    have h2 : altBitWord (2 * n + 1) = altBitWord (2 * n) ++ [false] := by
      rw [altBitWord_succ]
      have hmod : ((2 * n) % 2 == 1) = false := by
        have : (2 * n) % 2 = 0 := by omega
        simp [this]
      rw [hmod]
    rw [h1, h2, List.append_assoc]
    rfl

/-- Solution to Problem 1 (`\label{maximum}`, Section 5.1): among all words of length `n` in
`{A, B, C}`, the power `C^n` (`List.replicate n .C`) achieves the universal upper bound
`Nat.fib (2 * n + 1)`. -/
theorem maxMatrixEntry_evalCookieWord_replicate_C (n : ℕ) :
    maxMatrixEntry (evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) (List.replicate n .C)) =
      (Nat.fib (2 * n + 1) : ℤ) := by
  rw [evalCookieWord_int_eq_evalXYWord, cookieWordToXYBits_replicate_C]
  have h := maxMatrixEntry_evalParamWord_altBitWord (k := 1) (by decide) (2 * n)
  simpa [genPell_one_eq_fib] using h

/-- Every entry of `cookieHashInt u` is non-negative. -/
theorem cookieHashInt_entry_nonneg (u : List Bool) (i j : Fin 2) :
    0 ≤ cookieHashInt u i j := by
  rw [cookieHashInt_def]
  exact evalCookieWord_int_entry_nonneg (cookieWord u) i j

/-- Every entry of `cookieHashInt u` is at most `Nat.fib (2 * u.length + 1)`. -/
theorem cookieHashInt_entry_le_fib (u : List Bool) (i j : Fin 2) :
    cookieHashInt u i j ≤ (Nat.fib (2 * u.length + 1) : ℤ) := by
  rw [cookieHashInt_def]
  simpa [cookieWord_length] using evalCookieWord_int_entry_le_fib (cookieWord u) i j

/-- For every bit string `u : List Bool`, the maximum entry of `cookieHashInt u` is at most
`Nat.fib (2 * u.length + 1)` (Section 5.1). -/
theorem maxMatrixEntry_cookieHashInt_le_fib (u : List Bool) :
    maxMatrixEntry (cookieHashInt u) ≤ (Nat.fib (2 * u.length + 1) : ℤ) := by
  rw [cookieHashInt_def]
  simpa [cookieWord_length] using maxMatrixEntry_evalCookieWord_int_le_fib (cookieWord u)

/-! ### Section 5.1, Proposition 2: Exact Formula for `H(1^n)`, Counterexamples,
and Sharp Repaired Maximal-Growth Theorems -/

/-- Over `ℤ`, `(matB ℤ) ^ 3 = matParamB 6 = [[1, 0], [6, 1]]`. -/
theorem matB_int_pow_three : (matB ℤ) ^ 3 = matParamB (6 : ℤ) := by
  have h3 : (matB ℤ) ^ 3 = matB ℤ * (matB ℤ * matB ℤ) := by
    simp [pow_succ, mul_assoc]
  rw [h3, matB_eq_matParamB_two, matParamB_mul, matParamB_mul]
  norm_num

/-- Evaluating `[.B, .B, .B]` in `(matA ℤ, matB ℤ, matC ℤ)` gives `matParamB 6`. -/
theorem evalCookieWord_int_three_B :
    evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) [.B, .B, .B] = matParamB (6 : ℤ) := by
  have h : [.B, .B, .B] = List.replicate 3 CookieGen.B := rfl
  rw [h, evalCookieWord_replicate, CookieGen.eval_B, matB_int_pow_three]

/-- Over `ℤ`, `(matC ℤ) ^ k` equals `evalParamWord 1 1 (altBitWord (2 * k))`. -/
theorem matC_int_pow_eq_evalParamWord_altBitWord (k : ℕ) :
    (matC ℤ) ^ k = evalParamWord (1 : ℤ) (1 : ℤ) (altBitWord (2 * k)) := by
  simpa [← matC_eq_matParamA_one_mul_matParamB_one] using
    (evalParamWord_altBitWord_two_mul 1 k).symm

/-- The `(0, 0)`, `(0, 1)`, and `(1, 0)` entries of `(matC ℤ) ^ k` are `Nat.fib (2 * k + 1)`,
`Nat.fib (2 * k)`, and `Nat.fib (2 * k)`. -/
theorem matC_int_pow_entries (k : ℕ) :
    ((matC ℤ) ^ k) 0 0 = (Nat.fib (2 * k + 1) : ℤ) ∧
      ((matC ℤ) ^ k) 0 1 = (Nat.fib (2 * k) : ℤ) ∧
      ((matC ℤ) ^ k) 1 0 = (Nat.fib (2 * k) : ℤ) := by
  have h10 : ((matC ℤ) ^ k) 1 0 = (Nat.fib (2 * k) : ℤ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h00 := (matParamA_mul_matParamB_pow_row_zero 1 k).1
      simp only [Nat.cast_one, ← matC_eq_matParamA_one_mul_matParamB_one,
        genPell_one_eq_fib] at h00
      rw [pow_succ', mul_apply_fin2, h00, ih, matC_def]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
      have hfib : Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) :=
        Nat.fib_add_two
      omega
  have hrow0 := matParamA_mul_matParamB_pow_row_zero 1 k
  simp only [Nat.cast_one, ← matC_eq_matParamA_one_mul_matParamB_one, genPell_one_eq_fib] at hrow0
  exact ⟨hrow0.1, hrow0.2, h10⟩

/-- Exact formula for the maximum entry of `cookieHashInt (List.replicate n true)` (`H(1^n)`) for
`n ≥ 3` (Section 5.1, Proposition 2):
`maxMatrixEntry (cookieHashInt (List.replicate n true)) = 6 * F_{2(n-3)+1} + F_{2(n-3)}`. -/
theorem maxMatrixEntry_cookieHashInt_replicate_true {n : ℕ} (hn : 3 ≤ n) :
    maxMatrixEntry (cookieHashInt (List.replicate n true)) =
      (6 * Nat.fib (2 * (n - 3) + 1) + Nat.fib (2 * (n - 3)) : ℤ) := by
  rw [cookieHashInt_eq, cookieHash_replicate_true (matA ℤ) (matB ℤ) (matC ℤ) hn, matB_int_pow_three]
  set k := n - 3
  apply le_antisymm
  · rw [matC_int_pow_eq_evalParamWord_altBitWord, maxMatrixEntry_le_iff]
    intro i j
    have h0 : 0 ≤ matParamB (6 : ℤ) i 0 := by fin_cases i <;> simp
    have h1 : 0 ≤ matParamB (6 : ℤ) i 1 := by fin_cases i <;> simp
    have hmax : max (matParamB (6 : ℤ) i 0) (matParamB (6 : ℤ) i 1) ≤ 6 := by
      fin_cases i <;> simp
    have hmin : min (matParamB (6 : ℤ) i 0) (matParamB (6 : ℤ) i 1) ≤ 1 := by
      fin_cases i <;> simp
    have hrow := (mul_evalParamWord_row_max_le (k := 1) (by decide) (altBitWord (2 * k))
      (matParamB (6 : ℤ)) i 6 1 h0 h1 hmax hmin).2.2
    simp only [altBitWord_length, genPell_one_eq_fib, one_mul] at hrow
    have hj :
        (matParamB (6 : ℤ) * evalParamWord (1 : ℤ) (1 : ℤ) (altBitWord (2 * k))) i j ≤
          max ((matParamB (6 : ℤ) * evalParamWord (1 : ℤ) (1 : ℤ) (altBitWord (2 * k))) i 0)
            ((matParamB (6 : ℤ) * evalParamWord (1 : ℤ) (1 : ℤ) (altBitWord (2 * k))) i 1) := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hj.trans hrow
  · have h10 :
        (matParamB (6 : ℤ) * (matC ℤ) ^ k) 1 0 =
          (6 * Nat.fib (2 * k + 1) + Nat.fib (2 * k) : ℤ) := by
      rw [mul_apply_fin2, matParamB_one_zero, matParamB_one_one, one_mul,
        (matC_int_pow_entries k).1, (matC_int_pow_entries k).2.2]
    rw [← h10]
    exact entry_le_maxMatrixEntry _ 1 0

/-- Finite-length counterexample to unqualified fixed-length maximality of `1^n` at `n = 2`
(see `README.md`, Formalization Notes, Item 1):
`maxMatrixEntry (cookieHashInt [true, true]) = 4`, whereas
`maxMatrixEntry (cookieHashInt [false, true]) = 5`. -/
theorem maxMatrixEntry_cookieHashInt_two_counterexample :
    maxMatrixEntry (cookieHashInt [true, true]) = 4 ∧
      maxMatrixEntry (cookieHashInt [false, true]) = 5 ∧
      maxMatrixEntry (cookieHashInt [true, true]) <
        maxMatrixEntry (cookieHashInt [false, true]) := by
  simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def, cookieStep_def,
    maxMatrixEntry_def, matA_def, matB_def]

/-- Finite-length counterexample to unqualified fixed-length maximality of `1^n` at `n = 4` once
cookie mode `.C` is active in `1111` (see `README.md`, Formalization Notes, Item 1):
`maxMatrixEntry (cookieHashInt (List.replicate 4 true)) = 13`, whereas the cookie-free alternating
string `0101` achieves `maxMatrixEntry (cookieHashInt [false, true, false, true]) = 29`. -/
theorem maxMatrixEntry_cookieHashInt_four_counterexample :
    maxMatrixEntry (cookieHashInt (List.replicate 4 true)) = 13 ∧
      maxMatrixEntry (cookieHashInt [false, true, false, true]) = 29 ∧
      maxMatrixEntry (cookieHashInt (List.replicate 4 true)) <
        maxMatrixEntry (cookieHashInt [false, true, false, true]) := by
  simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def, cookieStep_def,
    maxMatrixEntry_def, matA_def, matB_def, matC_def]

/-- Literal disproof of the unqualified statement of **Proposition 2** (`\label{fastest}`,
Section 5.1, lines 281–283; see `README.md`, Formalization Notes, Item 1): it is false that
`1^n` maximizes `maxMatrixEntry (cookieHashInt u)` over all bit strings `u` of length `n` for
every `n : ℕ`. -/
theorem not_forall_maxMatrixEntry_cookieHashInt_le_replicate_true :
    ¬ ∀ (n : ℕ) (u : List Bool), u.length = n →
      maxMatrixEntry (cookieHashInt u) ≤
        maxMatrixEntry (cookieHashInt (List.replicate n true)) := by
  intro h
  have hle := h 4 [false, true, false, true] rfl
  have hlt := maxMatrixEntry_cookieHashInt_four_counterexample.2.2
  omega

private lemma altBitWord_getElem? (n i : ℕ) :
    (altBitWord n)[i]? = if i < n then some (i % 2 == 1) else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altBitWord_succ, List.getElem?_append, altBitWord_length, ih]
    split_ifs with h1 h2
    · rfl
    · omega
    · have h_eq : i = n := by omega
      subst h_eq
      simp
    · simp [show i - n ≠ 0 by omega]

/-- The alternating bit string `altBitWord n` never contains three consecutive `true` bits,
because adjacent positions have opposite parity. -/
theorem not_hasThreeConsecutiveOnes_altBitWord (n : ℕ) :
    ¬ HasThreeConsecutiveOnes (altBitWord n) := by
  rw [HasThreeConsecutiveOnes_def]
  rintro ⟨s, t, hst⟩
  have hlen : s.length + 3 + t.length = n := by
    have h := congrArg List.length hst
    simp only [altBitWord_length, List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hs1 : (s ++ [true, true, true] ++ t)[s.length]? = some true := by
    simp [List.append_assoc]
  have hs2 : (s ++ [true, true, true] ++ t)[s.length + 1]? = some true := by
    simp [List.append_assoc]
  rw [hst, altBitWord_getElem?] at hs1 hs2
  have hs1' : s.length % 2 = 1 := by
    simpa [show s.length < n by omega] using hs1
  have hs2' : (s.length + 1) % 2 = 1 := by
    simpa [show s.length + 1 < n by omega] using hs2
  omega

private lemma cookieMax_lt_pell_succ_of_three_le_le_fourteen {n : ℕ}
    (hn3 : 3 ≤ n) (hn14 : n ≤ 14) :
    6 * Nat.fib (2 * (n - 3) + 1) + Nat.fib (2 * (n - 3)) < Nat.pell (n + 1) := by
  have hp4 : Nat.pell 4 = 12 := by decide
  have hp5 : Nat.pell 5 = 29 := by decide
  have hp6 : Nat.pell 6 = 70 := by decide
  have hp7 : Nat.pell 7 = 169 := by decide
  have hp8 : Nat.pell (6 + 2) = 408 := by rw [Nat.pell_add_two, hp7, hp6]
  have hp9 : Nat.pell (7 + 2) = 985 := by rw [Nat.pell_add_two, hp8, hp7]
  have hp10 : Nat.pell (8 + 2) = 2378 := by rw [Nat.pell_add_two, hp9, hp8]
  have hp11 : Nat.pell (9 + 2) = 5741 := by rw [Nat.pell_add_two, hp10, hp9]
  have hp12 : Nat.pell (10 + 2) = 13860 := by rw [Nat.pell_add_two, hp11, hp10]
  have hp13 : Nat.pell (11 + 2) = 33461 := by rw [Nat.pell_add_two, hp12, hp11]
  have hp14 : Nat.pell (12 + 2) = 80782 := by rw [Nat.pell_add_two, hp13, hp12]
  have hp15 : Nat.pell (13 + 2) = 195025 := by rw [Nat.pell_add_two, hp14, hp13]
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15] <;> decide

/-- Exact finite-length counterexample boundary for **Proposition 2** (`\label{fastest}`,
Section 5.1; see `README.md`, Formalization Notes, Item 1): for **every** length `2 ≤ n ≤ 14`,
the alternating bit string `altBitWord n` of length `n` has a strictly larger maximum entry than
`1^n` (`List.replicate n true`). -/
theorem exists_maxMatrixEntry_cookieHashInt_gt_replicate_true_of_two_le_le_fourteen
    {n : ℕ} (hn2 : 2 ≤ n) (hn14 : n ≤ 14) :
    ∃ u : List Bool, u.length = n ∧
      maxMatrixEntry (cookieHashInt (List.replicate n true)) <
        maxMatrixEntry (cookieHashInt u) := by
  refine ⟨altBitWord n, altBitWord_length n, ?_⟩
  have halt :
      maxMatrixEntry (cookieHashInt (altBitWord n)) = (Nat.pell (n + 1) : ℤ) := by
    rw [cookieHashInt_eq,
      cookieHash_eq_standardCayleyHash_of_not_hasThreeConsecutiveOnes (matA ℤ) (matB ℤ) (matC ℤ)
        (not_hasThreeConsecutiveOnes_altBitWord n),
      ← standardHashTwoInt_eq, standardHashTwoInt_eq_evalParamWord_two]
    simpa [genPell_two_eq_pell] using
      maxMatrixEntry_evalParamWord_altBitWord (k := 2) (by decide) n
  rw [halt]
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have hrep : maxMatrixEntry (cookieHashInt (List.replicate 2 true)) = 4 :=
      maxMatrixEntry_cookieHashInt_two_counterexample.1
    have hp3 : (Nat.pell 3 : ℤ) = 5 := by exact_mod_cast Nat.pell_three
    rw [hrep, hp3]
    decide
  · rw [maxMatrixEntry_cookieHashInt_replicate_true hn3]
    exact_mod_cast cookieMax_lt_pell_succ_of_three_le_le_fourteen hn3 hn14

/-- Non-vacuity witness for `HasThreeConsecutiveOnes`: the Section 3 example bit string
`exampleBitString = 10011110001` contains three consecutive `1` bits. -/
theorem hasThreeConsecutiveOnes_exampleBitString :
    HasThreeConsecutiveOnes exampleBitString := by
  rw [HasThreeConsecutiveOnes_def, exampleBitString_def]
  exact ⟨[true, false, false], [true, false, false, false, true], rfl⟩

/-- If a generator word `w : List CookieGen` contains only `.A` and `.B` (no cookies `.C`), its
integer evaluation `evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w` coincides with
`evalParamWord (2 : ℤ) (2 : ℤ) (w.map CookieGen.toBit)`. -/
theorem evalCookieWord_int_eq_evalParamWord_two_of_no_C {w : List CookieGen}
    (h : ∀ g ∈ w, g = .A ∨ g = .B) :
    evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w =
      evalParamWord (2 : ℤ) (2 : ℤ) (w.map CookieGen.toBit) := by
  rw [evalCookieWord_eq_standardCayleyHash_map_toBit (matA ℤ) (matB ℤ) (matC ℤ) h]
  exact standardHashTwoInt_eq_evalParamWord_two (w.map CookieGen.toBit)

private lemma evalParamWord_two_row_max_min_le (v : List Bool) (i : Fin 2) :
    max (evalParamWord (2 : ℤ) (2 : ℤ) v i 0) (evalParamWord (2 : ℤ) (2 : ℤ) v i 1) ≤
        (Nat.pell (v.length + 1) : ℤ) ∧
      min (evalParamWord (2 : ℤ) (2 : ℤ) v i 0) (evalParamWord (2 : ℤ) (2 : ℤ) v i 1) ≤
        (Nat.pell v.length : ℤ) := by
  constructor
  · exact max_le
      (by simpa [genPell_two_eq_pell] using
        evalParamWord_entry_le_genPell (k := 2) (by decide) v i 0)
      (by simpa [genPell_two_eq_pell] using
        evalParamWord_entry_le_genPell (k := 2) (by decide) v i 1)
  · rcases v.eq_nil_or_concat with rfl | ⟨v', b, rfl⟩
    · rw [List.length_nil, Nat.pell_zero, evalParamWord_nil]
      fin_cases i <;> decide
    · rw [List.concat_eq_append, evalParamWord_append, List.length_append, List.length_singleton]
      cases b
      · have h0 :
            (evalParamWord (2 : ℤ) (2 : ℤ) v' * evalParamWord (2 : ℤ) (2 : ℤ) [false]) i 0 =
              evalParamWord (2 : ℤ) (2 : ℤ) v' i 0 := by
          simp [mul_apply_fin2]
        exact (min_le_left _ _).trans (h0.le.trans (by
          simpa [genPell_two_eq_pell] using
            evalParamWord_entry_le_genPell (k := 2) (by decide) v' i 0))
      · have h1 :
            (evalParamWord (2 : ℤ) (2 : ℤ) v' * evalParamWord (2 : ℤ) (2 : ℤ) [true]) i 1 =
              evalParamWord (2 : ℤ) (2 : ℤ) v' i 1 := by
          simp [mul_apply_fin2]
        exact (min_le_right _ _).trans (h1.le.trans (by
          simpa [genPell_two_eq_pell] using
            evalParamWord_entry_le_genPell (k := 2) (by decide) v' i 1))

private lemma evalCookieWord_int_B_cube_decomp_entry_le {p sfx : List CookieGen}
    (hp : ∀ g ∈ p, g = .A ∨ g = .B) (i j : Fin 2) :
    evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) (p ++ [.B, .B, .B] ++ sfx) i j ≤
      (6 * Nat.fib (2 * (p.length + sfx.length) + 1) +
        Nat.fib (2 * (p.length + sfx.length)) : ℤ) := by
  rw [evalCookieWord_append, evalCookieWord_append, evalCookieWord_int_three_B,
    evalCookieWord_int_eq_evalParamWord_two_of_no_C hp,
    evalCookieWord_int_eq_evalXYWord sfx]
  set v := p.map CookieGen.toBit
  have hv_len : v.length = p.length := List.length_map _
  set M := evalParamWord (2 : ℤ) (2 : ℤ) v
  set M' := M * matParamB (6 : ℤ)
  have hM0 : 0 ≤ M i 0 := evalParamWord_entry_nonneg (by decide) (by decide) v i 0
  have hM1 : 0 ≤ M i 1 := evalParamWord_entry_nonneg (by decide) (by decide) v i 1
  have hM_bounds := evalParamWord_two_row_max_min_le v i
  rw [hv_len] at hM_bounds
  have hM'0_eq : M' i 0 = M i 0 + 6 * M i 1 := by
    simp [M', mul_apply_fin2, mul_comm]
  have hM'1_eq : M' i 1 = M i 1 := by
    simp [M', mul_apply_fin2]
  have hM'0 : 0 ≤ M' i 0 := by rw [hM'0_eq]; omega
  have hM'1 : 0 ≤ M' i 1 := by rw [hM'1_eq]; exact hM1
  have hM'_max :
      max (M' i 0) (M' i 1) ≤ (6 * Nat.pell (p.length + 1) + Nat.pell p.length : ℤ) := by
    rw [hM'0_eq, hM'1_eq]
    have hsum : max (M i 0) (M i 1) + min (M i 0) (M i 1) = M i 0 + M i 1 :=
      max_add_min (M i 0) (M i 1)
    have hle1 : M i 1 ≤ max (M i 0) (M i 1) := le_max_right _ _
    have hmax1 : max (M i 0) (M i 1) ≤ (Nat.pell (p.length + 1) : ℤ) := hM_bounds.1
    have hmin1 : min (M i 0) (M i 1) ≤ (Nat.pell p.length : ℤ) := hM_bounds.2
    rw [max_eq_left (by omega)]
    omega
  have hM'_min : min (M' i 0) (M' i 1) ≤ (Nat.pell (p.length + 1) : ℤ) := by
    rw [hM'0_eq, hM'1_eq]
    exact (min_le_right _ _).trans ((le_max_right _ _).trans hM_bounds.1)
  have hrow := (mul_evalParamWord_row_max_le (k := 1) (by decide) (cookieWordToXYBits sfx) M' i
    (6 * Nat.pell (p.length + 1) + Nat.pell p.length : ℤ) (Nat.pell (p.length + 1) : ℤ)
    hM'0 hM'1 hM'_max hM'_min).2.2
  simp only [cookieWordToXYBits_length, genPell_one_eq_fib] at hrow
  have hj :
      (M' * evalParamWord (1 : ℤ) (1 : ℤ) (cookieWordToXYBits sfx)) i j ≤
        max ((M' * evalParamWord (1 : ℤ) (1 : ℤ) (cookieWordToXYBits sfx)) i 0)
          ((M' * evalParamWord (1 : ℤ) (1 : ℤ) (cookieWordToXYBits sfx)) i 1) := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine hj.trans (hrow.trans ?_)
  rcases Nat.eq_zero_or_pos p.length with hm0 | hm_pos
  · rw [hm0]
    simp only [zero_add, Nat.pell_one, Nat.pell_zero]
    push_cast
    linarith
  · have hstep := cookie_bound_step_le hm_pos sfx.length
    zify at hstep
    linarith

/-- **Repaired Proposition 2, Part A** (`\label{fastest}`, Section 5.1; see `README.md`,
Formalization Notes, Item 1): among all bit strings `u` of length `n ≥ 3` that activate at least
one cookie (`HasThreeConsecutiveOnes u`), the all-ones bit string `1^n`
(`List.replicate u.length true`) achieves the maximum matrix entry. -/
theorem maxMatrixEntry_cookieHashInt_le_replicate_true_of_hasThreeConsecutiveOnes
    {u : List Bool} (h : HasThreeConsecutiveOnes u) :
    maxMatrixEntry (cookieHashInt u) ≤
      maxMatrixEntry (cookieHashInt (List.replicate u.length true)) := by
  rcases (hasThreeConsecutiveOnes_iff_exists_B_cube_decomp u).mp h with ⟨p, sfx, hdecomp, hp⟩
  have hlen : u.length = p.length + 3 + sfx.length := by
    have hcw := congrArg List.length hdecomp
    rw [cookieWord_length, List.length_append, List.length_append] at hcw
    exact hcw
  have hn3 : 3 ≤ u.length := by omega
  have hsub : u.length - 3 = p.length + sfx.length := by omega
  rw [maxMatrixEntry_cookieHashInt_replicate_true hn3, hsub, cookieHashInt_def, hdecomp,
    maxMatrixEntry_le_iff]
  exact evalCookieWord_int_B_cube_decomp_entry_le hp

/-- **Repaired Proposition 2, Part B (Length `1`)** (`\label{fastest}`, Section 5.1):
for every bit string `u` of length `1`,
`maxMatrixEntry (cookieHashInt u) ≤ maxMatrixEntry (cookieHashInt (List.replicate u.length true))`.
-/
theorem maxMatrixEntry_cookieHashInt_le_replicate_true_of_length_eq_one
    {u : List Bool} (hu : u.length = 1) :
    maxMatrixEntry (cookieHashInt u) ≤
      maxMatrixEntry (cookieHashInt (List.replicate u.length true)) := by
  rcases u with _ | ⟨b, _ | _⟩
  · contradiction
  · cases b <;>
      simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def, cookieStep_def,
        maxMatrixEntry_def, matA_def, matB_def]
  · simp at hu

/-- If `cookieWord u` uses only `.A` and `.B`, then `cookieHashInt u = standardHashTwoInt u`. -/
theorem cookieHashInt_eq_standardHashTwoInt_of_no_C {u : List Bool}
    (h : ∀ g ∈ cookieWord u, g = .A ∨ g = .B) :
    cookieHashInt u = standardHashTwoInt u :=
  cookieHash_eq_standardCayleyHash_of_no_C (matA ℤ) (matB ℤ) (matC ℤ) h

/-- **Repaired Proposition 2, Part B (`n ≥ 15`)** (`\label{fastest}`, Section 5.1; see `README.md`,
Formalization Notes, Item 1): unconditionally over **all** bit strings `u` of length
`u.length ≥ 15` (both cookie-activating and cookie-free), the all-ones bit string
`List.replicate u.length true` achieves the maximum matrix entry. -/
theorem maxMatrixEntry_cookieHashInt_le_replicate_true_of_ge_fifteen
    {u : List Bool} (hu : 15 ≤ u.length) :
    maxMatrixEntry (cookieHashInt u) ≤
      maxMatrixEntry (cookieHashInt (List.replicate u.length true)) := by
  rcases cookieWord_dichotomy u with hno | hdecomp
  · rw [cookieHashInt_eq_standardHashTwoInt_of_no_C hno,
      standardHashTwoInt_eq_evalParamWord_two,
      maxMatrixEntry_cookieHashInt_replicate_true (by omega : 3 ≤ u.length)]
    have hle :
        maxMatrixEntry (evalParamWord (2 : ℤ) (2 : ℤ) u) ≤
          (Nat.pell (u.length + 1) : ℤ) := by
      simpa [genPell_two_eq_pell] using
        maxMatrixEntry_evalParamWord_le_genPell (k := 2) (by decide) u
    have hpell : (Nat.pell (u.length + 1) : ℤ) ≤
        (6 * Nat.fib (2 * (u.length - 3) + 1) + Nat.fib (2 * (u.length - 3)) : ℤ) := by
      exact_mod_cast pell_succ_le_cookieMax_of_ge_fifteen hu
    exact hle.trans hpell
  · exact maxMatrixEntry_cookieHashInt_le_replicate_true_of_hasThreeConsecutiveOnes
      ((hasThreeConsecutiveOnes_iff_exists_B_cube_decomp u).mpr hdecomp)

/-! ### Sections 2, 3, 5, 5.1, 9: Modular Reduction and Collision Resistance over `𝔽_p` (`ZMod p`)
-/

private lemma CookieGen.eval_zmod_apply (p : ℕ) (g : CookieGen) (i j : Fin 2) :
    g.eval (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) i j =
      ((g.eval (matA ℤ) (matB ℤ) (matC ℤ) i j : ℤ) : ZMod p) := by
  cases g <;> fin_cases i <;> fin_cases j <;> simp [matA_def, matB_def, matC_def]

/-- Evaluating a generator word `w : List CookieGen` over `ZMod p` equals the entrywise reduction
modulo `p` of its integer evaluation `evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w`. -/
theorem evalCookieWord_zmod_apply (p : ℕ) (w : List CookieGen) (i j : Fin 2) :
    evalCookieWord (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) w i j =
      ((evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ) w i j : ℤ) : ZMod p) := by
  induction w generalizing i j with
  | nil =>
    rw [evalCookieWord_nil, evalCookieWord_nil]
    fin_cases i <;> fin_cases j <;> simp
  | cons g w ih =>
    rw [evalCookieWord_cons, evalCookieWord_cons, mul_apply_fin2, mul_apply_fin2,
      CookieGen.eval_zmod_apply, CookieGen.eval_zmod_apply, ih 0 j, ih 1 j]
    push_cast
    rfl

/-- Entrywise modular reduction formula: `cookieHashMod p u` is obtained by reducing each integer
entry of `cookieHashInt u` modulo `p` in `ZMod p`. -/
theorem cookieHashMod_apply (p : ℕ) (u : List Bool) (i j : Fin 2) :
    cookieHashMod p u i j = ((cookieHashInt u i j : ℤ) : ZMod p) := by
  rw [cookieHashMod_def, cookieHashInt_def]
  exact evalCookieWord_zmod_apply p (cookieWord u) i j

/-- If two non-negative integers `a, b < p` have equal images in `ZMod p`, then `a = b`. -/
theorem int_eq_of_nonneg_of_lt_of_cast_zmod_eq {p : ℕ} {a b : ℤ}
    (ha0 : 0 ≤ a) (ha : a < (p : ℤ)) (hb0 : 0 ≤ b) (hb : b < (p : ℤ))
    (hmod : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have ha_nat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have hb_nat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  rw [← ha_nat, ← hb_nat, Int.cast_natCast, Int.cast_natCast] at hmod
  have hmod_nat : a.toNat % p = b.toNat % p :=
    (ZMod.natCast_eq_natCast_iff' a.toNat b.toNat p).mp hmod
  have ha_lt : a.toNat < p := by omega
  have hb_lt : b.toNat < p := by omega
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod_nat
  omega

/-- General collision-resistance criterion modulo `p` (Section 2, lines 151–155):
if `maxMatrixEntry (cookieHashInt u) < p` and `maxMatrixEntry (cookieHashInt v) < p`, then
`cookieHashMod p u = cookieHashMod p v` implies `u = v`. -/
theorem cookieHashMod_injective_on_lt {p : ℕ} {u v : List Bool}
    (hu : maxMatrixEntry (cookieHashInt u) < (p : ℤ))
    (hv : maxMatrixEntry (cookieHashInt v) < (p : ℤ))
    (hmod : cookieHashMod p u = cookieHashMod p v) : u = v := by
  apply cookieHashInt_injective
  ext i j
  have hcast : ((cookieHashInt u i j : ℤ) : ZMod p) = ((cookieHashInt v i j : ℤ) : ZMod p) := by
    rw [← cookieHashMod_apply, ← cookieHashMod_apply, hmod]
  exact int_eq_of_nonneg_of_lt_of_cast_zmod_eq
    (cookieHashInt_entry_nonneg u i j)
    ((entry_le_maxMatrixEntry (cookieHashInt u) i j).trans_lt hu)
    (cookieHashInt_entry_nonneg v i j)
    ((entry_le_maxMatrixEntry (cookieHashInt v) i j).trans_lt hv)
    hcast

/-- If `u ≠ v` and both integer hash matrices have maximum entry strictly less than `p`, then
their modular cookie hashes over `ZMod p` cannot collide. -/
theorem cookieHashMod_ne_of_maxMatrixEntry_lt {p : ℕ} {u v : List Bool}
    (huv : u ≠ v)
    (hu : maxMatrixEntry (cookieHashInt u) < (p : ℤ))
    (hv : maxMatrixEntry (cookieHashInt v) < (p : ℤ)) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  intro hmod
  exact huv (cookieHashMod_injective_on_lt hu hv hmod)

/-- Fibonacci collision-resistance bound over `ZMod p` (Section 5.1):
no two distinct bit strings `u ≠ v` with `Nat.fib (2 * u.length + 1) < p` and
`Nat.fib (2 * v.length + 1) < p` can produce the same hash value in
`Matrix (Fin 2) (Fin 2) (ZMod p)`. -/
theorem cookieHashMod_ne_of_fib_lt {p : ℕ} {u v : List Bool}
    (huv : u ≠ v)
    (hu : Nat.fib (2 * u.length + 1) < p)
    (hv : Nat.fib (2 * v.length + 1) < p) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  apply cookieHashMod_ne_of_maxMatrixEntry_lt huv
  · exact (maxMatrixEntry_cookieHashInt_le_fib u).trans_lt (by exact_mod_cast hu)
  · exact (maxMatrixEntry_cookieHashInt_le_fib v).trans_lt (by exact_mod_cast hv)

/-- Exponential collision-resistance threshold in terms of `cookieGrowthBase = (3 + √5) / 2 ≈ 2.618`
(Section 5.1, lines 294–297; Section 9, line 504): distinct bit strings `u ≠ v` satisfying
`cookieGrowthBase ^ u.length < p` and `cookieGrowthBase ^ v.length < p` cannot collide modulo `p`.
-/
theorem cookieHashMod_ne_of_cookieGrowthBase_pow_lt {p : ℕ} {u v : List Bool}
    (huv : u ≠ v)
    (hu : cookieGrowthBase ^ u.length < (p : ℝ))
    (hv : cookieGrowthBase ^ v.length < (p : ℝ)) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  apply cookieHashMod_ne_of_fib_lt huv
  · have hfib_u := (fib_two_mul_add_one_le_cookieGrowthBase_pow u.length).trans_lt hu
    exact_mod_cast hfib_u
  · have hfib_v := (fib_two_mul_add_one_le_cookieGrowthBase_pow v.length).trans_lt hv
    exact_mod_cast hfib_v

/-- Logarithmic collision-resistance lower bound (Section 5.1, line 297; Section 9, line 504):
for `1 < (p : ℝ)`, distinct bit strings `u ≠ v` of length strictly less than
`log_{(3 + √5)/2}(p)` (`Real.logb cookieGrowthBase p`) cannot collide under `cookieHashMod p`. -/
theorem cookieHashMod_ne_of_length_lt_logb {p : ℕ} (hp : 1 < (p : ℝ)) {u v : List Bool}
    (huv : u ≠ v)
    (hu : (u.length : ℝ) < Real.logb cookieGrowthBase (p : ℝ))
    (hv : (v.length : ℝ) < Real.logb cookieGrowthBase (p : ℝ)) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  have hbase : 1 < cookieGrowthBase := by
    have := cookieGrowthBase_bounds.1
    linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have hu' : cookieGrowthBase ^ u.length < (p : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.lt_logb_iff_rpow_lt hbase hp0).mp hu
  have hv' : cookieGrowthBase ^ v.length < (p : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.lt_logb_iff_rpow_lt hbase hp0).mp hv
  exact cookieHashMod_ne_of_cookieGrowthBase_pow_lt huv hu' hv'

private lemma maxMatrixEntry_cookieHashInt_lt_two_pow_255 {u : List Bool}
    (hu : u.length ≤ 184) :
    maxMatrixEntry (cookieHashInt u) < (2 ^ 255 : ℤ) := by
  rcases lt_or_ge u.length 15 with hlt | hge
  · have hle := maxMatrixEntry_cookieHashInt_le_fib u
    have hmono : Nat.fib (2 * u.length + 1) ≤ Nat.fib 29 := Nat.fib_mono (by omega)
    have h29 : Nat.fib 29 < 2 ^ 255 := by rw [show Nat.fib 29 = 514229 by rfl]; norm_num
    exact hle.trans_lt (by exact_mod_cast hmono.trans_lt h29)
  · have hle := maxMatrixEntry_cookieHashInt_le_replicate_true_of_ge_fifteen hge
    rw [maxMatrixEntry_cookieHashInt_replicate_true (by omega : 3 ≤ u.length)] at hle
    have hm1 := Nat.fib_mono (by omega : 2 * (u.length - 3) + 1 ≤ 2 * (184 - 3) + 1)
    have hm2 := Nat.fib_mono (by omega : 2 * (u.length - 3) ≤ 2 * (184 - 3))
    have hbound :
        6 * Nat.fib (2 * (u.length - 3) + 1) + Nat.fib (2 * (u.length - 3)) < 2 ^ 255 := by
      linarith [cookieMax_184_lt_two_pow_255]
    exact hle.trans_lt (by exact_mod_cast hbound)

/-- Sharp 256-bit prime collision-resistance theorem (Section 5.1, lines 298–299; Section 9,
lines 505–506): for EVERY 256-bit modulus `p ≥ 2 ^ 255` (including all `p ≥ 2 ^ 256`), there are
no collisions of `cookieHashMod p` among distinct bit strings of length at most `184`. -/
theorem cookieHashMod_ne_of_length_le_184 {p : ℕ} (hp : 2 ^ 255 ≤ p) {u v : List Bool}
    (huv : u ≠ v) (hu : u.length ≤ 184) (hv : v.length ≤ 184) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  apply cookieHashMod_ne_of_maxMatrixEntry_lt huv
  · exact (maxMatrixEntry_cookieHashInt_lt_two_pow_255 hu).trans_le (by exact_mod_cast hp)
  · exact (maxMatrixEntry_cookieHashInt_lt_two_pow_255 hv).trans_le (by exact_mod_cast hp)

/-- Sharp 512-bit prime collision-resistance theorem (Section 9, line 506):
for EVERY 512-bit modulus `p ≥ 2 ^ 511` (including all `p ≥ 2 ^ 512`), there are no collisions of
`cookieHashMod p` among distinct bit strings of length at most `368`. -/
theorem cookieHashMod_ne_of_length_le_368 {p : ℕ} (hp : 2 ^ 511 ≤ p) {u v : List Bool}
    (huv : u ≠ v) (hu : u.length ≤ 368) (hv : v.length ≤ 368) :
    cookieHashMod p u ≠ cookieHashMod p v := by
  apply cookieHashMod_ne_of_fib_lt huv
  · have hmono := Nat.fib_mono (by omega : 2 * u.length + 1 ≤ 2 * 368 + 1)
    exact (hmono.trans_lt fib_two_mul_368_add_one_lt_two_pow_511).trans_le hp
  · have hmono := Nat.fib_mono (by omega : 2 * v.length + 1 ≤ 2 * 368 + 1)
    exact (hmono.trans_lt fib_two_mul_368_add_one_lt_two_pow_511).trans_le hp

/-! ### Section 5, Item 3: Modular Collision Resistance for `standardHashTwoMod` (`w(A(2), B(2))`)
-/

/-- Entrywise modular reduction formula: `standardHashTwoMod p u` is obtained by reducing each
integer entry of `standardHashTwoInt u` modulo `p` in `ZMod p`. -/
theorem standardHashTwoMod_apply (p : ℕ) (u : List Bool) (i j : Fin 2) :
    standardHashTwoMod p u i j = ((standardHashTwoInt u i j : ℤ) : ZMod p) := by
  dsimp only [standardHashTwoMod]
  rw [standardCayleyHash_eq_evalCookieWord (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)),
    standardHashTwoInt_eq, standardCayleyHash_eq_evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ)]
  exact evalCookieWord_zmod_apply p _ i j

/-- Every entry of `standardHashTwoInt u` is non-negative. -/
theorem standardHashTwoInt_entry_nonneg (u : List Bool) (i j : Fin 2) :
    0 ≤ standardHashTwoInt u i j := by
  rw [standardHashTwoInt_eq_evalParamWord_two]
  exact evalParamWord_entry_nonneg (by decide) (by decide) u i j

/-- For every bit string `u : List Bool`, the maximum entry of `standardHashTwoInt u` is at most
`Nat.pell (u.length + 1)` (Section 5 item 3). -/
theorem maxMatrixEntry_standardHashTwoInt_le_pell (u : List Bool) :
    maxMatrixEntry (standardHashTwoInt u) ≤ (Nat.pell (u.length + 1) : ℤ) := by
  rw [standardHashTwoInt_eq_evalParamWord_two]
  simpa [genPell_two_eq_pell] using maxMatrixEntry_evalParamWord_le_genPell (k := 2) (by decide) u

/-- Pell collision-resistance bound for `standardHashTwoMod p` (`w(A(2), B(2))` over `ZMod p`,
Section 5 item 3): distinct bit strings `u ≠ v` with `Nat.pell (u.length + 1) < p` and
`Nat.pell (v.length + 1) < p` cannot collide modulo `p`. -/
theorem standardHashTwoMod_ne_of_pell_lt {p : ℕ} {u v : List Bool}
    (huv : u ≠ v) (hu : Nat.pell (u.length + 1) < p) (hv : Nat.pell (v.length + 1) < p) :
    standardHashTwoMod p u ≠ standardHashTwoMod p v := by
  intro hmod
  apply huv
  apply standardHashTwoInt_injective
  ext i j
  have hcast :
      ((standardHashTwoInt u i j : ℤ) : ZMod p) =
        ((standardHashTwoInt v i j : ℤ) : ZMod p) := by
    rw [← standardHashTwoMod_apply, ← standardHashTwoMod_apply, hmod]
  have hu_lt : standardHashTwoInt u i j < (p : ℤ) :=
    (entry_le_maxMatrixEntry _ i j).trans_lt
      ((maxMatrixEntry_standardHashTwoInt_le_pell u).trans_lt (by exact_mod_cast hu))
  have hv_lt : standardHashTwoInt v i j < (p : ℤ) :=
    (entry_le_maxMatrixEntry _ i j).trans_lt
      ((maxMatrixEntry_standardHashTwoInt_le_pell v).trans_lt (by exact_mod_cast hv))
  exact int_eq_of_nonneg_of_lt_of_cast_zmod_eq
    (standardHashTwoInt_entry_nonneg u i j) hu_lt
    (standardHashTwoInt_entry_nonneg v i j) hv_lt hcast

/-- Logarithmic collision-resistance lower bound for `standardHashTwoMod p` (Section 5 item 3,
lines 250–255): for `1 < (p : ℝ)`, distinct bit strings `u ≠ v` of length strictly less than
`log_{1 + √2}(p)` (`Real.logb (1 + Real.sqrt 2) p`) cannot collide modulo `p`. -/
theorem standardHashTwoMod_ne_of_length_lt_logb {p : ℕ} (hp : 1 < (p : ℝ))
    {u v : List Bool} (huv : u ≠ v)
    (hu : (u.length : ℝ) < Real.logb (1 + Real.sqrt 2) (p : ℝ))
    (hv : (v.length : ℝ) < Real.logb (1 + Real.sqrt 2) (p : ℝ)) :
    standardHashTwoMod p u ≠ standardHashTwoMod p v := by
  have hbase : 1 < 1 + Real.sqrt 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hp0 : 0 < (p : ℝ) := by linarith
  have hu' : (1 + Real.sqrt 2) ^ u.length < (p : ℝ) := by
    rw [← Real.rpow_natCast]; exact (Real.lt_logb_iff_rpow_lt hbase hp0).mp hu
  have hv' : (1 + Real.sqrt 2) ^ v.length < (p : ℝ) := by
    rw [← Real.rpow_natCast]; exact (Real.lt_logb_iff_rpow_lt hbase hp0).mp hv
  apply standardHashTwoMod_ne_of_pell_lt huv
  · exact_mod_cast (pell_succ_le_one_add_sqrt_two_pow u.length).trans_lt hu'
  · exact_mod_cast (pell_succ_le_one_add_sqrt_two_pow v.length).trans_lt hv'

private lemma pell_mono : Monotone Nat.pell := by
  intro m n hmn
  rw [← genPell_two_eq_pell, ← genPell_two_eq_pell]
  exact genPell_mono_right (k := 2) (by decide) hmn

/-- Sharp 256-bit prime collision-resistance theorem for `standardHashTwoMod p` (Section 5 item 3,
lines 253–255): for EVERY 256-bit modulus `p ≥ 2 ^ 255`, there are no collisions among distinct
bit strings of length at most `200`. -/
theorem standardHashTwoMod_ne_of_length_le_200 {p : ℕ} (hp : 2 ^ 255 ≤ p)
    {u v : List Bool} (huv : u ≠ v) (hu : u.length ≤ 200) (hv : v.length ≤ 200) :
    standardHashTwoMod p u ≠ standardHashTwoMod p v := by
  apply standardHashTwoMod_ne_of_pell_lt huv
  · exact ((pell_mono (by omega : u.length + 1 ≤ 200 + 1)).trans_lt
      pell_201_lt_two_pow_255).trans_le hp
  · exact ((pell_mono (by omega : v.length + 1 ≤ 200 + 1)).trans_lt
      pell_201_lt_two_pow_255).trans_le hp

/-- Sharp `2 ^ 256` collision-resistance theorem for `standardHashTwoMod p` (Section 5 item 3,
lines 253–255): for every modulus `p ≥ 2 ^ 256`, there are no collisions among distinct bit
strings of length at most `201`. -/
theorem standardHashTwoMod_ne_of_length_le_201 {p : ℕ} (hp : 2 ^ 256 ≤ p)
    {u v : List Bool} (huv : u ≠ v) (hu : u.length ≤ 201) (hv : v.length ≤ 201) :
    standardHashTwoMod p u ≠ standardHashTwoMod p v := by
  apply standardHashTwoMod_ne_of_pell_lt huv
  · exact ((pell_mono (by omega : u.length + 1 ≤ 201 + 1)).trans_lt
      pell_202_lt_two_pow_256).trans_le hp
  · exact ((pell_mono (by omega : v.length + 1 ≤ 201 + 1)).trans_lt
      pell_202_lt_two_pow_256).trans_le hp

/-! ### Section 6: Preimage Resistance and Breakdown of Greedy `L¹` Descent -/

/-- The integer inverse matrix `A⁻¹ = [[1, -2], [0, 1]]` of `matA ℤ` in `SL₂(ℤ)` (Section 6). -/
def matAInvInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -2], ![0, 1]]

/-- Explicit definition of `matAInvInt`. -/
theorem matAInvInt_def : matAInvInt = Matrix.of ![![1, -2], ![0, 1]] := by rfl

/-- The integer inverse matrix `B⁻¹ = [[1, 0], [-2, 1]]` of `matB ℤ` in `SL₂(ℤ)` (Section 6). -/
def matBInvInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-2, 1]]

/-- Explicit definition of `matBInvInt`. -/
theorem matBInvInt_def : matBInvInt = Matrix.of ![![1, 0], ![-2, 1]] := by rfl

/-- The integer inverse matrix `C⁻¹ = [[1, -1], [-1, 2]]` of `matC ℤ` in `SL₂(ℤ)` (Section 6). -/
def matCInvInt : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![-1, 2]]

/-- Explicit definition of `matCInvInt`. -/
theorem matCInvInt_def : matCInvInt = Matrix.of ![![1, -1], ![-1, 2]] := by rfl

/-- `matAInvInt` coincides with `matParamA (-2 : ℤ)`. -/
theorem matAInvInt_eq_matParamA_neg_two : matAInvInt = matParamA (-2 : ℤ) := by
  rw [matAInvInt_def]; apply ext_fin2 <;> simp

/-- `matBInvInt` coincides with `matParamB (-2 : ℤ)`. -/
theorem matBInvInt_eq_matParamB_neg_two : matBInvInt = matParamB (-2 : ℤ) := by
  rw [matBInvInt_def]; apply ext_fin2 <;> simp

@[simp]
theorem matA_int_mul_matAInvInt : matA ℤ * matAInvInt = 1 := by
  rw [matA_eq_matParamA_two, matAInvInt_eq_matParamA_neg_two, matParamA_mul_neg_self]

@[simp]
theorem matAInvInt_mul_matA_int : matAInvInt * matA ℤ = 1 := by
  rw [matA_eq_matParamA_two, matAInvInt_eq_matParamA_neg_two, matParamA_neg_mul_self]

@[simp]
theorem matB_int_mul_matBInvInt : matB ℤ * matBInvInt = 1 := by
  rw [matB_eq_matParamB_two, matBInvInt_eq_matParamB_neg_two, matParamB_mul_neg_self]

@[simp]
theorem matBInvInt_mul_matB_int : matBInvInt * matB ℤ = 1 := by
  rw [matB_eq_matParamB_two, matBInvInt_eq_matParamB_neg_two, matParamB_neg_mul_self]

@[simp]
theorem matC_int_mul_matCInvInt : matC ℤ * matCInvInt = 1 := by
  rw [matC_def, matCInvInt_def]; apply ext_fin2 <;> simp [mul_apply_fin2]

@[simp]
theorem matCInvInt_mul_matC_int : matCInvInt * matC ℤ = 1 := by
  rw [matC_def, matCInvInt_def]; apply ext_fin2 <;> simp [mul_apply_fin2]

/-- Section 6 observation (lines 308–309): for any non-empty bit string `u ≠ []` hashed under the
2-generator integer hash `W = standardHashTwoInt u`, **exactly one** of `W * A⁻¹` and `W * B⁻¹`
has strictly smaller `L¹`-norm (`matrixL1Norm`) than `W`, so the last factor is uniquely determined
by greedy `L¹`-norm descent over `ℤ`. -/
theorem standardHashTwoInt_l1Norm_unique_descent {u : List Bool} (hu : u ≠ []) :
    (matrixL1Norm (standardHashTwoInt u * matAInvInt) <
        matrixL1Norm (standardHashTwoInt u) ∧
      ¬ matrixL1Norm (standardHashTwoInt u * matBInvInt) <
        matrixL1Norm (standardHashTwoInt u)) ∨
    (matrixL1Norm (standardHashTwoInt u * matBInvInt) <
        matrixL1Norm (standardHashTwoInt u) ∧
      ¬ matrixL1Norm (standardHashTwoInt u * matAInvInt) <
        matrixL1Norm (standardHashTwoInt u)) := by
  rw [standardHashTwoInt_eq_evalParamWord_two, matAInvInt_eq_matParamA_neg_two,
    matBInvInt_eq_matParamB_neg_two]
  exact matrixL1Norm_mul_inv_lt_xor_of_ne_nil hu

/-- Section 6 observation (lines 310–311): for the 3-generator cookie hash over `ℤ`, unique greedy
`L¹`-norm reduction fails! For
`W = cookieHashInt [true, true, true, true] = B³ C = [[2, 1], [13, 7]]`
(which has `matrixL1Norm W = 23`), multiplying on the right by **either** `C⁻¹`
(`matrixL1Norm (W * C⁻¹) = 8 < 23`) **or** `B⁻¹` (`matrixL1Norm (W * B⁻¹) = 9 < 23`) strictly
decreases `matrixL1Norm`. -/
theorem cookieHashInt_four_true_l1Norm_ambiguous_descent :
    matrixL1Norm (cookieHashInt [true, true, true, true] * matCInvInt) <
        matrixL1Norm (cookieHashInt [true, true, true, true]) ∧
      matrixL1Norm (cookieHashInt [true, true, true, true] * matBInvInt) <
        matrixL1Norm (cookieHashInt [true, true, true, true]) := by
  simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def, cookieStep_def,
    matrixL1Norm_def, matB_def, matC_def, matBInvInt_def, matCInvInt_def]

/-- Even for the single generator matrix `C = matC ℤ` (`matrixL1Norm (matC ℤ) = 5`), multiplying on
the right by either `C⁻¹` (`matrixL1Norm = 2 < 5`) or `B⁻¹` (`matrixL1Norm = 3 < 5`) strictly
decreases `matrixL1Norm`. -/
theorem matC_int_l1Norm_ambiguous_descent :
    matrixL1Norm (matC ℤ * matCInvInt) < matrixL1Norm (matC ℤ) ∧
      matrixL1Norm (matC ℤ * matBInvInt) < matrixL1Norm (matC ℤ) := by
  simp [matrixL1Norm_def, matC_def, matBInvInt_def, matCInvInt_def]

/-- Section 6 observation (lines 315–318) over `ℤ`: on any bit string `u` without three
consecutive ones (`¬ HasThreeConsecutiveOnes u`), the 3-generator cookie hash `cookieHashInt u`
coincides with the 2-generator hash `standardHashTwoInt u`. -/
theorem cookieHashInt_eq_standardHashTwoInt_of_not_hasThreeConsecutiveOnes
    {u : List Bool} (h : ¬ HasThreeConsecutiveOnes u) :
    cookieHashInt u = standardHashTwoInt u :=
  cookieHash_eq_standardCayleyHash_of_not_hasThreeConsecutiveOnes (matA ℤ) (matB ℤ) (matC ℤ) h

/-- Section 6 observation (lines 315–318) over `ZMod p`: on any bit string `u` without three
consecutive ones (`¬ HasThreeConsecutiveOnes u`), the 3-generator cookie hash `cookieHashMod p u`
(`H₂`) coincides with the 2-generator hash `standardHashTwoMod p u` (`H₁`). -/
theorem cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes
    (p : ℕ) {u : List Bool} (h : ¬ HasThreeConsecutiveOnes u) :
    cookieHashMod p u = standardHashTwoMod p u :=
  cookieHash_eq_standardCayleyHash_of_not_hasThreeConsecutiveOnes
    (matA (ZMod p)) (matB (ZMod p)) (matC (ZMod p)) h

/-- Section 6 security comparison (lines 315–318): any inverter `inv` that recovers exact length-`n`
preimages for the cookie hash `H₂ = cookieHashMod p` immediately recovers the exact preimage under
the 2-generator hash `H₁ = standardHashTwoMod p` for every cookie-free bit string `u` of length `n`
(`¬ HasThreeConsecutiveOnes u`). -/
theorem standardHashTwoMod_preimage_of_cookieHashMod_exact_inverter
    (p n : ℕ) (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool)
    (hinv : ∀ v : List Bool, v.length = n → inv (cookieHashMod p v) = v)
    {u : List Bool} (hlen : u.length = n) (hno : ¬ HasThreeConsecutiveOnes u) :
    inv (standardHashTwoMod p u) = u ∧
      standardHashTwoMod p (inv (standardHashTwoMod p u)) = standardHashTwoMod p u := by
  have heq : cookieHashMod p u = standardHashTwoMod p u :=
    cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes p hno
  have hrec : inv (standardHashTwoMod p u) = u := by
    rw [← heq]
    exact hinv u hlen
  exact ⟨hrec, congrArg (standardHashTwoMod p) hrec⟩

/-- Section 6 security comparison (lines 315–318), functional preimage version: if `inv` finds
valid `H₂ = cookieHashMod p` preimages for length-`n` inputs, then for every cookie-free bit string
`u` of length `n` whose candidate preimage `inv (standardHashTwoMod p u)` is also cookie-free,
`inv (standardHashTwoMod p u)` is a valid `H₁ = standardHashTwoMod p` preimage of
`standardHashTwoMod p u`. -/
theorem standardHashTwoMod_preimage_of_cookieHashMod_preimage_finder
    (p n : ℕ) (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool)
    (hinv : ∀ v : List Bool, v.length = n →
      cookieHashMod p (inv (cookieHashMod p v)) = cookieHashMod p v)
    {u : List Bool} (hlen : u.length = n) (hno : ¬ HasThreeConsecutiveOnes u)
    (hno_inv : ¬ HasThreeConsecutiveOnes (inv (standardHashTwoMod p u))) :
    standardHashTwoMod p (inv (standardHashTwoMod p u)) = standardHashTwoMod p u := by
  have heq_u : cookieHashMod p u = standardHashTwoMod p u :=
    cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes p hno
  have heq_inv :
      cookieHashMod p (inv (standardHashTwoMod p u)) =
        standardHashTwoMod p (inv (standardHashTwoMod p u)) :=
    cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes p hno_inv
  have hfind := hinv u hlen
  rw [heq_u] at hfind
  rw [← heq_inv, hfind]

/-- Section 6 security comparison (lines 315–318) below the Fibonacci collision threshold:
whenever `Nat.fib (2 * n + 1) < p`, any length-preserving preimage finder `inv` for
`H₂ = cookieHashMod p` on length-`n` bit strings automatically recovers the exact preimage
`inv (standardHashTwoMod p u) = u` for every cookie-free bit string `u` of length `n`, without any
extra cookie-free hypothesis on the output of `inv`. -/
theorem standardHashTwoMod_preimage_of_cookieHashMod_finder_of_fib_lt
    (p n : ℕ) (hp : Nat.fib (2 * n + 1) < p)
    (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool)
    (hinv : ∀ v : List Bool, v.length = n →
      (inv (cookieHashMod p v)).length = n ∧
        cookieHashMod p (inv (cookieHashMod p v)) = cookieHashMod p v)
    {u : List Bool} (hlen : u.length = n) (hno : ¬ HasThreeConsecutiveOnes u) :
    inv (standardHashTwoMod p u) = u ∧
      standardHashTwoMod p (inv (standardHashTwoMod p u)) = standardHashTwoMod p u := by
  have heq : cookieHashMod p u = standardHashTwoMod p u :=
    cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes p hno
  obtain ⟨hinv_len, hinv_eq⟩ := hinv u hlen
  have hrec : inv (standardHashTwoMod p u) = u := by
    by_contra hne
    have hneq : inv (cookieHashMod p u) ≠ u := by rwa [heq]
    have hcoll := cookieHashMod_ne_of_fib_lt hneq
      (by rw [hinv_len]; exact hp) (by rw [hlen]; exact hp)
    exact hcoll hinv_eq
  exact ⟨hrec, congrArg (standardHashTwoMod p) hrec⟩

/-- Over `ℤ`, no bit string `v` satisfies `cookieHashInt v = standardHashTwoInt [true, true, true,
true]` (`B⁴`): `evalCookieWord_int_injective` forces `cookieWord v = [.B, .B, .B, .B]` and hence
`v = [true, true, true, true]`, contradicting `cookieWord [true, true, true, true]`. -/
theorem cookieHashInt_ne_standardHashTwoInt_four_true (v : List Bool) :
    cookieHashInt v ≠ standardHashTwoInt [true, true, true, true] := by
  intro h
  have hcw : cookieWord v = [.B, .B, .B, .B] := evalCookieWord_int_injective <| by
    rw [← cookieHashInt_def, h, standardHashTwoInt_eq,
      standardCayleyHash_eq_evalCookieWord (matA ℤ) (matB ℤ) (matC ℤ)]; rfl
  have hv : v = [true, true, true, true] := by simpa using congrArg (List.map CookieGen.toBit) hcw
  subst hv; simp [cookieWord_def, CookieState.initial_def, cookieStep_def] at hcw

private def allBits4 : List (List Bool) :=
  [false, true].flatMap fun b0 => [false, true].flatMap fun b1 =>
    [false, true].flatMap fun b2 => [false, true].map fun b3 => [b0, b1, b2, b3]

private lemma mem_allBits4_iff (v : List Bool) : v ∈ allBits4 ↔ v.length = 4 := by
  constructor
  · intro hv; simp only [allBits4, List.mem_flatMap, List.mem_map] at hv
    rcases hv with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
  · intro hv; rcases v with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hv
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private def exactInvMod37 (M : Matrix (Fin 2) (Fin 2) (ZMod 37)) : List Bool :=
  (allBits4.find? (fun v => decide (cookieHashMod 37 v = M))).getD []

private lemma exactInvMod37_cookieHashMod (v : List Bool) (hv : v.length = 4) :
    exactInvMod37 (cookieHashMod 37 v) = v := by
  dsimp only [exactInvMod37]
  cases h : allBits4.find? (fun w => decide (cookieHashMod 37 w = cookieHashMod 37 v)) with
  | none =>
    have hfalse := List.find?_eq_none.mp h v ((mem_allBits4_iff v).mpr hv); simp at hfalse
  | some w =>
    simp only [Option.getD_some]
    have hw_len : w.length = 4 := (mem_allBits4_iff w).mp (List.mem_of_find?_eq_some h)
    have hmod : cookieHashMod 37 w = cookieHashMod 37 v := by simpa using List.find?_some h
    by_contra hne
    exact cookieHashMod_ne_of_fib_lt hne (by rw [hw_len]; decide) (by rw [hv]; decide) hmod

/-- Disproof of the unqualified Section 6 preimage reduction (`main.tex` lines 315–317):
at prime `p = 37` (`Nat.fib 9 = 34 < 37`) and `n = 4`, the exact `H₂`-inverter `exactInvMod37`
fails to produce an `H₁`-preimage for `u = [true, true, true, true]`. -/
theorem not_forall_standardHashTwoMod_preimage_of_cookieHashMod_exact_inverter :
    ¬ ∀ (p n : ℕ), Nat.Prime p →
      ∀ (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool),
        (∀ v : List Bool, v.length = n → inv (cookieHashMod p v) = v) →
        ∀ u : List Bool, u.length = n →
          standardHashTwoMod p (inv (standardHashTwoMod p u)) =
            standardHashTwoMod p u := by
  intro hall
  have hspec := hall 37 4 (by decide) exactInvMod37 exactInvMod37_cookieHashMod
    [true, true, true, true] rfl
  have hnone : allBits4.find? (fun w => decide
      (cookieHashMod 37 w = standardHashTwoMod 37 [true, true, true, true])) = none := by
    rw [List.find?_eq_none]; intro w hw hdec
    have hw_len : w.length = 4 := (mem_allBits4_iff w).mp hw
    have hmod : cookieHashMod 37 w = standardHashTwoMod 37 [true, true, true, true] := by
      simpa using hdec
    apply cookieHashInt_ne_standardHashTwoInt_four_true w; ext i j
    have hcast : ((cookieHashInt w i j : ℤ) : ZMod 37) =
        ((standardHashTwoInt [true, true, true, true] i j : ℤ) : ZMod 37) := by
      rw [← cookieHashMod_apply, ← standardHashTwoMod_apply, hmod]
    exact int_eq_of_nonneg_of_lt_of_cast_zmod_eq (cookieHashInt_entry_nonneg w i j)
      ((entry_le_maxMatrixEntry _ i j).trans_lt
        ((maxMatrixEntry_cookieHashInt_le_fib w).trans_lt (by rw [hw_len]; decide)))
      (standardHashTwoInt_entry_nonneg _ i j)
      ((entry_le_maxMatrixEntry _ i j).trans_lt
        ((maxMatrixEntry_standardHashTwoInt_le_pell _).trans_lt (by decide))) hcast
  have hnil : exactInvMod37 (standardHashTwoMod 37 [true, true, true, true]) = [] := by
    rw [exactInvMod37, hnone]; rfl
  rw [hnil] at hspec
  have h10 := congrFun (congrFun hspec 1) 0
  rw [standardHashTwoMod_apply, standardHashTwoMod_apply] at h10
  have hval0 : standardHashTwoInt [] 1 0 = 0 := by simp
  have hval : standardHashTwoInt [true, true, true, true] 1 0 = 8 := by
    simp [standardCayleyHash_def, matB_def, mul_apply_fin2]
  rw [hval0, hval] at h10; exact absurd h10 (by decide)

private def collidingFinderMod3 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : List Bool :=
  if M = cookieHashMod 3 [false, false, true, true] then [true, true, true, true]
  else (allBits4.find? (fun v => decide (cookieHashMod 3 v = M))).getD [false, false, false, false]

private lemma not_hasThreeConsecutiveOnes_fftt :
    ¬ HasThreeConsecutiveOnes [false, false, true, true] := by
  rw [HasThreeConsecutiveOnes_def]; rintro ⟨l₁, l₂, heq⟩
  cases l₁ with
  | nil => simp at heq
  | cons _ l₁ => cases l₁ with
    | nil => simp at heq
    | cons _ _ => have := congrArg List.length heq; simp at this; omega

/-- Disproof of the Section 6 preimage-finder reduction without `hno_inv` or collision-freeness:
at prime `p = 3` and `n = 4`, `cookieHashMod 3 [true, true, true, true] = cookieHashMod 3 u` for
cookie-free `u = [false, false, true, true]`, while their `standardHashTwoMod 3` images differ. -/
theorem not_forall_standardHashTwoMod_preimage_of_cookieHashMod_finder_without_hno_inv :
    ¬ ∀ (p n : ℕ), Nat.Prime p →
      ∀ (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool),
        (∀ v : List Bool, v.length = n →
          (inv (cookieHashMod p v)).length = n ∧
          cookieHashMod p (inv (cookieHashMod p v)) = cookieHashMod p v) →
        ∀ u : List Bool, u.length = n → ¬ HasThreeConsecutiveOnes u →
          standardHashTwoMod p (inv (standardHashTwoMod p u)) =
            standardHashTwoMod p u := by
  intro hall
  have hcoll : cookieHashMod 3 [true, true, true, true] =
      cookieHashMod 3 [false, false, true, true] := by
    have h1 : cookieHashInt [true, true, true, true] = Matrix.of ![![2, 1], ![13, 7]] := by
      apply ext_fin2 <;> simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def,
        cookieStep_def, matB_def, matC_def, mul_apply_fin2]
    have h2 : cookieHashInt [false, false, true, true] = Matrix.of ![![17, 4], ![4, 1]] := by
      apply ext_fin2 <;> simp [cookieHashInt_def, cookieWord_def, CookieState.initial_def,
        cookieStep_def, matA_def, matB_def, mul_apply_fin2]
    ext i j; rw [cookieHashMod_apply, cookieHashMod_apply, h1, h2]
    fin_cases i <;> fin_cases j <;> decide
  have hfinder : ∀ v : List Bool, v.length = 4 →
      (collidingFinderMod3 (cookieHashMod 3 v)).length = 4 ∧
      cookieHashMod 3 (collidingFinderMod3 (cookieHashMod 3 v)) = cookieHashMod 3 v := by
    intro v hv; dsimp only [collidingFinderMod3]; split_ifs with heq
    · exact ⟨rfl, hcoll.trans heq.symm⟩
    · cases h : allBits4.find? (fun w => decide (cookieHashMod 3 w = cookieHashMod 3 v)) with
      | none =>
        have hfalse := List.find?_eq_none.mp h v ((mem_allBits4_iff v).mpr hv); simp at hfalse
      | some w =>
        exact ⟨(mem_allBits4_iff w).mp (List.mem_of_find?_eq_some h),
          by simpa using List.find?_some h⟩
  have hspec := hall 3 4 (by decide) collidingFinderMod3 hfinder
    [false, false, true, true] rfl not_hasThreeConsecutiveOnes_fftt
  have heq_u : standardHashTwoMod 3 [false, false, true, true] =
      cookieHashMod 3 [false, false, true, true] :=
    (cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes 3
      not_hasThreeConsecutiveOnes_fftt).symm
  rw [heq_u] at hspec; simp only [collidingFinderMod3, ↓reduceIte] at hspec
  have h00 := congrFun (congrFun hspec 0) 0
  rw [standardHashTwoMod_apply, ← heq_u, standardHashTwoMod_apply] at h00
  have hL : standardHashTwoInt [true, true, true, true] 0 0 = 1 := by
    simp [standardCayleyHash_def, matB_def, mul_apply_fin2]
  have hR : standardHashTwoInt [false, false, true, true] 0 0 = 17 := by
    simp [standardCayleyHash_def, matA_def, matB_def, mul_apply_fin2]
  rw [hL, hR] at h00; exact absurd h00 (by decide)

/-- Joint-hypothesis non-vacuity witness for all three repaired Section 6 preimage-reduction
theorems (`p = 37`, `n = 4`, `inv = exactInvMod37`, `u = [false, false, true, true]`). -/
theorem standardHashTwoMod_preimage_reduction_witness :
    ∃ (p n : ℕ) (inv : Matrix (Fin 2) (Fin 2) (ZMod p) → List Bool) (u : List Bool),
      Nat.Prime p ∧ Nat.fib (2 * n + 1) < p ∧ u.length = n ∧ ¬ HasThreeConsecutiveOnes u ∧
      (∀ v : List Bool, v.length = n → inv (cookieHashMod p v) = v) ∧
      (∀ v : List Bool, v.length = n →
        (inv (cookieHashMod p v)).length = n ∧
        cookieHashMod p (inv (cookieHashMod p v)) = cookieHashMod p v) ∧
      ¬ HasThreeConsecutiveOnes (inv (standardHashTwoMod p u)) := by
  refine ⟨37, 4, exactInvMod37, [false, false, true, true], by decide, by decide, rfl,
    not_hasThreeConsecutiveOnes_fftt, exactInvMod37_cookieHashMod, ?_, ?_⟩
  · intro v hv; rw [exactInvMod37_cookieHashMod v hv]; exact ⟨hv, rfl⟩
  · rw [← cookieHashMod_eq_standardHashTwoMod_of_not_hasThreeConsecutiveOnes 37
      not_hasThreeConsecutiveOnes_fftt, exactInvMod37_cookieHashMod _ rfl]
    exact not_hasThreeConsecutiveOnes_fftt

end Papers.arxiv_2402_04943

end
