module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.Domains

/-!
# Canonical Matrix Models for Five-Dimensional Noncommutative Heisenberg Algebras

This module formalizes the sixteen canonical $4 \times 4$ complex congruence representatives,
their quadratic matrix-pencil polynomial evaluations, and the fifteen nonzero isomorphism-family
models together with their derivation-algebra dimension formulas from Ivan Kaygorodov and
Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra
(2023) (`arXiv:2406.07557v1`).

## Main declarations

* `Papers.«arxiv-2406.07557».matH00` .. `Papers.«arxiv-2406.07557».matH15`: the sixteen canonical
  $4 \times 4$ complex matrices under congruence, with `@[simp, grind =]` entry and pencil
  evaluation lemmas.
* `Papers.«arxiv-2406.07557».Heisenberg5Model`,
  `Papers.«arxiv-2406.07557».Heisenberg5Model.IsCanonical`,
  `Papers.«arxiv-2406.07557».Heisenberg5Model.toMatrix`,
  `Papers.«arxiv-2406.07557».thetaParam`,
  `Papers.«arxiv-2406.07557».Heisenberg5Model.derivationDim`: enumeration of the fifteen nonzero
  five-dimensional noncommutative Heisenberg algebra families, canonical parameter conditions,
  associated $4 \times 4$ structure matrices, and closed-form derivation dimensions.

## Source correspondence

* `main.tex`, lines 263–483 (`The algebraic classification of
  five-dimensional noncommutative Heisenberg algebras`, canonical $4 \times 4$ matrices and
  Theorem 1).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open scoped Matrix

/-! ### Sixteen Canonical $4 \times 4$ Matrices Under Congruence -/

/-- Canonical zero $4 \times 4$ complex matrix. -/
def matH00 : Matrix (Fin 4) (Fin 4) ℂ := 0
lemma matH00_def : matH00 = 0 := rfl
@[simp, grind =] lemma matH00_eq_zero : matH00 = 0 := rfl
lemma matH00_apply (i j : Fin 4) : matH00 i j = 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{01}$: $e_1 e_1 = e_5$. -/
def matH01 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
lemma matH01_def : matH01 = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl
@[simp, grind =] lemma matH01_apply (i j : Fin 4) :
    matH01 i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{02}$:
$e_1 e_2 = -e_5$, $e_2 e_1 = e_5$, $e_2 e_2 = e_5$. -/
def matH02 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if i = 0 ∧ j = 1 then -1 else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
lemma matH02_def : matH02 = Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 := rfl
@[simp, grind =] lemma matH02_apply (i j : Fin 4) : matH02 i j =
    if i = 0 ∧ j = 1 then -1 else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{03}^\lambda$:
$e_1 e_2 = e_5$, $e_2 e_1 = \lambda e_5$. -/
def matH03 (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then lam else 0
lemma matH03_def (lam : ℂ) : matH03 lam =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then lam else 0 := rfl
@[simp, grind =] lemma matH03_apply (lam : ℂ) (i j : Fin 4) :
    matH03 lam i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then lam else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{04}$:
$e_1 e_1 = e_5$, $e_2 e_3 = -e_5$, $e_3 e_2 = e_5$, $e_3 e_3 = e_5$. -/
def matH04 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if i = 1 ∧ j = 2 then -1 else if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
lemma matH04_def : matH04 = Matrix.of fun i j ↦
    if i = 1 ∧ j = 2 then -1
    else if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 := rfl
@[simp, grind =] lemma matH04_apply (i j : Fin 4) : matH04 i j =
    if i = 1 ∧ j = 2 then -1
    else if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{05}^\lambda$:
$e_1 e_1 = e_5$, $e_2 e_3 = e_5$, $e_3 e_2 = \lambda e_5$. -/
def matH05 (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else if i = 2 ∧ j = 1 then lam else 0
lemma matH05_def (lam : ℂ) : matH05 lam = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else if i = 2 ∧ j = 1 then lam else 0 := rfl
@[simp, grind =] lemma matH05_apply (lam : ℂ) (i j : Fin 4) : matH05 lam i j =
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else if i = 2 ∧ j = 1 then lam else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{06}$: $e_1 e_2 = e_5$, $e_2 e_3 = e_5$. -/
def matH06 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
lemma matH06_def :
    matH06 = Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl
@[simp, grind =] lemma matH06_apply (i j : Fin 4) :
    matH06 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{07}$:
$e_1 e_3 = e_5$, $e_2 e_2 = -e_5$, $e_2 e_3 = -e_5$, $e_3 e_1 = e_5$, $e_3 e_2 = e_5$. -/
def matH07 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
lemma matH07_def : matH07 = Matrix.of fun i j ↦
    if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl
@[simp, grind =] lemma matH07_apply (i j : Fin 4) : matH07 i j =
    if (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{08}$:
$e_1 e_4 = -e_5$, $e_2 e_3 = e_5$, $e_2 e_4 = e_5$, $e_3 e_2 = -e_5$, $e_3 e_3 = -e_5$,
$e_4 e_1 = e_5$, $e_4 e_2 = e_5$. -/
def matH08 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then -1
  else if (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0
lemma matH08_def : matH08 = Matrix.of fun i j ↦
  if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then -1
  else if (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 := rfl
@[simp, grind =] lemma matH08_apply (i j : Fin 4) : matH08 i j =
  if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then -1
  else if (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{09}^\lambda$:
$e_1 e_3 = e_5$, $e_2 e_4 = e_5$, $e_3 e_1 = \lambda e_5$, $e_3 e_2 = e_5$,
$e_4 e_2 = \lambda e_5$. -/
def matH09 (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) then 1
  else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then lam else 0
lemma matH09_def (lam : ℂ) : matH09 lam = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then lam else 0 := rfl
@[simp, grind =] lemma matH09_apply (lam : ℂ) (i j : Fin 4) : matH09 lam i j =
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then lam else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{10}$:
$e_1 e_1 = e_5$, $e_2 e_3 = e_5$, $e_3 e_4 = e_5$. -/
def matH10 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0
lemma matH10_def : matH10 = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl
@[simp, grind =] lemma matH10_apply (i j : Fin 4) : matH10 i j =
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{11}$:
$e_1 e_1 = e_5$, $e_2 e_4 = e_5$, $e_3 e_3 = -e_5$, $e_3 e_4 = -e_5$, $e_4 e_2 = e_5$,
$e_4 e_3 = e_5$. -/
def matH11 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0
lemma matH11_def : matH11 = Matrix.of fun i j ↦
  if (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0 := rfl
@[simp, grind =] lemma matH11_apply (i j : Fin 4) : matH11 i j =
  if (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{12}$:
$e_1 e_2 = -e_5$, $e_2 e_1 = e_5$, $e_2 e_2 = e_5$, $e_3 e_4 = -e_5$, $e_4 e_3 = e_5$,
$e_4 e_4 = e_5$. -/
def matH12 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0
lemma matH12_def : matH12 = Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0 := rfl
@[simp, grind =] lemma matH12_apply (i j : Fin 4) : matH12 i j =
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1
  else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1 else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{13}^{\lambda;\mu}$:
$e_1 e_2 = e_5$, $e_2 e_1 = \mu e_5$, $e_3 e_4 = e_5$, $e_4 e_3 = \lambda e_5$. -/
def matH13 (lam mu : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
  else if i = 1 ∧ j = 0 then mu else if i = 3 ∧ j = 2 then lam else 0
lemma matH13_def (lam mu : ℂ) : matH13 lam mu = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 1 ∧ j = 0 then mu else if i = 3 ∧ j = 2 then lam else 0 := rfl
@[simp, grind =] lemma matH13_apply (lam mu : ℂ) (i j : Fin 4) : matH13 lam mu i j =
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
    else if i = 1 ∧ j = 0 then mu else if i = 3 ∧ j = 2 then lam else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{14}^\lambda$:
$e_1 e_2 = e_5$, $e_2 e_1 = \lambda e_5$, $e_3 e_4 = -e_5$, $e_4 e_3 = e_5$, $e_4 e_4 = e_5$. -/
def matH14 (lam : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  if i = 2 ∧ j = 3 then -1
  else if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
  else if i = 1 ∧ j = 0 then lam else 0
lemma matH14_def (lam : ℂ) : matH14 lam = Matrix.of fun i j ↦
    if i = 2 ∧ j = 3 then -1
    else if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
    else if i = 1 ∧ j = 0 then lam else 0 := rfl
@[simp, grind =] lemma matH14_apply (lam : ℂ) (i j : Fin 4) : matH14 lam i j =
    if i = 2 ∧ j = 3 then -1
    else if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
    else if i = 1 ∧ j = 0 then lam else 0 := rfl

/-- Canonical $4 \times 4$ matrix for $\mathfrak{H}_{15}$:
$e_1 e_2 = e_5$, $e_2 e_3 = e_5$, $e_3 e_4 = e_5$. -/
def matH15 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0
lemma matH15_def : matH15 = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl
@[simp, grind =] lemma matH15_apply (i j : Fin 4) :
    matH15 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-! ### Matrix-Pencil Polynomial Evaluations on Canonical Models -/

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

@[simp, grind =] lemma matrixPencilPoly_matH08 :
    matrixPencilPoly matH08 = pencilQuadFactor (-1) ^ 2 := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH08_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one, map_neg]; ring
@[simp, grind =] lemma matrixPencilPoly_matH09 (lam : ℂ) :
    matrixPencilPoly (matH09 lam) = pencilQuadFactor lam ^ 2 := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH09_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one]; ring
@[simp, grind =] lemma matrixPencilPoly_matH11 :
    matrixPencilPoly matH11 = pencilQuadFactor 1 ^ 2 := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH11_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one, map_neg]; ring
@[simp, grind =] lemma matrixPencilPoly_matH12 :
    matrixPencilPoly matH12 = pencilQuadFactor (-1) * pencilQuadFactor (-1) := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH12_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one, map_neg]; ring
@[simp, grind =] lemma matrixPencilPoly_matH13 (lam mu : ℂ) :
    matrixPencilPoly (matH13 lam mu) = pencilQuadFactor lam * pencilQuadFactor mu := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH13_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one]; ring
@[simp, grind =] lemma matrixPencilPoly_matH14 (lam : ℂ) :
    matrixPencilPoly (matH14 lam) = pencilQuadFactor lam * pencilQuadFactor (-1) := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH14_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one, map_neg]; ring
@[simp, grind =] lemma matrixPencilPoly_matH15 :
    matrixPencilPoly matH15 = pencilQuadFactor 0 * pencilQuadFactor 0 := by
  rw [matrixPencilPoly_def, det_fin_four, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, matH15_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_true,
    or_false, ↓reduceIte, map_zero, map_one]; ring

/-! ### Nonzero Model Enumeration, Canonical Domain, and Derivation Dimensions -/

/-- Enumeration of the fifteen isomorphism families $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$ of
nonzero five-dimensional complex noncommutative Heisenberg algebras (equivalently, nonzero
$4 \times 4$ complex matrices up to congruence, or nonzero four-dimensional anticommutative
$3$-ary algebras). -/
inductive Heisenberg5Model : Type
  /-- Model $\mathfrak{H}_{01}$: $e_1 e_1 = e_5$. -/
  | h01 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{02}$: $e_1 e_2 = -e_5$, $e_2 e_1 = e_5$, $e_2 e_2 = e_5$. -/
  | h02 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{03}^\lambda$: $e_1 e_2 = e_5$, $e_2 e_1 = \lambda e_5$. -/
  | h03 (lam : ℂ) : Heisenberg5Model
  /-- Model $\mathfrak{H}_{04}$: $e_1 e_1 = e_5$, $e_2 e_3 = -e_5$, $e_3 e_2 = e_5$,
  $e_3 e_3 = e_5$. -/
  | h04 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{05}^\lambda$: $e_1 e_1 = e_5$, $e_2 e_3 = e_5$,
  $e_3 e_2 = \lambda e_5$. -/
  | h05 (lam : ℂ) : Heisenberg5Model
  /-- Model $\mathfrak{H}_{06}$: $e_1 e_2 = e_5$, $e_2 e_3 = e_5$. -/
  | h06 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{07}$: $e_1 e_3 = e_5$, $e_2 e_2 = -e_5$, $e_2 e_3 = -e_5$,
  $e_3 e_1 = e_5$, $e_3 e_2 = e_5$. -/
  | h07 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{08}$: $e_1 e_4 = -e_5$, $e_2 e_3 = e_5$, $e_2 e_4 = e_5$,
  $e_3 e_2 = -e_5$, $e_3 e_3 = -e_5$, $e_4 e_1 = e_5$, $e_4 e_2 = e_5$. -/
  | h08 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{09}^\lambda$: $e_1 e_3 = e_5$, $e_2 e_4 = e_5$, $e_3 e_1 = \lambda e_5$,
  $e_3 e_2 = e_5$, $e_4 e_2 = \lambda e_5$. -/
  | h09 (lam : ℂ) : Heisenberg5Model
  /-- Model $\mathfrak{H}_{10}$: $e_1 e_1 = e_5$, $e_2 e_3 = e_5$, $e_3 e_4 = e_5$. -/
  | h10 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{11}$: $e_1 e_1 = e_5$, $e_2 e_4 = e_5$, $e_3 e_3 = -e_5$,
  $e_3 e_4 = -e_5$, $e_4 e_2 = e_5$, $e_4 e_3 = e_5$. -/
  | h11 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{12}$: $e_1 e_2 = -e_5$, $e_2 e_1 = e_5$, $e_2 e_2 = e_5$,
  $e_3 e_4 = -e_5$, $e_4 e_3 = e_5$, $e_4 e_4 = e_5$. -/
  | h12 : Heisenberg5Model
  /-- Model $\mathfrak{H}_{13}^{\lambda;\mu}$: $e_1 e_2 = e_5$, $e_2 e_1 = \mu e_5$,
  $e_3 e_4 = e_5$, $e_4 e_3 = \lambda e_5$. -/
  | h13 (lam mu : ℂ) : Heisenberg5Model
  /-- Model $\mathfrak{H}_{14}^\lambda$: $e_1 e_2 = e_5$, $e_2 e_1 = \lambda e_5$,
  $e_3 e_4 = -e_5$, $e_4 e_3 = e_5$, $e_4 e_4 = e_5$. -/
  | h14 (lam : ℂ) : Heisenberg5Model
  /-- Model $\mathfrak{H}_{15}$: $e_1 e_2 = e_5$, $e_2 e_3 = e_5$, $e_3 e_4 = e_5$. -/
  | h15 : Heisenberg5Model

/-- Default canonical witness $\mathfrak{H}_{01}$. -/
instance : Inhabited Heisenberg5Model := ⟨.h01⟩

namespace Heisenberg5Model

/-- Canonical parameter-domain predicate selecting a unique representative from each isomorphism
class of nonzero five-dimensional complex noncommutative Heisenberg algebras. -/
def IsCanonical : Heisenberg5Model → Prop
  | .h01 | .h02 | .h04 | .h06 | .h07 | .h08 | .h10 | .h11 | .h12 | .h15 => True
  | .h03 lam | .h05 lam | .h14 lam => inClosedUnitHalfDisk lam
  | .h09 lam => inClosedUnitHalfDisk lam ∧ lam ≠ -1 ∧ lam ≠ 0
  | .h13 lam mu => inClosedUnitHalfDisk lam ∧ inClosedUnitHalfDisk mu ∧ inRightHalfPlane (lam - mu)

@[simp, grind .] lemma isCanonical_h01 : h01.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h02 : h02.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h04 : h04.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h06 : h06.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h07 : h07.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h08 : h08.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h10 : h10.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h11 : h11.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h12 : h12.IsCanonical := trivial
@[simp, grind .] lemma isCanonical_h15 : h15.IsCanonical := trivial
@[simp, grind =] lemma isCanonical_h03 (lam : ℂ) :
    (h03 lam).IsCanonical ↔ inClosedUnitHalfDisk lam := Iff.rfl
@[simp, grind =] lemma isCanonical_h05 (lam : ℂ) :
    (h05 lam).IsCanonical ↔ inClosedUnitHalfDisk lam := Iff.rfl
@[simp, grind =] lemma isCanonical_h09 (lam : ℂ) :
    (h09 lam).IsCanonical ↔ inClosedUnitHalfDisk lam ∧ lam ≠ -1 ∧ lam ≠ 0 := Iff.rfl
@[simp, grind =] lemma isCanonical_h13 (lam mu : ℂ) :
    (h13 lam mu).IsCanonical ↔
      inClosedUnitHalfDisk lam ∧ inClosedUnitHalfDisk mu ∧ inRightHalfPlane (lam - mu) := Iff.rfl
@[simp, grind =] lemma isCanonical_h14 (lam : ℂ) :
    (h14 lam).IsCanonical ↔ inClosedUnitHalfDisk lam := Iff.rfl

/-- The canonical $4 \times 4$ complex structure matrix attached to each model in
`Heisenberg5Model`. -/
def toMatrix : Heisenberg5Model → Matrix (Fin 4) (Fin 4) ℂ
  | .h01 => matH01
  | .h02 => matH02
  | .h03 lam => matH03 lam
  | .h04 => matH04
  | .h05 lam => matH05 lam
  | .h06 => matH06
  | .h07 => matH07
  | .h08 => matH08
  | .h09 lam => matH09 lam
  | .h10 => matH10
  | .h11 => matH11
  | .h12 => matH12
  | .h13 lam mu => matH13 lam mu
  | .h14 lam => matH14 lam
  | .h15 => matH15

@[simp, grind =] lemma toMatrix_h01 : h01.toMatrix = matH01 := rfl
@[simp, grind =] lemma toMatrix_h02 : h02.toMatrix = matH02 := rfl
@[simp, grind =] lemma toMatrix_h03 (lam : ℂ) : (h03 lam).toMatrix = matH03 lam := rfl
@[simp, grind =] lemma toMatrix_h04 : h04.toMatrix = matH04 := rfl
@[simp, grind =] lemma toMatrix_h05 (lam : ℂ) : (h05 lam).toMatrix = matH05 lam := rfl
@[simp, grind =] lemma toMatrix_h06 : h06.toMatrix = matH06 := rfl
@[simp, grind =] lemma toMatrix_h07 : h07.toMatrix = matH07 := rfl
@[simp, grind =] lemma toMatrix_h08 : h08.toMatrix = matH08 := rfl
@[simp, grind =] lemma toMatrix_h09 (lam : ℂ) : (h09 lam).toMatrix = matH09 lam := rfl
@[simp, grind =] lemma toMatrix_h10 : h10.toMatrix = matH10 := rfl
@[simp, grind =] lemma toMatrix_h11 : h11.toMatrix = matH11 := rfl
@[simp, grind =] lemma toMatrix_h12 : h12.toMatrix = matH12 := rfl
@[simp, grind =] lemma toMatrix_h13 (lam mu : ℂ) : (h13 lam mu).toMatrix = matH13 lam mu := rfl
@[simp, grind =] lemma toMatrix_h14 (lam : ℂ) : (h14 lam).toMatrix = matH14 lam := rfl
@[simp, grind =] lemma toMatrix_h15 : h15.toMatrix = matH15 := rfl

private lemma matrix_ne_zero_of_entry_eq_one {M : Matrix (Fin 4) (Fin 4) ℂ} (i j : Fin 4)
    (h : M i j = 1) : M ≠ 0 := by intro h0; rw [h0] at h; exact zero_ne_one h

/-- Every model in `Heisenberg5Model` has a nonzero $4 \times 4$ structure matrix. -/
theorem toMatrix_ne_zero (m : Heisenberg5Model) : m.toMatrix ≠ 0 := by
  cases m with
  | h01 | h04 | h05 _ | h10 | h11 => exact matrix_ne_zero_of_entry_eq_one 0 0 (by simp)
  | h02 | h12 => exact matrix_ne_zero_of_entry_eq_one 1 0 (by simp)
  | h03 _ | h06 | h13 _ _ | h14 _ | h15 => exact matrix_ne_zero_of_entry_eq_one 0 1 (by simp)
  | h07 | h09 _ => exact matrix_ne_zero_of_entry_eq_one 0 2 (by simp)
  | h08 => exact matrix_ne_zero_of_entry_eq_one 1 2 (by simp)

end Heisenberg5Model

private lemma complex_one_ne_neg_one : (1 : ℂ) ≠ -1 := by norm_num
private lemma complex_neg_one_ne_one : (-1 : ℂ) ≠ 1 := by norm_num

/-- The parameter jump term
$\theta_{\lambda,\mu} = 2\delta_{\lambda,\mu} + 2\delta_{\lambda,-1}\delta_{\mu,-1} +
2\delta_{\lambda,1}\delta_{\mu,1} + 2\delta_{\lambda,-1} + 2\delta_{\mu,-1}$
controlling the derivation dimension $7 + \theta_{\lambda,\mu}$ of
$\mathfrak{H}_{13}^{\lambda;\mu}$. -/
noncomputable def thetaParam (lam mu : ℂ) : ℕ :=
  (if lam = mu then 2 else 0) + (if lam = -1 ∧ mu = -1 then 2 else 0) +
    (if lam = 1 ∧ mu = 1 then 2 else 0) + (if lam = -1 then 2 else 0) + (if mu = -1 then 2 else 0)

lemma thetaParam_def (lam mu : ℂ) :
    thetaParam lam mu =
      (if lam = mu then 2 else 0) + (if lam = -1 ∧ mu = -1 then 2 else 0) +
        (if lam = 1 ∧ mu = 1 then 2 else 0) + (if lam = -1 then 2 else 0) +
        (if mu = -1 then 2 else 0) := rfl

@[simp, grind =] lemma thetaParam_neg_one_neg_one : thetaParam (-1) (-1) = 8 := by
  norm_num [thetaParam_def]
@[simp, grind =] lemma thetaParam_one_one : thetaParam 1 1 = 4 := by norm_num [thetaParam_def]
/-- Along the diagonal $\lambda = \mu$ away from $\pm 1$, $\theta_{\lambda,\lambda} = 2$. -/
theorem thetaParam_diag_of_ne (lam : ℂ) (hneg : lam ≠ -1) (hone : lam ≠ 1) :
    thetaParam lam lam = 2 := by simp [thetaParam_def, hneg, hone]
/-- For $\lambda \neq -1$ and $\mu = -1$, $\theta_{\lambda,-1} = 2$. -/
theorem thetaParam_neg_one_right (lam : ℂ) (hneg : lam ≠ -1) :
    thetaParam lam (-1) = 2 := by simp [thetaParam_def, hneg, complex_neg_one_ne_one]
/-- For $\lambda = -1$ and $\mu \neq -1$, $\theta_{-1,\mu} = 2$. -/
theorem thetaParam_neg_one_left (mu : ℂ) (hneg : mu ≠ -1) :
    thetaParam (-1) mu = 2 := by simp [thetaParam_def, hneg, hneg.symm, complex_neg_one_ne_one]
/-- Away from $\lambda = -1$, $\mu = -1$, and $\mu = \lambda$, $\theta_{\lambda,\mu} = 0$. -/
theorem thetaParam_generic {lam mu : ℂ}
    (hlam : lam ≠ -1) (hmu : mu ≠ -1) (hne : mu ≠ lam) : thetaParam lam mu = 0 := by
  have h1 : ¬ (lam = 1 ∧ mu = 1) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  simp [thetaParam_def, hlam, hmu, hne.symm, h1]

namespace Heisenberg5Model

/-- Closed-form dimension $\dim_{\mathbb{C}} \mathfrak{Der}(\mathfrak{H})$ of the derivation
algebra of each model in `Heisenberg5Model`. -/
noncomputable def derivationDim : Heisenberg5Model → ℕ
  | .h01 => 17
  | .h02 => 14
  | .h03 lam => 14 + (if lam = -1 then 2 else 0)
  | .h04 => 10
  | .h05 lam => 10 + (if lam = 1 then 2 else 0) + (if lam = -1 then 2 else 0)
  | .h06 => 11
  | .h07 => 10
  | .h08 => 7
  | .h09 lam => 7 + (if lam = 1 then 2 else 0)
  | .h10 => 8
  | .h11 => 7
  | .h12 => 9
  | .h13 lam mu => 7 + thetaParam lam mu
  | .h14 lam => 7 + (if lam = -1 then 4 else 0)
  | .h15 => 7

@[simp, grind =] lemma derivationDim_h01 : h01.derivationDim = 17 := rfl
@[simp, grind =] lemma derivationDim_h02 : h02.derivationDim = 14 := rfl
@[simp, grind =] lemma derivationDim_h03 (lam : ℂ) :
    (h03 lam).derivationDim = 14 + (if lam = -1 then 2 else 0) := rfl
@[simp, grind =] lemma derivationDim_h04 : h04.derivationDim = 10 := rfl
@[simp, grind =] lemma derivationDim_h05 (lam : ℂ) :
    (h05 lam).derivationDim = 10 + (if lam = 1 then 2 else 0) + (if lam = -1 then 2 else 0) := rfl
@[simp, grind =] lemma derivationDim_h06 : h06.derivationDim = 11 := rfl
@[simp, grind =] lemma derivationDim_h07 : h07.derivationDim = 10 := rfl
@[simp, grind =] lemma derivationDim_h08 : h08.derivationDim = 7 := rfl
@[simp, grind =] lemma derivationDim_h09 (lam : ℂ) :
    (h09 lam).derivationDim = 7 + (if lam = 1 then 2 else 0) := rfl
@[simp, grind =] lemma derivationDim_h10 : h10.derivationDim = 8 := rfl
@[simp, grind =] lemma derivationDim_h11 : h11.derivationDim = 7 := rfl
@[simp, grind =] lemma derivationDim_h12 : h12.derivationDim = 9 := rfl
@[simp, grind =] lemma derivationDim_h13 (lam mu : ℂ) :
    (h13 lam mu).derivationDim = 7 + thetaParam lam mu := rfl
@[simp, grind =] lemma derivationDim_h14 (lam : ℂ) :
    (h14 lam).derivationDim = 7 + (if lam = -1 then 4 else 0) := rfl
@[simp, grind =] lemma derivationDim_h15 : h15.derivationDim = 7 := rfl

/-- Special-case derivation dimension for $\mathfrak{H}_{03}^{-1}$. -/
theorem derivationDim_h03_neg_one : (h03 (-1)).derivationDim = 16 := by simp
/-- Generic derivation dimension for $\mathfrak{H}_{03}^\lambda$ with $\lambda \neq -1$. -/
theorem derivationDim_h03_of_ne {lam : ℂ} (hlam : lam ≠ -1) :
    (h03 lam).derivationDim = 14 := by simp [hlam]
/-- Special-case derivation dimension for $\mathfrak{H}_{05}^1$. -/
theorem derivationDim_h05_one : (h05 1).derivationDim = 12 := by simp [complex_one_ne_neg_one]
/-- Special-case derivation dimension for $\mathfrak{H}_{05}^{-1}$. -/
theorem derivationDim_h05_neg_one : (h05 (-1)).derivationDim = 12 := by
  simp [complex_neg_one_ne_one]
/-- Generic derivation dimension for $\mathfrak{H}_{05}^\lambda$ with $\lambda \neq \pm 1$. -/
theorem derivationDim_h05_of_ne {lam : ℂ} (hone : lam ≠ 1) (hneg : lam ≠ -1) :
    (h05 lam).derivationDim = 10 := by simp [hone, hneg]
/-- Special-case derivation dimension for $\mathfrak{H}_{09}^1$. -/
theorem derivationDim_h09_one : (h09 1).derivationDim = 9 := by simp
/-- Generic derivation dimension for $\mathfrak{H}_{09}^\lambda$ with $\lambda \neq 1$. -/
theorem derivationDim_h09_of_ne {lam : ℂ} (hone : lam ≠ 1) :
    (h09 lam).derivationDim = 7 := by simp [hone]
/-- Special-case derivation dimension for the Heisenberg Lie algebra $\mathfrak{H}_{13}^{-1;-1}$. -/
theorem derivationDim_h13_neg_one_neg_one : (h13 (-1) (-1)).derivationDim = 15 := by simp
/-- Special-case derivation dimension for the symmetric algebra $\mathfrak{H}_{13}^{1;1}$. -/
theorem derivationDim_h13_one_one : (h13 1 1).derivationDim = 11 := by simp
/-- Special-case derivation dimension for $\mathfrak{H}_{13}^{\lambda;\lambda}$ with
$\lambda \neq \pm 1$. -/
theorem derivationDim_h13_diag {lam : ℂ} (hneg : lam ≠ -1) (hone : lam ≠ 1) :
    (h13 lam lam).derivationDim = 9 := by simp [thetaParam_diag_of_ne lam hneg hone]
/-- Special-case derivation dimension for $\mathfrak{H}_{13}^{\lambda;-1}$ with
$\lambda \neq -1$. -/
theorem derivationDim_h13_neg_one_right {lam : ℂ} (hneg : lam ≠ -1) :
    (h13 lam (-1)).derivationDim = 9 := by simp [thetaParam_neg_one_right lam hneg]
/-- Generic derivation dimension for $\mathfrak{H}_{13}^{\lambda;\mu}$ with $\lambda \neq -1$,
$\mu \neq -1$, and $\mu \neq \lambda$. -/
theorem derivationDim_h13_generic {lam mu : ℂ}
    (hlam : lam ≠ -1) (hmu : mu ≠ -1) (hne : mu ≠ lam) :
    (h13 lam mu).derivationDim = 7 := by simp [thetaParam_generic hlam hmu hne]
/-- Special-case derivation dimension for $\mathfrak{H}_{14}^{-1}$. -/
theorem derivationDim_h14_neg_one : (h14 (-1)).derivationDim = 11 := by simp
/-- Generic derivation dimension for $\mathfrak{H}_{14}^\lambda$ with $\lambda \neq -1$. -/
theorem derivationDim_h14_of_ne {lam : ℂ} (hneg : lam ≠ -1) :
    (h14 lam).derivationDim = 7 := by simp [hneg]

/-- Every nonzero five-dimensional noncommutative Heisenberg model has derivation dimension
between $7$ and $17$. -/
theorem derivationDim_bounds (m : Heisenberg5Model) :
    7 ≤ m.derivationDim ∧ m.derivationDim ≤ 17 := by
  cases m with
  | h01 | h02 | h04 | h06 | h07 | h08 | h10 | h11 | h12 | h15 => simp
  | h03 lam => simp only [derivationDim_h03]; split_ifs <;> omega
  | h05 lam =>
    by_cases h1 : lam = 1
    · subst h1; simp [complex_one_ne_neg_one]
    · simp only [derivationDim_h05, h1, ↓reduceIte]; split_ifs <;> omega
  | h09 lam => simp only [derivationDim_h09]; split_ifs <;> omega
  | h13 lam mu =>
    by_cases h1 : lam = -1
    · subst h1
      by_cases h2 : mu = -1
      · subst h2; simp
      · simp [thetaParam_neg_one_left mu h2]
    · by_cases h2 : mu = -1
      · subst h2; simp [thetaParam_neg_one_right lam h1]
      · by_cases h3 : mu = lam
        · subst h3
          by_cases h4 : mu = 1
          · subst h4; simp
          · simp [thetaParam_diag_of_ne mu h1 h4]
        · simp [thetaParam_generic h1 h2 h3]
  | h14 lam => simp only [derivationDim_h14]; split_ifs <;> omega

end Heisenberg5Model

end Papers.arxiv_2406_07557
