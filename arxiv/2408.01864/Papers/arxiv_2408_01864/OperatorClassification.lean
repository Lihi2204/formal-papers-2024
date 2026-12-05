module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_01864.Defs

/-!
# Classification of Translation-Invariant Involutive Affine Operators

This module formalizes the uniqueness characterization of the parabolic operators $L'$ and $L''$
from Cristian Cobeli, Aaditya Raghavan, and Alexandru Zaharescu, *On the central ball in a
translation invariant involutive field* (`arXiv:2408.01864`, Section 1), under standard Lean
axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».horizAffine_diagTransInv_involutive_eq`: characterization of
  diagonal-translation-invariant horizontal affine involutions $T(x, y) = (a x + b y + c, y)$.
- `Papers.«arxiv-2408.01864».vertAffine_diagTransInv_involutive_eq`: characterization of
  diagonal-translation-invariant vertical affine involutions $T(x, y) = (x, a x + b y + c)$.

## Source correspondence
- `arXiv:2408.01864`, Section 1 (uniqueness of $L', L''$).
-/

public section

namespace Papers.arxiv_2408_01864

/-- A horizontal componentwise-affine map $T(x, y) = (a x + b y + c, y)$ on $\mathbb{Z}^2$ that is
invariant under diagonal translations $(x, y) \mapsto (x + t, y + t)$ and is an involution must be
either the identity ($a = 1, b = 0, c = 0$) or a horizontal parabolic reflection
$T(x, y) = (-x + 2y + c, y)$ ($a = -1, b = 2$). Setting the minimal positive shift $c = 1$ yields
uniquely `parabolicLeft`. -/
theorem horizAffine_diagTransInv_involutive_eq {a b c : ℤ}
    (htrans : ∀ x y t : ℤ, a * (x + t) + b * (y + t) + c = (a * x + b * y + c) + t)
    (hinv : ∀ x y : ℤ, a * (a * x + b * y + c) + b * y + c = x) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = -1 ∧ b = 2) := by
  have hab : a + b = 1 := by
    have h := htrans 0 0 1
    linarith
  have ha2 : a * a = 1 := by
    have h0 := hinv 0 0
    have h1 := hinv 1 0
    linarith
  have hrc : a = 1 ∨ a = -1 := by
    have hfac : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; omega
    · right; omega
  rcases hrc with rfl | rfl
  · left
    have h0 := hinv 0 0
    refine ⟨rfl, by omega, by omega⟩
  · right
    refine ⟨rfl, by omega⟩

/-- A vertical componentwise-affine map $T(x, y) = (x, a x + b y + c)$ on $\mathbb{Z}^2$ that is
invariant under diagonal translations $(x, y) \mapsto (x + t, y + t)$ and is an involution must be
either the identity ($a = 0, b = 1, c = 0$) or a vertical parabolic reflection
$T(x, y) = (x, 2x - y + c)$ ($a = 2, b = -1$). Setting the minimal positive shift $c = 1$ yields
uniquely `parabolicRight`. -/
theorem vertAffine_diagTransInv_involutive_eq {a b c : ℤ}
    (htrans : ∀ x y t : ℤ, a * (x + t) + b * (y + t) + c = (a * x + b * y + c) + t)
    (hinv : ∀ x y : ℤ, a * x + b * (a * x + b * y + c) + c = y) :
    (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = -1) := by
  have hab : a + b = 1 := by
    have h := htrans 0 0 1
    linarith
  have hb2 : b * b = 1 := by
    have h0 := hinv 0 0
    have h1 := hinv 0 1
    linarith
  have hrc : b = 1 ∨ b = -1 := by
    have hfac : (b - 1) * (b + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; omega
    · right; omega
  rcases hrc with rfl | rfl
  · left
    have h0 := hinv 0 0
    refine ⟨by omega, rfl, by omega⟩
  · right
    refine ⟨by omega, rfl⟩

end Papers.arxiv_2408_01864
