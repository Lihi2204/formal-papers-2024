module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2408_02428.TestMatrices

import Mathlib.Analysis.Matrix.Normed

/-!
# Generator Sets for General and Fixed-Pattern Sign-Regularity Preservers

Elementary generator sets for linear preservers of sign-regular and strictly sign-regular matrices
in the general (`m, n ≥ 2`, `max m n ≥ 3`) and fixed-sign-pattern (`m, n ≥ 2`) regimes:

* General sign-regularity generator set `srPreserverGen m n` (positive diagonal equivalences,
  negation, left exchange, right exchange, and transposition when `m = n`), its `Matrix.IsDiag`
  characterization, its square 4-generator reduction `srPreserverGenSquare n` showing that right
  exchange is redundant when `m = n`, transposition conjugation between `(m, n)` and `(n, m)`, and
  setwise invariance of `IsSignRegular`, `IsSignRegularOfOrder r`, `IsStrictlySignRegular`, and
  `IsStrictlySignRegularOfOrder r`.
* Fixed-sign-pattern generator set `srPatternPreserverGen m n` (positive diagonal equivalences,
  simultaneous two-sided exchange, and transposition when `m = n`), its `Matrix.IsDiag`
  characterization, transposition conjugation, and setwise invariance of `IsSignRegularWith ε`,
  `IsSignRegularOfOrderWith r ε`, `IsStrictlySignRegularWith ε`, and
  `IsStrictlySignRegularOfOrderWith r ε`.
* Closure-based reduction from strict sign-regularity preservers to sign-regularity preservers via
  the order-`r` Gantmacher–Krein density theorem and the closure preserver lemma.

## Main declarations

* `srPreserverGen`, `mem_srPreserverGen_iff`, `mem_srPreserverGen_iff_isDiag`,
  `srPreserverGenSquare`, `mem_srPreserverGenSquare_iff`, `rightExchangeLin_isCompOf_square`,
  `isCompOf_srPreserverGen_iff_square`, `isCompOf_srPreserverGen_conj_transpose`,
  `isCompOf_srPreserverGen_image_isSignRegularOfOrder`,
  `isCompOf_srPreserverGen_image_isSignRegular`,
  `isCompOf_srPreserverGen_image_isStrictlySignRegularOfOrder`,
  `isCompOf_srPreserverGen_image_isStrictlySignRegular`.
* `srPatternPreserverGen`, `mem_srPatternPreserverGen_iff`,
  `mem_srPatternPreserverGen_iff_isDiag`, `isCompOf_srPatternPreserverGen_conj_transpose`,
  `isCompOf_srPatternPreserverGen_image_isSignRegularOfOrderWith`,
  `isCompOf_srPatternPreserverGen_image_isSignRegularWith`,
  `isCompOf_srPatternPreserverGen_image_isStrictlySignRegularOfOrderWith`,
  `isCompOf_srPatternPreserverGen_image_isStrictlySignRegularWith`.
* `image_isSignRegularOfOrder_eq_of_strict`, `image_isSignRegular_eq_of_strict`,
  `image_isSignRegularOfOrderWith_eq_of_strict`, `image_isSignRegularWith_eq_of_strict`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - `\label{D}` part (3) and note on redundancy of (3)(d) when `m = n` -> `srPreserverGen`,
    `srPreserverGenSquare`, `rightExchangeLin_isCompOf_square`,
    `isCompOf_srPreserverGen_iff_square`, `isCompOf_srPreserverGen_image_*`
  - `\label{F}` part (3) -> `srPatternPreserverGen`, `isCompOf_srPatternPreserverGen_image_*`
  - `\label{SSR_proof}` and Section 3 strict remark -> `image_isSignRegular*_eq_of_strict`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Generator set for general sign-regularity preservers -/

section GeneralSRGenerators

/-- Elementary generator set for linear preservers of `m × n` sign-regular and strictly
sign-regular matrices (`m, n ≥ 2`, `max m n ≥ 3`): two-sided positive diagonal equivalence,
negation, left exchange multiplication `A ↦ P_m * A`, right exchange multiplication `A ↦ A * P_n`,
and transposition `A ↦ Aᵀ` when `m = n`. -/
def srPreserverGen (m n : ℕ) :
    Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :=
  {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = -LinearMap.id ∨ T = leftExchangeLin m n ∨ T = rightExchangeLin m n ∨
      (∃ h : m = n, T = castTransposeLin h)}

theorem srPreserverGen_def (m n : ℕ) :
    srPreserverGen m n =
      {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
            (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
          T = -LinearMap.id ∨ T = leftExchangeLin m n ∨ T = rightExchangeLin m n ∨
          (∃ h : m = n, T = castTransposeLin h)} := rfl

@[simp, grind =] theorem mem_srPreserverGen_iff (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ srPreserverGen m n ↔
      (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = -LinearMap.id ∨ T = leftExchangeLin m n ∨ T = rightExchangeLin m n ∨
      (∃ h : m = n, T = castTransposeLin h) := Iff.rfl

/-- Characterization of `srPreserverGen m n` in terms of positive diagonal matrices
(`Matrix.IsDiag`), negation, exchange multiplications, and transposition when `m = n`. -/
theorem mem_srPreserverGen_iff_isDiag (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ srPreserverGen m n ↔
      (∃ (F : Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin n) ℝ),
          F.IsDiag ∧ E.IsDiag ∧ (∀ i, 0 < F i i) ∧ (∀ j, 0 < E j j) ∧ ∀ A, T A = F * A * E) ∨
        (∀ A, T A = -A) ∨
        (∀ A, T A = Matrix.exchangeMatrix m ℝ * A) ∨
        (∀ A, T A = A * Matrix.exchangeMatrix n ℝ) ∨
        (∃ h : m = n, ∀ A, T A = Aᵀ.submatrix (Fin.cast h) (Fin.cast h.symm)) := by
  rw [mem_srPreserverGen_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · rw [exists_pos_diagEquivLin_iff_exists_diag]
    exact exists_congr fun F ↦ exists_congr fun E ↦ Iff.rfl
  · exact ⟨fun h A ↦ by rw [h]; rfl, fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, leftExchangeLin_def], fun h ↦ LinearMap.ext h⟩
  · exact ⟨fun h A ↦ by rw [h, rightExchangeLin_def], fun h ↦ LinearMap.ext h⟩
  · refine exists_congr fun h ↦ ?_
    exact ⟨fun hT A ↦ by rw [hT, castTransposeLin_def], fun hT ↦ LinearMap.ext hT⟩

/-- Reduced 4-generator set for square `n × n` sign-regularity preservers omitting right exchange
multiplication `A ↦ A * P_n`. -/
def srPreserverGenSquare (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :=
  {T | (∃ (d₁ d₂ : Fin n → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = -LinearMap.id ∨ T = leftExchangeLin n n ∨ T = castTransposeLin rfl}

theorem srPreserverGenSquare_def (n : ℕ) :
    srPreserverGenSquare n =
      {T | (∃ (d₁ d₂ : Fin n → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
          T = -LinearMap.id ∨ T = leftExchangeLin n n ∨ T = castTransposeLin rfl} := rfl

@[simp, grind =] theorem mem_srPreserverGenSquare_iff (n : ℕ)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    T ∈ srPreserverGenSquare n ↔
      (∃ (d₁ d₂ : Fin n → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = -LinearMap.id ∨ T = leftExchangeLin n n ∨ T = castTransposeLin rfl := Iff.rfl

/-- For square `n × n` matrices, right exchange multiplication `A ↦ A * P_n` factors as
`transpose ∘ leftExchange ∘ transpose`. -/
theorem rightExchangeLin_eq_transpose_comp_leftExchange_comp_transpose (n : ℕ) :
    rightExchangeLin n n =
      (castTransposeLin rfl).comp ((leftExchangeLin n n).comp (castTransposeLin rfl)) := by
  ext A i j
  simp [rightExchangeLin_apply, leftExchangeLin_apply, castTransposeLin_rfl_apply]

/-- For square `n × n` matrices, right exchange multiplication lies in the compositions generated by
`srPreserverGenSquare n`. -/
theorem rightExchangeLin_isCompOf_square (n : ℕ) :
    IsCompOf (srPreserverGenSquare n) (rightExchangeLin n n) := by
  rw [rightExchangeLin_eq_transpose_comp_leftExchange_comp_transpose]
  exact (IsCompOf.single (by simp)).comp
    ((IsCompOf.single (by simp)).comp (IsCompOf.single (by simp)))

/-- In the square case `m = n`, omitting right exchange multiplication `A ↦ A * P_n` generates the
exact same class of compositions as `srPreserverGen n n`. -/
theorem isCompOf_srPreserverGen_iff_square (n : ℕ)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    IsCompOf (srPreserverGen n n) L ↔ IsCompOf (srPreserverGenSquare n) L := by
  constructor
  · intro hL
    obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hL
    induction l with
    | nil => exact absurd rfl hl_ne
    | cons g tl ih =>
      have hg : IsCompOf (srPreserverGenSquare n) g := by
        rcases hl_mem g List.mem_cons_self with
          ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
        · exact IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)
        · exact IsCompOf.single (by simp)
        · exact IsCompOf.single (by simp)
        · exact rightExchangeLin_isCompOf_square n
        · exact IsCompOf.single (by simp)
      cases tl with
      | nil => simpa using hg
      | cons g₂ tl₂ =>
        have htl := ih (List.cons_ne_nil g₂ tl₂) (fun x hx ↦ hl_mem x (List.mem_cons_of_mem g hx))
        simpa [List.foldr_cons] using hg.comp htl
  · refine IsCompOf.mono fun T hT ↦ ?_
    rcases hT with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl
    · exact Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Conjugating a composition in `srPreserverGen m n` by `Matrix.transposeLinearEquiv` yields a
composition in `srPreserverGen n m`. -/
theorem isCompOf_srPreserverGen_conj_transpose {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPreserverGen m n) L) :
    IsCompOf (srPreserverGen n m)
      ((Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
        (L.comp (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap)) := by
  refine (hL.conj (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ)).mono ?_
  rintro T ⟨g, hg, rfl⟩
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨hmn, rfl⟩
  · rw [transposeLinearEquiv_conj_diagEquivLin]
    exact Or.inl ⟨d₂, d₁, hd₂, hd₁, rfl⟩
  · rw [transposeLinearEquiv_conj_neg_id]
    exact Or.inr (Or.inl rfl)
  · rw [transposeLinearEquiv_conj_leftExchangeLin]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [transposeLinearEquiv_conj_rightExchangeLin]
    exact Or.inr (Or.inr (Or.inl rfl))
  · subst hmn
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
    ext A i j
    simp [Matrix.transposeLinearEquiv, castTransposeLin_rfl_apply]

/-- Every composition from `srPreserverGen m n` maps `IsSignRegularOfOrder r` onto itself. -/
theorem isCompOf_srPreserverGen_image_isSignRegularOfOrder {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPreserverGen m n) L) :
    L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
  refine hL.image_eq_of_forall fun g hg ↦ ?_
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨hmn, rfl⟩
  · exact image_diagEquivLin_isSignRegularOfOrder hd₁ hd₂
  · exact image_neg_id_isSignRegularOfOrder m n r
  · exact image_leftExchangeLin_isSignRegularOfOrder m n r
  · exact image_rightExchangeLin_isSignRegularOfOrder m n r
  · exact image_castTransposeLin_isSignRegularOfOrder hmn r

/-- Every composition from `srPreserverGen m n` maps `IsSignRegular` onto itself. -/
theorem isCompOf_srPreserverGen_image_isSignRegular {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPreserverGen m n) L) :
    L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq]
  exact isCompOf_srPreserverGen_image_isSignRegularOfOrder hL

/-- Every composition from `srPreserverGen m n` maps `IsStrictlySignRegularOfOrder r` onto
itself. -/
theorem isCompOf_srPreserverGen_image_isStrictlySignRegularOfOrder {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPreserverGen m n) L) :
    L '' {A | A.IsStrictlySignRegularOfOrder r} = {A | A.IsStrictlySignRegularOfOrder r} := by
  refine hL.image_eq_of_forall fun g hg ↦ ?_
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨hmn, rfl⟩
  · exact image_diagEquivLin_isStrictlySignRegularOfOrder hd₁ hd₂
  · exact image_neg_id_isStrictlySignRegularOfOrder m n r
  · exact image_leftExchangeLin_isStrictlySignRegularOfOrder m n r
  · exact image_rightExchangeLin_isStrictlySignRegularOfOrder m n r
  · exact image_castTransposeLin_isStrictlySignRegularOfOrder hmn r

/-- Every composition from `srPreserverGen m n` maps `IsStrictlySignRegular` onto itself. -/
theorem isCompOf_srPreserverGen_image_isStrictlySignRegular {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPreserverGen m n) L) :
    L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A | A.IsStrictlySignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq]
  exact isCompOf_srPreserverGen_image_isStrictlySignRegularOfOrder hL

end GeneralSRGenerators

/-! ### 2. Generator set for fixed-sign-pattern preservers -/

section FixedPatternGenerators

/-- Elementary generator set for linear preservers of `m × n` sign-regular and strictly
sign-regular matrices with a fixed sign pattern `ε` (`m, n ≥ 2`): two-sided positive diagonal
equivalence `A ↦ F * A * E`, simultaneous two-sided exchange `A ↦ P_m * A * P_n`, and transposition
`A ↦ Aᵀ` when `m = n`. -/
def srPatternPreserverGen (m n : ℕ) :
    Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :=
  {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = bothExchangeLin m n ∨ (∃ h : m = n, T = castTransposeLin h)}

theorem srPatternPreserverGen_def (m n : ℕ) :
    srPatternPreserverGen m n =
      {T | (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
            (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
          T = bothExchangeLin m n ∨ (∃ h : m = n, T = castTransposeLin h)} := rfl

@[simp, grind =] theorem mem_srPatternPreserverGen_iff (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ srPatternPreserverGen m n ↔
      (∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
        (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ T = diagEquivLin d₁ d₂) ∨
      T = bothExchangeLin m n ∨ (∃ h : m = n, T = castTransposeLin h) := Iff.rfl

/-- Characterization of `srPatternPreserverGen m n` in terms of positive diagonal matrices
(`Matrix.IsDiag`), simultaneous two-sided exchange multiplication, and transposition when
`m = n`. -/
theorem mem_srPatternPreserverGen_iff_isDiag (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    T ∈ srPatternPreserverGen m n ↔
      (∃ (F : Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin n) ℝ),
          F.IsDiag ∧ E.IsDiag ∧ (∀ i, 0 < F i i) ∧ (∀ j, 0 < E j j) ∧ ∀ A, T A = F * A * E) ∨
        (∀ A, T A = Matrix.exchangeMatrix m ℝ * A * Matrix.exchangeMatrix n ℝ) ∨
        (∃ h : m = n, ∀ A, T A = Aᵀ.submatrix (Fin.cast h) (Fin.cast h.symm)) := by
  rw [mem_srPatternPreserverGen_iff]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [exists_pos_diagEquivLin_iff_exists_diag]
    exact exists_congr fun F ↦ exists_congr fun E ↦ Iff.rfl
  · exact ⟨fun h A ↦ by rw [h, bothExchangeLin_def], fun h ↦ LinearMap.ext h⟩
  · refine exists_congr fun h ↦ ?_
    exact ⟨fun hT A ↦ by rw [hT, castTransposeLin_def], fun hT ↦ LinearMap.ext hT⟩

/-- Conjugating a composition in `srPatternPreserverGen m n` by `Matrix.transposeLinearEquiv`
yields a composition in `srPatternPreserverGen n m`. -/
theorem isCompOf_srPatternPreserverGen_conj_transpose {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    IsCompOf (srPatternPreserverGen n m)
      ((Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
        (L.comp (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap)) := by
  refine (hL.conj (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ)).mono ?_
  rintro T ⟨g, hg, rfl⟩
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨hmn, rfl⟩
  · rw [transposeLinearEquiv_conj_diagEquivLin]
    exact Or.inl ⟨d₂, d₁, hd₂, hd₁, rfl⟩
  · rw [transposeLinearEquiv_conj_bothExchangeLin]
    exact Or.inr (Or.inl rfl)
  · subst hmn
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    ext A i j
    simp [Matrix.transposeLinearEquiv, castTransposeLin_rfl_apply]

/-- Every composition from `srPatternPreserverGen m n` maps `IsSignRegularOfOrderWith r ε` onto
itself. -/
theorem isCompOf_srPatternPreserverGen_image_isSignRegularOfOrderWith {m n r : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  refine hL.image_eq_of_forall fun g hg ↦ ?_
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨hmn, rfl⟩
  · exact image_diagEquivLin_isSignRegularOfOrderWith ε hd₁ hd₂
  · exact image_bothExchangeLin_isSignRegularOfOrderWith m n r ε
  · exact image_castTransposeLin_isSignRegularOfOrderWith hmn r ε

/-- Every composition from `srPatternPreserverGen m n` maps `IsSignRegularWith ε` onto itself. -/
theorem isCompOf_srPatternPreserverGen_image_isSignRegularWith {m n : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularWith ε} =
      {A | A.IsSignRegularOfOrderWith (min m n) ε} := by ext A; simp
  rw [heq]
  exact isCompOf_srPatternPreserverGen_image_isSignRegularOfOrderWith ε hL

/-- Every composition from `srPatternPreserverGen m n` maps `IsStrictlySignRegularOfOrderWith r ε`
onto itself. -/
theorem isCompOf_srPatternPreserverGen_image_isStrictlySignRegularOfOrderWith {m n r : ℕ}
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    L '' {A | A.IsStrictlySignRegularOfOrderWith r ε} =
      {A | A.IsStrictlySignRegularOfOrderWith r ε} := by
  refine hL.image_eq_of_forall fun g hg ↦ ?_
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨hmn, rfl⟩
  · exact image_diagEquivLin_isStrictlySignRegularOfOrderWith ε hd₁ hd₂
  · exact image_bothExchangeLin_isStrictlySignRegularOfOrderWith m n r ε
  · exact image_castTransposeLin_isStrictlySignRegularOfOrderWith hmn r ε

/-- Every composition from `srPatternPreserverGen m n` maps `IsStrictlySignRegularWith ε` onto
itself. -/
theorem isCompOf_srPatternPreserverGen_image_isStrictlySignRegularWith {m n : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularWith ε} =
      {A | A.IsStrictlySignRegularOfOrderWith (min m n) ε} := by ext A; simp
  rw [heq]
  exact isCompOf_srPatternPreserverGen_image_isStrictlySignRegularOfOrderWith ε hL

end FixedPatternGenerators

/-! ### 3. Closure reduction from strict to non-strict preservers -/

section StrictToNonStrictClosure

private lemma image_closure_eq_matrix {m n : ℕ} {S : Set (Matrix (Fin m) (Fin n) ℝ)}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ} (hL : L '' S = S) :
    L '' closure S = closure S := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedSpace
  exact image_closure_eq_of_image_eq hL

/-- Any linear preserver of `IsStrictlySignRegularOfOrder r` preserves `IsSignRegularOfOrder r`
via the order-`r` Gantmacher–Krein density theorem and the closure preserver lemma. -/
theorem image_isSignRegularOfOrder_eq_of_strict {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsStrictlySignRegularOfOrder r} = {A | A.IsStrictlySignRegularOfOrder r}) :
    L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
  rw [← closure_isStrictlySignRegularOfOrder m n r]
  exact image_closure_eq_matrix hL

/-- Any linear preserver of `IsStrictlySignRegular` preserves `IsSignRegular`. -/
theorem image_isSignRegular_eq_of_strict {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular}) :
    L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} := by
  rw [← closure_isStrictlySignRegular m n]
  exact image_closure_eq_matrix hL

/-- Any linear preserver of `IsStrictlySignRegularOfOrderWith r ε` preserves
`IsSignRegularOfOrderWith r ε`. -/
theorem image_isSignRegularOfOrderWith_eq_of_strict {m n r : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsStrictlySignRegularOfOrderWith r ε} =
      {A | A.IsStrictlySignRegularOfOrderWith r ε}) :
    L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  rw [← closure_isStrictlySignRegularOfOrderWith m n r ε]
  exact image_closure_eq_matrix hL

/-- Any linear preserver of `IsStrictlySignRegularWith ε` preserves `IsSignRegularWith ε`. -/
theorem image_isSignRegularWith_eq_of_strict {m n : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsStrictlySignRegularWith ε} = {A | A.IsStrictlySignRegularWith ε}) :
    L '' {A | A.IsSignRegularWith ε} = {A | A.IsSignRegularWith ε} := by
  rw [← closure_isStrictlySignRegularWith m n ε]
  exact image_closure_eq_matrix hL

end StrictToNonStrictClosure

end Papers.arxiv_2408_02428
