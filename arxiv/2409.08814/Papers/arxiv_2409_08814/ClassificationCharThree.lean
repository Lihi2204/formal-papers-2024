module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_08814.ClassificationTags

import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras in Characteristic `3` (Theorem 2.7)

This module proves Theorem 2.7 of Sh. Eshmirzayev and U. Bekbaev, *A Description of Automorphisms
and Derivations of All Two-Dimensional Algebras over an Arbitrary Field* (`arXiv:2409.08814`, under
standard Lean axioms): over any field `F` of characteristic `3` (`(3 : F) = 0`), every non-trivial
two-dimensional non-associative algebra is isomorphic to `c.toStructMatrix.Alg` for some canonical
tag `c : ClassFormCharThree F`, and two canonical tags yield isomorphic algebras if and only if
`c₁.SameClass c₂`.

## Main declarations

- `Papers.arxiv_2409_08814.exists_changeBasis_classFormCharThree`: basis reduction of any
  non-trivial `M : StructMatrix F` in characteristic `3` to `c.toStructMatrix`.
- `Papers.arxiv_2409_08814.ClassFormCharThree.nonempty_algEquiv_iff_sameClass`: exact
  characterization `Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂`
  together with `ClassFormCharThree.equivalence_sameClass` and family-level `iff` theorems.
- `Papers.arxiv_2409_08814.exists_algEquiv_and_unique_classFormCharThree`: complete Theorem 2.7
  classification for abstract two-dimensional algebras `A` over `F` (`(3 : F) = 0`).
- `Papers.arxiv_2409_08814.erratum3_algA9_one_zero_zmod3`: counterexample over `ZMod 3` showing
  `A_{9,3}(1) ≃ A_{9,3}(0)` while the unamended nonvanishing guard in the source fails for all
  `a : ZMod 3`.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 2,
Theorem 2.7 (lines 307–397).

## Formalization Notes

In Theorem 2.7 (`A_{9,3}`, lines 357–366), the condition
$(\beta_1 a^3 - 1)(\beta_1 a^2 + \beta_1 a + 1)(\beta_1^2 a^3 + \beta_1 + 1) \neq 0$ excludes
$a = 1$ when $\beta_1 = 1$, missing $A_{9,3}(1) \simeq A_{9,3}(0)$
(`erratum3_algA9_one_zero_zmod3`). `ClassFormCharThree.SameClass` includes
$\beta'_1 = 2\beta_1 + 1$ and $\beta'_1 = \beta_1$ unconditionally.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

/-! ### 1. Characteristic-`3` arithmetic and basis-change helpers -/

section Helpers

variable {F : Type*} [Field F]

private theorem two_ne_zero_of_char_three (h3 : (3 : F) = 0) : (2 : F) ≠ 0 := fun h2 ↦
  one_ne_zero (by linear_combination h3 - h2)

private theorem eq_gl2Mk (g : GL (Fin 2) F) :
    ∃ hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0,
      g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) hdet := by
  obtain ⟨h00, h01, h10, h11⟩ := gl2_mul_inv_entries g
  have hmul : (g 0 0 * g 1 1 - g 0 1 * g 1 0) *
      (g⁻¹ 0 0 * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0) = 1 := by
    calc _ = (g 0 0 * g⁻¹ 0 0 + g 0 1 * g⁻¹ 1 0) * (g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1) -
          (g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1) * (g 1 0 * g⁻¹ 0 0 + g 1 1 * g⁻¹ 1 0) := by ring
      _ = 1 := by rw [h00, h01, h10, h11]; ring
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := fun h ↦
    zero_ne_one (by rw [h, zero_mul] at hmul; exact hmul)
  exact ⟨hdet, Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)⟩

private theorem exists_gl2_normalize_vec {v₁ v₂ : F} (h : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ∃ g : GL (Fin 2) F, g 0 0 * v₁ + g 1 0 * v₂ = 1 ∧ g 0 1 * v₁ + g 1 1 * v₂ = 0 := by
  by_cases hv₁ : v₁ ≠ 0
  · exact ⟨gl2Mk v₁⁻¹ (-v₂) 0 v₁ (by rw [inv_mul_cancel₀ hv₁]; simp),
      by simp [inv_mul_cancel₀ hv₁], by simp only [gl2Mk_0_1, gl2Mk_1_1]; ring⟩
  · push Not at hv₁; have hv₂ := h.resolve_left (not_not.mpr hv₁)
    exact ⟨gl2Mk 0 1 v₂⁻¹ 0 (by simp [hv₂]), by simp [hv₁, inv_mul_cancel₀ hv₂], by simp [hv₁]⟩

private theorem changeBasis_gl2Mk_eq_iff (M N : StructMatrix F) (a b c d : F)
    (hdet : a * d - b * c ≠ 0) :
    M.changeBasis (gl2Mk a b c d hdet) = N ↔
      d * (M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c) -
        b * (M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c) =
          N.α₁ * (a * d - b * c) ∧
      d * (M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d) -
        b * (M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d) =
          N.α₂ * (a * d - b * c) ∧
      d * (M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c) -
        b * (M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c) =
          N.α₃ * (a * d - b * c) ∧
      d * (M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d) -
        b * (M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d) =
          N.α₄ * (a * d - b * c) ∧
      -c * (M.α₁ * a * a + M.α₂ * a * c + M.α₃ * c * a + M.α₄ * c * c) +
        a * (M.β₁ * a * a + M.β₂ * a * c + M.β₃ * c * a + M.β₄ * c * c) =
          N.β₁ * (a * d - b * c) ∧
      -c * (M.α₁ * a * b + M.α₂ * a * d + M.α₃ * c * b + M.α₄ * c * d) +
        a * (M.β₁ * a * b + M.β₂ * a * d + M.β₃ * c * b + M.β₄ * c * d) =
          N.β₂ * (a * d - b * c) ∧
      -c * (M.α₁ * b * a + M.α₂ * b * c + M.α₃ * d * a + M.α₄ * d * c) +
        a * (M.β₁ * b * a + M.β₂ * b * c + M.β₃ * d * a + M.β₄ * d * c) =
          N.β₃ * (a * d - b * c) ∧
      -c * (M.α₁ * b * b + M.α₂ * b * d + M.α₃ * d * b + M.α₄ * d * d) +
        a * (M.β₁ * b * b + M.β₂ * b * d + M.β₃ * d * b + M.β₄ * d * d) =
          N.β₄ * (a * d - b * c) := by
  have hmul : ∀ x y : F, x * (a * d - b * c)⁻¹ = y ↔ x = y * (a * d - b * c) := fun x y ↦
    ⟨fun h ↦ by rw [← h, mul_assoc, inv_mul_cancel₀ hdet, mul_one],
      fun h ↦ by rw [h, mul_assoc, mul_inv_cancel₀ hdet, mul_one]⟩
  rw [StructMatrix.ext_iff, StructMatrix.changeBasis_gl2Mk_α₁, StructMatrix.changeBasis_gl2Mk_α₂,
    StructMatrix.changeBasis_gl2Mk_α₃, StructMatrix.changeBasis_gl2Mk_α₄,
    StructMatrix.changeBasis_gl2Mk_β₁, StructMatrix.changeBasis_gl2Mk_β₂,
    StructMatrix.changeBasis_gl2Mk_β₃, StructMatrix.changeBasis_gl2Mk_β₄]
  simp only [hmul]

private theorem changeBasis_lower_entries (M : StructMatrix F) (c : F) {d : F} (hd : d ≠ 0) :
    let M' := M.changeBasis (gl2Mk 1 0 c d (by simpa using hd))
    M'.α₄ = d ^ 2 * M.α₄ ∧ M'.α₂ = d * (M.α₂ + c * M.α₄) ∧
      M'.α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ ∧
      M'.β₂ = -c * (M.α₂ + c * M.α₄) + (M.β₂ + c * M.β₄) ∧
      d * M'.β₁ = -c * (M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄) +
        (M.β₁ + c * (M.β₂ + M.β₃) + c ^ 2 * M.β₄) := by
  intro M'
  obtain ⟨e1, e2, _, e4, eb1, eb2, _, _⟩ :=
    (changeBasis_gl2Mk_eq_iff M M' 1 0 c d (by simpa using hd)).mp rfl
  exact ⟨mul_right_cancel₀ hd (by linear_combination -e4),
    mul_right_cancel₀ hd (by linear_combination -e2),
    mul_right_cancel₀ hd (by linear_combination -e1),
    mul_right_cancel₀ hd (by linear_combination -eb2), by linear_combination -eb1⟩

private theorem gl2_lower_of_traces {M N : StructMatrix F} {g : GL (Fin 2) F}
    (h : M.changeBasis g = N)
    (htr : (M.rightTrace₁ = 1 ∧ M.rightTrace₂ = 0 ∧ N.rightTrace₁ = 1 ∧ N.rightTrace₂ = 0) ∨
      (M.leftTrace₁ = 1 ∧ M.leftTrace₂ = 0 ∧ N.leftTrace₁ = 1 ∧ N.leftTrace₂ = 0)) :
    ∃ (d : F) (hd : d ≠ 0), g = gl2Mk 1 0 (g 1 0) d (by simpa using hd) := by
  have h01_eq : g 0 0 = 1 ∧ g 0 1 = 0 := by
    rcases htr with ⟨r1, r2, nr1, nr2⟩ | ⟨l1, l2, nl1, nl2⟩
    · have ht1 := congrArg StructMatrix.rightTrace₁ h
      have ht2 := congrArg StructMatrix.rightTrace₂ h
      rw [StructMatrix.rightTrace₁_changeBasis, r1, r2, nr1] at ht1
      rw [StructMatrix.rightTrace₂_changeBasis, r1, r2, nr2] at ht2
      exact ⟨by linear_combination ht1, by linear_combination ht2⟩
    · have ht1 := congrArg StructMatrix.leftTrace₁ h
      have ht2 := congrArg StructMatrix.leftTrace₂ h
      rw [StructMatrix.leftTrace₁_changeBasis, l1, l2, nl1] at ht1
      rw [StructMatrix.leftTrace₂_changeBasis, l1, l2, nl2] at ht2
      exact ⟨by linear_combination ht1, by linear_combination ht2⟩
  obtain ⟨hdet, _⟩ := eq_gl2Mk g
  have hd : g 1 1 ≠ 0 := fun h0 ↦ hdet (by rw [h01_eq.1, h01_eq.2, h0]; ring)
  exact ⟨g 1 1, hd, Units.ext (Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [h01_eq.1, h01_eq.2])⟩

end Helpers

/-! ### 2. Existence of canonical basis (`exists_changeBasis_classFormCharThree`) -/

section Existence

variable {F : Type*} [Field F]

private theorem exists_changeBasis_stratum2a_char3 (h3 : (3 : F) = 0) (M : StructMatrix F)
    (hr1 : M.rightTrace₁ = 1) (hr2 : M.rightTrace₂ = 0) (hl2 : M.leftTrace₂ = 0) :
    ∃ c : ClassFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  have htr : ∀ (N : StructMatrix F), N.rightTrace₁ = 1 → N.rightTrace₂ = 0 → N.leftTrace₂ = 0 →
      N.α₃ = N.α₂ ∧ N.β₃ = 1 - N.α₁ ∧ N.β₄ = -N.α₂ := fun N r1 r2 l2 ↦ by
    rw [StructMatrix.rightTrace₁_def] at r1; rw [StructMatrix.rightTrace₂_def] at r2
    rw [StructMatrix.leftTrace₂_def] at l2
    exact ⟨by linear_combination l2 - r2, by linear_combination r1, by linear_combination r2⟩
  have htr_l : ∀ (N : StructMatrix F), N.rightTrace₁ = 1 → N.rightTrace₂ = 0 →
      N.leftTrace₂ = 0 → ∀ (c : F) {d : F} (hd : d ≠ 0),
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).rightTrace₁ = 1 ∧
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).rightTrace₂ = 0 ∧
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).leftTrace₂ = 0 :=
    fun N r1 r2 l2 c d hd ↦
      ⟨by simp [StructMatrix.rightTrace₁_changeBasis, r1, r2],
        by simp [StructMatrix.rightTrace₂_changeBasis, r1, r2],
        by simp [StructMatrix.leftTrace₂_changeBasis, l2]⟩
  obtain ⟨hMα₃, hMβ₃, hMβ₄⟩ := htr M hr1 hr2 hl2
  by_cases hα₄ : M.α₄ ≠ 0
  · let g₁ := gl2Mk 1 0 (-M.α₂ * M.α₄⁻¹) 1 (by simp)
    set N := M.changeBasis g₁
    obtain ⟨nr1, nr2, nl2⟩ := htr_l M hr1 hr2 hl2 (-M.α₂ * M.α₄⁻¹) one_ne_zero
    obtain ⟨hNα₃, hNβ₃, hNβ₄⟩ := htr N nr1 nr2 nl2
    obtain ⟨hNα₄, hNα₂, _, _, _⟩ := changeBasis_lower_entries M (-M.α₂ * M.α₄⁻¹) one_ne_zero
    replace hNα₄ : N.α₄ = M.α₄ := by linear_combination hNα₄
    replace hNα₂ : N.α₂ = 0 := by
      rw [mul_assoc, inv_mul_cancel₀ hα₄] at hNα₂; linear_combination hNα₂
    by_cases hNβ₁ : N.β₁ = 0
    · refine ⟨.a3 N.α₁ M.α₄ N.β₂, g₁, ?_⟩
      change N = _; rw [ClassFormCharThree.toStructMatrix_a3, algA3Char3_eq]
      ext <;> simp [hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₃, hNβ₄]
    · let g₂ := gl2Mk 1 0 0 N.β₁ (by simpa using hNβ₁)
      set N' := N.changeBasis g₂
      obtain ⟨nr1', nr2', nl2'⟩ := htr_l N nr1 nr2 nl2 0 hNβ₁
      obtain ⟨hNα₃', hNβ₃', hNβ₄'⟩ := htr N' nr1' nr2' nl2'
      obtain ⟨hNα₄', hNα₂', hNα₁', hNβ₂', hNβ₁'⟩ := changeBasis_lower_entries N 0 hNβ₁
      rw [hNα₄] at hNα₄'; rw [hNα₂] at hNα₂'
      have hb1 : N'.β₁ = 1 := mul_left_cancel₀ hNβ₁ (by linear_combination hNβ₁')
      refine ⟨.a2 N.α₁ (N.β₁ ^ 2 * M.α₄) N.β₂ (mul_ne_zero (pow_ne_zero 2 hNβ₁) hα₄),
        g₁ * g₂, ?_⟩
      rw [← StructMatrix.changeBasis_mul, ClassFormCharThree.toStructMatrix_a2, algA2Char3_eq]
      change N' = _; dsimp only [N', g₂] at *
      ext <;> simp [hNα₁', hNα₂', hNα₃', hNα₄', hb1, hNβ₂', hNβ₃', hNβ₄']
  · push Not at hα₄
    by_cases hα₂ : M.α₂ ≠ 0
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      let g := gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using hd)
      set M' := M.changeBasis g
      obtain ⟨r1', r2', l2'⟩ := htr_l M hr1 hr2 hl2 (M.α₁ * M.α₂⁻¹) hd
      obtain ⟨hα₃', hβ₃', hβ₄'⟩ := htr M' r1' r2' l2'
      obtain ⟨hα₄', hα₂', hα₁', _, _⟩ := changeBasis_lower_entries M (M.α₁ * M.α₂⁻¹) hd
      rw [hα₄, mul_zero] at hα₄'
      rw [hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂] at hα₂'
      have ha1 : M'.α₁ = 0 := by
        rw [hα₄, hMα₃] at hα₁'
        have hmul : M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₂) = 2 * M.α₁ := by
          calc _ = 2 * M.α₁ * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * M.α₁ := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul] at hα₁'; linear_combination hα₁' + M.α₁ * h3
      refine ⟨.a4 M'.β₁ M'.β₂, g, ?_⟩
      change M' = _; rw [ClassFormCharThree.toStructMatrix_a4, algA4Char3_eq]
      dsimp only [M', g] at *; ext <;> simp [ha1, hα₂', hα₃', hα₄', hβ₃', hβ₄']
    · push Not at hα₂; rw [hα₂] at hMα₃ hMβ₄; simp only [neg_zero] at hMβ₄
      by_cases hrel : M.β₂ - (2 * M.α₁ - 1) ≠ 0
      · let c := -M.β₁ * (M.β₂ - (2 * M.α₁ - 1))⁻¹
        let g := gl2Mk 1 0 c 1 (by simp)
        set M' := M.changeBasis g
        obtain ⟨r1', r2', l2'⟩ := htr_l M hr1 hr2 hl2 c one_ne_zero
        obtain ⟨hα₃', hβ₃', hβ₄'⟩ := htr M' r1' r2' l2'
        obtain ⟨hα₄', hα₂', _, _, hβ₁'⟩ := changeBasis_lower_entries M c one_ne_zero
        rw [hα₄, mul_zero] at hα₄'; rw [hα₂, hα₄] at hα₂'
        have hb1 : M'.β₁ = 0 := by
          rw [one_mul, hα₂, hMα₃, hα₄, hMβ₄, hMβ₃] at hβ₁'
          have hc : c * (M.β₂ - (2 * M.α₁ - 1)) = -M.β₁ := by
            dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hrel, mul_one]
          linear_combination hβ₁' + hc
        refine ⟨.a3 M'.α₁ 0 M'.β₂, g, ?_⟩
        change M' = _; rw [ClassFormCharThree.toStructMatrix_a3, algA3Char3_eq]
        dsimp only [M', g] at *; ext <;> simp [hα₂', hα₃', hα₄', hb1, hβ₃', hβ₄']
      · push Not at hrel; have hMβ₂ : M.β₂ = 2 * M.α₁ - 1 := by linear_combination hrel
        by_cases hβ₁ : M.β₁ = 0
        · refine ⟨.a3 M.α₁ 0 M.β₂, 1, ?_⟩
          rw [StructMatrix.changeBasis_one, ClassFormCharThree.toStructMatrix_a3, algA3Char3_eq]
          ext <;> simp [hα₂, hMα₃, hα₄, hβ₁, hMβ₃, hMβ₄]
        · let g := gl2Mk 1 0 0 M.β₁ (by simpa using hβ₁)
          set M' := M.changeBasis g
          obtain ⟨r1', r2', l2'⟩ := htr_l M hr1 hr2 hl2 0 hβ₁
          obtain ⟨hα₃', hβ₃', hβ₄'⟩ := htr M' r1' r2' l2'
          obtain ⟨hα₄', hα₂', hα₁', hβ₂', hβ₁'⟩ := changeBasis_lower_entries M 0 hβ₁
          rw [hα₄] at hα₄'; rw [hα₂, hα₄] at hα₂'; rw [hMβ₂] at hβ₂'
          have hb1 : M'.β₁ = 1 := mul_left_cancel₀ hβ₁ (by linear_combination hβ₁')
          refine ⟨.a5 M.α₁, g, ?_⟩
          change M' = _; rw [ClassFormCharThree.toStructMatrix_a5, algA5Char3_eq]
          dsimp only [M', g] at *
          ext <;> simp [hα₁', hα₂', hα₃', hα₄', hb1, hβ₂', hβ₃', hβ₄']

private theorem exists_changeBasis_stratum2b_char3 (h3 : (3 : F) = 0) (M : StructMatrix F)
    (hl1 : M.leftTrace₁ = 1) (hl2 : M.leftTrace₂ = 0) (hr1 : M.rightTrace₁ = 0)
    (hr2 : M.rightTrace₂ = 0) :
    ∃ c : ClassFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  have htr : ∀ (N : StructMatrix F), N.leftTrace₁ = 1 → N.leftTrace₂ = 0 → N.rightTrace₁ = 0 →
      N.rightTrace₂ = 0 → N.α₃ = N.α₂ ∧ N.β₂ = 1 - N.α₁ ∧ N.β₃ = -N.α₁ ∧ N.β₄ = -N.α₂ :=
    fun N l1 l2 r1 r2 ↦ by
      rw [StructMatrix.leftTrace₁_def] at l1; rw [StructMatrix.leftTrace₂_def] at l2
      rw [StructMatrix.rightTrace₁_def] at r1; rw [StructMatrix.rightTrace₂_def] at r2
      exact ⟨by linear_combination l2 - r2, by linear_combination l1, by linear_combination r1,
        by linear_combination r2⟩
  have htr_l : ∀ (N : StructMatrix F), N.leftTrace₁ = 1 → N.leftTrace₂ = 0 →
      N.rightTrace₁ = 0 → N.rightTrace₂ = 0 → ∀ (c : F) {d : F} (hd : d ≠ 0),
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).leftTrace₁ = 1 ∧
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).leftTrace₂ = 0 ∧
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).rightTrace₁ = 0 ∧
      (N.changeBasis (gl2Mk 1 0 c d (by simpa using hd))).rightTrace₂ = 0 :=
    fun N l1 l2 r1 r2 c d hd ↦
      ⟨by simp [StructMatrix.leftTrace₁_changeBasis, l1, l2],
        by simp [StructMatrix.leftTrace₂_changeBasis, l1, l2],
        by simp [StructMatrix.rightTrace₁_changeBasis, r1, r2],
        by simp [StructMatrix.rightTrace₂_changeBasis, r1, r2]⟩
  obtain ⟨hMα₃, hMβ₂, hMβ₃, hMβ₄⟩ := htr M hl1 hl2 hr1 hr2
  by_cases hα₄ : M.α₄ ≠ 0
  · let g₁ := gl2Mk 1 0 (-M.α₂ * M.α₄⁻¹) 1 (by simp)
    set N := M.changeBasis g₁
    obtain ⟨nl1, nl2, nr1, nr2⟩ := htr_l M hl1 hl2 hr1 hr2 (-M.α₂ * M.α₄⁻¹) one_ne_zero
    obtain ⟨hNα₃, hNβ₂, hNβ₃, hNβ₄⟩ := htr N nl1 nl2 nr1 nr2
    obtain ⟨hNα₄, hNα₂, _, _, _⟩ := changeBasis_lower_entries M (-M.α₂ * M.α₄⁻¹) one_ne_zero
    replace hNα₄ : N.α₄ = M.α₄ := by linear_combination hNα₄
    replace hNα₂ : N.α₂ = 0 := by
      rw [mul_assoc, inv_mul_cancel₀ hα₄] at hNα₂; linear_combination hNα₂
    by_cases hNβ₁ : N.β₁ = 0
    · refine ⟨.a7 N.α₁ M.α₄, g₁, ?_⟩
      change N = _; rw [ClassFormCharThree.toStructMatrix_a7, algA7Char3_eq]
      ext <;> simp [hNα₂, hNα₃, hNα₄, hNβ₁, hNβ₂, hNβ₃, hNβ₄]
    · let g₂ := gl2Mk 1 0 0 N.β₁ (by simpa using hNβ₁)
      set N' := N.changeBasis g₂
      obtain ⟨nl1', nl2', nr1', nr2'⟩ := htr_l N nl1 nl2 nr1 nr2 0 hNβ₁
      obtain ⟨hNα₃', hNβ₂', hNβ₃', hNβ₄'⟩ := htr N' nl1' nl2' nr1' nr2'
      obtain ⟨hNα₄', hNα₂', hNα₁', _, hNβ₁'⟩ := changeBasis_lower_entries N 0 hNβ₁
      rw [hNα₄] at hNα₄'; rw [hNα₂] at hNα₂'
      have hb1 : N'.β₁ = 1 := mul_left_cancel₀ hNβ₁ (by linear_combination hNβ₁')
      refine ⟨.a6 N.α₁ (N.β₁ ^ 2 * M.α₄) (mul_ne_zero (pow_ne_zero 2 hNβ₁) hα₄), g₁ * g₂, ?_⟩
      rw [← StructMatrix.changeBasis_mul, ClassFormCharThree.toStructMatrix_a6, algA6Char3_eq]
      change N' = _; dsimp only [N', g₂] at *
      ext <;> simp [hNα₁', hNα₂', hNα₃', hNα₄', hb1, hNβ₂', hNβ₃', hNβ₄']
  · push Not at hα₄
    by_cases hα₂ : M.α₂ ≠ 0
    · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
      let g := gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using hd)
      set M' := M.changeBasis g
      obtain ⟨l1', l2', r1', r2'⟩ := htr_l M hl1 hl2 hr1 hr2 (M.α₁ * M.α₂⁻¹) hd
      obtain ⟨hα₃', hβ₂', hβ₃', hβ₄'⟩ := htr M' l1' l2' r1' r2'
      obtain ⟨hα₄', hα₂', hα₁', _, _⟩ := changeBasis_lower_entries M (M.α₁ * M.α₂⁻¹) hd
      rw [hα₄, mul_zero] at hα₄'
      rw [hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂] at hα₂'
      have ha1 : M'.α₁ = 0 := by
        rw [hα₄, hMα₃] at hα₁'
        have hmul : M.α₁ * M.α₂⁻¹ * (M.α₂ + M.α₂) = 2 * M.α₁ := by
          calc _ = 2 * M.α₁ * (M.α₂⁻¹ * M.α₂) := by ring
            _ = 2 * M.α₁ := by rw [inv_mul_cancel₀ hα₂]; ring
        rw [hmul] at hα₁'; linear_combination hα₁' + M.α₁ * h3
      refine ⟨.a8 M'.β₁, g, ?_⟩
      change M' = _; rw [ClassFormCharThree.toStructMatrix_a8, algA8Char3_eq]
      dsimp only [M', g] at *; ext <;> simp [ha1, hα₂', hα₃', hα₄', hβ₂', hβ₃', hβ₄']
    · push Not at hα₂; rw [hα₂] at hMα₃ hMβ₄; simp only [neg_zero] at hMβ₄
      let g := gl2Mk 1 0 (-M.β₁) 1 (by simp)
      set M' := M.changeBasis g
      obtain ⟨l1', l2', r1', r2'⟩ := htr_l M hl1 hl2 hr1 hr2 (-M.β₁) one_ne_zero
      obtain ⟨hα₃', hβ₂', hβ₃', hβ₄'⟩ := htr M' l1' l2' r1' r2'
      obtain ⟨hα₄', hα₂', _, _, hβ₁'⟩ := changeBasis_lower_entries M (-M.β₁) one_ne_zero
      rw [hα₄, mul_zero] at hα₄'; rw [hα₂, hα₄] at hα₂'
      have hb1 : M'.β₁ = 0 := by
        rw [one_mul, hα₂, hMα₃, hα₄, hMβ₄, hMβ₂, hMβ₃] at hβ₁'
        linear_combination hβ₁' + M.β₁ * M.α₁ * h3
      refine ⟨.a7 M'.α₁ 0, g, ?_⟩
      change M' = _; rw [ClassFormCharThree.toStructMatrix_a7, algA7Char3_eq]
      dsimp only [M', g] at *; ext <;> simp [hα₂', hα₃', hα₄', hb1, hβ₂', hβ₃', hβ₄']

private theorem exists_changeBasis_stratum3_alpha2_zero (h3 : (3 : F) = 0) (M : StructMatrix F)
    (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0) (hr1 : M.rightTrace₁ = 0)
    (hr2 : M.rightTrace₂ = 0) (hα₂ : M.α₂ = 0) (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : ClassFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  have hMβ₂ : M.β₂ = -M.α₁ := by rw [StructMatrix.leftTrace₁_def] at hl1; linear_combination hl1
  have hMβ₃ : M.β₃ = -M.α₁ := by rw [StructMatrix.rightTrace₁_def] at hr1; linear_combination hr1
  have hMβ₄ : M.β₄ = 0 := by rw [StructMatrix.rightTrace₂_def] at hr2; linear_combination hr2 - hα₂
  have hMα₃ : M.α₃ = 0 := by rw [StructMatrix.leftTrace₂_def] at hl2; linear_combination hl2 - hMβ₄
  by_cases hα₁ : M.α₁ ≠ 0
  · by_cases hβ₁ : M.β₁ ≠ 0
    · have hγ : M.α₁⁻¹ ≠ 0 := inv_ne_zero hα₁
      have hdet : (2 * M.α₁⁻¹) * 0 - M.α₁⁻¹ * (M.β₁ * M.α₁⁻¹ ^ 2) ≠ 0 := by
        rw [mul_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero hγ (mul_ne_zero hβ₁ (pow_ne_zero 2 hγ))
      have hai : M.α₁ * M.α₁⁻¹ = 1 := mul_inv_cancel₀ hα₁
      refine ⟨.a9 (1 + M.α₄ * M.β₁ ^ 2 * M.α₁⁻¹ ^ 3),
        gl2Mk (2 * M.α₁⁻¹) M.α₁⁻¹ (M.β₁ * M.α₁⁻¹ ^ 2) 0 hdet, ?_⟩
      rw [ClassFormCharThree.toStructMatrix_a9, algA9Char3_eq, changeBasis_gl2Mk_eq_iff]
      simp only [hα₂, hMα₃, hMβ₂, hMβ₃, hMβ₄, algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
        algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
      exact ⟨by linear_combination 4 * M.β₁ * M.α₁⁻¹ ^ 3 * hai,
        by linear_combination (M.β₁ * M.α₁⁻¹ ^ 3) * hai,
        by linear_combination (M.β₁ * M.α₁⁻¹ ^ 3) * hai, by ring,
        by linear_combination -12 * M.β₁ * M.α₁⁻¹ ^ 3 * hai - M.β₁ * M.α₁⁻¹ ^ 3 * h3,
        by linear_combination -4 * M.β₁ * M.α₁⁻¹ ^ 3 * hai,
        by linear_combination -4 * M.β₁ * M.α₁⁻¹ ^ 3 * hai,
        by linear_combination -(M.β₁ * M.α₁⁻¹ ^ 3) * hai⟩
    · push Not at hβ₁
      have hai : M.α₁ * M.α₁⁻¹ = 1 := mul_inv_cancel₀ hα₁
      refine ⟨.a11 (-M.α₄ * M.α₁), gl2Mk 0 (-M.α₁⁻¹) 1 0 (by simp [hα₁]), ?_⟩
      rw [ClassFormCharThree.toStructMatrix_a11, algA11Char3_eq, changeBasis_gl2Mk_eq_iff]
      simp only [hα₂, hMα₃, hβ₁, hMβ₂, hMβ₃, hMβ₄, algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
        algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
      exact ⟨by ring, by linear_combination M.α₁⁻¹ * hai, by linear_combination M.α₁⁻¹ * hai,
        by ring, by linear_combination M.α₄ * hai, by ring, by ring,
        by linear_combination -M.α₁⁻¹ * hai⟩
  · push Not at hα₁; rw [hα₁, neg_zero] at hMβ₂ hMβ₃
    by_cases hα₄ : M.α₄ ≠ 0
    · refine ⟨.a10 (M.α₄ ^ 2 * M.β₁), gl2Mk M.α₄ 0 0 1 (by simpa using hα₄), ?_⟩
      rw [ClassFormCharThree.toStructMatrix_a10, algA10Char3_eq, changeBasis_gl2Mk_eq_iff]
      simp only [hα₁, hα₂, hMα₃, hMβ₂, hMβ₃, hMβ₄, algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
        algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · push Not at hα₄
      have hβ₁ : M.β₁ ≠ 0 := by
        rw [StructMatrix.isNonZeroMul_alg_iff] at hM
        simpa [hα₁, hα₂, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄] using hM
      refine ⟨.a10 0, gl2Mk 0 1 M.β₁ 0 (by simp [hβ₁]), ?_⟩
      rw [ClassFormCharThree.toStructMatrix_a10, algA10Char3_eq, changeBasis_gl2Mk_eq_iff]
      simp only [hα₁, hα₂, hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄, algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
        algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Every non-trivial structure-constants matrix `M : StructMatrix F` over a field `F` of
characteristic `3` (`(3 : F) = 0`) reduces via `GL (Fin 2) F` basis change to `c.toStructMatrix`
for some canonical tag `c : ClassFormCharThree F` (Theorem 2.7, existence). -/
theorem exists_changeBasis_classFormCharThree (h3 : (3 : F) = 0) (M : StructMatrix F)
    (hM : NonAssocAlgebra.IsNonZeroMul M.Alg) :
    ∃ c : ClassFormCharThree F, ∃ g : GL (Fin 2) F, M.changeBasis g = c.toStructMatrix := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ :=
      StructMatrix.exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact ⟨.a1 α₁ α₂ α₄ β₁, g, by
      rw [ClassFormCharThree.toStructMatrix_a1, algA1Char3_eq, algA1_eq_mscA1, hg]⟩
  · push Not at hdet
    by_cases hrt : M.rightTrace₁ ≠ 0 ∨ M.rightTrace₂ ≠ 0
    · obtain ⟨g₁, hr1, hr2⟩ := exists_gl2_normalize_vec hrt
      set M₁ := M.changeBasis g₁
      have hdet₁ : M₁.traceDet = 0 :=
        (StructMatrix.traceDet_eq_zero_iff_of_changeBasis M g₁).mpr hdet
      have hr1' : M₁.rightTrace₁ = 1 := by rw [StructMatrix.rightTrace₁_changeBasis]; exact hr1
      have hr2' : M₁.rightTrace₂ = 0 := by rw [StructMatrix.rightTrace₂_changeBasis]; exact hr2
      have hl2' : M₁.leftTrace₂ = 0 := by
        rw [StructMatrix.traceDet_def, hr1', hr2'] at hdet₁; linear_combination -hdet₁
      obtain ⟨c, g₂, hg₂⟩ := exists_changeBasis_stratum2a_char3 h3 M₁ hr1' hr2' hl2'
      exact ⟨c, g₁ * g₂, by rw [← StructMatrix.changeBasis_mul]; exact hg₂⟩
    · push Not at hrt; rcases hrt with ⟨hr1, hr2⟩
      by_cases hlt : M.leftTrace₁ ≠ 0 ∨ M.leftTrace₂ ≠ 0
      · obtain ⟨g₁, hl1, hl2⟩ := exists_gl2_normalize_vec hlt
        set M₁ := M.changeBasis g₁
        have hl1' : M₁.leftTrace₁ = 1 := by rw [StructMatrix.leftTrace₁_changeBasis]; exact hl1
        have hl2' : M₁.leftTrace₂ = 0 := by rw [StructMatrix.leftTrace₂_changeBasis]; exact hl2
        have hr1' : M₁.rightTrace₁ = 0 := by
          simp [M₁, StructMatrix.rightTrace₁_changeBasis, hr1, hr2]
        have hr2' : M₁.rightTrace₂ = 0 := by
          simp [M₁, StructMatrix.rightTrace₂_changeBasis, hr1, hr2]
        obtain ⟨c, g₂, hg₂⟩ := exists_changeBasis_stratum2b_char3 h3 M₁ hl1' hl2' hr1' hr2'
        exact ⟨c, g₁ * g₂, by rw [← StructMatrix.changeBasis_mul]; exact hg₂⟩
      · push Not at hlt; rcases hlt with ⟨hl1, hl2⟩
        by_cases hα₄ : M.α₄ ≠ 0
        · let g₁ := gl2Mk 1 0 (-M.α₂ * M.α₄⁻¹) 1 (by simp)
          set M₁ := M.changeBasis g₁
          obtain ⟨t1, t2, t3, t4⟩ :=
            (StructMatrix.traces_eq_zero_iff_of_changeBasis M g₁).mpr ⟨hl1, hl2, hr1, hr2⟩
          obtain ⟨_, hα₂₁, _, _, _⟩ := changeBasis_lower_entries M (-M.α₂ * M.α₄⁻¹) one_ne_zero
          replace hα₂₁ : M₁.α₂ = 0 := by
            rw [mul_assoc, inv_mul_cancel₀ hα₄] at hα₂₁; linear_combination hα₂₁
          have hM₁ : NonAssocAlgebra.IsNonZeroMul M₁.Alg :=
            (NonAssocAlgebra.isNonZeroMul_congr (M.changeBasisAlgEquiv g₁)).mp hM
          obtain ⟨c, g₂, hg₂⟩ :=
            exists_changeBasis_stratum3_alpha2_zero h3 M₁ t1 t2 t3 t4 hα₂₁ hM₁
          exact ⟨c, g₁ * g₂, by rw [← StructMatrix.changeBasis_mul]; exact hg₂⟩
        · push Not at hα₄
          by_cases hα₂ : M.α₂ ≠ 0
          · have hd : M.α₂⁻¹ ≠ 0 := inv_ne_zero hα₂
            have hai : M.α₂ * M.α₂⁻¹ = 1 := mul_inv_cancel₀ hα₂
            have hMβ₂ : M.β₂ = -M.α₁ := by
              rw [StructMatrix.leftTrace₁_def] at hl1; linear_combination hl1
            have hMβ₃ : M.β₃ = -M.α₁ := by
              rw [StructMatrix.rightTrace₁_def] at hr1; linear_combination hr1
            have hMβ₄ : M.β₄ = -M.α₂ := by
              rw [StructMatrix.rightTrace₂_def] at hr2; linear_combination hr2
            have hMα₃ : M.α₃ = M.α₂ := by
              rw [StructMatrix.leftTrace₂_def] at hl2
              rw [StructMatrix.rightTrace₂_def] at hr2; linear_combination hl2 - hr2
            refine ⟨.a11 (M.β₁ * M.α₂), gl2Mk 1 0 (M.α₁ * M.α₂⁻¹) M.α₂⁻¹ (by simpa using hd), ?_⟩
            rw [ClassFormCharThree.toStructMatrix_a11, algA11Char3_eq, changeBasis_gl2Mk_eq_iff]
            simp only [hMα₃, hα₄, hMβ₂, hMβ₃, hMβ₄, algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
              algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
            exact ⟨by linear_combination (2 * M.α₁ * M.α₂⁻¹) * hai + M.α₁ * M.α₂⁻¹ * h3,
              by linear_combination M.α₂⁻¹ * hai, by linear_combination M.α₂⁻¹ * hai, by ring,
              by linear_combination (-M.β₁ - 3 * M.α₁ ^ 2 * M.α₂⁻¹) * hai -
                2 * M.α₁ ^ 2 * M.α₂⁻¹ * h3,
              by linear_combination (-2 * M.α₁ * M.α₂⁻¹) * hai - M.α₁ * M.α₂⁻¹ * h3,
              by linear_combination (-2 * M.α₁ * M.α₂⁻¹) * hai - M.α₁ * M.α₂⁻¹ * h3,
              by linear_combination -M.α₂⁻¹ * hai⟩
          · push Not at hα₂
            exact exists_changeBasis_stratum3_alpha2_zero h3 M hl1 hl2 hr1 hr2 hα₂ hM

end Existence

/-! ### 3. `SameClass` characterization (`nonempty_algEquiv_iff_sameClass`) -/

section SameClassProofs

variable {F : Type*} [Field F]

private theorem algA10_changeBasis_rat (h3 : (3 : F) = 0) {β₁ t : F}
    (hf1 : β₁ * t ^ 3 - 1 ≠ 0) (hq : β₁ * t ^ 2 + β₁ * t + 1 ≠ 0)
    (hf2 : β₁ ^ 2 * t ^ 3 + β₁ + 1 ≠ 0) :
    ∃ g : GL (Fin 2) F, (algA10 β₁).changeBasis g =
      algA10 ((β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 / (β₁ * t ^ 2 + β₁ * t + 1) ^ 3) := by
  set q := β₁ * t ^ 2 + β₁ * t + 1
  set s := q⁻¹
  set b := (2 * t + 1) * s; set d := (β₁ * t ^ 2 - 1) * s
  set a := b + 2 * b * d + d ^ 2; set c := d - d ^ 2 + β₁ * b ^ 2
  have hqs : q * s = 1 := mul_inv_cancel₀ hq
  have ha : a = ((2 * t + 1) * q + 2 * (2 * t + 1) * (β₁ * t ^ 2 - 1) +
      (β₁ * t ^ 2 - 1) ^ 2) * s ^ 2 := by
    dsimp only [a, b, d]; linear_combination -(2 * t + 1) * s * hqs
  have hc : c = ((β₁ * t ^ 2 - 1) * q - (β₁ * t ^ 2 - 1) ^ 2 +
      β₁ * (2 * t + 1) ^ 2) * s ^ 2 := by
    dsimp only [c, b, d]; linear_combination -(β₁ * t ^ 2 - 1) * s * hqs
  have hf1' : β₁ * t ^ 3 - 3 * t - 1 ≠ 0 := fun h ↦ hf1 (by linear_combination h + t * h3)
  have hf2' : β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2 ≠ 0 := fun h ↦
    hf2 (by linear_combination h - (2 * β₁ * t ^ 2 + β₁ * t - 1) * h3)
  have hdet_eq : a * d - b * c =
      (β₁ * t ^ 3 - 3 * t - 1) * (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) *
        s ^ 3 := by rw [ha, hc]; dsimp only [b, d, q]; ring
  have hdet : a * d - b * c ≠ 0 := by
    rw [hdet_eq]; exact mul_ne_zero (mul_ne_zero hf1' hf2') (pow_ne_zero 3 (inv_ne_zero hq))
  have hdiv : (β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 / q ^ 3 =
      (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 * s ^ 3 := by
    have hsq3 : (β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 =
        (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 := by
      linear_combination -(2 * β₁ * t ^ 2 + β₁ * t - 1) *
        (2 * β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + 2 * β₁ - 1) * h3
    rw [hsq3, div_eq_mul_inv, ← inv_pow]
  refine ⟨gl2Mk a b c d hdet, ?_⟩
  rw [changeBasis_gl2Mk_eq_iff]
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄]
  have hd2 : d * (a * d + c * b + c * d) - b * (β₁ * a * b - c * d) = a * d - b * c := by
    rw [hdet_eq, ha, hc]; dsimp only [b, d]
    linear_combination (β₁ * t ^ 3 - 3 * t - 1) *
      (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) * s ^ 3 * hqs
  exact ⟨by rw [ha, hc]; dsimp only [b, d, q]; ring, by linear_combination hd2,
    by linear_combination hd2, by dsimp only [a, c]; ring,
    by rw [hdiv, hdet_eq, ha, hc]; dsimp only [b, d, q]; ring,
    by dsimp only [a, b, c, d, s, q]; field_simp; ring,
    by dsimp only [a, b, c, d, s, q]; field_simp; ring,
    by dsimp only [a, c]; ring⟩

private theorem sameClass_a9_a9_of_changeBasis (h3 : (3 : F) = 0) {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA10 β₁).changeBasis g = algA10 β'₁) :
    (ClassFormCharThree.a9 β₁).SameClass (.a9 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, _, _, _⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  by_cases hb : b = 0
  · have had : a * d ≠ 0 := by simpa [hb] using hdet
    have hd : d ≠ 0 := right_ne_zero_of_mul had
    have hc_or : c = 0 ∨ 2 * a + c = 0 := by
      have hprod : d * c * (2 * a + c) = 0 := by
        linear_combination e1 + (β₁ * a ^ 2 - c ^ 2) * hb
      rcases mul_eq_zero.mp hprod with hdc | h2ac
      · exact Or.inl ((mul_eq_zero.mp hdc).resolve_left hd)
      · exact Or.inr h2ac
    rcases hc_or with hc0 | h2ac
    · have hd1 : d = 1 := mul_left_cancel₀ had (by
        linear_combination e2 + (β₁ * a * b - 2 * c * d - c) * hb - d ^ 2 * hc0)
      have ha1 : a = 1 := by
        linear_combination -e3 + (3 * d ^ 2 - β₁ * b ^ 2 + c) * hb + (d ^ 2 + d + 1 - a) * hd1
      left
      linear_combination -e4 + (-c * (2 * a + c) - a * c) * hc0 +
        β'₁ * c * hb + (β₁ * a ^ 2 + β₁ * a + β₁ - β'₁ * d) * ha1 - β'₁ * hd1
    · have hc : c = -2 * a := by linear_combination h2ac
      have hd1 : d = -1 := mul_left_cancel₀ had (by
        linear_combination -e2 - (β₁ * a * b - 2 * c * d - c) * hb + d ^ 2 * hc)
      have ha1 : a = 1 := by
        linear_combination e3 - (3 * d ^ 2 - β₁ * b ^ 2 + c) * hb - (d ^ 2 - d + 1 - a) * hd1
      right; left
      linear_combination e4 + (c ^ 2 + a * c - 2 * a ^ 2) * hc - β'₁ * c * hb +
        β'₁ * a * hd1 - (β'₁ + (β₁ - 4) * (a ^ 2 + a + 1)) * ha1 - (β₁ - 1) * h3
  · by_cases hc : c = 0
    · have had : a * d ≠ 0 := by simpa [hc] using hdet
      have ha : a ≠ 0 := left_ne_zero_of_mul had
      have hβ₁ : β₁ = 0 := by
        have h0 : b * (a ^ 2 * β₁) = 0 := by
          linear_combination -e1 + (2 * a * d + c * d + b * c) * hc
        exact ((mul_eq_zero.mp h0).resolve_left hb |> mul_eq_zero.mp).resolve_left
          (pow_ne_zero 2 ha)
      have hβ'₁ : β'₁ = 0 := mul_right_cancel₀ had (by
        linear_combination -e4 - (2 * a * c + c ^ 2 + a * c - β'₁ * b) * hc + a ^ 3 * hβ₁)
      exact Or.inl (by rw [hβ'₁, hβ₁])
    · set t := a * c⁻¹
      have hatc : a = t * c := by dsimp only [t]; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      by_cases ht1 : t = 1
      · have hac : a = c := by rw [hatc, ht1, one_mul]
        have hβ₁ : β₁ = 1 := by
          have h0 : c ^ 2 * b * (β₁ - 1) = 0 := by
            linear_combination -e1 + (2 * d * c - b * β₁ * (a + c)) * hac + d * c ^ 2 * h3
          linear_combination (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero 2 hc) hb)
        have hβ'₁ : β'₁ = 0 := mul_right_cancel₀ hdet (by
          linear_combination -e4 + (β₁ * (a ^ 2 + a * c + c ^ 2) - 3 * c ^ 2) * hac +
            c ^ 3 * hβ₁ - c ^ 3 * h3)
        exact Or.inr (Or.inl (by rw [hβ'₁, hβ₁]; linear_combination -h3))
      · have h2t1 : 2 * t + 1 ≠ 0 := fun h ↦ ht1 (by linear_combination -h + t * h3)
        set s := b * (2 * t + 1)⁻¹
        have hs : s ≠ 0 := mul_ne_zero hb (inv_ne_zero h2t1)
        have hbs : b = (2 * t + 1) * s := by
          dsimp only [s]; rw [mul_comm (2 * t + 1), mul_assoc, inv_mul_cancel₀ h2t1, mul_one]
        have hds : d = (β₁ * t ^ 2 - 1) * s := mul_right_cancel₀ h2t1 (by
          have h0 : c ^ 2 * (d * (2 * t + 1) - b * (β₁ * t ^ 2 - 1)) = 0 := by
            linear_combination e1 - (2 * d * c - b * β₁ * (a + t * c)) * hatc
          have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hc)
          linear_combination h1 + (β₁ * t ^ 2 - 1) * hbs)
        have hdet_cs : a * d - b * c = c * s * (β₁ * t ^ 3 - 3 * t - 1) := by
          linear_combination d * hatc - c * hbs + t * c * hds
        have hf1' : β₁ * t ^ 3 - 3 * t - 1 ≠ 0 := fun h ↦ hdet (by rw [hdet_cs, h, mul_zero])
        have hf1 : β₁ * t ^ 3 - 1 ≠ 0 := fun h ↦ hf1' (by linear_combination h - t * h3)
        set q := β₁ * t ^ 2 + β₁ * t + 1
        have hqs : q * s = 1 := by
          have h0 : c * s * (β₁ * t ^ 3 - 3 * t - 1) * (q * s - 1) = 0 := by
            dsimp only [q]
            linear_combination e2 + (d - d ^ 2 + β₁ * b ^ 2) * hatc +
              (-c - 2 * c * d + β₁ * t * c * (b + (2 * t + 1) * s)) * hbs -
              ((t + 1) * c * (d + (β₁ * t ^ 2 - 1) * s) - t * c + 2 * (2 * t + 1) * s * c) * hds
          linear_combination (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hc hs) hf1')
        have hq : q ≠ 0 := fun h ↦ zero_ne_one (by rw [h, zero_mul] at hqs; exact hqs)
        have hs_eq : s = q⁻¹ := mul_left_cancel₀ hq (by rw [hqs, mul_inv_cancel₀ hq])
        have hc_eq : c = d - d ^ 2 + β₁ * b ^ 2 := by
          have he3 := e3
          rw [hdet_cs, hbs, hds, hs_eq] at he3
          field_simp at he3
          rw [hbs, hds, hs_eq]
          apply mul_left_cancel₀ hf1'
          field_simp
          dsimp only [q] at he3 ⊢; linear_combination -he3
        have ha_eq : a = b + 2 * b * d + d ^ 2 := by
          rw [hatc, hc_eq, hbs, hds, hs_eq]; field_simp; dsimp only [q]; ring
        have ha_q : a = ((2 * t + 1) * q + 2 * (2 * t + 1) * (β₁ * t ^ 2 - 1) +
            (β₁ * t ^ 2 - 1) ^ 2) * s ^ 2 := by
          rw [ha_eq, hbs, hds]; linear_combination -(2 * t + 1) * s * hqs
        have hc_q : c = ((β₁ * t ^ 2 - 1) * q - (β₁ * t ^ 2 - 1) ^ 2 +
            β₁ * (2 * t + 1) ^ 2) * s ^ 2 := by
          rw [hc_eq, hbs, hds]; linear_combination -(β₁ * t ^ 2 - 1) * s * hqs
        have hdet_q : a * d - b * c = (β₁ * t ^ 3 - 3 * t - 1) *
            (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) * s ^ 3 := by
          rw [ha_q, hc_q, hbs, hds]; dsimp only [q]; ring
        have hf2' : β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2 ≠ 0 := fun h0 ↦
          hdet (by rw [hdet_q, h0, mul_zero, zero_mul])
        have hf2 : β₁ ^ 2 * t ^ 3 + β₁ + 1 ≠ 0 := fun h0 ↦
          hf2' (by linear_combination h0 + (2 * β₁ * t ^ 2 + β₁ * t - 1) * h3)
        have hβ'₁_eq : β'₁ = (β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 / q ^ 3 := by
          have hsq3 : (β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 =
              (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 := by
            linear_combination -(2 * β₁ * t ^ 2 + β₁ * t - 1) *
              (2 * β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + 2 * β₁ - 1) * h3
          have hdiv : (β₁ ^ 2 * t ^ 3 + β₁ + 1) ^ 2 / q ^ 3 =
              (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 * s ^ 3 := by
            rw [hsq3, div_eq_mul_inv, ← inv_pow, ← hs_eq]
          apply mul_right_cancel₀ hdet
          rw [← e4, hdiv, hdet_q, ha_q, hc_q]; dsimp only [q]; ring
        exact Or.inr (Or.inr ⟨t, ht1, hf1, hq, hf2, hβ'₁_eq⟩)

private theorem algA11_changeBasis_algA10 {β₁ β'₁ t : F} (ht : t ≠ 0) (hβ'₁ : β'₁ ≠ 0)
    (hne : β'₁ ^ 2 * t ^ 6 ≠ 1) (hrel : β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹) :
    ∃ g : GL (Fin 2) F, (algA11 β'₁).changeBasis g = algA10 β₁ := by
  have hb't : β'₁ * t ≠ 0 := mul_ne_zero hβ'₁ ht
  set u := (β'₁ * t)⁻¹
  set b := u; set d := t; set a := u + t ^ 2; set c := u ^ 2 * β'₁ + t
  have hdet_eq : a * d - b * c = (β'₁ ^ 2 * t ^ 6 - 1) * (β'₁ * u ^ 3) := by
    dsimp only [a, b, c, d, u]; field_simp; ring
  have hdet : a * d - b * c ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero hβ'₁ (pow_ne_zero 3 (inv_ne_zero hb't)))
  refine ⟨gl2Mk a b c d hdet, ?_⟩
  rw [changeBasis_gl2Mk_eq_iff]
  simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
    algA11_β₄, algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄]
  have hd1 : d * c ^ 2 - b * β'₁ * a ^ 2 = 0 := by dsimp only [a, b, c, d, u]; field_simp; ring
  have hd2 : d ^ 2 * c - β'₁ * b ^ 2 * a = a * d - b * c := by
    dsimp only [a, b, c, d, u]; field_simp
  have hd4 : d ^ 3 - β'₁ * b ^ 3 = a * d - b * c := by dsimp only [a, b, c, d]; ring
  have ht0 : t ≠ 0 := ht
  have hb1 : -c ^ 3 + β'₁ * a ^ 3 = β₁ * (a * d - b * c) := by
    rw [hrel]; dsimp only [a, b, c, d, u]; field_simp [ht0]; ring
  exact ⟨by linear_combination hd1, by linear_combination hd2, by linear_combination hd2,
    by linear_combination hd4, by linear_combination hb1,
    by dsimp only [a, b, c, d, u]; field_simp [ht0]; ring,
    by dsimp only [a, b, c, d, u]; field_simp [ht0]; ring,
    by linear_combination -hd4⟩

private theorem sameClass_a9_a10_of_changeBasis {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA11 β'₁).changeBasis g = algA10 β₁) :
    (ClassFormCharThree.a9 β₁).SameClass (.a10 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
    algA11_β₄, algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, _, _, _⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  have hacd : a = c * d := by
    have hmul : (a * d - b * c) * (a - c * d) = 0 := by linear_combination -a * e2 + b * e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdet)
  have hc : c ≠ 0 := fun h0 ↦ hdet (by linear_combination d * hacd + (d ^ 2 - b) * h0)
  have hd : d ≠ 0 := fun h0 ↦ by
    have ha0 : a = 0 := by linear_combination hacd + c * h0
    have hbc0 : b * c = 0 := by
      have h0' : β'₁ * b ^ 2 * a = 0 := by rw [ha0]; ring
      linear_combination e2 - c * d * h0 + h0' + d * ha0
    exact hdet (by linear_combination d * ha0 - hbc0)
  have hb'bd : β'₁ * b * d = 1 := by
    have h0 : c ^ 2 * d * (1 - β'₁ * b * d) = 0 := by
      linear_combination e1 + b * β'₁ * (a + c * d) * hacd
    linear_combination -(mul_eq_zero.mp h0).resolve_left (mul_ne_zero (pow_ne_zero 2 hc) hd)
  have hβ'₁ : β'₁ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_mul, zero_mul] at hb'bd; exact hb'bd)
  have hb : b ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, mul_zero, zero_mul] at hb'bd; exact hb'bd)
  have hne : β'₁ ^ 2 * d ^ 6 ≠ 1 := fun h1 ↦ by
    have h0 : b ^ 3 * (a * d - b * c) = 0 := by
      have hbbd3 : (β'₁ * b * d) ^ 3 = 1 := by rw [hb'bd, one_pow]
      linear_combination -b ^ 3 * e3 + β'₁ * b ^ 6 * h1 - b ^ 3 * d ^ 3 * hbbd3
    exact mul_ne_zero (pow_ne_zero 3 hb) hdet h0
  have hm1 : β'₁ * d ^ 3 - 1 ≠ 0 := fun h0 ↦ hne (by
    linear_combination (β'₁ * d ^ 3 + 1) * h0)
  have hc_eq : c = b ^ 2 * β'₁ + d := by
    have h0 : d * (β'₁ * d ^ 3 - 1) * (c - (b ^ 2 * β'₁ + d)) = 0 := by
      linear_combination -β'₁ * d ^ 2 * (e3 + d * hacd) +
        (c * d - b ^ 2 * β'₁ * d - d ^ 2 * (β'₁ * b * d + 1)) * hb'bd
    linear_combination (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hd hm1)
  have ha_eq : a = b + d ^ 2 := by
    linear_combination hacd + d * hc_eq + b * hb'bd
  have hbu : b = (β'₁ * d)⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination hb'bd)
  refine ⟨d, hd, hβ'₁, hne, mul_right_cancel₀ hdet ?_⟩
  rw [← e4, ha_eq, hc_eq, hbu]; field_simp; ring

private theorem algA12_changeBasis_algA10 (h3 : (3 : F) = 0) {β₁ β'₁ t s : F}
    (ht1 : t ≠ 1) (htn1 : t ≠ -1) (hs : s ≠ 0) (hb1 : β₁ = t ^ 3 - 1)
    (hsb : s ^ 2 * β'₁ = 1 - t ^ 2) :
    ∃ g : GL (Fin 2) F, (algA12 β'₁).changeBasis g = algA10 β₁ := by
  set b := s; set d := t; set a := s * (1 + 2 * t); set c := 1 + t - 2 * t ^ 2
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ht1.symm) (fun h ↦ htn1 (by linear_combination h))
  have hdet : a * d - b * c ≠ 0 := fun h0 ↦ mul_ne_zero hs h1mt2 (by
    dsimp only [a, b, c, d] at h0; linear_combination -h0 + s * t ^ 2 * h3)
  refine ⟨gl2Mk a b c d hdet, ?_⟩
  rw [changeBasis_gl2Mk_eq_iff]
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
    algA12_β₄, algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄]
  dsimp only [a, b, c, d]
  exact ⟨by linear_combination -s * (1 + 2 * t) ^ 2 * hsb,
    by linear_combination -s * (1 + 2 * t) * hsb, by linear_combination -s * (1 + 2 * t) * hsb,
    by linear_combination -s * hsb,
    by rw [hb1]; linear_combination s * (1 + 2 * t) ^ 3 * hsb +
      s * (-1 - 2 * t + 4 * t ^ 2 + 11 * t ^ 3 - 12 * t ^ 5) * h3,
    by linear_combination s * (1 + 2 * t) ^ 2 * hsb,
    by linear_combination s * (1 + 2 * t) ^ 2 * hsb,
    by linear_combination s * (1 + 2 * t) * hsb⟩

private theorem sameClass_a9_a11_of_changeBasis (h3 : (3 : F) = 0) {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA12 β'₁).changeBasis g = algA10 β₁) :
    (ClassFormCharThree.a9 β₁).SameClass (.a11 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
    algA12_β₄, algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
    algA10_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, eb2, _, eb4⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  have ha : a = b + 2 * b * d := mul_left_cancel₀ hdet (by linear_combination -a * e3 - b * eb4)
  have hc : c = d - d ^ 2 + β'₁ * b ^ 2 := mul_left_cancel₀ hdet (by
    linear_combination -c * e3 - d * eb4)
  have huv : a * d + b * c = a := mul_left_cancel₀ hdet (by linear_combination a * e2 + b * eb2)
  have hu2 : 2 * a * c = β₁ * b := mul_left_cancel₀ hdet (by linear_combination a * e1 + b * e4)
  have hdet_b : a * d - b * c = -(b ^ 3 * β'₁) := by linear_combination -e3 + b * d ^ 2 * h3
  have hb : b ≠ 0 := fun h0 ↦ hdet (by rw [hdet_b, h0]; ring)
  have hβ'₁ : β'₁ ≠ 0 := fun h0 ↦ hdet (by rw [hdet_b, h0]; ring)
  have hsb : b ^ 2 * β'₁ = 1 - d ^ 2 := by
    have h0 : b * (b ^ 2 * β'₁ - (1 - d ^ 2)) = 0 := by rw [ha, hc] at huv; linear_combination huv
    linear_combination (mul_eq_zero.mp h0).resolve_left hb
  have hd1 : d ≠ 1 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 hb) hβ'₁ (by rw [hsb, h0]; ring)
  have hdn1 : d ≠ -1 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 hb) hβ'₁ (by rw [hsb, h0]; ring)
  have hb1 : β₁ = d ^ 3 - 1 := mul_right_cancel₀ hb (by
    rw [← hu2, ha, hc]
    linear_combination 2 * b * (1 + 2 * d) * hsb + b * (1 + 2 * d - 3 * d ^ 3) * h3)
  exact ⟨d, b, hd1, hdn1, hb, hb1, hsb⟩

private theorem algA12_changeBasis_algA11 (h3 : (3 : F) = 0) {β₁ β'₁ s t : F} (hs : s ≠ 0)
    (ht : t ≠ 0) (hb1 : β₁ = t ^ 3) (hbp1 : β'₁ = -(s ^ 2)) :
    ∃ g : GL (Fin 2) F, (algA12 β'₁).changeBasis g = algA11 β₁ := by
  set b := t * s⁻¹; set d := t; set a := 2 * t ^ 2 * s⁻¹; set c := -2 * t ^ 2
  have h4 : (4 : F) ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h0 - h3)
  have hdet : a * d - b * c ≠ 0 := by
    rw [show a * d - b * c = 4 * t ^ 3 * s⁻¹ by dsimp only [a, b, c, d]; ring]
    exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 3 ht)) (inv_ne_zero hs)
  refine ⟨gl2Mk a b c d hdet, ?_⟩
  rw [changeBasis_gl2Mk_eq_iff]
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
    algA12_β₄, algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
    algA11_β₄]
  rw [hb1, hbp1]; dsimp only [a, b, c, d]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring, by field_simp; ring,
    by field_simp; linear_combination -12 * t ^ 6 * s * h3,
    by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

private theorem sameClass_a10_a11_of_changeBasis (h3 : (3 : F) = 0) {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA12 β'₁).changeBasis g = algA11 β₁) :
    (ClassFormCharThree.a10 β₁).SameClass (.a11 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
    algA12_β₄, algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
    algA11_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, eb2, _, eb4⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  have ha : a = 2 * b * d := mul_left_cancel₀ hdet (by linear_combination -a * e3 - b * eb4)
  have hc : c = β'₁ * b ^ 2 - d ^ 2 := mul_left_cancel₀ hdet (by
    linear_combination -c * e3 - d * eb4)
  have huv : a * d + b * c = 0 := mul_left_cancel₀ hdet (by linear_combination a * e2 + b * eb2)
  have hu2 : 2 * a * c = β₁ * b := mul_left_cancel₀ hdet (by linear_combination a * e1 + b * e4)
  have hdet_b : a * d - b * c = -(b ^ 3 * β'₁) := by linear_combination -e3 + b * d ^ 2 * h3
  have hb : b ≠ 0 := fun h0 ↦ hdet (by rw [hdet_b, h0]; ring)
  have hβ'₁ : β'₁ ≠ 0 := fun h0 ↦ hdet (by rw [hdet_b, h0]; ring)
  have hbp : β'₁ * b ^ 2 = -(d ^ 2) := by
    have h0 : b * (β'₁ * b ^ 2 + d ^ 2) = 0 := by rw [ha, hc] at huv; linear_combination huv
    linear_combination (mul_eq_zero.mp h0).resolve_left hb
  have hd : d ≠ 0 := fun h0 ↦ mul_ne_zero hβ'₁ (pow_ne_zero 2 hb) (by rw [hbp, h0]; ring)
  refine ⟨d * b⁻¹, -2 * d, mul_ne_zero hd (inv_ne_zero hb),
    mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_of_char_three h3)) hd,
    mul_right_cancel₀ hb (by rw [← hu2, ha, hc]; linear_combination 4 * b * d * hbp),
    mul_right_cancel₀ (pow_ne_zero 2 hb) ?_⟩
  have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  linear_combination hbp + d ^ 2 * (b * b⁻¹ + 1) * hb1

private theorem sameClass_a10_a10_of_changeBasis {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA11 β₁).changeBasis g = algA11 β'₁) :
    (ClassFormCharThree.a10 β₁).SameClass (.a10 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
    algA11_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, _, _, _⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  by_cases hb : b = 0
  · have had : a * d ≠ 0 := by simpa [hb] using hdet
    have hd : d ≠ 0 := right_ne_zero_of_mul had
    have hc : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      linear_combination e1 + β₁ * a ^ 2 * hb : d * c ^ 2 = 0)).resolve_left hd)
    have ha : a = d ^ 2 := mul_right_cancel₀ hd (by
      linear_combination -e3 - (β₁ * b ^ 2 - c) * hb)
    left; refine ⟨d, hd, mul_right_cancel₀ had ?_⟩
    linear_combination -e4 - c ^ 2 * hc + β'₁ * c * hb + β₁ * a * (a + d ^ 2) * ha
  · by_cases hd : d = 0
    · have hbc : b * c ≠ 0 := fun h0 ↦ hdet (by rw [hd, mul_zero, zero_sub, neg_eq_zero]; exact h0)
      have hβ₁ : β₁ ≠ 0 := fun h0 ↦ hdet (by
        linear_combination -e3 + d ^ 2 * hd - b ^ 3 * h0)
      have ha : a = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        linear_combination -e1 + c ^ 2 * hd : b * β₁ * a ^ 2 = 0)).resolve_left
        (mul_ne_zero hb hβ₁))
      have hc_eq : c = β₁ * b ^ 2 := mul_left_cancel₀ hb (by
        linear_combination e3 - (d ^ 2 - a) * hd)
      right; refine ⟨b, hb, mul_right_cancel₀ hbc ?_⟩
      linear_combination e4 + c * (c + β₁ * b ^ 2) * hc_eq - β₁ * a ^ 2 * ha + β'₁ * a * hd
    · by_cases ha : a = 0
      · exfalso; have hc0 : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
          linear_combination e1 + b * β₁ * a * ha : d * c ^ 2 = 0)).resolve_left hd)
        exact hdet (by rw [ha, hc0]; ring)
      · by_cases hc : c = 0
        · have hβ₁ : β₁ = 0 := ((mul_eq_zero.mp (by
            linear_combination -e1 + d * c * hc : b * β₁ * a ^ 2 = 0)).resolve_right
            (pow_ne_zero 2 ha) |> mul_eq_zero.mp).resolve_left hb
          have hβ'₁ : β'₁ = 0 := mul_right_cancel₀ hdet (by
            linear_combination -e4 - c ^ 2 * hc + a ^ 3 * hβ₁)
          exact Or.inl ⟨1, one_ne_zero, by rw [hβ'₁, hβ₁]; ring⟩
        · exfalso
          have hβ₁ : β₁ ≠ 0 := fun h0 ↦ mul_ne_zero hd (pow_ne_zero 2 hc) (by
            linear_combination e1 + b * a ^ 2 * h0)
          have hfac : (β₁ * a * b * c * d) * (a * d - b * c) = 0 := by
            linear_combination -d ^ 2 * c * e1 + d * c ^ 2 * e2
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ₁ ha) hb) hc) hd)
            hdet hfac

private theorem sameClass_a11_a11_of_changeBasis (h3 : (3 : F) = 0) {β₁ β'₁ : F} {g : GL (Fin 2) F}
    (h : (algA12 β₁).changeBasis g = algA12 β'₁) :
    (ClassFormCharThree.a11 β₁).SameClass (.a11 β'₁) := by
  obtain ⟨hdet, hg⟩ := eq_gl2Mk g; rw [hg, changeBasis_gl2Mk_eq_iff] at h
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
    algA12_β₄] at h
  obtain ⟨e1, e2, _, e3, e4, _, _, _⟩ := h
  set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
  have hb3 : β₁ * b ^ 3 = 0 := by linear_combination -e3 + b * d ^ 2 * h3
  by_cases hb : b = 0
  · have had : a * d ≠ 0 := by simpa [hb] using hdet
    have ha : a ≠ 0 := left_ne_zero_of_mul had
    have hd1 : d = 1 := mul_left_cancel₀ had (by
      linear_combination e2 + (β₁ * a * b - 2 * c * d - c) * hb)
    have hc : c = 0 := (mul_eq_zero.mp (by
      linear_combination e1 + (β₁ * a ^ 2 - c ^ 2) * hb - 2 * a * c * hd1 :
      2 * a * c = 0)).resolve_left (mul_ne_zero (two_ne_zero_of_char_three h3) ha)
    refine ⟨a, ha, mul_right_cancel₀ ha ?_⟩
    linear_combination -e4 - (2 * a * c + a * c) * hc + β'₁ * c * hb - β'₁ * a * hd1
  · have hβ₁ : β₁ = 0 := (mul_eq_zero.mp hb3).resolve_right (pow_ne_zero 3 hb)
    have hc : c = 0 := by
      have h0 : c * (2 * a * d + b * c) = 0 := by linear_combination e1 + b * a ^ 2 * hβ₁
      rcases mul_eq_zero.mp h0 with hc0 | h2ad
      · exact hc0
      · exfalso; exact hdet (by linear_combination -h2ad + a * d * h3)
    have had : a * d ≠ 0 := by simpa [hc] using hdet
    have hβ'₁ : β'₁ = 0 := mul_right_cancel₀ had (by
      linear_combination -e4 - (2 * a * c + a * c - β'₁ * b) * hc + a ^ 3 * hβ₁)
    exact ⟨1, one_ne_zero, by rw [hβ'₁, hβ₁]; ring⟩

private theorem algEquiv_of_sameClass_char3 (h3 : (3 : F) = 0) {c₁ c₂ : ClassFormCharThree F}
    (h : c₁.SameClass c₂) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) := by
  rw [StructMatrix.nonempty_algEquiv_iff_exists_changeBasis]
  cases c₁ <;> cases c₂ <;> try exact False.elim h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · rcases h with ⟨rfl, rfl, a, ha, rfl⟩
    refine ⟨gl2Mk 1 0 0 a (by simpa using ha), ?_⟩
    rw [ClassFormCharThree.toStructMatrix_a3, ClassFormCharThree.toStructMatrix_a3,
      algA3Char3_eq, algA3Char3_eq, changeBasis_gl2Mk_eq_iff]
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · subst h; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · rcases h with ⟨rfl, a, ha, rfl⟩
    refine ⟨gl2Mk 1 0 0 a (by simpa using ha), ?_⟩
    rw [ClassFormCharThree.toStructMatrix_a7, ClassFormCharThree.toStructMatrix_a7,
      algA7Char3_eq, algA7Char3_eq, changeBasis_gl2Mk_eq_iff]
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · subst h; exact ⟨1, StructMatrix.changeBasis_one _⟩
  · simp only [ClassFormCharThree.toStructMatrix_a9, algA9Char3_eq]
    rcases h with rfl | rfl | ⟨t, _, hf1, hq, hf2, rfl⟩
    · exact ⟨1, StructMatrix.changeBasis_one _⟩
    · refine ⟨gl2Mk 1 0 1 2 (by simpa using two_ne_zero_of_char_three h3), ?_⟩
      rw [changeBasis_gl2Mk_eq_iff]
      simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄, algA10_β₁, algA10_β₂, algA10_β₃,
        algA10_β₄]
      exact ⟨by linear_combination 2 * h3, by linear_combination 2 * h3,
        by linear_combination 2 * h3, by linear_combination 2 * h3,
        by linear_combination -(_ + 2) * h3, by linear_combination -2 * h3,
        by linear_combination -2 * h3, by linear_combination -2 * h3⟩
    · exact algA10_changeBasis_rat h3 hf1 hq hf2
  · simp only [ClassFormCharThree.toStructMatrix_a9, ClassFormCharThree.toStructMatrix_a10,
      algA9Char3_eq, algA10Char3_eq]
    rcases h with ⟨t, ht, hβ'₁, hne, hrel⟩
    obtain ⟨g, hg⟩ := algA11_changeBasis_algA10 ht hβ'₁ hne hrel
    exact ⟨g⁻¹, by rw [← hg, StructMatrix.changeBasis_mul, mul_inv_cancel,
      StructMatrix.changeBasis_one]⟩
  · simp only [ClassFormCharThree.toStructMatrix_a9, ClassFormCharThree.toStructMatrix_a11,
      algA9Char3_eq, algA11Char3_eq]
    rcases h with ⟨t, s, ht1, htn1, hs, hb1, hsb⟩
    obtain ⟨g, hg⟩ := algA12_changeBasis_algA10 h3 ht1 htn1 hs hb1 hsb
    exact ⟨g⁻¹, by rw [← hg, StructMatrix.changeBasis_mul, mul_inv_cancel,
      StructMatrix.changeBasis_one]⟩
  · simp only [ClassFormCharThree.toStructMatrix_a9, ClassFormCharThree.toStructMatrix_a10,
      algA9Char3_eq, algA10Char3_eq]
    rcases h with ⟨t, ht, hβ'₁, hne, hrel⟩; exact algA11_changeBasis_algA10 ht hβ'₁ hne hrel
  · rename_i β₁ β'₁
    simp only [ClassFormCharThree.toStructMatrix_a10, algA10Char3_eq]
    rcases h with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨gl2Mk (b ^ 2) 0 0 b (by simpa using mul_ne_zero (pow_ne_zero 2 hb) hb), ?_⟩
      rw [changeBasis_gl2Mk_eq_iff]
      simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
        algA11_β₄]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · by_cases hβ : β₁ = 0
      · rw [hβ]; exact ⟨1, by simp [StructMatrix.changeBasis_one]⟩
      · refine ⟨gl2Mk 0 a (β₁ * a ^ 2) 0 (by simp [ha, hβ]), ?_⟩
        rw [changeBasis_gl2Mk_eq_iff]
        simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄, algA11_β₁, algA11_β₂, algA11_β₃,
          algA11_β₄]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · simp only [ClassFormCharThree.toStructMatrix_a10, ClassFormCharThree.toStructMatrix_a11,
      algA10Char3_eq, algA11Char3_eq]
    rcases h with ⟨s, t, hs, ht, hb1, hbp1⟩
    obtain ⟨g, hg⟩ := algA12_changeBasis_algA11 h3 hs ht hb1 hbp1
    exact ⟨g⁻¹, by rw [← hg, StructMatrix.changeBasis_mul, mul_inv_cancel,
      StructMatrix.changeBasis_one]⟩
  · simp only [ClassFormCharThree.toStructMatrix_a9, ClassFormCharThree.toStructMatrix_a11,
      algA9Char3_eq, algA11Char3_eq]
    rcases h with ⟨t, s, ht1, htn1, hs, hb1, hsb⟩
    exact algA12_changeBasis_algA10 h3 ht1 htn1 hs hb1 hsb
  · simp only [ClassFormCharThree.toStructMatrix_a10, ClassFormCharThree.toStructMatrix_a11,
      algA10Char3_eq, algA11Char3_eq]
    rcases h with ⟨s, t, hs, ht, hb1, hbp1⟩
    exact algA12_changeBasis_algA11 h3 hs ht hb1 hbp1
  · simp only [ClassFormCharThree.toStructMatrix_a11, algA11Char3_eq]
    rcases h with ⟨a, ha, rfl⟩
    refine ⟨gl2Mk a 0 0 1 (by simpa using ha), ?_⟩
    rw [changeBasis_gl2Mk_eq_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄, algA12_β₁, algA12_β₂, algA12_β₃,
      algA12_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private def tagStratum : ClassFormCharThree F → Fin 4
  | .a1 .. => 0
  | .a2 .. | .a3 .. | .a4 .. | .a5 .. => 1
  | .a6 .. | .a7 .. | .a8 .. => 2
  | .a9 .. | .a10 .. | .a11 .. => 3

private theorem tagStratum_eq_of_changeBasis {c₁ c₂ : ClassFormCharThree F} {g : GL (Fin 2) F}
    (h : c₁.toStructMatrix.changeBasis g = c₂.toStructMatrix) :
    tagStratum c₁ = tagStratum c₂ := by
  have htd : c₁.toStructMatrix.traceDet = 0 ↔ c₂.toStructMatrix.traceDet = 0 := by
    rw [← h, StructMatrix.traceDet_eq_zero_iff_of_changeBasis]
  have htr0 : (c₁.toStructMatrix.leftTrace₁ = 0 ∧ c₁.toStructMatrix.leftTrace₂ = 0 ∧
      c₁.toStructMatrix.rightTrace₁ = 0 ∧ c₁.toStructMatrix.rightTrace₂ = 0) ↔
      (c₂.toStructMatrix.leftTrace₁ = 0 ∧ c₂.toStructMatrix.leftTrace₂ = 0 ∧
        c₂.toStructMatrix.rightTrace₁ = 0 ∧ c₂.toStructMatrix.rightTrace₂ = 0) := by
    rw [← h, StructMatrix.traces_eq_zero_iff_of_changeBasis]
  have hr0 : (c₁.toStructMatrix.rightTrace₁ = 0 ∧ c₁.toStructMatrix.rightTrace₂ = 0) ↔
      (c₂.toStructMatrix.rightTrace₁ = 0 ∧ c₂.toStructMatrix.rightTrace₂ = 0) := by
    refine ⟨fun ⟨r1, r2⟩ ↦ ⟨?_, ?_⟩, fun ⟨r1, r2⟩ ↦ ?_⟩
    · rw [← h, StructMatrix.rightTrace₁_changeBasis, r1, r2]; ring
    · rw [← h, StructMatrix.rightTrace₂_changeBasis, r1, r2]; ring
    · have hinv : c₂.toStructMatrix.changeBasis g⁻¹ = c₁.toStructMatrix := by
        rw [← h, StructMatrix.changeBasis_mul, mul_inv_cancel, StructMatrix.changeBasis_one]
      exact ⟨by rw [← hinv, StructMatrix.rightTrace₁_changeBasis, r1, r2]; ring,
        by rw [← hinv, StructMatrix.rightTrace₂_changeBasis, r1, r2]; ring⟩
  cases c₁ <;> cases c₂ <;> first | rfl | (
    exfalso
    simp only [ClassFormCharThree.toStructMatrix_a1, ClassFormCharThree.toStructMatrix_a2,
      ClassFormCharThree.toStructMatrix_a3, ClassFormCharThree.toStructMatrix_a4,
      ClassFormCharThree.toStructMatrix_a5, ClassFormCharThree.toStructMatrix_a6,
      ClassFormCharThree.toStructMatrix_a7, ClassFormCharThree.toStructMatrix_a8,
      ClassFormCharThree.toStructMatrix_a9, ClassFormCharThree.toStructMatrix_a10,
      ClassFormCharThree.toStructMatrix_a11,
      algA1Char3_eq, algA2Char3_eq, algA3Char3_eq, algA4Char3_eq, algA5Char3_eq,
      algA6Char3_eq, algA7Char3_eq, algA8Char3_eq, algA9Char3_eq, algA10Char3_eq,
      algA11Char3_eq] at htd htr0 hr0
    simp at htd htr0 hr0)

private theorem sameClass_stratum2_of_lower (h3 : (3 : F) = 0) {c₁ c₂ : ClassFormCharThree F}
    {c d : F} (hd : d ≠ 0)
    (h : c₁.toStructMatrix.changeBasis (gl2Mk 1 0 c d (by simpa using hd)) = c₂.toStructMatrix)
    (hs1 : tagStratum c₁ = 1 ∨ tagStratum c₁ = 2) (hs2 : tagStratum c₁ = tagStratum c₂) :
    c₁.SameClass c₂ := by
  obtain ⟨e4, e2, e1, eb2, eb1⟩ := changeBasis_lower_entries c₁.toStructMatrix c hd
  rw [h] at e4 e2 e1 eb2 eb1
  cases c₁ <;> cases c₂ <;>
    try (exfalso; simp [tagStratum] at hs1 hs2; done)
  all_goals simp only [ClassFormCharThree.toStructMatrix_a2, ClassFormCharThree.toStructMatrix_a3,
    ClassFormCharThree.toStructMatrix_a4, ClassFormCharThree.toStructMatrix_a5,
    ClassFormCharThree.toStructMatrix_a6, ClassFormCharThree.toStructMatrix_a7,
    ClassFormCharThree.toStructMatrix_a8,
    algA2Char3_eq, algA3Char3_eq, algA4Char3_eq, algA5Char3_eq, algA6Char3_eq, algA7Char3_eq,
    algA8Char3_eq, algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄, algA2_β₁, algA2_β₂, algA2_β₃,
    algA2_β₄, algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄,
    algA4_α₁, algA4_α₂, algA4_α₃, algA4_α₄, algA4_β₁, algA4_β₂, algA4_β₃, algA4_β₄,
    algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄, algA5_β₁, algA5_β₂, algA5_β₃, algA5_β₄,
    algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄, algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄,
    algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄,
    algA8_α₁, algA8_α₂, algA8_α₃, algA8_α₄, algA8_β₁, algA8_β₂, algA8_β₃, algA8_β₄]
              at e4 e2 e1 eb2 eb1 ⊢
  · rename_i α₁ α₄ β₂ hα₄ _ _ _ _
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    have hd1 : d = 1 := by rw [hc] at eb1; linear_combination eb1
    rw [hc] at e1 eb2; rw [hd1] at e4
    exact ⟨by linear_combination -e1, by linear_combination -e4, by linear_combination -eb2⟩
  · rename_i α₁ α₄ β₂ hα₄ _ _ _
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    rw [hc] at eb1; exact one_ne_zero (by linear_combination -eb1)
  · rename_i α₁ α₄ β₂ hα₄ _ _
    exact mul_ne_zero (pow_ne_zero 2 hd) hα₄ (by linear_combination -e4)
  · rename_i α₁ α₄ β₂ hα₄ _
    exact mul_ne_zero (pow_ne_zero 2 hd) hα₄ (by linear_combination -e4)
  · rename_i α₁ α₄ β₂ α'₁ α'₄ β'₂ hα'₄
    have hα₄ : α₄ ≠ 0 := fun h0 ↦ hα'₄ (by rw [e4, h0, mul_zero])
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    rw [hc] at eb1; exact hd (by linear_combination eb1)
  · rename_i α₁ α₄ β₂ α'₁ α'₄ β'₂
    have hca4 : c * α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e2)).resolve_left hd
    exact ⟨by linear_combination -e1 - c * hca4, by linear_combination -eb2 + c * hca4,
      d, hd, e4⟩
  · rename_i α₁ α₄ β₂ β'₁ β'₂
    have hα₄ : α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e4)).resolve_left
      (pow_ne_zero 2 hd)
    exact zero_ne_one (by rw [hα₄] at e2; linear_combination -e2)
  · rename_i α₁ α₄ β₂ α'₁
    have hα₄ : α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e4)).resolve_left
      (pow_ne_zero 2 hd)
    rw [hα₄] at e1 eb2 eb1
    exact hd (by linear_combination eb1 - c * eb2 + 2 * c * e1)
  · rename_i _ _ _ _ _ hα'₄; exact hα'₄ (by linear_combination e4)
  · exact hd (by linear_combination -e2)
  · have hc : c = 0 := (mul_eq_zero.mp (by linear_combination -e1 : 2 * c = 0)).resolve_left
      (two_ne_zero_of_char_three h3)
    have hd1 : d = 1 := by linear_combination -e2
    rw [hc, hd1] at eb1; rw [hc] at eb2
    exact ⟨by linear_combination -eb1, by linear_combination -eb2⟩
  · exact hd (by linear_combination -e2)
  · rename_i _ _ _ _ hα'₄; exact hα'₄ (by linear_combination e4)
  · exact one_ne_zero (by linear_combination -eb1)
  · exact zero_ne_one (by linear_combination -e2)
  · change _ = _; linear_combination -e1
  · rename_i α₁ α₄ hα₄ _ _ _
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    have hd1 : d = 1 := by rw [hc] at eb1; linear_combination eb1
    rw [hc] at e1; rw [hd1] at e4
    exact ⟨by linear_combination -e1, by linear_combination -e4⟩
  · rename_i α₁ α₄ hα₄ _ _
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    rw [hc] at eb1; exact one_ne_zero (by linear_combination -eb1)
  · rename_i α₁ α₄ hα₄ _
    exact mul_ne_zero (pow_ne_zero 2 hd) hα₄ (by linear_combination -e4)
  · rename_i α₁ α₄ α'₁ α'₄ hα'₄
    have hα₄ : α₄ ≠ 0 := fun h0 ↦ hα'₄ (by rw [e4, h0, mul_zero])
    have hc : c = 0 := ((mul_eq_zero.mp (by linear_combination -e2 : d * (c * α₄) = 0)).resolve_left
      hd |> mul_eq_zero.mp).resolve_right hα₄
    rw [hc] at eb1; exact hd (by linear_combination eb1)
  · rename_i α₁ α₄ α'₁ α'₄
    have hca4 : c * α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e2)).resolve_left hd
    exact ⟨by linear_combination -e1 - c * hca4, d, hd, e4⟩
  · rename_i α₁ α₄ β'₁
    have hα₄ : α₄ = 0 := (mul_eq_zero.mp (by linear_combination -e4)).resolve_left
      (pow_ne_zero 2 hd)
    exact zero_ne_one (by rw [hα₄] at e2; linear_combination -e2)
  · rename_i _ _ _ hα'₄; exact hα'₄ (by linear_combination e4)
  · exact hd (by linear_combination -e2)
  · have hc : c = 0 := (mul_eq_zero.mp (by linear_combination -e1 : 2 * c = 0)).resolve_left
      (two_ne_zero_of_char_three h3)
    have hd1 : d = 1 := by linear_combination -e2
    rw [hc, hd1] at eb1; change _ = _; linear_combination -eb1

private theorem sameClass_of_changeBasis_char3 (h3 : (3 : F) = 0) {c₁ c₂ : ClassFormCharThree F}
    {g : GL (Fin 2) F} (h : c₁.toStructMatrix.changeBasis g = c₂.toStructMatrix) :
    c₁.SameClass c₂ := by
  have hs := tagStratum_eq_of_changeBasis h
  rcases hsc : (tagStratum c₁).val with _ | _ | _ | _
  · cases c₁ <;> cases c₂ <;> try (exfalso; simp [tagStratum] at hsc hs; done)
    simp only [ClassFormCharThree.toStructMatrix_a1, algA1Char3_eq] at h
    have hP := congrArg traceMatrix h
    rw [traceMatrix_changeBasis, traceMatrix_algA1, traceMatrix_algA1, Matrix.one_mul] at hP
    have hg1 : g = 1 := Units.ext hP; rw [hg1, StructMatrix.changeBasis_one] at h
    exact ⟨by simpa using congrArg StructMatrix.α₁ h, by simpa using congrArg StructMatrix.α₂ h,
      by simpa using congrArg StructMatrix.α₄ h, by simpa using congrArg StructMatrix.β₁ h⟩
  · have hs1 : tagStratum c₁ = 1 := Fin.ext hsc
    have htr : c₁.toStructMatrix.rightTrace₁ = 1 ∧ c₁.toStructMatrix.rightTrace₂ = 0 ∧
        c₂.toStructMatrix.rightTrace₁ = 1 ∧ c₂.toStructMatrix.rightTrace₂ = 0 := by
      cases c₁ <;> cases c₂ <;> try (exfalso; simp [tagStratum] at hs1 hs; done)
      all_goals simp [ClassFormCharThree.toStructMatrix_a2,
        ClassFormCharThree.toStructMatrix_a3, ClassFormCharThree.toStructMatrix_a4,
        ClassFormCharThree.toStructMatrix_a5, algA2Char3_eq, algA3Char3_eq,
        algA4Char3_eq, algA5Char3_eq]
    obtain ⟨d, hd, hg⟩ := gl2_lower_of_traces h (Or.inl htr); rw [hg] at h
    exact sameClass_stratum2_of_lower h3 hd h (Or.inl hs1) hs
  · have hs1 : tagStratum c₁ = 2 := Fin.ext hsc
    have htr : c₁.toStructMatrix.leftTrace₁ = 1 ∧ c₁.toStructMatrix.leftTrace₂ = 0 ∧
        c₂.toStructMatrix.leftTrace₁ = 1 ∧ c₂.toStructMatrix.leftTrace₂ = 0 := by
      cases c₁ <;> cases c₂ <;> try (exfalso; simp [tagStratum] at hs1 hs; done)
      all_goals simp [ClassFormCharThree.toStructMatrix_a6,
        ClassFormCharThree.toStructMatrix_a7, ClassFormCharThree.toStructMatrix_a8,
        algA6Char3_eq, algA7Char3_eq, algA8Char3_eq]
    obtain ⟨d, hd, hg⟩ := gl2_lower_of_traces h (Or.inr htr); rw [hg] at h
    exact sameClass_stratum2_of_lower h3 hd h (Or.inr hs1) hs
  · have hs3 : tagStratum c₁ = 3 := Fin.ext (Nat.eq_of_lt_succ_of_not_lt (tagStratum c₁).isLt
      (by omega))
    cases c₁ <;> cases c₂ <;> try (exfalso; simp [tagStratum] at hs3 hs; done)
    all_goals simp only [ClassFormCharThree.toStructMatrix_a9,
      ClassFormCharThree.toStructMatrix_a10, ClassFormCharThree.toStructMatrix_a11,
      algA9Char3_eq, algA10Char3_eq, algA11Char3_eq] at h
    · exact sameClass_a9_a9_of_changeBasis h3 h
    · exact sameClass_a9_a10_of_changeBasis (by
        rw [← h, StructMatrix.changeBasis_mul, mul_inv_cancel, StructMatrix.changeBasis_one])
    · exact sameClass_a9_a11_of_changeBasis h3 (by
        rw [← h, StructMatrix.changeBasis_mul, mul_inv_cancel, StructMatrix.changeBasis_one])
    · exact sameClass_a9_a10_of_changeBasis h
    · exact sameClass_a10_a10_of_changeBasis h
    · exact sameClass_a10_a11_of_changeBasis h3 (by
        rw [← h, StructMatrix.changeBasis_mul, mul_inv_cancel, StructMatrix.changeBasis_one])
    · exact sameClass_a9_a11_of_changeBasis h3 h
    · exact sameClass_a10_a11_of_changeBasis h3 h
    · exact sameClass_a11_a11_of_changeBasis h3 h

end SameClassProofs

/-! ### 4. Public Theorem 2.7 classification API and Erratum 3 counterexample -/

namespace ClassFormCharThree

variable {F : Type*} [Field F]

/-- Two Theorem 2.7 canonical tags define isomorphic two-dimensional algebras over `F`
(`(3 : F) = 0`) if and only if `c₁.SameClass c₂`. -/
theorem nonempty_algEquiv_iff_sameClass (h3 : (3 : F) = 0) (c₁ c₂ : ClassFormCharThree F) :
    Nonempty (c₁.toStructMatrix.Alg ≃ₙₐ[F] c₂.toStructMatrix.Alg) ↔ c₁.SameClass c₂ := by
  refine ⟨fun he ↦ ?_, algEquiv_of_sameClass_char3 h3⟩
  obtain ⟨g, hg⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mp he
  exact sameClass_of_changeBasis_char3 h3 hg

/-- `ClassFormCharThree.SameClass` is an equivalence relation in characteristic `3`. -/
theorem equivalence_sameClass (h3 : (3 : F) = 0) :
    Equivalence (ClassFormCharThree.SameClass (F := F)) := by
  refine ⟨fun c ↦ ?_, fun h ↦ ?_, fun h₁₂ h₂₃ ↦ ?_⟩
  · exact (nonempty_algEquiv_iff_sameClass h3 c c).mp
      ⟨c.toStructMatrix.changeBasisAlgEquiv 1 |>.trans (by rw [StructMatrix.changeBasis_one])⟩
  · obtain ⟨e⟩ := (nonempty_algEquiv_iff_sameClass h3 _ _).mpr h
    exact (nonempty_algEquiv_iff_sameClass h3 _ _).mp ⟨e.symm⟩
  · obtain ⟨e₁₂⟩ := (nonempty_algEquiv_iff_sameClass h3 _ _).mpr h₁₂
    obtain ⟨e₂₃⟩ := (nonempty_algEquiv_iff_sameClass h3 _ _).mpr h₂₃
    exact (nonempty_algEquiv_iff_sameClass h3 _ _).mp ⟨e₁₂.trans e₂₃⟩

/-- Isomorphism criterion between `A_{9,3}(β₁)` and `A_{9,3}(β'₁)` in characteristic `3`
(incorporating Erratum 3). -/
theorem nonempty_algEquiv_algA9Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA9Char3 β₁).Alg ≃ₙₐ[F] (algA9Char3 β'₁).Alg) ↔
      β'₁ = β₁ ∨ β'₁ = 2 * β₁ + 1 ∨
        ∃ a : F, a ≠ 1 ∧ β₁ * a ^ 3 - 1 ≠ 0 ∧ β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 ∧
          β₁ ^ 2 * a ^ 3 + β₁ + 1 ≠ 0 ∧
          β'₁ = (β₁ ^ 2 * a ^ 3 + β₁ + 1) ^ 2 / (β₁ * a ^ 2 + β₁ * a + 1) ^ 3 :=
  nonempty_algEquiv_iff_sameClass h3 (.a9 β₁) (.a9 β'₁)

/-- Isomorphism criterion between `A_{10,3}(β₁)` and `A_{10,3}(β'₁)` in characteristic `3`. -/
theorem nonempty_algEquiv_algA10Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA10Char3 β₁).Alg ≃ₙₐ[F] (algA10Char3 β'₁).Alg) ↔
      (∃ b : F, b ≠ 0 ∧ β'₁ = b ^ 3 * β₁) ∨ (∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 3 * β₁ ^ 2) :=
  nonempty_algEquiv_iff_sameClass h3 (.a10 β₁) (.a10 β'₁)

/-- Isomorphism criterion between `A_{11,3}(β₁)` and `A_{11,3}(β'₁)` in characteristic `3`. -/
theorem nonempty_algEquiv_algA11Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA11Char3 β₁).Alg ≃ₙₐ[F] (algA11Char3 β'₁).Alg) ↔
      ∃ a : F, a ≠ 0 ∧ β'₁ = a ^ 2 * β₁ :=
  nonempty_algEquiv_iff_sameClass h3 (.a11 β₁) (.a11 β'₁)

/-- Cross-family isomorphism criterion between `A_{9,3}(β₁)` and `A_{10,3}(β'₁)` in characteristic
`3`. -/
theorem nonempty_algEquiv_algA9Char3_algA10Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA9Char3 β₁).Alg ≃ₙₐ[F] (algA10Char3 β'₁).Alg) ↔
      ∃ t : F, t ≠ 0 ∧ β'₁ ≠ 0 ∧ β'₁ ^ 2 * t ^ 6 ≠ 1 ∧
        β₁ = β'₁ * t ^ 3 + 2 + (β'₁ * t ^ 3)⁻¹ :=
  nonempty_algEquiv_iff_sameClass h3 (.a9 β₁) (.a10 β'₁)

/-- Cross-family isomorphism criterion between `A_{9,3}(β₁)` and `A_{11,3}(β'₁)` in characteristic
`3`. -/
theorem nonempty_algEquiv_algA9Char3_algA11Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA9Char3 β₁).Alg ≃ₙₐ[F] (algA11Char3 β'₁).Alg) ↔
      ∃ t s : F, t ≠ 1 ∧ t ≠ -1 ∧ s ≠ 0 ∧ β₁ = t ^ 3 - 1 ∧ s ^ 2 * β'₁ = 1 - t ^ 2 :=
  nonempty_algEquiv_iff_sameClass h3 (.a9 β₁) (.a11 β'₁)

/-- Cross-family isomorphism criterion between `A_{10,3}(β₁)` and `A_{11,3}(β'₁)` in characteristic
`3`. -/
theorem nonempty_algEquiv_algA10Char3_algA11Char3_iff (h3 : (3 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA10Char3 β₁).Alg ≃ₙₐ[F] (algA11Char3 β'₁).Alg) ↔
      ∃ s t : F, s ≠ 0 ∧ t ≠ 0 ∧ β₁ = t ^ 3 ∧ β'₁ = -(s ^ 2) :=
  nonempty_algEquiv_iff_sameClass h3 (.a10 β₁) (.a11 β'₁)

end ClassFormCharThree

section AbstractClassification

variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Theorem 2.7 (complete classification in characteristic `3`): every non-trivial two-dimensional
algebra `A` over a field `F` with `(3 : F) = 0` is isomorphic to `c.toStructMatrix.Alg` for some
canonical tag `c : ClassFormCharThree F`, and any tag `c'` is isomorphic to `A` if and only if
`c.SameClass c'`. -/
theorem exists_algEquiv_and_unique_classFormCharThree (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hA : NonAssocAlgebra.IsNonZeroMul A) :
    ∃ c : ClassFormCharThree F,
      Nonempty (A ≃ₙₐ[F] c.toStructMatrix.Alg) ∧
      ∀ c' : ClassFormCharThree F,
        Nonempty (A ≃ₙₐ[F] c'.toStructMatrix.Alg) ↔ c.SameClass c' := by
  obtain ⟨M, ⟨eM⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix hdim
  have hM : NonAssocAlgebra.IsNonZeroMul M.Alg := (NonAssocAlgebra.isNonZeroMul_congr eM).mp hA
  obtain ⟨c, g, hg⟩ := exists_changeBasis_classFormCharThree h3 M hM
  obtain ⟨ec⟩ := (StructMatrix.nonempty_algEquiv_iff_exists_changeBasis M c.toStructMatrix).mpr
    ⟨g, hg⟩
  have e : A ≃ₙₐ[F] c.toStructMatrix.Alg := eM.trans ec
  refine ⟨c, ⟨e⟩, fun c' ↦ ⟨fun ⟨e'⟩ ↦ ?_, fun hsc ↦ ?_⟩⟩
  · exact (ClassFormCharThree.nonempty_algEquiv_iff_sameClass h3 c c').mp ⟨e.symm.trans e'⟩
  · obtain ⟨e'⟩ := (ClassFormCharThree.nonempty_algEquiv_iff_sameClass h3 c c').mpr hsc
    exact ⟨e.trans e'⟩

end AbstractClassification

section Erratum3

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Erratum 3 witness over `ZMod 3`: `A_{9,3}(1) ≃ A_{9,3}(0)` holds over `ZMod 3`, whereas the
unamended source guard $(\beta_1 a^3 - 1)(\beta_1 a^2 + \beta_1 a + 1)(\beta_1^2 a^3 + \beta_1 + 1)
\neq 0$ fails for every `a : ZMod 3` when $\beta_1 = 1$. -/
theorem erratum3_algA9_one_zero_zmod3 :
    Nonempty ((algA9Char3 (1 : ZMod 3)).Alg ≃ₙₐ[ZMod 3] (algA9Char3 (0 : ZMod 3)).Alg) ∧
      ¬ ∃ a : ZMod 3,
        ((1 : ZMod 3) * a ^ 3 - 1) * (1 * a ^ 2 + 1 * a + 1) * (1 ^ 2 * a ^ 3 + 1 + 1) ≠ 0 ∧
        (0 : ZMod 3) =
          if a = 1 then 2 * (1 : ZMod 3) + 1
          else (1 ^ 2 * a ^ 3 + 1 + 1) ^ 2 / (1 * a ^ 2 + 1 * a + 1) ^ 3 := by
  refine ⟨(ClassFormCharThree.nonempty_algEquiv_algA9Char3_iff
    (F := ZMod 3) (by decide) 1 0).mpr (Or.inr (Or.inl (by decide))), ?_⟩
  rintro ⟨a, hnz, heq⟩
  rcases eq_or_ne a 1 with rfl | ha1
  · exact absurd hnz (by decide)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha1] at heq
    have hd : (1 * a ^ 2 + 1 * a + 1 : ZMod 3) ^ 3 ≠ 0 := by
      fin_cases a <;> first | exact absurd rfl ha1 | decide
    rw [eq_div_iff hd] at heq
    fin_cases a <;> first | exact absurd rfl ha1 | exact absurd heq (by decide)

end Erratum3

end Papers.arxiv_2409_08814
