module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03294.FiniteCrypto
public import Papers.arxiv_2404_03294.Tropical

/-!
# Source Discrepancy Counterexamples for `arXiv:2404.03294v1`

This module provides compiling counterexamples on genuine mathematical carriers for two
unconditional system-compatibility claims in `Fuzzy.tex`
(`arXiv:2404.03294v1`), documented in `README.md#formalization-notes`.

## Main declarations

- `counterexample_solucionSemianilloTropical`: disproves the unqualified existence statement of
  Theorem `\ref{solucionSemianilloTropical}` (`Fuzzy.tex:266–268`) and Corollary
  `\ref{caracterizacionMaximo}` (`Fuzzy.tex:292–294`) over `(ℝ, max, +)` (`MaxTropical ℝ`).
- `counterexample_finiteSemiringUnconditional`: disproves the unqualified compatibility statement
  of the Section 4 theorem (`Fuzzy.tex:659–667`) over `BoolSemifield`.

## Source correspondence

- `Fuzzy.tex` (lines 266–268, 292–294, and 659–667).
- Compatibility-guarded theorems: `solucion_semianillo_tropical_repaired`,
  `caracterizacion_maximo_repaired` (`Tropical.lean`), and
  `finite_semiring_maximal_solution_repaired`, `finite_semiring_compatible_iff`
  (`FiniteCrypto.lean`).
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-- **Counterexample to Theorem `\ref{solucionSemianilloTropical}` (`Fuzzy.tex:266–268`) and
Corollary `\ref{caracterizacionMaximo}` (`Fuzzy.tex:292–294`)**:
Over the generalized tropical semiring `R = MaxTropical ℝ` (whose multiplicative part `(ℝ, +)` is
an abelian group), let `A = [[0, 0]] : Matrix (Fin 1) (Fin 2) (MaxTropical ℝ)` and
`Y = (0, 1) : Fin 2 → MaxTropical ℝ`. Then no `X : Fin 1 → MaxTropical ℝ` solves `X · A = Y`,
and the candidate maximal vector `tropMaxVec A Y` is not a solution. -/
theorem counterexample_solucionSemianilloTropical :
    let _ := groupAddIdempSemiring (MaxTropical ℝ)
    let A : Matrix (Fin 1) (Fin 2) (MaxTropical ℝ) :=
      Matrix.of ![![MaxTropical.trop (0 : ℝ), MaxTropical.trop 0]]
    let Y : Fin 2 → MaxTropical ℝ := ![MaxTropical.trop (0 : ℝ), MaxTropical.trop 1]
    (¬ ∃ X : Fin 1 → MaxTropical ℝ,
      @aiVecMul (Fin 1) (Fin 2) (MaxTropical ℝ) (groupAddIdempSemiring (MaxTropical ℝ))
        _ _ X A = Y) ∧
    (@aiVecMul (Fin 1) (Fin 2) (MaxTropical ℝ) (groupAddIdempSemiring (MaxTropical ℝ)) _ _
      (tropMaxVec A Y) A ≠ Y) := by
  intro _ A Y
  let _ := groupAddIdempSemiring (MaxTropical ℝ)
  have hno : ¬ ∃ X : Fin 1 → MaxTropical ℝ, aiVecMul X A = Y := by
    rintro ⟨X, hX⟩
    have h0 := congrArg MaxTropical.untrop (congrFun hX 0)
    have h1 := congrArg MaxTropical.untrop (congrFun hX 1)
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    have hsum : ∀ f : Fin 1 → MaxTropical ℝ,
        AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty f = f 0 := fun f ↦ by
      rw [AddIdempSemiring.finsetSum_congr Finset.univ_nonempty (Finset.singleton_nonempty 0)
        huniv (fun _ _ ↦ rfl), AddIdempSemiring.finsetSum_singleton]
    simp only [aiVecMul_apply, hsum, A, Y, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, MaxTropical.untrop_trop] at h0 h1
    linarith
  exact ⟨hno, fun hsol ↦ hno ⟨tropMaxVec A Y, hsol⟩⟩

/-- **Counterexample to the Section 4 unconditional compatibility claim (`Fuzzy.tex:659–667`)**:
Over the finite additively idempotent semiring `BoolSemifield`, let
`A = [[1, 1]] : Matrix (Fin 1) (Fin 2) BoolSemifield` and `Y = (0, 1) : Fin 2 → BoolSemifield`.
Then no `X : Fin 1 → BoolSemifield` solves `X ᵥ* A = Y`, and `finiteMaxCandidate A Y` is not a
solution. -/
theorem counterexample_finiteSemiringUnconditional :
    let A : Matrix (Fin 1) (Fin 2) BoolSemifield := Matrix.of ![![(1 : BoolSemifield), 1]]
    let Y : Fin 2 → BoolSemifield := ![(0 : BoolSemifield), 1]
    (¬ ∃ X : Fin 1 → BoolSemifield, X ᵥ* A = Y) ∧
      (finiteMaxCandidate A Y ᵥ* A ≠ Y) := by
  intro A Y
  have hno : ¬ ∃ X : Fin 1 → BoolSemifield, X ᵥ* A = Y := by
    rintro ⟨X, hX⟩
    have h0 := congrFun hX 0
    have h1 := congrFun hX 1
    simp only [Matrix.vecMul, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, A, Y, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  exact ⟨hno, fun hsol ↦ hno ⟨finiteMaxCandidate A Y, hsol⟩⟩

end Papers.arxiv_2404_03294
