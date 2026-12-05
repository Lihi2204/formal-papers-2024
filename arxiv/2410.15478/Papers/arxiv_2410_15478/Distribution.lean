module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Bobadilla Osses, Mauricio Godoy
   Molina, "Left-invariant distributions and metric Hamiltonians on ${\rm SL}(n,{\mathbb R})$
   induced by its Killing form", arXiv:2410.15478, https://arxiv.org/abs/2410.15478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Papers.arxiv_2410_15478.BasisAndGram
public import Papers.arxiv_2410_15478.Preliminaries
public import TauCeti.Geometry.Lie.InvariantVectorField.Distribution

/-!
# Low-Dimensional Examples and Left-Invariant Distributions on `SL(n, ℝ)`

Formalization of the second half of Section 3 (`\label{sec:framework}`, lines 304–372) of Abraham
Bobadilla Osses and Mauricio Godoy Molina, *Left-invariant distributions and metric Hamiltonians on
$\mathrm{SL}(n, \mathbb{R})$ induced by its Killing form* (`arXiv:2410.15478v1`), under standard
Lean axioms:

1. **Concrete low-dimensional realizations (`n = 2` and `n = 3`)** (`\begin{Ej}`):
   explicit basis matrices, Gram matrix entries, eigenvector bases `(H, X_1, Y_1)` and
   `(X_1, X_2, X_3, Y_1, Y_2, Y_3, Z_1, H)`, unique coordinate decompositions of general
   traceless matrices `L ∈ sl(2, ℝ)` and `L ∈ sl(3, ℝ)`, and exact quadratic formulas for
   `B(L, L) = trace(L * L)`.
2. **Step-2 bracket generation and restricted Gram nondegeneracy in `sl(n, ℝ)`**:
   proof that `subspaceCI n hn I` is step-2 bracket-generating (`Submodule.IsStepBracketGenerating`
   at step `2`) for `2 ≤ n` (and strictly proper / non-involutive), and that
   `(traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I)` is nondegenerate with negative index
   `n * (n - 1) / 2`.
3. **The left-invariant distributions `D_I` on `SL(n, ℝ)` (`\begin{Th}`)**:
   construction of `slDistribution n hn I` via `TauCeti.mulInvariantDistribution`, global smooth
   frame `isDistributionFrameOn_slDistribution`, `C^∞` rank `n * (n - 1) + I.card` and corank
   `n - 1 - I.card`, step-2 bracket generation of the Lie-algebra fiber (and non-involutivity on
   `SL(n, ℝ)`), bi-invariance of `slAmbientMetric n`, left-invariant nondegeneracy of its
   restriction to `slDistribution n hn I` at every `x : SL(n, ℝ)`, subspace index
   `n * (n - 1) / 2`, and non-invariance of `slDistribution n hn I` under right translations
   (`exists_not_mem_slDistribution_mfderiv_mul_right`).

## Main declarations

* `Papers.arxiv_2410_15478.sl2_decomp_and_traceBilinForm_self`,
  `Papers.arxiv_2410_15478.sl3_decomp_and_traceBilinForm_self`: low-dimensional examples.
* `Papers.arxiv_2410_15478.isStepBracketGenerating_subspaceCI`,
  `Papers.arxiv_2410_15478.traceBilinForm_restrict_subspaceCI_nondegenerate`,
  `Papers.arxiv_2410_15478.subspaceIndex_traceBilinForm_subspaceCI`: algebraic inputs on `D_I`.
* `Papers.arxiv_2410_15478.slDistributionSubspace`, `Papers.arxiv_2410_15478.slDistribution`,
  `Papers.arxiv_2410_15478.slDistributionFrame`: left-invariant distribution `D_I` and global
  smooth frame on `SL(n, ℝ)`.
* `Papers.arxiv_2410_15478.finrank_slDistribution`,
  `Papers.arxiv_2410_15478.corank_slDistribution`: rank and corank.
* `Papers.arxiv_2410_15478.slDistribution_biInvariant_nondegenerate_and_index`: main distribution
  and sub-pseudo-Riemannian metric theorem.
* `Papers.arxiv_2410_15478.exists_not_mem_slDistribution_mfderiv_mul_right`: explicit
  counterexample to right-translation invariance of the distribution `D_I` itself.

## Source correspondence

* `main.tex` (`arXiv:2410.15478v1`):
  * Section `\label{sec:framework}`, Example `\begin{Ej}` (lines 304–360):
    `val_eOne_two_zero`, `val_eTwo_two_zero`, `val_eDiag_two_zero`, `sl2_eigenvectors_eq`,
    `sl2_gramMatrixB_eq`, `sl2_decomp_and_traceBilinForm_self`, `sl3_basisB_matrices_eq`,
    `sl3_eigenvectors_eq`, `sl3_decomp_and_traceBilinForm_self`.
  * Section `\label{sec:framework}`, Theorem `\begin{Th}` (lines 364–367):
    `slDistributionSubspace`, `slDistribution`, `isDistributionFrameOn_slDistribution`,
    `isContMDiffDistribution_slDistribution`, `finrank_slDistribution`, `corank_slDistribution`,
    `isStepBracketGenerating_slDistributionSubspace`, `not_isInvolutiveDistribution_slDistribution`,
    `slDistribution_nondegenerate`, `slDistribution_subspaceIndex`,
    `slDistribution_biInvariant_nondegenerate_and_index`,
    `exists_not_mem_slDistribution_mfderiv_mul_right`.

## Formalization Notes

* In `main.tex` lines 339 and 342 (`\begin{Ej}` for `n = 3`), `X_1` and `Y_1` are both written as
  `e_1^1` before the second `=` sign, whereas their displayed `3 × 3` matrices are `e_1^1 + e_1^2`
  and `e_1^1 - e_1^2` respectively.
* In Theorem 3.7 (`main.tex` lines 364–367), the bilinear form `B` induces a genuinely bi-invariant
  ambient pseudo-Riemannian metric on `SL(n, ℝ)` (`slAmbientMetric_biInvariant`) whose restriction
  to the left-invariant distribution `D_I` is left-invariant and nondegenerate; however, `D_I`
  itself is not invariant under right translations
  (`exists_not_mem_slDistribution_mfderiv_mul_right`).
-/

public section

namespace Papers.arxiv_2410_15478

open scoped Manifold Matrix.Norms.Operator ContDiff

/-! ## 1. Low-dimensional examples (`n = 2` and `n = 3`) and algebraic properties of `D_I` -/

section AlgebraicExamplesAndDI

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section Examples

private lemma lexUpperTriEquiv_two_zero :
    (lexUpperTriEquiv 2 ⟨0, by decide⟩).1 = ((0 : Fin 2), (1 : Fin 2)) :=
  congrArg Subtype.val
    ((lexUpperTriEquiv_apply_iff 2 ⟨0, by decide⟩ ⟨(0, 1), by decide⟩).mpr (by decide))

private lemma lexUpperTriEquiv_three_zero :
    (lexUpperTriEquiv 3 ⟨0, by decide⟩).1 = ((0 : Fin 3), (1 : Fin 3)) :=
  congrArg Subtype.val
    ((lexUpperTriEquiv_apply_iff 3 ⟨0, by decide⟩ ⟨(0, 1), by decide⟩).mpr (by decide))

private lemma lexUpperTriEquiv_three_one :
    (lexUpperTriEquiv 3 ⟨1, by decide⟩).1 = ((0 : Fin 3), (2 : Fin 3)) :=
  congrArg Subtype.val
    ((lexUpperTriEquiv_apply_iff 3 ⟨1, by decide⟩ ⟨(0, 2), by decide⟩).mpr (by decide))

private lemma lexUpperTriEquiv_three_two :
    (lexUpperTriEquiv 3 ⟨2, by decide⟩).1 = ((1 : Fin 3), (2 : Fin 3)) :=
  congrArg Subtype.val
    ((lexUpperTriEquiv_apply_iff 3 ⟨2, by decide⟩ ⟨(1, 2), by decide⟩).mpr (by decide))

/-- Explicit `2 × 2` basis matrix `e_1^1 = E_{0,1}` in `sl (Fin 2) ℝ`. -/
theorem val_eOne_two_zero :
    (eOne (n := 2) ⟨0, by decide⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![0, 1], ![0, 0]] := by
  ext i j
  rw [eOne_apply, lexUpperTriEquiv_two_zero]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` basis matrix `e_1^2 = E_{1,0}` in `sl (Fin 2) ℝ`. -/
theorem val_eTwo_two_zero :
    (eTwo (n := 2) ⟨0, by decide⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![0, 0], ![1, 0]] := by
  ext i j
  rw [eTwo_apply, lexUpperTriEquiv_two_zero]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` diagonal basis matrix `e_1 = E_{1,1} - E_{0,0}` in `sl (Fin 2) ℝ`. -/
theorem val_eDiag_two_zero :
    (eDiag (n := 2) (by decide) ⟨0, by decide⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![-1, 0], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eDiag_apply]

/-- Explicit `2 × 2` eigenvector basis `(H, X_1, Y_1)` in `sl (Fin 2) ℝ`. -/
theorem sl2_eigenvectors_eq :
    (vecH (n := 2) (by decide) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![-1, 0], ![0, 1]] ∧
      (vecX (n := 2) ⟨0, by decide⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![0, 1], ![1, 0]] ∧
      (vecY (n := 2) ⟨0, by decide⟩ : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![0, 1], ![-1, 0]] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · fin_cases i <;> fin_cases j <;> simp [val_vecH]
  · rw [val_vecX, Matrix.add_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_two_zero]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecY, Matrix.sub_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_two_zero]
    fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` Gram matrix entries for `sl (Fin 2) ℝ`. -/
theorem sl2_gramMatrixB_eq :
    gramMatrixB 2 (.inl (⟨0, by decide⟩, 0)) (.inl (⟨0, by decide⟩, 0)) = 0 ∧
      gramMatrixB 2 (.inl (⟨0, by decide⟩, 1)) (.inl (⟨0, by decide⟩, 1)) = 0 ∧
      gramMatrixB 2 (.inl (⟨0, by decide⟩, 0)) (.inl (⟨0, by decide⟩, 1)) = 1 ∧
      gramMatrixB 2 (.inr ⟨0, by decide⟩) (.inr ⟨0, by decide⟩) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gramMatrixB_apply_inl_inl]; simp
  · rw [gramMatrixB_apply_inl_inl]; simp
  · rw [gramMatrixB_apply_inl_inl]; simp
  · rw [gramMatrixB_apply_inr_inr, pMatrix_apply]; simp

/-- Every `2 × 2` traceless matrix `L` with entries `((-a, b), (c, a))` decomposes uniquely in
terms of `(H, X_1, Y_1)` and satisfies `B(L, L) = 2 a^2 + 2 b c`. -/
theorem sl2_decomp_and_traceBilinForm_self (a b c : ℝ) :
    let L : sl (Fin 2) ℝ := ⟨Matrix.of ![![-a, b], ![c, a]], by
      rw [mem_sl_iff, Matrix.trace_fin_two]; simp⟩
    L = a • vecH (n := 2) (by decide) + ((b + c) / 2) • vecX (n := 2) ⟨0, by decide⟩ +
        ((b - c) / 2) • vecY (n := 2) ⟨0, by decide⟩ ∧
      traceBilinForm (Fin 2) ℝ L L = 2 * a ^ 2 + 2 * b * c := by
  intro L
  have hdec : L = a • vecH (n := 2) (by decide) + ((b + c) / 2) • vecX (n := 2) ⟨0, by decide⟩ +
      ((b - c) / 2) • vecY (n := 2) ⟨0, by decide⟩ := by
    apply Subtype.ext; ext i j
    have hv := sl2_eigenvectors_eq
    simp only [AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [hv.1, hv.2.1, hv.2.2]
    fin_cases i <;> fin_cases j <;> simp [L] <;> ring
  refine ⟨hdec, ?_⟩
  rw [traceBilinForm_apply]
  change (L.1 * L.1).trace = 2 * a ^ 2 + 2 * b * c
  rw [Matrix.trace_fin_two]
  simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Explicit `3 × 3` basis matrices `(e_1^1, e_1^2, e_2^1, e_2^2, e_3^1, e_3^2, e_1, e_2)` in
`sl (Fin 3) ℝ`. -/
theorem sl3_basisB_matrices_eq :
    (eOne (n := 3) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]] ∧
      (eTwo (n := 3) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]] ∧
      (eOne (n := 3) ⟨1, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]] ∧
      (eTwo (n := 3) ⟨1, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]] ∧
      (eOne (n := 3) ⟨2, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]] ∧
      (eTwo (n := 3) ⟨2, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] ∧
      (eDiag (n := 3) (by decide) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![-1, 0, 0], ![0, 0, 0], ![0, 0, 1]] ∧
      (eDiag (n := 3) (by decide) ⟨1, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j
  · rw [eOne_apply, lexUpperTriEquiv_three_zero]; fin_cases i <;> fin_cases j <;> simp
  · rw [eTwo_apply, lexUpperTriEquiv_three_zero]; fin_cases i <;> fin_cases j <;> simp
  · rw [eOne_apply, lexUpperTriEquiv_three_one]; fin_cases i <;> fin_cases j <;> simp
  · rw [eTwo_apply, lexUpperTriEquiv_three_one]; fin_cases i <;> fin_cases j <;> simp
  · rw [eOne_apply, lexUpperTriEquiv_three_two]; fin_cases i <;> fin_cases j <;> simp
  · rw [eTwo_apply, lexUpperTriEquiv_three_two]; fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp

/-- Explicit `3 × 3` eigenvector matrices `(X_1, X_2, X_3, Y_1, Y_2, Y_3, Z_1, H)` in
`sl (Fin 3) ℝ`. Note that `X_1 = e_1^1 + e_1^2` and `Y_1 = e_1^1 - e_1^2`. -/
theorem sl3_eigenvectors_eq :
    (vecX (n := 3) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] ∧
      (vecX (n := 3) ⟨1, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]] ∧
      (vecX (n := 3) ⟨2, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]] ∧
      (vecY (n := 3) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] ∧
      (vecY (n := 3) ⟨1, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]] ∧
      (vecY (n := 3) ⟨2, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
      (vecZ (n := 3) (by decide) ⟨0, by decide⟩ : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 0]] ∧
      (vecH (n := 3) (by decide) : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 2]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j
  · rw [val_vecX, Matrix.add_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_zero]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecX, Matrix.add_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_one]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecX, Matrix.add_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_two]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecY, Matrix.sub_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_zero]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecY, Matrix.sub_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_one]
    fin_cases i <;> fin_cases j <;> simp
  · rw [val_vecY, Matrix.sub_apply, eOne_apply, eTwo_apply, lexUpperTriEquiv_three_two]
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Every `3 × 3` traceless matrix `L` with entries `((-a, b, c), (d, -e, f), (g, h, a + e))`
decomposes into `(Z_1, H, X_1, Y_1, X_2, Y_2, X_3, Y_3)` and satisfies
`B(L, L) = 2 (a^2 + a e + e^2 + b d + c g + f h)`. -/
theorem sl3_decomp_and_traceBilinForm_self (a b c d e f g h : ℝ) :
    let L : sl (Fin 3) ℝ := ⟨Matrix.of ![![-a, b, c], ![d, -e, f], ![g, h, a + e]], by
      rw [mem_sl_iff, Matrix.trace_fin_three]; simp; ring⟩
    L = ((a - e) / 2) • vecZ (n := 3) (by decide) ⟨0, by decide⟩ +
        ((a + e) / 2) • vecH (n := 3) (by decide) +
        ((b + d) / 2) • vecX (n := 3) ⟨0, by decide⟩ +
        ((b - d) / 2) • vecY (n := 3) ⟨0, by decide⟩ +
        ((c + g) / 2) • vecX (n := 3) ⟨1, by decide⟩ +
        ((c - g) / 2) • vecY (n := 3) ⟨1, by decide⟩ +
        ((f + h) / 2) • vecX (n := 3) ⟨2, by decide⟩ +
        ((f - h) / 2) • vecY (n := 3) ⟨2, by decide⟩ ∧
      traceBilinForm (Fin 3) ℝ L L = 2 * (a ^ 2 + a * e + e ^ 2 + b * d + c * g + f * h) := by
  intro L
  have hdec : L = ((a - e) / 2) • vecZ (n := 3) (by decide) ⟨0, by decide⟩ +
      ((a + e) / 2) • vecH (n := 3) (by decide) +
      ((b + d) / 2) • vecX (n := 3) ⟨0, by decide⟩ +
      ((b - d) / 2) • vecY (n := 3) ⟨0, by decide⟩ +
      ((c + g) / 2) • vecX (n := 3) ⟨1, by decide⟩ +
      ((c - g) / 2) • vecY (n := 3) ⟨1, by decide⟩ +
      ((f + h) / 2) • vecX (n := 3) ⟨2, by decide⟩ +
      ((f - h) / 2) • vecY (n := 3) ⟨2, by decide⟩ := by
    apply Subtype.ext; ext i j
    have hv := sl3_eigenvectors_eq
    simp only [AddMemClass.coe_add, SetLike.val_smul]
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
    fin_cases i <;> fin_cases j <;> simp [L] <;> ring
  refine ⟨hdec, ?_⟩
  rw [traceBilinForm_apply]
  change (L.1 * L.1).trace = 2 * (a ^ 2 + a * e + e ^ 2 + b * d + c * g + f * h)
  rw [Matrix.trace_fin_three]
  simp [L, Matrix.mul_apply, Fin.sum_univ_three]
  ring

end Examples

section AlgebraicSubspaceDI

/-- `subspaceXY n` is contained in `subspaceCI n hn I`. -/
theorem subspaceXY_le_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    subspaceXY n ≤ subspaceCI n hn I := by
  rw [subspaceXY_def, subspaceCI_def, Submodule.span_le]
  rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
  · exact Submodule.subset_span ⟨.inl r, familyCI_inl hn I r⟩
  · exact Submodule.subset_span ⟨.inr (.inl r), familyCI_inr_inl hn I r⟩

/-- `vecH hn` does not lie in `subspaceCI n hn I` for any `I : Finset (Fin (n - 2))`. -/
theorem vecH_notMem_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    vecH hn ∉ subspaceCI n hn I := by
  intro hmem
  have hkill : ∀ v ∈ subspaceCI n hn I,
      ∑ l : Fin (n - 1), (basisB n hn).repr v (.inr l) = 0 := by
    intro v hv
    rw [subspaceCI_def] at hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, ha, hb, add_zero])
      (fun c _ _ ha ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, ha, mul_zero]) hv
    rintro _ ⟨idx, rfl⟩
    rcases idx with r | (r | k)
    · simp
    · simp
    · rw [familyCI_inr_inr, basisB_repr_vecZ]
      simp [Finsupp.single_apply]
  have hH := hkill (vecH hn) hmem
  rw [basisB_repr_vecH] at hH
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Sum.inr.injEq] at hH
  have hsum : (∑ l : Fin (n - 1), ∑ x : Fin (n - 1), if x = l then (1 : ℝ) else 0) =
      ((n - 1 : ℕ) : ℝ) := by
    simp
  rw [hsum, Nat.cast_eq_zero] at hH
  omega

/-- For `2 ≤ n` and any `I : Finset (Fin (n - 2))`, `subspaceCI n hn I` is step-2
bracket-generating in `sl (Fin n) ℝ`. -/
theorem isStepBracketGenerating_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Submodule.IsStepBracketGenerating 2 (subspaceCI n hn I) := by
  rw [Submodule.isStepBracketGenerating_iff, LieAlgebra.bracketFlag_def, eq_top_iff]
  intro A _
  obtain ⟨u, v, w, hu, hvw, rfl⟩ := exists_add_sum_lie_of_sl hn A
  have hu' : u ∈ LieAlgebra.bracketLayer (subspaceCI n hn I) 1 := by
    rw [LieAlgebra.bracketLayer_one]
    exact subspaceXY_le_subspaceCI hn I hu
  have hbr : ∑ l : Fin (n - 1), ⁅v l, w l⁆ ∈ LieAlgebra.bracketLayer (subspaceCI n hn I) 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, LieAlgebra.bracketLayer_succ_of_pos _ le_rfl,
      LieAlgebra.bracketLayer_one]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.lie_mem_lieBracketSpan
      (subspaceXY_le_subspaceCI hn I (hvw l).1) (subspaceXY_le_subspaceCI hn I (hvw l).2)
  exact Submodule.add_mem _
    (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide : 1 ≤ 2) hu'))
    (Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem (by decide : 2 ≤ 2) hbr))

/-- `subspaceCI n hn I` is not closed under the Lie bracket when `2 ≤ n` (witnessed by
`vecH hn ∈ [D_I, D_I] \ D_I`). -/
theorem subspaceCI_not_lieClosed {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    ¬ ∀ u ∈ subspaceCI n hn I, ∀ w ∈ subspaceCI n hn I, ⁅u, w⁆ ∈ subspaceCI n hn I := by
  intro hclosed
  have hbr : lieBracketSubmodule (subspaceXY n) (subspaceXY n) ≤ subspaceCI n hn I := by
    rw [lieBracketSubmodule_def, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    exact hclosed u (subspaceXY_le_subspaceCI hn I hu) w (subspaceXY_le_subspaceCI hn I hw)
  exact vecH_notMem_subspaceCI hn I (hbr (vecH_mem_lieBracketSubmodule_subspaceXY hn))

/-- `gramMatrixCI n m` has strictly nonzero determinant. -/
theorem gramMatrixCI_det_ne_zero (n m : ℕ) : (gramMatrixCI n m).det ≠ 0 := by
  let r := n * (n - 1) / 2
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun _ ↦ 2)
  let B₂ : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun _ ↦ -2)
  let D : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℝ := Matrix.fromBlocks B₂ 0 0 (pMatrix m)
  have hEq : gramMatrixCI n m = Matrix.fromBlocks A 0 0 D := by
    ext idx₁ idx₂
    rcases idx₁ with i | (i | k) <;> rcases idx₂ with j | (j | l) <;>
      simp [A, B₂, D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
  rw [hEq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
  have hB : B₂.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
  have hP : (pMatrix m).det ≠ 0 := ne_of_gt (pMatrix_posDef m).det_pos
  exact mul_ne_zero hA (mul_ne_zero hB hP)

/-- The trace bilinear form restricted to `subspaceCI n hn I` is nondegenerate. -/
theorem traceBilinForm_restrict_subspaceCI_nondegenerate {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    ((traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I)).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (basisCI n hn I),
    toMatrix_traceBilinForm_basisCI]
  exact gramMatrixCI_det_ne_zero n I.card

private lemma subspaceCI_splitting_facts {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    let P : Submodule ℝ (sl (Fin n) ℝ) :=
      Submodule.span ℝ (Set.range (vecX (n := n)) ∪
        Set.range (fun k : Fin I.card ↦ vecZ hn (I.orderEmbOfFin rfl k)))
    let N : Submodule ℝ (sl (Fin n) ℝ) := Submodule.span ℝ (Set.range (vecY (n := n)))
    P ≤ subspaceCI n hn I ∧ N ≤ subspaceCI n hn I ∧ Disjoint P N ∧ P ⊔ N = subspaceCI n hn I ∧
      (∀ x ∈ P, 0 ≤ traceBilinForm (Fin n) ℝ x x) ∧
      (∀ x ∈ N, x ≠ 0 → traceBilinForm (Fin n) ℝ x x < 0) ∧
      Module.finrank ℝ N = n * (n - 1) / 2 := by
  intro P N
  let b := basisCI n hn I
  have hPD : P ≤ subspaceCI n hn I := by
    rw [Submodule.span_le, subspaceCI_def]
    rintro _ (⟨r, rfl⟩ | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨.inl r, familyCI_inl hn I r⟩
    · exact Submodule.subset_span ⟨.inr (.inr k), familyCI_inr_inr hn I k⟩
  have hND : N ≤ subspaceCI n hn I := by
    rw [Submodule.span_le, subspaceCI_def]
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨.inr (.inl r), familyCI_inr_inl hn I r⟩
  have hsum : P ⊔ N = subspaceCI n hn I := by
    refine le_antisymm (sup_le hPD hND) ?_
    rw [subspaceCI_def, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    rcases idx with r | (r | k)
    · exact Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_union_left _
          (Set.mem_range.mpr ⟨r, (familyCI_inl hn I r).symm⟩)))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_range.mpr ⟨r, (familyCI_inr_inl hn I r).symm⟩))
    · exact Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_union_right _
          (Set.mem_range.mpr ⟨k, (familyCI_inr_inr hn I k).symm⟩)))
  have hP_coord : ∀ {v : sl (Fin n) ℝ} (hv : v ∈ P) (r : Fin (n * (n - 1) / 2)),
      b.repr ⟨v, hPD hv⟩ (.inr (.inl r)) = 0 := by
    intro v hv r
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨s, rfl⟩ | ⟨k, rfl⟩
      · have hEq : (⟨vecX s, hPD (Submodule.subset_span (Or.inl ⟨s, rfl⟩))⟩ :
            subspaceCI n hn I) = b (.inl s) :=
          Subtype.ext ((coe_basisCI_apply n hn I (.inl s)).trans (familyCI_inl hn I s)).symm
        rw [hEq, Module.Basis.repr_self, Finsupp.single_apply]; simp
      · have hEq : (⟨vecZ hn (I.orderEmbOfFin rfl k),
            hPD (Submodule.subset_span (Or.inr ⟨k, rfl⟩))⟩ : subspaceCI n hn I) =
            b (.inr (.inr k)) :=
          Subtype.ext
            ((coe_basisCI_apply n hn I (.inr (.inr k))).trans (familyCI_inr_inr hn I k)).symm
        rw [hEq, Module.Basis.repr_self, Finsupp.single_apply]; simp
    | zero =>
      rw [show (⟨0, hPD (zero_mem P)⟩ : subspaceCI n hn I) = 0 from rfl,
        map_zero, Finsupp.coe_zero, Pi.zero_apply]
    | add x y hx hy hx0 hy0 =>
      have hsum_v : (⟨x + y, hPD (Submodule.add_mem _ hx hy)⟩ : subspaceCI n hn I) =
          ⟨x, hPD hx⟩ + ⟨y, hPD hy⟩ := rfl
      rw [hsum_v, map_add, Finsupp.add_apply, hx0, hy0, add_zero]
    | smul c x hx hx0 =>
      have hsmul_v : (⟨c • x, hPD (Submodule.smul_mem _ c hx)⟩ : subspaceCI n hn I) =
          c • ⟨x, hPD hx⟩ := rfl
      rw [hsmul_v, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hx0, mul_zero]
  have hN_coord : ∀ {v : sl (Fin n) ℝ} (hv : v ∈ N),
      (∀ r, b.repr ⟨v, hND hv⟩ (.inl r) = 0) ∧
        (∀ k, b.repr ⟨v, hND hv⟩ (.inr (.inr k)) = 0) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨s, rfl⟩
      have hEq : (⟨vecY s, hND (Submodule.subset_span ⟨s, rfl⟩)⟩ : subspaceCI n hn I) =
          b (.inr (.inl s)) :=
        Subtype.ext
          ((coe_basisCI_apply n hn I (.inr (.inl s))).trans (familyCI_inr_inl hn I s)).symm
      refine ⟨fun r ↦ by rw [hEq, Module.Basis.repr_self, Finsupp.single_apply]; simp,
        fun k ↦ by rw [hEq, Module.Basis.repr_self, Finsupp.single_apply]; simp⟩
    | zero =>
      refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
      · rw [show (⟨0, hND (zero_mem N)⟩ : subspaceCI n hn I) = 0 from rfl,
          map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · rw [show (⟨0, hND (zero_mem N)⟩ : subspaceCI n hn I) = 0 from rfl,
          map_zero, Finsupp.coe_zero, Pi.zero_apply]
    | add x y hx hy hxh hyh =>
      have hsum_v : (⟨x + y, hND (Submodule.add_mem _ hx hy)⟩ : subspaceCI n hn I) =
          ⟨x, hND hx⟩ + ⟨y, hND hy⟩ := rfl
      refine ⟨fun r ↦ by rw [hsum_v, map_add, Finsupp.add_apply, hxh.1 r, hyh.1 r, add_zero],
        fun k ↦ by rw [hsum_v, map_add, Finsupp.add_apply, hxh.2 k, hyh.2 k, add_zero]⟩
    | smul c x hx hxh =>
      have hsmul_v : (⟨c • x, hND (Submodule.smul_mem _ c hx)⟩ : subspaceCI n hn I) =
          c • ⟨x, hND hx⟩ := rfl
      refine ⟨fun r ↦ by rw [hsmul_v, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          hxh.1 r, mul_zero],
        fun k ↦ by rw [hsmul_v, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          hxh.2 k, mul_zero]⟩
  have hdisj : Disjoint P N := by
    rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hvP, hvN⟩
    have hzero : ∀ idx, b.repr ⟨v, hPD hvP⟩ idx = 0 := by
      rintro (r | (r | k))
      · exact (hN_coord hvN).1 r
      · exact hP_coord hvP r
      · exact (hN_coord hvN).2 k
    have h0 : (⟨v, hPD hvP⟩ : subspaceCI n hn I) = 0 :=
      b.repr.injective (by ext idx; simp [hzero idx])
    exact congrArg Subtype.val h0
  have hQuad (v : sl (Fin n) ℝ) (hv : v ∈ subspaceCI n hn I) :
      traceBilinForm (Fin n) ℝ v v =
        2 * ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨v, hv⟩ (.inl r)) ^ 2 -
          2 * ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨v, hv⟩ (.inr (.inl r))) ^ 2 +
          (fun k ↦ b.repr ⟨v, hv⟩ (.inr (.inr k))) ⬝ᵥ
            (pMatrix I.card *ᵥ (fun k ↦ b.repr ⟨v, hv⟩ (.inr (.inr k)))) := by
    let c := b.repr ⟨v, hv⟩
    let B := (traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I)
    have hbil : traceBilinForm (Fin n) ℝ v v = B ⟨v, hv⟩ ⟨v, hv⟩ := rfl
    have hmat : B ⟨v, hv⟩ ⟨v, hv⟩ = c ⬝ᵥ (gramMatrixCI n I.card *ᵥ c) := by
      have hu : (⟨v, hv⟩ : subspaceCI n hn I) = ∑ i, c i • b i := (b.sum_repr ⟨v, hv⟩).symm
      calc
        B ⟨v, hv⟩ ⟨v, hv⟩ = B (∑ i, c i • b i) (∑ j, c j • b j) := by
          conv_lhs => rw [hu]
        _ = ∑ i, c i * ∑ j, B (b i) (b j) * c j := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsymm : B (b j) (b i) = B (b i) (b j) :=
            (traceBilinForm_isSymm (Fin n) ℝ).eq (b j).1 (b i).1
          rw [hsymm]; ring
        _ = ∑ i, c i * ∑ j, gramMatrixCI n I.card i j * c j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hm := congrFun (congrFun (toMatrix_traceBilinForm_basisCI hn I) i) j
          rw [LinearMap.BilinForm.toMatrix_apply] at hm
          change B (b i) (b j) = gramMatrixCI n I.card i j at hm
          rw [hm]
        _ = c ⬝ᵥ (gramMatrixCI n I.card *ᵥ c) := rfl
    rw [hbil, hmat]
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, gramMatrixCI_apply_inl_inl,
      gramMatrixCI_apply_inl_inr, gramMatrixCI_apply_inr_inl, gramMatrixCI_apply_inr_inl_inr_inl,
      gramMatrixCI_apply_inr_inr_inr_inl, gramMatrixCI_apply_inr_inl_inr_inr,
      gramMatrixCI_apply_inr_inr_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hX : ∑ i : Fin (n * (n - 1) / 2), c (.inl i) * ∑ j, (if i = j then (2 : ℝ) else 0) *
        c (.inl j) = 2 * ∑ i, (c (.inl i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [sq]; ring
    have hY : ∑ i : Fin (n * (n - 1) / 2), c (.inr (.inl i)) *
        ∑ j, (if i = j then (-2 : ℝ) else 0) * c (.inr (.inl j)) =
        -(2 * ∑ i, (c (.inr (.inl i))) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [sq]; ring
    rw [hX, hY]; ring
  have hP_pos : ∀ x ∈ P, 0 ≤ traceBilinForm (Fin n) ℝ x x := fun x hx ↦ by
    rw [hQuad x (hPD hx)]
    have hY0 : ∀ r, b.repr ⟨x, hPD hx⟩ (.inr (.inl r)) = 0 := hP_coord hx
    have hp := pMatrix_dotProduct_mulVec I.card (fun k ↦ b.repr ⟨x, hPD hx⟩ (.inr (.inr k)))
    have hsum_y : ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨x, hPD hx⟩ (.inr (.inl r))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hY0 r]
    rw [hsum_y, mul_zero, sub_zero, hp]
    have h1 : 0 ≤ ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨x, hPD hx⟩ (.inl r)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ k : Fin I.card, (b.repr ⟨x, hPD hx⟩ (.inr (.inr k))) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ (∑ k : Fin I.card, b.repr ⟨x, hPD hx⟩ (.inr (.inr k))) ^ 2 := sq_nonneg _
    linarith
  have hN_neg : ∀ x ∈ N, x ≠ 0 → traceBilinForm (Fin n) ℝ x x < 0 := fun x hx hx0 ↦ by
    rw [hQuad x (hND hx)]
    have hXZ := hN_coord hx
    have hsum_x : ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨x, hND hx⟩ (.inl r)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hXZ.1 r]
    have hp : (fun k ↦ b.repr ⟨x, hND hx⟩ (.inr (.inr k))) ⬝ᵥ
        (pMatrix I.card *ᵥ (fun k ↦ b.repr ⟨x, hND hx⟩ (.inr (.inr k)))) = 0 := by
      simp [dotProduct, hXZ.2]
    rw [hsum_x, mul_zero, zero_sub, hp, add_zero]
    have hne : ∃ r : Fin (n * (n - 1) / 2), b.repr ⟨x, hND hx⟩ (.inr (.inl r)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      have hzero : ∀ idx, b.repr ⟨x, hND hx⟩ idx = 0 := by
        rintro (r | (r | k))
        · exact hXZ.1 r
        · exact hall r
        · exact hXZ.2 k
      have h0 : (⟨x, hND hx⟩ : subspaceCI n hn I) = 0 :=
        b.repr.injective (by ext idx; simp [hzero idx])
      exact congrArg Subtype.val h0
    obtain ⟨r₀, hr₀⟩ := hne
    have hpos : 0 < ∑ r : Fin (n * (n - 1) / 2), (b.repr ⟨x, hND hx⟩ (.inr (.inl r))) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero hr₀⟩
    linarith
  have hN_lin : LinearIndependent ℝ (fun r : Fin (n * (n - 1) / 2) ↦ (vecY r : sl (Fin n) ℝ)) := by
    have hcomp : (fun r : Fin (n * (n - 1) / 2) ↦ (vecY r : sl (Fin n) ℝ)) =
        (familyCI hn I ∘ Sum.inr) ∘ Sum.inl :=
      funext fun r ↦ (familyCI_inr_inl hn I r).symm
    rw [hcomp]
    exact ((linearIndependent_familyCI hn I).comp Sum.inr Sum.inr_injective).comp
      Sum.inl Sum.inl_injective
  have hN_rank : Module.finrank ℝ N = n * (n - 1) / 2 := by
    dsimp only [N]
    rw [finrank_span_eq_card hN_lin, Fintype.card_fin]
  exact ⟨hPD, hND, hdisj, hsum, hP_pos, hN_neg, hN_rank⟩

/-- The negative index of inertia of `traceBilinForm (Fin n) ℝ` restricted to `subspaceCI n hn I`
is `n * (n - 1) / 2`. -/
theorem subspaceIndex_traceBilinForm_subspaceCI {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    subspaceIndex (traceBilinForm (Fin n) ℝ) (subspaceCI n hn I) = n * (n - 1) / 2 := by
  rcases subspaceCI_splitting_facts hn I with ⟨hPD, hND, hdisj, hsum, hP, hN, hrank⟩
  exact (subspaceIndex_eq_finrank_of_disjoint_of_sup_eq (traceBilinForm (Fin n) ℝ)
    hPD hND hdisj hsum hP hN).trans hrank

end AlgebraicSubspaceDI

end AlgebraicExamplesAndDI

/-! ## 2. Left-invariant sub-pseudo-Riemannian distributions `D_I` on `SL(n, ℝ)` -/

section GeometricDistributionDI

open LieAlgebra.SpecialLinear Matrix Matrix.SpecialLinearGroup Manifold

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section DistributionDI

/-- The subspace `D_I` inside
`GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)`,
obtained by pulling `subspaceCI n hn I` back along `groupLieAlgebraEquivSl n`. -/
noncomputable def slDistributionSubspace (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :=
  (subspaceCI n hn I).map (groupLieAlgebraEquivSl n).symm.toLinearMap

theorem slDistributionSubspace_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    slDistributionSubspace n hn I =
      (subspaceCI n hn I).map (groupLieAlgebraEquivSl n).symm.toLinearMap := by rfl

@[simp]
theorem mem_slDistributionSubspace_iff {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (v : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    v ∈ slDistributionSubspace n hn I ↔ groupLieAlgebraEquivSl n v ∈ subspaceCI n hn I := by
  rw [slDistributionSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hv
    exact ⟨groupLieAlgebraEquivSl n v, hv, (groupLieAlgebraEquivSl n).symm_apply_apply v⟩

/-- The **left-invariant distribution `D_I`** on `SL(n, ℝ)` for `2 ≤ n` and
`I : Finset (Fin (n - 2))`: at `x : SL(n, ℝ)`, its fiber is `d(L_x)_1 (D_I)`. -/
noncomputable def slDistribution (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) :=
  TauCeti.mulInvariantDistribution (slDistributionSubspace n hn I) x

theorem slDistribution_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    slDistribution n hn I x =
      TauCeti.mulInvariantDistribution (slDistributionSubspace n hn I) x := by rfl

@[simp]
theorem slDistribution_one {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    slDistribution n hn I (1 : SpecialLinearGroup (Fin n) ℝ) = slDistributionSubspace n hn I := by
  rw [slDistribution_def, TauCeti.mulInvariantDistribution_one]

/-- Left translation `L_g` maps `slDistribution n hn I x` onto `slDistribution n hn I (g * x)`. -/
theorem map_mfderiv_mul_left_slDistribution {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (g x : SpecialLinearGroup (Fin n) ℝ) :
    (slDistribution n hn I x).map
        (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x :
          TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) (g * x)).toLinearMap =
      slDistribution n hn I (g * x) :=
  TauCeti.map_mfderiv_mul_left_mulInvariantDistribution g x

/-- Ordered global `C^∞` frame of `slDistribution n hn I` on `SL(n, ℝ)` formed by the
left-invariant vector fields generated by `basisCI n hn I`. -/
noncomputable def slDistributionFrame (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) →
      (x : SpecialLinearGroup (Fin n) ℝ) → TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x :=
  fun idx ↦ mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (familyCI hn I idx))

theorem slDistributionFrame_def (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    slDistributionFrame n hn I =
      fun idx ↦ mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (familyCI hn I idx)) := by
  rfl

@[simp, grind =]
theorem slDistributionFrame_apply (n : ℕ) (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (idx : Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card)
    (x : SpecialLinearGroup (Fin n) ℝ) :
    slDistributionFrame n hn I idx x =
      mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm (familyCI hn I idx)) x := by rfl

/-- `slDistributionFrame n hn I` is a global `C^∞` frame of `slDistribution n hn I`. -/
theorem isDistributionFrameOn_slDistribution {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    TauCeti.IsDistributionFrameOn 𝓘(ℝ, Model (Fin n) ℝ) ∞ (slDistribution n hn I)
      (slDistributionFrame n hn I) Set.univ := by
  let e : subspaceCI n hn I ≃ₗ[ℝ] slDistributionSubspace n hn I :=
    { toFun := fun u ↦ ⟨(groupLieAlgebraEquivSl n).symm u.1,
        (mem_slDistributionSubspace_iff hn I _).mpr (by simp [u.2])⟩
      invFun := fun v ↦ ⟨groupLieAlgebraEquivSl n v.1,
        (mem_slDistributionSubspace_iff hn I v.1).mp v.2⟩
      left_inv := fun u ↦ Subtype.ext ((groupLieAlgebraEquivSl n).apply_symm_apply u.1)
      right_inv := fun v ↦ Subtype.ext ((groupLieAlgebraEquivSl n).symm_apply_apply v.1)
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add _ u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul _ c u.1) }
  let b : Module.Basis (Fin (n * (n - 1) / 2) ⊕ Fin (n * (n - 1) / 2) ⊕ Fin I.card) ℝ
      (slDistributionSubspace n hn I) := (basisCI n hn I).map e
  have hb : (fun idx ↦ mulInvariantVectorField (b idx :
        GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ))) =
      slDistributionFrame n hn I := by
    funext idx x
    simp [b, e, slDistributionFrame, coe_basisCI_apply]
  have hframe := TauCeti.isDistributionFrameOn_mulInvariantDistribution
    (I := 𝓘(ℝ, Model (Fin n) ℝ)) (G := SpecialLinearGroup (Fin n) ℝ) (m := ∞) (n := ∞)
    (by simp) b
  rw [hb] at hframe
  exact hframe

/-- Dimension (`finrank`) of `slDistributionSubspace n hn I`: `n * (n - 1) + I.card`. -/
theorem finrank_slDistributionSubspace {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    Module.finrank ℝ (slDistributionSubspace n hn I) = n * (n - 1) + I.card := by
  rw [slDistributionSubspace_def]
  have hrank : Module.finrank ℝ
      ((subspaceCI n hn I).map (groupLieAlgebraEquivSl n).symm.toLieHom.toLinearMap) =
      Module.finrank ℝ (subspaceCI n hn I) :=
    (Submodule.equivMapOfInjective
      (groupLieAlgebraEquivSl n).symm.toLieHom.toLinearMap
      (groupLieAlgebraEquivSl n).symm.injective (subspaceCI n hn I)).symm.finrank_eq
  exact hrank.trans (finrank_subspaceCI hn I)

/-- `slDistribution n hn I` is a smooth (`C^∞`) distribution of rank `n * (n - 1) + I.card`. -/
theorem isContMDiffDistribution_slDistribution {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2))) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, Model (Fin n) ℝ) ∞ (n * (n - 1) + I.card)
      (slDistribution n hn I) := by
  rw [← finrank_slDistributionSubspace hn I]
  exact TauCeti.isContMDiffDistribution_mulInvariantDistribution (m := ∞) (n := ∞) (by simp)

/-- At every `x : SL(n, ℝ)`, `finrank ℝ (slDistribution n hn I x) = n * (n - 1) + I.card`. -/
theorem finrank_slDistribution {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    Module.finrank ℝ (slDistribution n hn I x) = n * (n - 1) + I.card :=
  (isContMDiffDistribution_slDistribution hn I).finrank_eq x

private noncomputable def slTangentIso (n : ℕ) (x : SpecialLinearGroup (Fin n) ℝ) :
    sl (Fin n) ℝ ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x :=
  (groupLieAlgebraEquivSl n).symm.toLinearEquiv.trans
    { toFun := fun v ↦ mulInvariantVectorField v x
      invFun := mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (x⁻¹ * ·) x
      left_inv := fun v ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField v x
      right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
      map_add' := fun v w ↦ by rw [mulInvariantVectorField_add, Pi.add_apply]
      map_smul' := fun c v ↦ by rw [mulInvariantVectorField_smul, Pi.smul_apply]; rfl }

/-- At every `x : SL(n, ℝ)`, the **corank** of `slDistribution n hn I` is
`dim(T_x SL(n, ℝ)) - dim(D_I(x)) = n - 1 - I.card`. -/
theorem corank_slDistribution {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) -
        Module.finrank ℝ (slDistribution n hn I x) = n - 1 - I.card := by
  have hhalf : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnn : n * n = n * (n - 1) + n := by
    calc n * n = n * ((n - 1) + 1) := by congr 1; omega
      _ = n * (n - 1) + n := by rw [mul_add, mul_one]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) = n * n - 1 := by
    rw [(slTangentIso n x).symm.finrank_eq, Module.finrank_eq_card_basis (basisB n hn)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hle : I.card ≤ n - 2 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  rw [hdim, finrank_slDistribution hn I x]
  omega

/-- The generating Lie-algebra subspace `slDistributionSubspace n hn I` is step-2
bracket-generating (and hence bracket-generating) in `GroupLieAlgebra` for `2 ≤ n`. -/
theorem isStepBracketGenerating_slDistributionSubspace {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    Submodule.IsStepBracketGenerating 2 (slDistributionSubspace n hn I) := by
  rw [slDistributionSubspace_def]
  exact (isStepBracketGenerating_subspaceCI hn I).map (groupLieAlgebraEquivSl n).symm.surjective

/-- `slDistributionSubspace n hn I` is bracket-generating at the Lie algebra level. -/
theorem isBracketGenerating_slDistributionSubspace {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    (slDistributionSubspace n hn I).IsBracketGenerating :=
  (isStepBracketGenerating_slDistributionSubspace hn I).isBracketGenerating

/-- `slDistribution n hn I` is **not involutive** on `SL(n, ℝ)` for `2 ≤ n`. -/
theorem not_isInvolutiveDistribution_slDistribution {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    ¬ TauCeti.IsInvolutiveDistribution 𝓘(ℝ, Model (Fin n) ℝ) (slDistribution n hn I) := by
  have hsl : slDistribution n hn I =
      TauCeti.mulInvariantDistribution (slDistributionSubspace n hn I) :=
    funext fun x ↦ slDistribution_def n hn I x
  rw [hsl, TauCeti.isInvolutiveDistribution_mulInvariantDistribution_iff]
  intro hclosed
  apply subspaceCI_not_lieClosed hn I
  intro u hu w hw
  have hu' : (groupLieAlgebraEquivSl n).symm u ∈ slDistributionSubspace n hn I :=
    (mem_slDistributionSubspace_iff hn I _).mpr (by simpa using hu)
  have hw' : (groupLieAlgebraEquivSl n).symm w ∈ slDistributionSubspace n hn I :=
    (mem_slDistributionSubspace_iff hn I _).mpr (by simpa using hw)
  have hlie := (mem_slDistributionSubspace_iff hn I _).mp (hclosed _ hu' _ hw')
  simpa only [LieEquiv.map_lie, LieEquiv.apply_symm_apply] using hlie

private lemma slTangentIso_map_subspaceCI {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    (subspaceCI n hn I).map (slTangentIso n x).toLinearMap = slDistribution n hn I x := by
  ext v
  rw [Submodule.mem_map, slDistribution_def, TauCeti.mem_mulInvariantDistribution]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(groupLieAlgebraEquivSl n).symm u,
      (mem_slDistributionSubspace_iff hn I _).mpr (by simpa using hu), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨groupLieAlgebraEquivSl n w, (mem_slDistributionSubspace_iff hn I w).mp hw, ?_⟩
    change mulInvariantVectorField
        ((groupLieAlgebraEquivSl n).symm (groupLieAlgebraEquivSl n w)) x =
      mulInvariantVectorField w x
    rw [(groupLieAlgebraEquivSl n).symm_apply_apply]

private lemma slAmbientMetric_slTangentIso {n : ℕ} (x : SpecialLinearGroup (Fin n) ℝ)
    (u w : sl (Fin n) ℝ) :
    slAmbientMetric n x (slTangentIso n x u) (slTangentIso n x w) =
      traceBilinForm (Fin n) ℝ u w := by
  change slAmbientMetric n x (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm u) x)
    (mulInvariantVectorField ((groupLieAlgebraEquivSl n).symm w) x) = _
  rw [slAmbientMetric_mulInvariantVectorField, LieEquiv.apply_symm_apply,
    LieEquiv.apply_symm_apply]

/-- The Killing-induced metric `slAmbientMetric n x` restricts to a **nondegenerate** symmetric
bilinear form on `slDistribution n hn I x` at every `x : SL(n, ℝ)`. -/
theorem slDistribution_nondegenerate {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    ((slAmbientMetric n x).toBilinForm.restrict (slDistribution n hn I x)).Nondegenerate := by
  let Φ := slTangentIso n x
  have hsub := slTangentIso_map_subspaceCI hn I x
  let e : subspaceCI n hn I ≃ₗ[ℝ] slDistribution n hn I x :=
    { toFun := fun u ↦ ⟨Φ u.1, hsub ▸ Submodule.mem_map_of_mem u.2⟩
      invFun := fun v ↦ ⟨Φ.symm v.1, by
        have hv : v.1 ∈ (subspaceCI n hn I).map Φ.toLinearMap := by rw [hsub]; exact v.2
        rcases Submodule.mem_map.mp hv with ⟨u, hu, hu_eq⟩
        have hsymm : Φ.symm v.1 = u := Φ.symm_apply_eq.mpr hu_eq.symm
        rw [hsymm]; exact hu⟩
      left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (Φ.apply_symm_apply v.1)
      map_add' := fun u₁ u₂ ↦ Subtype.ext (Φ.map_add u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (Φ.map_smul c u.1) }
  have hcongr : (slAmbientMetric n x).toBilinForm.restrict (slDistribution n hn I x) =
      LinearMap.BilinForm.congr e ((traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I)) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have hu_eq : (⟨u, hu⟩ : slDistribution n hn I x) = e (e.symm ⟨u, hu⟩) :=
      (e.apply_symm_apply ⟨u, hu⟩).symm
    have hv_eq : (⟨v, hv⟩ : slDistribution n hn I x) = e (e.symm ⟨v, hv⟩) :=
      (e.apply_symm_apply ⟨v, hv⟩).symm
    calc
      ((slAmbientMetric n x).toBilinForm.restrict (slDistribution n hn I x)) ⟨u, hu⟩ ⟨v, hv⟩
        = ((slAmbientMetric n x).toBilinForm.restrict (slDistribution n hn I x))
            (e (e.symm ⟨u, hu⟩)) (e (e.symm ⟨v, hv⟩)) := by rw [← hu_eq, ← hv_eq]
      _ = slAmbientMetric n x (Φ (e.symm ⟨u, hu⟩).1) (Φ (e.symm ⟨v, hv⟩).1) := rfl
      _ = traceBilinForm (Fin n) ℝ (e.symm ⟨u, hu⟩).1 (e.symm ⟨v, hv⟩).1 :=
            slAmbientMetric_slTangentIso x _ _
      _ = (LinearMap.BilinForm.congr e
            ((traceBilinForm (Fin n) ℝ).restrict (subspaceCI n hn I))) ⟨u, hu⟩ ⟨v, hv⟩ := rfl
  rw [hcongr]
  exact (traceBilinForm_restrict_subspaceCI_nondegenerate hn I).congr e

/-- The **index** of `slAmbientMetric n x` restricted to `slDistribution n hn I x` is
`n * (n - 1) / 2` at every point `x : SL(n, ℝ)`. -/
theorem slDistribution_subspaceIndex {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin (n - 2)))
    (x : SpecialLinearGroup (Fin n) ℝ) :
    subspaceIndex (slAmbientMetric n x).toBilinForm (slDistribution n hn I x) =
      n * (n - 1) / 2 := by
  let Φ := slTangentIso n x
  have hsub := slTangentIso_map_subspaceCI hn I x
  let P0 : Submodule ℝ (sl (Fin n) ℝ) :=
    Submodule.span ℝ (Set.range (vecX (n := n)) ∪
      Set.range (fun k : Fin I.card ↦ vecZ hn (I.orderEmbOfFin rfl k)))
  let N0 : Submodule ℝ (sl (Fin n) ℝ) := Submodule.span ℝ (Set.range (vecY (n := n)))
  rcases subspaceCI_splitting_facts hn I with
    ⟨hP0D, hN0D, hdisj0, hsum0, hP0_pos, hN0_neg, hN0_rank⟩
  let P : Submodule ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) := P0.map Φ.toLinearMap
  let N : Submodule ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) := N0.map Φ.toLinearMap
  have hPD : P ≤ slDistribution n hn I x := hsub ▸ Submodule.map_mono hP0D
  have hND : N ≤ slDistribution n hn I x := hsub ▸ Submodule.map_mono hN0D
  have hsum : P ⊔ N = slDistribution n hn I x := by
    rw [← hsub, ← Submodule.map_sup, hsum0]
  have hdisj : Disjoint P N := by
    rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨⟨a, ha, rfl⟩, ⟨c, hc, hca⟩⟩
    have hac : a = c := Φ.injective hca.symm
    have hbot : a ∈ P0 ⊓ N0 := ⟨ha, hac ▸ hc⟩
    rw [hdisj0.eq_bot, Submodule.mem_bot] at hbot
    simp [hbot]
  have hP_pos : ∀ v ∈ P, 0 ≤ (slAmbientMetric n x).toBilinForm v v := by
    rintro _ ⟨a, ha, rfl⟩
    change 0 ≤ slAmbientMetric n x (Φ a) (Φ a)
    rw [slAmbientMetric_slTangentIso]
    exact hP0_pos a ha
  have hN_neg : ∀ v ∈ N, v ≠ 0 → (slAmbientMetric n x).toBilinForm v v < 0 := by
    rintro _ ⟨c, hc, rfl⟩ hc0
    change slAmbientMetric n x (Φ c) (Φ c) < 0
    rw [slAmbientMetric_slTangentIso]
    exact hN0_neg c hc (fun h0 ↦ hc0 (by simp [h0]))
  have hidx := subspaceIndex_eq_finrank_of_disjoint_of_sup_eq (slAmbientMetric n x).toBilinForm
    hPD hND hdisj hsum hP_pos hN_neg
  have hN_rank : Module.finrank ℝ N = Module.finrank ℝ N0 :=
    (Φ.submoduleMap N0).symm.finrank_eq
  exact hidx.trans (hN_rank.trans hN0_rank)

/-- **Right-translation non-invariance of `slDistribution`**: for every `2 ≤ n` (in particular
`3 ≤ n`) and every `I : Finset (Fin (n - 2))`, although `slAmbientMetric n` is bi-invariant, the
left-invariant distribution `slDistribution n hn I` is **not** preserved by right translations:
there exist `g : SL(n, ℝ)` and `v ∈ slDistribution n hn I 1` such that `d(R_g)_1(v)` does not lie
in `slDistribution n hn I g`. -/
theorem exists_not_mem_slDistribution_mfderiv_mul_right {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    ∃ (g : SpecialLinearGroup (Fin n) ℝ)
      (v : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) (1 : SpecialLinearGroup (Fin n) ℝ)),
      v ∈ slDistribution n hn I 1 ∧
        mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) 1 v ∉
          slDistribution n hn I g := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hij : i₀ ≠ j₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, j₀] at hv; omega
  have hlt : i₀ < j₀ := by change 0 < n - 1; omega
  let t : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i₀, j₀, hij, 1⟩
  let g₀ : SpecialLinearGroup (Fin n) ℝ := t.toSpecialLinearGroup
  have hg₀_coe : (g₀ : Matrix (Fin n) (Fin n) ℝ) = 1 + Matrix.single i₀ j₀ 1 := by
    rw [Matrix.TransvectionStruct.toSpecialLinearGroup_coe, Matrix.TransvectionStruct.toMatrix_mk]
    rfl
  have hg₀_inv_coe : ((g₀⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      1 - Matrix.single i₀ j₀ 1 := by
    have hmul : (g₀ : Matrix (Fin n) (Fin n) ℝ) * (1 - Matrix.single i₀ j₀ 1) = 1 := by
      rw [hg₀_coe, add_mul, one_mul, mul_sub, mul_one]
      simp [hij.symm, Matrix.single_mul_single_of_ne]
    calc
      ((g₀⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((g₀⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            ((g₀ : Matrix (Fin n) (Fin n) ℝ) * (1 - Matrix.single i₀ j₀ 1)) := by
              rw [hmul, Matrix.mul_one]
      _ = (((g₀⁻¹ : SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            (g₀ : Matrix (Fin n) (Fin n) ℝ)) * (1 - Matrix.single i₀ j₀ 1) := by
              rw [Matrix.mul_assoc]
      _ = 1 - Matrix.single i₀ j₀ 1 := by
              rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
                Matrix.one_mul]
  let r₀ : Fin (n * (n - 1) / 2) := (lexUpperTriEquiv n).symm ⟨(i₀, j₀), hlt⟩
  have hr₀ : (lexUpperTriEquiv n r₀).1 = (i₀, j₀) :=
    congrArg Subtype.val ((lexUpperTriEquiv n).apply_symm_apply _)
  let u : sl (Fin n) ℝ := vecX r₀
  have hu_mem : u ∈ subspaceCI n hn I := by
    rw [subspaceCI_def]
    exact Submodule.subset_span ⟨.inl r₀, familyCI_inl hn I r₀⟩
  let X : GroupLieAlgebra 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ) :=
    (groupLieAlgebraEquivSl n).symm u
  have hX_mem : X ∈ slDistributionSubspace n hn I :=
    (mem_slDistributionSubspace_iff hn I X).mpr (by simpa [X] using hu_mem)
  refine ⟨g₀⁻¹, mulInvariantVectorField X 1, ?_, ?_⟩
  · rw [slDistribution_def, TauCeti.mem_mulInvariantDistribution]
    exact ⟨X, hX_mem, rfl⟩
  · intro hmem
    rw [TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField, one_mul, inv_inv] at hmem
    rw [slDistribution_def, TauCeti.mem_mulInvariantDistribution] at hmem
    rcases hmem with ⟨Y, hY_mem, hY_eq⟩
    have hYX : Y = TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, Model (Fin n) ℝ)) g₀ X :=
      (TauCeti.mfderiv_inv_mul_mulInvariantVectorField Y g₀⁻¹).symm.trans
        (by rw [hY_eq, TauCeti.mfderiv_inv_mul_mulInvariantVectorField])
    have hconj_mem : conjLieEquiv g₀ u ∈ subspaceCI n hn I := by
      have hY_sub := (mem_slDistributionSubspace_iff hn I Y).mp hY_mem
      rw [hYX, groupLieAlgebraEquivSl_adjointContinuousLinearMap_eq] at hY_sub
      simpa [X] using hY_sub
    have hlast_zero : ∀ w ∈ subspaceCI n hn I, (w : Matrix (Fin n) (Fin n) ℝ) j₀ j₀ = 0 := by
      intro w hw
      rw [subspaceCI_def] at hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun c a _ ha ↦ by simp [ha]) hw
      rintro _ ⟨idx, rfl⟩
      rcases idx with r | (r | k)
      · rw [familyCI_inl, val_vecX, Matrix.add_apply, eOne_apply, eTwo_apply]
        have hpq := (lexUpperTriEquiv n r).2
        simp [show ¬ ((lexUpperTriEquiv n r).1.1 = j₀ ∧ (lexUpperTriEquiv n r).1.2 = j₀) from
          fun ⟨h1, h2⟩ ↦ hpq.ne (h1.trans h2.symm),
          show ¬ ((lexUpperTriEquiv n r).1.2 = j₀ ∧ (lexUpperTriEquiv n r).1.1 = j₀) from
          fun ⟨h1, h2⟩ ↦ hpq.ne (h2.trans h1.symm)]
      · rw [familyCI_inr_inl, val_vecY, Matrix.sub_apply, eOne_apply, eTwo_apply]
        have hpq := (lexUpperTriEquiv n r).2
        simp [show ¬ ((lexUpperTriEquiv n r).1.1 = j₀ ∧ (lexUpperTriEquiv n r).1.2 = j₀) from
          fun ⟨h1, h2⟩ ↦ hpq.ne (h1.trans h2.symm),
          show ¬ ((lexUpperTriEquiv n r).1.2 = j₀ ∧ (lexUpperTriEquiv n r).1.1 = j₀) from
          fun ⟨h1, h2⟩ ↦ hpq.ne (h2.trans h1.symm)]
      · rw [familyCI_inr_inr, val_vecZ, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
        have h1 : (⟨n - 2, by omega⟩ : Fin n) ≠ j₀ := by
          intro h; have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega
        have h2 : (⟨(I.orderEmbOfFin rfl k).1, by omega⟩ : Fin n) ≠ j₀ := by
          intro h; have hv := congrArg Fin.val h
          have hk := (I.orderEmbOfFin rfl k).2; dsimp [j₀] at hv; omega
        simp [h1, h2]
    have hzero := hlast_zero (conjLieEquiv g₀ u) hconj_mem
    have hu_val : (u : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.single i₀ j₀ 1 + Matrix.single j₀ i₀ 1 := by
      rw [show u = vecX r₀ from rfl, val_vecX, val_eOne, val_eTwo, hr₀]
    have hval : ((conjLieEquiv g₀ u : sl (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j₀ j₀ = -1 := by
      have hsq : Matrix.single i₀ j₀ (1 : ℝ) * Matrix.single i₀ j₀ 1 = 0 := by
        simp [hij.symm, Matrix.single_mul_single_of_ne]
      have hmul1 : (1 + Matrix.single i₀ j₀ (1 : ℝ)) *
          (Matrix.single i₀ j₀ 1 + Matrix.single j₀ i₀ 1) =
          Matrix.single i₀ j₀ 1 + Matrix.single j₀ i₀ 1 + Matrix.single i₀ i₀ 1 := by
        rw [add_mul, one_mul, mul_add, hsq, Matrix.single_mul_single_same, mul_one, zero_add,
          add_assoc]
      have hmul2 : (Matrix.single i₀ j₀ (1 : ℝ) + Matrix.single j₀ i₀ 1 + Matrix.single i₀ i₀ 1) *
          (1 - Matrix.single i₀ j₀ 1) =
          Matrix.single j₀ i₀ 1 + Matrix.single i₀ i₀ 1 - Matrix.single j₀ j₀ 1 := by
        rw [mul_sub, mul_one, add_mul, add_mul, hsq, Matrix.single_mul_single_same,
          Matrix.single_mul_single_same, mul_one, zero_add]
        abel
      rw [coe_conjLieEquiv, hg₀_coe, hg₀_inv_coe, hu_val, hmul1, hmul2]
      simp [hij]
    linarith

/-- **Main Distribution Theorem (`\begin{Th}` of Section 3)**:
for `2 ≤ n` (and in particular `3 ≤ n`) and any `I : Finset (Fin (n - 2))`, left-translation of
`subspaceCI n hn I` defines a smooth (`C^∞`) left-invariant distribution `slDistribution n hn I` on
`SL(n, ℝ)` that is step-2 bracket-generating, non-involutive, of rank `n * (n - 1) + I.card` and
corank `n - 1 - I.card`, on which the bi-invariant ambient metric `slAmbientMetric n` restricts to a
nondegenerate symmetric bilinear form of index `n * (n - 1) / 2`. -/
theorem slDistribution_biInvariant_nondegenerate_and_index {n : ℕ} (hn : 2 ≤ n)
    (I : Finset (Fin (n - 2))) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, Model (Fin n) ℝ) ∞ (n * (n - 1) + I.card)
        (slDistribution n hn I) ∧
      Submodule.IsStepBracketGenerating 2 (slDistributionSubspace n hn I) ∧
      (¬ TauCeti.IsInvolutiveDistribution 𝓘(ℝ, Model (Fin n) ℝ) (slDistribution n hn I)) ∧
      (∀ (g x : SpecialLinearGroup (Fin n) ℝ) (v w : TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x),
        slAmbientMetric n (g * x)
            (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x v)
            (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (g * ·) x w) =
          slAmbientMetric n x v w ∧
        slAmbientMetric n (x * g)
            (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x v)
            (mfderiv 𝓘(ℝ, Model (Fin n) ℝ) 𝓘(ℝ, Model (Fin n) ℝ) (· * g) x w) =
          slAmbientMetric n x v w) ∧
      (∀ x : SpecialLinearGroup (Fin n) ℝ,
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, Model (Fin n) ℝ) x) -
            Module.finrank ℝ (slDistribution n hn I x) = n - 1 - I.card ∧
          ((slAmbientMetric n x).toBilinForm.restrict (slDistribution n hn I x)).Nondegenerate ∧
          subspaceIndex (slAmbientMetric n x).toBilinForm (slDistribution n hn I x) =
            n * (n - 1) / 2) := by
  refine ⟨isContMDiffDistribution_slDistribution hn I,
    isStepBracketGenerating_slDistributionSubspace hn I,
    not_isInvolutiveDistribution_slDistribution hn I,
    fun g x v w ↦ slAmbientMetric_biInvariant n g x v w,
    fun x ↦ ⟨corank_slDistribution hn I x, slDistribution_nondegenerate hn I x,
      slDistribution_subspaceIndex hn I x⟩⟩

end DistributionDI

end GeometricDistributionDI

end Papers.arxiv_2410_15478
