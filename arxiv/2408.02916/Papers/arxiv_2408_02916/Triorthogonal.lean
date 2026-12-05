module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, Ivan Soprunov, "Binary Triorthogonal and
   CSS-T Codes for Quantum Error Correction", arXiv:2408.02916 (v1),
   https://arxiv.org/abs/2408.02916. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.CSST
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Binary Triorthogonal Matrices, Triorthogonal Codes, and Quantum Triorthogonal Codes

This module formalizes the foundational definitions and Section 3 results of Camps-Moreno, López,
Matthews, Ruano, San-José, and Soprunov (`arXiv:2408.02916v1`):

* CSS-T minimum distance lower bound (`prop:CSST_params`).
* Triorthogonal binary matrices `IsTriorthogonalMatrix` and triorthogonal codes
  `IsTriorthogonalCode`, together with odd/even row-parity block decomposition (`e:trimat`).
* Bravyi–Haah Lemma 1 (`rem:matrix_rep`): the span of the even-weight rows of any triorthogonal
  generator matrix equals `C.hull`.
* Inclusion `C^{⋆ 2} ≤ C ⊔ C^⊥` and the CSS-T pair `(C, C.hull)` (`prop:tri_is_csst`),
  strictness example (`Example` in Section 3), quantum triorthogonal codes `Q(C, C.hull)`,
  and the relative hull identity `Hull_{C^{⋆ 2}}(C) = Hull(C)` (`rem:hullc2`).

## Main declarations

* `Papers.arxiv_2408_02916.prop_CSST_params_enat`, `Papers.arxiv_2408_02916.prop_CSST_params`
* `Papers.arxiv_2408_02916.IsTriorthogonalMatrix`,
  `Papers.arxiv_2408_02916.IsTriorthogonalCode`,
  `Papers.arxiv_2408_02916.isTriorthogonalCode_iff_exists_generatorMatrix`
* `Papers.arxiv_2408_02916.IsSplitTriorthogonalGenerator`,
  `Papers.arxiv_2408_02916.IsTriorthogonalCode.exists_splitGenerator`
* `Papers.arxiv_2408_02916.IsTriorthogonalMatrix.generatedBy_evenRows_eq_hull`
* `Papers.arxiv_2408_02916.IsTriorthogonalCode.schurSquare_le_sup_euclideanDual`,
  `Papers.arxiv_2408_02916.IsTriorthogonalCode.isCSSTPair_hull`
* `Papers.arxiv_2408_02916.exampleNotTriorthogonalCode`,
  `Papers.arxiv_2408_02916.exampleNotTriorthogonalCode_submodules`,
  `Papers.arxiv_2408_02916.exampleNotTriorthogonalCode_schurSquare_eq`,
  `Papers.arxiv_2408_02916.not_isTriorthogonalCode_exampleNotTriorthogonalCode`
* `Papers.arxiv_2408_02916.triorthogonalCSSTPair`,
  `Papers.arxiv_2408_02916.quantumTriorthogonalCode`,
  `Papers.arxiv_2408_02916.IsTriorthogonalCode.relativeHull_schurSquare_eq_hull`

## Source correspondence

* `Allerton.tex` (`arXiv:2408.02916v1`):
  `\label{prop:CSST_params}` (lines 271–273), Definition of triorthogonal matrices and codes
  (lines 281–284), `\label{rem:matrix_rep}` and `\label{e:trimat}` (lines 286–301),
  `\label{prop:tri_is_csst}` (lines 305–308), Section 3 Example (lines 321–325), Definition of
  quantum triorthogonal code (lines 329–331), and `\label{rem:hullc2}` (lines 333–338).

## Formalization notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2408_02916

open Matrix Submodule TauCeti QuantumCoding

/-! ### CSS-T quantum parameters (`prop:CSST_params`) -/
section CSSTParams

variable {ι : Type*} [Fintype ι]

/-- Extended-natural CSS-T parameters: if `(C₁, C₂)` is a binary CSS-T pair, then `Q(C₁, C₂)` has
Hilbert-space dimension `2 ^ (dim C₁ - dim C₂)` and extended minimum distance at least
`d_∞(C₂^⊥)`. -/
theorem prop_CSST_params_enat {C₁ C₂ : LinearCode (ZMod 2) ι} (h : IsCSSTPair C₁ C₂) :
    Module.finrank ℂ (cssStabilizerCode C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) ∧
    Set.hammingMinDistENat (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDistENat C₁ C₂ :=
  ⟨finrank_cssStabilizerCode (Eq.mp (isCSSTPair_def C₁ C₂) h).1, cssDistENat_ge_of_isCSSTPair h⟩

/-- Natural-number CSS-T parameters when `C₂ < C₁`: if `(C₁, C₂)` is a binary CSS-T pair with
`C₂ < C₁`, then `Q(C₁, C₂)` has Hilbert-space dimension `2 ^ (dim C₁ - dim C₂)` and minimum
distance at least `d(C₂^⊥)`. -/
theorem prop_CSST_params {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : IsCSSTPair C₁ C₂) (hlt : C₂ < C₁) :
    Module.finrank ℂ (cssStabilizerCode C₁ C₂) =
      2 ^ (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) ∧
    Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2)) ≤ cssDist C₁ C₂ :=
  ⟨finrank_cssStabilizerCode hlt.le, cssDist_ge_of_isCSSTPair h hlt⟩

end CSSTParams

/-! ### Binary triorthogonal matrices and parity-split generators -/
section TriorthogonalMatrix

variable {ρ ρ' ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- A binary matrix `G` is *triorthogonal* if every pair of distinct rows has even-weight
Schur product (`G.row r₁ * G.row r₂`) and every triple of distinct rows has even-weight triple
Schur product (`G.row r₁ * G.row r₂ * G.row r₃`). -/
def IsTriorthogonalMatrix (G : Matrix ρ ι (ZMod 2)) : Prop :=
  (∀ r₁ r₂ : ρ, r₁ ≠ r₂ → Even (hammingNorm (G.row r₁ * G.row r₂))) ∧
  (∀ r₁ r₂ r₃ : ρ, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
    Even (hammingNorm (G.row r₁ * G.row r₂ * G.row r₃)))

/-- Definitional expansion of `IsTriorthogonalMatrix`. -/
theorem isTriorthogonalMatrix_def (G : Matrix ρ ι (ZMod 2)) :
    IsTriorthogonalMatrix G =
      ((∀ r₁ r₂ : ρ, r₁ ≠ r₂ → Even (hammingNorm (G.row r₁ * G.row r₂))) ∧
       (∀ r₁ r₂ r₃ : ρ, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
         Even (hammingNorm (G.row r₁ * G.row r₂ * G.row r₃)))) := by rfl

/-- Characterization of `IsTriorthogonalMatrix G` in terms of even pairwise and triple row
Schur products. -/
theorem isTriorthogonalMatrix_iff {G : Matrix ρ ι (ZMod 2)} :
    IsTriorthogonalMatrix G ↔
      (∀ r₁ r₂ : ρ, r₁ ≠ r₂ → Even (hammingNorm (G.row r₁ * G.row r₂))) ∧
      (∀ r₁ r₂ r₃ : ρ, r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
        Even (hammingNorm (G.row r₁ * G.row r₂ * G.row r₃))) := by rfl

/-- Distinct rows of a binary triorthogonal matrix have even-weight Schur product. -/
theorem IsTriorthogonalMatrix.even_pair {G : Matrix ρ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix G) {r₁ r₂ : ρ} (h12 : r₁ ≠ r₂) :
    Even (hammingNorm (G.row r₁ * G.row r₂)) :=
  hG.1 r₁ r₂ h12

/-- Distinct rows of a binary triorthogonal matrix are Euclidean-orthogonal. -/
theorem IsTriorthogonalMatrix.dotProduct_eq_zero {G : Matrix ρ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix G) {r₁ r₂ : ρ} (h12 : r₁ ≠ r₂) :
    G.row r₁ ⬝ᵥ G.row r₂ = 0 := by
  have heven := hG.even_pair h12
  rw [dotProduct_eq_card_support_inter]
  have hsupp : (Finset.univ.filter fun i ↦ G.row r₁ i ≠ 0 ∧ G.row r₂ i ≠ 0) =
      (Finset.univ.filter fun i ↦ (G.row r₁ * G.row r₂) i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, mul_ne_zero_iff]
  rw [hsupp]
  change (hammingNorm (G.row r₁ * G.row r₂) : ZMod 2) = 0
  exact ZMod.natCast_eq_zero_iff_even.mpr heven

/-- Pairwise distinct rows of a binary triorthogonal matrix have even-weight triple Schur
product. -/
theorem IsTriorthogonalMatrix.even_triple {G : Matrix ρ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix G) {r₁ r₂ r₃ : ρ}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    Even (hammingNorm (G.row r₁ * G.row r₂ * G.row r₃)) :=
  hG.2 r₁ r₂ r₃ h12 h13 h23

/-- Passing to an injective selection of rows preserves `IsTriorthogonalMatrix`. -/
theorem IsTriorthogonalMatrix.submatrix_row {G : Matrix ρ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix G) {f : ρ' → ρ} (hf : Function.Injective f) :
    IsTriorthogonalMatrix (G.submatrix f id) := by
  refine ⟨fun r₁ r₂ h12 ↦ ?_, fun r₁ r₂ r₃ h12 h13 h23 ↦ ?_⟩
  · exact hG.even_pair (hf.ne h12)
  · exact hG.even_triple (hf.ne h12) (hf.ne h13) (hf.ne h23)

/-- Permuting columns preserves `IsTriorthogonalMatrix`. -/
theorem IsTriorthogonalMatrix.submatrix_col {G : Matrix ρ ι (ZMod 2)}
    (hG : IsTriorthogonalMatrix G) (e : ι' ≃ ι) :
    IsTriorthogonalMatrix (G.submatrix id e) := by
  have hnorm : ∀ w : ι → ZMod 2, hammingNorm (w ∘ e) = hammingNorm w := fun w ↦ by
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩
  refine ⟨fun r₁ r₂ h12 ↦ ?_, fun r₁ r₂ r₃ h12 h13 h23 ↦ ?_⟩
  · have hrow : (G.submatrix id e).row r₁ * (G.submatrix id e).row r₂ =
        (G.row r₁ * G.row r₂) ∘ e := rfl
    rw [hrow, hnorm]
    exact hG.even_pair h12
  · have hrow : (G.submatrix id e).row r₁ * (G.submatrix id e).row r₂ *
        (G.submatrix id e).row r₃ = (G.row r₁ * G.row r₂ * G.row r₃) ∘ e := rfl
    rw [hrow, hnorm]
    exact hG.even_triple h12 h13 h23

/-- Block characterization of `IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀)`. -/
theorem isTriorthogonalMatrix_fromRows_iff {m n : Type*}
    (G₁ : Matrix m ι (ZMod 2)) (G₀ : Matrix n ι (ZMod 2)) :
    IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) ↔
      IsTriorthogonalMatrix G₁ ∧
      IsTriorthogonalMatrix G₀ ∧
      (∀ i j, Even (hammingNorm (G₁.row i * G₀.row j))) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → Even (hammingNorm (G₁.row i₁ * G₁.row i₂ * G₀.row j))) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → Even (hammingNorm (G₁.row i * G₀.row j₁ * G₀.row j₂))) := by
  have hrowL : ∀ i, (Matrix.fromRows G₁ G₀).row (Sum.inl i) = G₁.row i := fun _ ↦ rfl
  have hrowR : ∀ j, (Matrix.fromRows G₁ G₀).row (Sum.inr j) = G₀.row j := fun _ ↦ rfl
  have hsubL : (Matrix.fromRows G₁ G₀).submatrix Sum.inl id = G₁ := by ext i c; rfl
  have hsubR : (Matrix.fromRows G₁ G₀).submatrix Sum.inr id = G₀ := by ext j c; rfl
  constructor
  · intro h
    refine ⟨?_, ?_, fun i j ↦ ?_, fun i₁ i₂ j h12 ↦ ?_, fun i j₁ j₂ h12 ↦ ?_⟩
    · rw [← hsubL]
      exact h.submatrix_row Sum.inl_injective
    · rw [← hsubR]
      exact h.submatrix_row Sum.inr_injective
    · rw [← hrowL i, ← hrowR j]
      exact h.even_pair (Sum.inl_ne_inr (a := i) (b := j))
    · rw [← hrowL i₁, ← hrowL i₂, ← hrowR j]
      exact h.even_triple (Sum.inl_injective.ne h12) Sum.inl_ne_inr Sum.inl_ne_inr
    · rw [← hrowL i, ← hrowR j₁, ← hrowR j₂]
      exact h.even_triple Sum.inl_ne_inr Sum.inl_ne_inr (Sum.inr_injective.ne h12)
  · rintro ⟨hG₁, hG₀, h10, h110, h100⟩
    refine ⟨?_, ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) h12
      · rw [hrowL i₁, hrowL i₂]
        exact hG₁.even_pair (fun h ↦ h12 (congrArg Sum.inl h))
      · rw [hrowL i₁, hrowR j₂]
        exact h10 i₁ j₂
      · rw [hrowR j₁, hrowL i₂, mul_comm]
        exact h10 i₂ j₁
      · rw [hrowR j₁, hrowR j₂]
        exact hG₀.even_pair (fun h ↦ h12 (congrArg Sum.inr h))
    · rintro (i₁ | j₁) (i₂ | j₂) (i₃ | j₃) h12 h13 h23
      · rw [hrowL i₁, hrowL i₂, hrowL i₃]
        exact hG₁.even_triple
          (fun h ↦ h12 (congrArg Sum.inl h))
          (fun h ↦ h13 (congrArg Sum.inl h))
          (fun h ↦ h23 (congrArg Sum.inl h))
      · rw [hrowL i₁, hrowL i₂, hrowR j₃]
        exact h110 i₁ i₂ j₃ (fun h ↦ h12 (congrArg Sum.inl h))
      · rw [hrowL i₁, hrowR j₂, hrowL i₃, mul_right_comm]
        exact h110 i₁ i₃ j₂ (fun h ↦ h13 (congrArg Sum.inl h))
      · rw [hrowL i₁, hrowR j₂, hrowR j₃]
        exact h100 i₁ j₂ j₃ (fun h ↦ h23 (congrArg Sum.inr h))
      · rw [hrowR j₁, hrowL i₂, hrowL i₃,
          show G₀.row j₁ * G₁.row i₂ * G₁.row i₃ = G₁.row i₂ * G₁.row i₃ * G₀.row j₁ by ac_rfl]
        exact h110 i₂ i₃ j₁ (fun h ↦ h23 (congrArg Sum.inl h))
      · rw [hrowR j₁, hrowL i₂, hrowR j₃,
          show G₀.row j₁ * G₁.row i₂ * G₀.row j₃ = G₁.row i₂ * G₀.row j₁ * G₀.row j₃ by ac_rfl]
        exact h100 i₂ j₁ j₃ (fun h ↦ h13 (congrArg Sum.inr h))
      · rw [hrowR j₁, hrowR j₂, hrowL i₃,
          show G₀.row j₁ * G₀.row j₂ * G₁.row i₃ = G₁.row i₃ * G₀.row j₁ * G₀.row j₂ by ac_rfl]
        exact h100 i₃ j₁ j₂ (fun h ↦ h12 (congrArg Sum.inr h))
      · rw [hrowR j₁, hrowR j₂, hrowR j₃]
        exact hG₀.even_triple
          (fun h ↦ h12 (congrArg Sum.inr h))
          (fun h ↦ h13 (congrArg Sum.inr h))
          (fun h ↦ h23 (congrArg Sum.inr h))

/-- Predicate asserting that every row of a binary matrix has odd Hamming weight. -/
def IsOddRowMatrix (G : Matrix ρ ι (ZMod 2)) : Prop :=
  ∀ r : ρ, Odd (hammingNorm (G.row r))

/-- Predicate asserting that every row of a binary matrix has even Hamming weight. -/
def IsEvenRowMatrix (G : Matrix ρ ι (ZMod 2)) : Prop :=
  ∀ r : ρ, Even (hammingNorm (G.row r))

/-- Definitional expansion of `IsOddRowMatrix`. -/
theorem isOddRowMatrix_def (G : Matrix ρ ι (ZMod 2)) :
    IsOddRowMatrix G = ∀ r : ρ, Odd (hammingNorm (G.row r)) := by rfl

/-- Definitional expansion of `IsEvenRowMatrix`. -/
theorem isEvenRowMatrix_def (G : Matrix ρ ι (ZMod 2)) :
    IsEvenRowMatrix G = ∀ r : ρ, Even (hammingNorm (G.row r)) := by rfl

/-- Characterization of `IsOddRowMatrix`. -/
theorem isOddRowMatrix_iff {G : Matrix ρ ι (ZMod 2)} :
    IsOddRowMatrix G ↔ ∀ r : ρ, Odd (hammingNorm (G.row r)) := by rfl

/-- Characterization of `IsEvenRowMatrix`. -/
theorem isEvenRowMatrix_iff {G : Matrix ρ ι (ZMod 2)} :
    IsEvenRowMatrix G ↔ ∀ r : ρ, Even (hammingNorm (G.row r)) := by rfl

/-- Every row of an even-row binary matrix has zero self-dot-product. -/
theorem IsEvenRowMatrix.dotProduct_self_eq_zero {G : Matrix ρ ι (ZMod 2)}
    (hG : IsEvenRowMatrix G) (r : ρ) :
    G.row r ⬝ᵥ G.row r = 0 := by
  rw [dotProduct_self_eq_hammingNorm]
  exact ZMod.natCast_eq_zero_iff_even.mpr (hG r)

/-- Every row of an odd-row binary matrix has unit self-dot-product. -/
theorem IsOddRowMatrix.dotProduct_self_eq_one {G : Matrix ρ ι (ZMod 2)}
    (hG : IsOddRowMatrix G) (r : ρ) :
    G.row r ⬝ᵥ G.row r = 1 := by
  rw [dotProduct_self_eq_hammingNorm]
  rcases hG r with ⟨m, hm⟩
  rw [hm]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- The row space of an even-row binary matrix is an even binary code. -/
theorem isEven_generatedBy_of_isEvenRowMatrix [Fintype ρ]
    {G : Matrix ρ ι (ZMod 2)} (heven : IsEvenRowMatrix G) :
    BinaryCode.IsEven G.generatedBy := by
  rw [BinaryCode.isEven_iff_one_mem_euclideanDual, generatedBy_eq_span_rows,
    mem_euclideanDual_span]
  rintro _ ⟨r, rfl⟩
  rw [dotProduct_one_eq_hammingNorm]
  exact ZMod.natCast_eq_zero_iff_even.mpr (heven r)

/-- The row space of an even-row triorthogonal matrix is self-orthogonal. -/
theorem IsTriorthogonalMatrix.isSelfOrthogonal_generatedBy_of_isEvenRowMatrix [Fintype ρ]
    {G : Matrix ρ ι (ZMod 2)} (hG : IsTriorthogonalMatrix G) (heven : IsEvenRowMatrix G) :
    G.generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_eq_span_rows, isSelfOrthogonal_iff]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨r₁, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨r₂, rfl⟩
      by_cases h12 : r₁ = r₂
      · subst h12
        exact heven.dotProduct_self_eq_zero r₁
      · exact hG.dotProduct_eq_zero h12
    | zero => simp
    | add v₁ v₂ _ _ hv₁ hv₂ => simp [dotProduct_add, hv₁, hv₂]
    | smul a v _ hv => simp [dotProduct_smul, hv]
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ => simp [add_dotProduct, hu₁, hu₂]
  | smul a u _ hu => simp [smul_dotProduct, hu]

end TriorthogonalMatrix

/-! ### Triorthogonal codes, Bravyi–Haah Lemma 1, and CSS-T connection -/
section TriorthogonalCode

variable {ι : Type*} [Fintype ι]

/-- A binary linear code `C ≤ (ι → ZMod 2)` is *triorthogonal* if it admits a full-rank
triorthogonal generator matrix `G : Matrix (Fin k) ι (ZMod 2)`. -/
def IsTriorthogonalCode (C : LinearCode (ZMod 2) ι) : Prop :=
  ∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod 2)),
    C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧ IsTriorthogonalMatrix G

/-- Definitional expansion of `IsTriorthogonalCode`. -/
theorem isTriorthogonalCode_def (C : LinearCode (ZMod 2) ι) :
    IsTriorthogonalCode C =
      (∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod 2)),
        C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧ IsTriorthogonalMatrix G) := by
  rfl

/-- Characterization of `IsTriorthogonalCode` via a full-rank triorthogonal generator matrix. -/
theorem isTriorthogonalCode_iff {C : LinearCode (ZMod 2) ι} :
    IsTriorthogonalCode C ↔
      ∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod 2)),
        C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧ IsTriorthogonalMatrix G := by
  rfl

private lemma evenRows_span_eq_hull {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G) :
    Submodule.span (ZMod 2) {x : ι → ZMod 2 | ∃ r, Even (hammingNorm (G.row r)) ∧ G.row r = x} =
      C.hull := by
  set E : LinearCode (ZMod 2) ι :=
    Submodule.span (ZMod 2) {x : ι → ZMod 2 | ∃ r, Even (hammingNorm (G.row r)) ∧ G.row r = x}
  have hEC : E ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨r, _, rfl⟩
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen]
    exact Matrix.row_mem_generatedBy G r
  have hEdual : E ≤ C.euclideanDual := by
    rw [Submodule.span_le]
    rintro _ ⟨r₀, heven₀, rfl⟩
    rw [SetLike.mem_coe, ← (LinearCode.isGeneratorMatrix_def C G).mp hgen,
      generatedBy_eq_span_rows, mem_euclideanDual_span]
    rintro _ ⟨r, rfl⟩
    by_cases hrr₀ : r = r₀
    · subst hrr₀
      rw [dotProduct_self_eq_hammingNorm]
      exact ZMod.natCast_eq_zero_iff_even.mpr heven₀
    · exact hG.dotProduct_eq_zero hrr₀
  rw [hull_def]
  apply le_antisymm (le_inf hEC hEdual)
  intro x hx
  rw [Submodule.mem_inf, ← (LinearCode.isGeneratorMatrix_def C G).mp hgen,
    mem_generatedBy_iff] at hx
  rcases hx with ⟨⟨a, ha⟩, hxdual⟩
  have hodd_zero : ∀ r : ρ, ¬Even (hammingNorm (G.row r)) → a r = 0 := by
    intro r hodd
    have hdot : (∑ i : ρ, a i • G.row i) ⬝ᵥ G.row r = 0 := by
      have h0 : x ⬝ᵥ G.row r = 0 :=
        (mem_euclideanDual'.mp hxdual) (G.row r) (Matrix.row_mem_generatedBy G r)
      rw [← ha, vecMul_eq_sum] at h0
      exact h0
    rw [sum_dotProduct] at hdot
    have hsum : (∑ i : ρ, (a i • G.row i) ⬝ᵥ G.row r) = a r * (G.row r ⬝ᵥ G.row r) := by
      rw [Finset.sum_eq_single r]
      · rw [smul_dotProduct, smul_eq_mul]
      · intro i _ hir
        rw [smul_dotProduct, hG.dotProduct_eq_zero hir, smul_eq_mul, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    rw [hsum, dotProduct_self_eq_hammingNorm] at hdot
    have hnorm1 : (hammingNorm (G.row r) : ZMod 2) = 1 := by
      have hodd' : Odd (hammingNorm (G.row r)) := Nat.not_even_iff_odd.mp hodd
      rcases hodd' with ⟨m, hm⟩
      rw [hm]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    simpa [hnorm1] using hdot
  rw [← ha, vecMul_eq_sum]
  refine Submodule.sum_mem E fun r _ ↦ ?_
  by_cases heven : Even (hammingNorm (G.row r))
  · exact E.smul_mem (a r) (Submodule.subset_span ⟨r, heven, rfl⟩)
  · simp [hodd_zero r heven]

/-- For any triorthogonal generator matrix `G` of a binary linear code `C`, the span of the
even-weight rows of `G` equals `C.hull`. -/
theorem IsTriorthogonalMatrix.generatedBy_evenRows_eq_hull {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G) :
    (G.submatrix (Subtype.val : {r : ρ // Even (hammingNorm (G.row r))} → ρ) id).generatedBy =
      C.hull := by
  rw [generatedBy_eq_span_rows, ← evenRows_span_eq_hull hgen hG]
  congr 1
  ext x
  simp only [Set.mem_range, Subtype.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩

/-- Any triorthogonal generator matrix `G : Matrix ρ ι (ZMod 2)` (even with redundant even rows)
witnesses that `C` is a binary triorthogonal code. -/
theorem IsTriorthogonalCode.of_isGeneratorMatrix {ρ : Type*} [Fintype ρ]
    {C : LinearCode (ZMod 2) ι} {G : Matrix ρ ι (ZMod 2)}
    (hgen : C.IsGeneratorMatrix G) (hG : IsTriorthogonalMatrix G) :
    IsTriorthogonalCode C := by
  classical
  let G_even := G.submatrix (Subtype.val : {r : ρ // Even (hammingNorm (G.row r))} → ρ) id
  obtain ⟨s₀, hli₀, hspan₀⟩ := Matrix.exists_linearIndependent_generatedBy_submatrix G_even
  let f : {r : ρ // Odd (hammingNorm (G.row r))} ⊕ s₀ → ρ :=
    Sum.elim Subtype.val (fun x ↦ x.1.1)
  have hf_inj : Function.Injective f := by
    rintro (⟨r₁, h1⟩ | ⟨⟨r₁, h1⟩, _⟩) (⟨r₂, h2⟩ | ⟨⟨r₂, h2⟩, _⟩) h
    · cases h
      rfl
    · dsimp [f] at h
      subst h
      exact absurd h2 (Nat.not_even_iff_odd.mpr h1)
    · dsimp [f] at h
      subst h
      exact absurd h1 (Nat.not_even_iff_odd.mpr h2)
    · dsimp [f] at h
      subst h
      rfl
  let G' := G.submatrix f id
  have hG' : IsTriorthogonalMatrix G' := hG.submatrix_row hf_inj
  have hgen' : C.IsGeneratorMatrix G' := by
    rw [LinearCode.isGeneratorMatrix_def] at hgen ⊢
    apply le_antisymm
    · rw [← hgen, generatedBy_le_iff]
      intro u
      exact Matrix.row_mem_generatedBy G (f u)
    · rw [← hgen, generatedBy_le_iff]
      intro r
      by_cases heven : Even (hammingNorm (G.row r))
      · have hmem : G.row r ∈ G_even.generatedBy :=
          Matrix.row_mem_generatedBy G_even ⟨r, heven⟩
        rw [← hspan₀, generatedBy_eq_span_rows] at hmem
        rw [generatedBy_eq_span_rows]
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨x, rfl⟩
        exact ⟨Sum.inr x, rfl⟩
      · have hodd : Odd (hammingNorm (G.row r)) := Nat.not_even_iff_odd.mp heven
        rw [generatedBy_eq_span_rows]
        exact Submodule.subset_span ⟨Sum.inl ⟨r, hodd⟩, rfl⟩
  have hli' : LinearIndependent (ZMod 2) G'.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have heven_part : ∀ x : s₀, a (Sum.inr x) = 0 := by
      have hsum_even :
          ∑ x : s₀, a (Sum.inr x) • G'.row (Sum.inr x) =
            ∑ i : {r : ρ // Odd (hammingNorm (G.row r))}, a (Sum.inl i) • G'.row (Sum.inl i) := by
        rw [Fintype.sum_sum_type] at ha
        have hneg : ∀ w : ι → ZMod 2, -w = w := fun w ↦ by
          ext j
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (w j) with h | h <;> simp [h]
        have heq := eq_neg_of_add_eq_zero_right ha
        rw [hneg] at heq
        exact heq
      have hmem_hull :
          (∑ x : s₀, a (Sum.inr x) • G'.row (Sum.inr x)) ∈ C.hull := by
        rw [← hG.generatedBy_evenRows_eq_hull hgen, generatedBy_eq_span_rows]
        refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨x.1, rfl⟩
      have hodd_zero : ∀ i : {r : ρ // Odd (hammingNorm (G.row r))}, a (Sum.inl i) = 0 := by
        intro i
        have hdot :
            (∑ x : s₀, a (Sum.inr x) • G'.row (Sum.inr x)) ⬝ᵥ G.row i.1 = 0 := by
          refine (mem_euclideanDual'.mp (hull_le_right C hmem_hull)) (G.row i.1) ?_
          rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen]
          exact Matrix.row_mem_generatedBy G i.1
        rw [hsum_even, sum_dotProduct] at hdot
        have hsingle :
            (∑ i' : {r : ρ // Odd (hammingNorm (G.row r))},
              (a (Sum.inl i') • G'.row (Sum.inl i')) ⬝ᵥ G.row i.1) = a (Sum.inl i) := by
          rw [Finset.sum_eq_single i]
          · change (a (Sum.inl i) • G.row i.1) ⬝ᵥ G.row i.1 = a (Sum.inl i)
            rw [smul_dotProduct, dotProduct_self_eq_hammingNorm]
            rcases i.2 with ⟨m, hm⟩
            rw [hm]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            simp [h2]
          · intro i' _ hi'
            have hne : i'.1 ≠ i.1 := fun h ↦ hi' (Subtype.ext h)
            change (a (Sum.inl i') • G.row i'.1) ⬝ᵥ G.row i.1 = 0
            rw [smul_dotProduct, hG.dotProduct_eq_zero hne, smul_eq_mul, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ i) hmem
        rw [hsingle] at hdot
        exact hdot
      rw [Fintype.linearIndependent_iff] at hli₀
      refine hli₀ (fun x ↦ a (Sum.inr x)) ?_
      have hzero :
          (∑ x : s₀, a (Sum.inr x) • G'.row (Sum.inr x)) = (0 : ι → ZMod 2) := by
        rw [hsum_even]
        simp only [hodd_zero, zero_smul, Finset.sum_const_zero]
      exact hzero
    intro u
    rcases u with i | x
    · rw [Fintype.sum_sum_type] at ha
      simp only [heven_part, zero_smul, Finset.sum_const_zero, add_zero] at ha
      have hdot :
          (∑ i' : {r : ρ // Odd (hammingNorm (G.row r))},
            (a (Sum.inl i') • G'.row (Sum.inl i')) ⬝ᵥ G.row i.1) = 0 := by
        simpa [sum_dotProduct] using congrArg (fun w : ι → ZMod 2 ↦ w ⬝ᵥ G.row i.1) ha
      have hsingle :
          (∑ i' : {r : ρ // Odd (hammingNorm (G.row r))},
            (a (Sum.inl i') • G'.row (Sum.inl i')) ⬝ᵥ G.row i.1) = a (Sum.inl i) := by
        rw [Finset.sum_eq_single i]
        · change (a (Sum.inl i) • G.row i.1) ⬝ᵥ G.row i.1 = a (Sum.inl i)
          rw [smul_dotProduct, dotProduct_self_eq_hammingNorm]
          rcases i.2 with ⟨m, hm⟩
          rw [hm]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
        · intro i' _ hi'
          have hne : i'.1 ≠ i.1 := fun h ↦ hi' (Subtype.ext h)
          change (a (Sum.inl i') • G.row i'.1) ⬝ᵥ G.row i.1 = 0
          rw [smul_dotProduct, hG.dotProduct_eq_zero hne, smul_eq_mul, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      rw [hsingle] at hdot
      exact hdot
    · exact heven_part x
  let e := Fintype.equivFin ({r : ρ // Odd (hammingNorm (G.row r))} ⊕ s₀)
  refine ⟨Fintype.card ({r : ρ // Odd (hammingNorm (G.row r))} ⊕ s₀),
    G'.submatrix e.symm id, ?_, ?_, hG'.submatrix_row e.symm.injective⟩
  · rw [LinearCode.isGeneratorMatrix_def] at hgen' ⊢
    rw [← hgen']
    apply le_antisymm
    · rw [generatedBy_le_iff]
      intro r
      exact Matrix.row_mem_generatedBy G' (e.symm r)
    · rw [generatedBy_le_iff]
      intro r
      have hrow_eq : (G'.submatrix e.symm id).row (e r) = G'.row r := by
        ext c
        change G' (e.symm (e r)) c = G' r c
        rw [e.symm_apply_apply]
      rw [← hrow_eq]
      exact Matrix.row_mem_generatedBy (G'.submatrix e.symm id) (e r)
  · have hrow : (G'.submatrix e.symm id).row = G'.row ∘ e.symm := rfl
    rw [hrow]
    exact hli'.comp e.symm e.symm.injective

/-- Characterization of `IsTriorthogonalCode` without an explicit row-independence hypothesis:
a binary linear code `C` is triorthogonal iff it admits some `k × n` triorthogonal generator
matrix. -/
theorem isTriorthogonalCode_iff_exists_generatorMatrix {C : LinearCode (ZMod 2) ι} :
    IsTriorthogonalCode C ↔
      ∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod 2)),
        C.IsGeneratorMatrix G ∧ IsTriorthogonalMatrix G := by
  constructor
  · rintro ⟨k, G, hgen, _, hG⟩
    exact ⟨k, G, hgen, hG⟩
  · rintro ⟨k, G, hgen, hG⟩
    exact IsTriorthogonalCode.of_isGeneratorMatrix hgen hG

/-- A binary triorthogonal generator matrix in row-parity split block form:
`G = Matrix.fromRows G₁ G₀` where `G₁` has odd-weight rows, `G₀` has even-weight rows,
and `G` is a full-rank triorthogonal generator matrix of `C`. -/
def IsSplitTriorthogonalGenerator {k₁ k₀ : ℕ} (C : LinearCode (ZMod 2) ι)
    (G₁ : Matrix (Fin k₁) ι (ZMod 2)) (G₀ : Matrix (Fin k₀) ι (ZMod 2)) : Prop :=
  C.IsGeneratorMatrix (Matrix.fromRows G₁ G₀) ∧
  LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row ∧
  IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) ∧
  IsOddRowMatrix G₁ ∧
  IsEvenRowMatrix G₀

/-- Definitional expansion of `IsSplitTriorthogonalGenerator`. -/
theorem isSplitTriorthogonalGenerator_def {k₁ k₀ : ℕ} (C : LinearCode (ZMod 2) ι)
    (G₁ : Matrix (Fin k₁) ι (ZMod 2)) (G₀ : Matrix (Fin k₀) ι (ZMod 2)) :
    IsSplitTriorthogonalGenerator C G₁ G₀ =
      (C.IsGeneratorMatrix (Matrix.fromRows G₁ G₀) ∧
        LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row ∧
        IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) ∧
        IsOddRowMatrix G₁ ∧
        IsEvenRowMatrix G₀) := by rfl

/-- Characterization of `IsSplitTriorthogonalGenerator`. -/
@[simp]
theorem isSplitTriorthogonalGenerator_iff {k₁ k₀ : ℕ} {C : LinearCode (ZMod 2) ι}
    {G₁ : Matrix (Fin k₁) ι (ZMod 2)} {G₀ : Matrix (Fin k₀) ι (ZMod 2)} :
    IsSplitTriorthogonalGenerator C G₁ G₀ ↔
      C.IsGeneratorMatrix (Matrix.fromRows G₁ G₀) ∧
      LinearIndependent (ZMod 2) (Matrix.fromRows G₁ G₀).row ∧
      IsTriorthogonalMatrix (Matrix.fromRows G₁ G₀) ∧
      IsOddRowMatrix G₁ ∧
      IsEvenRowMatrix G₀ := by rfl

/-- Every binary triorthogonal code admits a full-rank triorthogonal generator matrix partitioned
into odd-weight rows `G₁` followed by even-weight rows `G₀`. -/
theorem IsTriorthogonalCode.exists_splitGenerator {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    ∃ (k₁ k₀ : ℕ) (G₁ : Matrix (Fin k₁) ι (ZMod 2)) (G₀ : Matrix (Fin k₀) ι (ZMod 2)),
      IsSplitTriorthogonalGenerator C G₁ G₀ := by
  classical
  rcases hC with ⟨k, G, hgen, hli, hG⟩
  let P : Fin k → Prop := fun r ↦ Odd (hammingNorm (G.row r))
  let e₁ := Fintype.equivFin {r : Fin k // P r}
  let e₀ := Fintype.equivFin {r : Fin k // ¬P r}
  let k₁ := Fintype.card {r : Fin k // P r}
  let k₀ := Fintype.card {r : Fin k // ¬P r}
  let f : Fin k₁ ⊕ Fin k₀ → Fin k := Sum.elim (fun i ↦ (e₁.symm i).1) (fun j ↦ (e₀.symm j).1)
  have hf_bij : Function.Bijective f := by
    have heq : f = (Equiv.sumCompl P) ∘ (Equiv.sumCongr e₁.symm e₀.symm) := by
      ext (i | j) <;> rfl
    rw [heq]
    exact (Equiv.sumCompl P).bijective.comp (Equiv.sumCongr e₁.symm e₀.symm).bijective
  let G₁ : Matrix (Fin k₁) ι (ZMod 2) := G.submatrix (fun i ↦ (e₁.symm i).1) id
  let G₀ : Matrix (Fin k₀) ι (ZMod 2) := G.submatrix (fun j ↦ (e₀.symm j).1) id
  have hfrom : Matrix.fromRows G₁ G₀ = G.submatrix f id := by
    ext (i | j) c <;> rfl
  refine ⟨k₁, k₀, G₁, G₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfrom, LinearCode.isGeneratorMatrix_def] at *
    rw [← hgen]
    apply le_antisymm
    · rw [generatedBy_le_iff]
      intro u
      exact Matrix.row_mem_generatedBy G (f u)
    · rw [generatedBy_le_iff]
      intro r
      obtain ⟨u, rfl⟩ := hf_bij.2 r
      exact Matrix.row_mem_generatedBy (G.submatrix f id) u
  · rw [hfrom]
    have hrow : (G.submatrix f id).row = G.row ∘ f := rfl
    rw [hrow]
    exact hli.comp f hf_bij.1
  · rw [hfrom]
    exact hG.submatrix_row hf_bij.1
  · intro i
    exact (e₁.symm i).2
  · intro j
    exact Nat.not_odd_iff_even.mp (e₀.symm j).2

/-- In a split triorthogonal generator matrix `G = Matrix.fromRows G₁ G₀`, the even-weight rows
`G₀` generate `C.hull`, and `dim C = k₁ + k₀` while `dim C.hull = k₀`. -/
theorem IsSplitTriorthogonalGenerator.generatedBy_even_eq_hull {k₁ k₀ : ℕ}
    {C : LinearCode (ZMod 2) ι}
    {G₁ : Matrix (Fin k₁) ι (ZMod 2)} {G₀ : Matrix (Fin k₀) ι (ZMod 2)}
    (hsplit : IsSplitTriorthogonalGenerator C G₁ G₀) :
    G₀.generatedBy = C.hull ∧
    Module.finrank (ZMod 2) C = k₁ + k₀ ∧
    Module.finrank (ZMod 2) C.hull = k₀ := by
  rcases hsplit with ⟨hgen, hli, hG, hodd, heven⟩
  have heven_span : G₀.generatedBy = C.hull := by
    rw [← hG.generatedBy_evenRows_eq_hull hgen, generatedBy_eq_span_rows, generatedBy_eq_span_rows]
    congr 1
    ext x
    simp only [Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Sum.inr j, heven j, rfl⟩
    · rintro ⟨i | j, hr, rfl⟩
      · exact absurd hr (Nat.not_even_iff_odd.mpr (hodd i))
      · exact ⟨j, rfl⟩
  have hdimC : Module.finrank (ZMod 2) C = k₁ + k₀ := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen hli
    simpa [Fintype.card_sum] using hcard.symm
  have hli₀ : LinearIndependent (ZMod 2) G₀.row := by
    have hrow : G₀.row = (Matrix.fromRows G₁ G₀).row ∘ Sum.inr := by
      ext j c
      rfl
    rw [hrow]
    exact hli.comp Sum.inr Sum.inr_injective
  have hdimH : Module.finrank (ZMod 2) C.hull = k₀ := by
    rw [← heven_span]
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₀) hli₀
    simpa using hcard.symm
  exact ⟨heven_span, hdimC, hdimH⟩

/-- For any binary triorthogonal code `C`, its Schur square is contained in `C ⊔ C^⊥`. -/
theorem IsTriorthogonalCode.schurSquare_le_sup_euclideanDual {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    C.schurSquare ≤ C ⊔ C.euclideanDual := by
  rcases hC with ⟨k, G, hgen, _, hG⟩
  rw [← (LinearCode.isGeneratorMatrix_def C G).mp hgen, generatedBy_eq_span_rows,
    schurSquare_span, Submodule.span_le]
  rintro _ ⟨_, ⟨r₁, rfl⟩, _, ⟨r₂, rfl⟩, rfl⟩
  by_cases h12 : r₁ = r₂
  · subst h12
    have hmul : G.row r₁ * G.row r₁ = G.row r₁ := funext fun i ↦
      (by decide : ∀ x : ZMod 2, x * x = x) (G.row r₁ i)
    rw [SetLike.mem_coe, hmul]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨r₁, rfl⟩)
  · refine Submodule.mem_sup_right ?_
    rw [mem_euclideanDual_span]
    rintro _ ⟨r₃, rfl⟩
    by_cases h13 : r₁ = r₃
    · subst h13
      have hmul : (G.row r₁ * G.row r₂) ⬝ᵥ G.row r₁ = G.row r₁ ⬝ᵥ G.row r₂ := by
        simp only [dotProduct, Pi.mul_apply, Matrix.row_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (G r₁ i) with h | h <;> simp [h]
      rw [dotProduct_comm, hmul]
      exact hG.dotProduct_eq_zero h12
    · by_cases h23 : r₂ = r₃
      · subst h23
        have hmul : (G.row r₁ * G.row r₂) ⬝ᵥ G.row r₂ = G.row r₁ ⬝ᵥ G.row r₂ := by
          simp only [dotProduct, Pi.mul_apply, Matrix.row_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (G r₂ i) with h | h <;> simp [h]
        rw [dotProduct_comm, hmul]
        exact hG.dotProduct_eq_zero h12
      · rw [dotProduct_eq_card_support_inter]
        have hsupp : (Finset.univ.filter fun i ↦
            G.row r₃ i ≠ 0 ∧ (G.row r₁ * G.row r₂) i ≠ 0) =
            (Finset.univ.filter fun i ↦ (G.row r₁ * G.row r₂ * G.row r₃) i ≠ 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, mul_ne_zero_iff]
          tauto
        rw [hsupp]
        change (hammingNorm (G.row r₁ * G.row r₂ * G.row r₃) : ZMod 2) = 0
        exact ZMod.natCast_eq_zero_iff_even.mpr (hG.even_triple h12 h13 h23)

/-- For any binary triorthogonal code `C`, the pair `(C, C.hull)` is a binary CSS-T pair. -/
theorem IsTriorthogonalCode.isCSSTPair_hull {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    IsCSSTPair C C.hull := by
  rw [isCSSTPair_def]
  refine ⟨hull_le_left C, ?_⟩
  have hdual := euclideanDual_antitone hC.schurSquare_le_sup_euclideanDual
  rw [euclideanDual_sup, euclideanDual_euclideanDual, inf_comm, ← hull_def] at hdual
  exact hdual

/-- Bundled binary CSS-T pair `(C, C.hull)` associated with a binary triorthogonal code `C`. -/
def triorthogonalCSSTPair {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C) :
    CSSTPair ι :=
  ⟨C, C.hull, hC.isCSSTPair_hull⟩

/-- Definitional expansion of `triorthogonalCSSTPair`. -/
theorem triorthogonalCSSTPair_def {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C) :
    triorthogonalCSSTPair hC = ⟨C, C.hull, hC.isCSSTPair_hull⟩ := by rfl

@[simp]
theorem triorthogonalCSSTPair_code₁ {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C) :
    (triorthogonalCSSTPair hC).code₁ = C := by rfl

@[simp]
theorem triorthogonalCSSTPair_code₂ {C : LinearCode (ZMod 2) ι} (hC : IsTriorthogonalCode C) :
    (triorthogonalCSSTPair hC).code₂ = C.hull := by rfl

/-- The quantum triorthogonal code associated with a binary code `C` is the CSS stabilizer code
`Q(C, C.hull)`. -/
noncomputable def quantumTriorthogonalCode (C : LinearCode (ZMod 2) ι) :
    Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) :=
  cssStabilizerCode C C.hull

/-- Definitional expansion of `quantumTriorthogonalCode`. -/
theorem quantumTriorthogonalCode_def (C : LinearCode (ZMod 2) ι) :
    quantumTriorthogonalCode C = cssStabilizerCode C C.hull := by rfl

/-- For any binary triorthogonal code `C`, the relative hull `Hull_{C^{⋆ 2}}(C)` equals `C.hull`. -/
theorem IsTriorthogonalCode.relativeHull_schurSquare_eq_hull {C : LinearCode (ZMod 2) ι}
    (hC : IsTriorthogonalCode C) :
    C.relativeHull C.schurSquare = C.hull := by
  apply le_antisymm
  · rw [relativeHull_def, hull_def]
    exact inf_le_inf_left C (euclideanDual_antitone (le_schurSquare_of_zmod_two C))
  · rw [relativeHull_def]
    exact le_inf (hull_le_left C) ((isCSSTPair_def C C.hull).mp hC.isCSSTPair_hull).2

end TriorthogonalCode

/-! ### Section 3 Example: `C^{⋆ 2} = C ⊔ C^⊥` does not imply triorthogonality -/
section CounterexampleNotTriorthogonal

/-- Generator matrix `![ ![1,1,0,0,0], ![0,1,1,0,0], ![0,0,0,1,1] ]` of a `[5, 3]` even binary
code satisfying `C^{⋆ 2} = C ⊔ C^⊥` without being triorthogonal. -/
def exampleNotTriorthogonalMatrix : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 => 1
    | 1, 1 | 1, 2 => 1
    | 2, 3 | 2, 4 => 1
    | _, _ => 0

/-- The `[5, 3]` binary linear code generated by `exampleNotTriorthogonalMatrix`. -/
def exampleNotTriorthogonalCode : LinearCode (ZMod 2) (Fin 5) :=
  exampleNotTriorthogonalMatrix.generatedBy

private lemma example_row0_eq :
    exampleNotTriorthogonalMatrix.row 0 = ![1, 1, 0, 0, 0] := by
  ext j
  fin_cases j <;> rfl

private lemma example_row1_eq :
    exampleNotTriorthogonalMatrix.row 1 = ![0, 1, 1, 0, 0] := by
  ext j
  fin_cases j <;> rfl

private lemma example_row2_eq :
    exampleNotTriorthogonalMatrix.row 2 = ![0, 0, 0, 1, 1] := by
  ext j
  fin_cases j <;> rfl

private lemma example_dot_fin5 (x y : Fin 5 → ZMod 2) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  rw [dotProduct, Fin.sum_univ_five]

/-- For `exampleNotTriorthogonalCode`, `C^{⋆ 2} = C ⊔ C^⊥`. -/
theorem exampleNotTriorthogonalCode_schurSquare_eq :
    exampleNotTriorthogonalCode.schurSquare =
      exampleNotTriorthogonalCode ⊔ exampleNotTriorthogonalCode.euclideanDual := by
  set C₅ : LinearCode (ZMod 2) (Fin 5) :=
    Submodule.span (ZMod 2) {![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 0, 1, 1]}
  have hcode : exampleNotTriorthogonalCode = C₅ := by
    rw [exampleNotTriorthogonalCode, generatedBy_eq_span_rows]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl example_row0_eq
      · exact Or.inr (Or.inl example_row1_eq)
      · exact Or.inr (Or.inr example_row2_eq)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, example_row0_eq⟩
      · exact ⟨1, example_row1_eq⟩
      · exact ⟨2, example_row2_eq⟩
  rw [hcode]
  have hr0 : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∈ C₅ := Submodule.subset_span (by simp)
  have hr1 : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ C₅ := Submodule.subset_span (by simp)
  have hr2 : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) ∈ C₅ := Submodule.subset_span (by simp)
  have he1 : (![0, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∈ C₅.schurSquare := by
    have hmul : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) * ![0, 1, 1, 0, 0] = ![0, 1, 0, 0, 0] := by
      decide
    rw [← hmul]
    exact mul_mem_schurSquare hr0 hr1
  have he0 : (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) ∈ C₅.schurSquare := by
    have hsum : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) + ![0, 1, 0, 0, 0] = ![1, 0, 0, 0, 0] := by
      decide
    rw [← hsum]
    exact Submodule.add_mem _ (le_schurSquare_of_zmod_two _ hr0) he1
  have he2 : (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) ∈ C₅.schurSquare := by
    have hsum : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) + ![0, 1, 0, 0, 0] = ![0, 0, 1, 0, 0] := by
      decide
    rw [← hsum]
    exact Submodule.add_mem _ (le_schurSquare_of_zmod_two _ hr1) he1
  have he34 : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) ∈ C₅.schurSquare :=
    le_schurSquare_of_zmod_two _ hr2
  have huniv : ∀ w : Fin 5 → ZMod 2, w ∈ ({![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 1]} : Set (Fin 5 → ZMod 2)) →
      w = ![1, 1, 0, 0, 0] ∨ w = ![0, 1, 1, 0, 0] ∨ w = ![0, 0, 0, 1, 1] := by
    intro w hw
    simpa using hw
  have h111_dual : (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ C₅.euclideanDual := by
    rw [mem_euclideanDual_span]
    intro w hw
    rcases huniv w hw with rfl | rfl | rfl <;> (rw [example_dot_fin5]; decide)
  apply le_antisymm
  · rw [schurSquare_span, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [SetLike.mem_coe]
    rcases huniv u hu with rfl | rfl | rfl <;> rcases huniv v hv with rfl | rfl | rfl
    · have : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) * ![1, 1, 0, 0, 0] = ![1, 1, 0, 0, 0] := by
        decide
      rw [this]; exact Submodule.mem_sup_left hr0
    · have : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) * ![0, 1, 1, 0, 0] =
          ![1, 1, 0, 0, 0] + ![0, 1, 1, 0, 0] + ![1, 1, 1, 0, 0] := by decide
      rw [this]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left hr0) (Submodule.mem_sup_left hr1))
        (Submodule.mem_sup_right h111_dual)
    · have : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) * ![0, 0, 0, 1, 1] = 0 := by decide
      rw [this]; exact Submodule.zero_mem _
    · have : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) * ![1, 1, 0, 0, 0] =
          ![1, 1, 0, 0, 0] + ![0, 1, 1, 0, 0] + ![1, 1, 1, 0, 0] := by decide
      rw [this]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left hr0) (Submodule.mem_sup_left hr1))
        (Submodule.mem_sup_right h111_dual)
    · have : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) * ![0, 1, 1, 0, 0] = ![0, 1, 1, 0, 0] := by
        decide
      rw [this]; exact Submodule.mem_sup_left hr1
    · have : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) * ![0, 0, 0, 1, 1] = 0 := by decide
      rw [this]; exact Submodule.zero_mem _
    · have : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) * ![1, 1, 0, 0, 0] = 0 := by decide
      rw [this]; exact Submodule.zero_mem _
    · have : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) * ![0, 1, 1, 0, 0] = 0 := by decide
      rw [this]; exact Submodule.zero_mem _
    · have : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) * ![0, 0, 0, 1, 1] = ![0, 0, 0, 1, 1] := by
        decide
      rw [this]; exact Submodule.mem_sup_left hr2
  · refine sup_le (le_schurSquare_of_zmod_two _) ?_
    intro x hx
    rw [mem_euclideanDual_span] at hx
    have h01 : x 0 + x 1 = 0 := by
      have h := hx (Set.mem_insert _ _)
      rw [example_dot_fin5] at h
      simpa using h
    have h12 : x 1 + x 2 = 0 := by
      have h := hx (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      rw [example_dot_fin5] at h
      simpa using h
    have h34 : x 3 + x 4 = 0 := by
      have h := hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [example_dot_fin5] at h
      simpa using h
    have hx3_eq : x 3 = x 4 := by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 3) with h3 | h3 <;>
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 4) with h4 | h4 <;>
        simp_all
    have hdecomp : x =
        x 0 • ![1, 0, 0, 0, 0] + x 1 • ![0, 1, 0, 0, 0] +
        x 2 • ![0, 0, 1, 0, 0] + x 3 • ![0, 0, 0, 1, 1] := by
      ext j
      fin_cases j <;> simp [hx3_eq]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ he0)
          (Submodule.smul_mem _ _ he1))
        (Submodule.smul_mem _ _ he2))
      (Submodule.smul_mem _ _ he34)

/-- Explicit generator descriptions of `C^⊥`, `C^{⋆ 2}`, `C.hull`, and evenness for
`exampleNotTriorthogonalCode`. -/
theorem exampleNotTriorthogonalCode_submodules :
    BinaryCode.IsEven exampleNotTriorthogonalCode ∧
    exampleNotTriorthogonalCode.euclideanDual =
      Submodule.span (ZMod 2) {![1, 1, 1, 0, 0], ![0, 0, 0, 1, 1]} ∧
    exampleNotTriorthogonalCode.schurSquare =
      Submodule.span (ZMod 2)
        {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 1]} ∧
    exampleNotTriorthogonalCode.hull =
      Submodule.span (ZMod 2) {![0, 0, 0, 1, 1]} := by
  have heven : BinaryCode.IsEven exampleNotTriorthogonalCode := by
    rw [BinaryCode.isEven_iff_one_mem_euclideanDual, exampleNotTriorthogonalCode,
      generatedBy_eq_span_rows, mem_euclideanDual_span]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change exampleNotTriorthogonalMatrix.row 0 ⬝ᵥ 1 = 0
      rw [example_row0_eq, example_dot_fin5]; decide
    · change exampleNotTriorthogonalMatrix.row 1 ⬝ᵥ 1 = 0
      rw [example_row1_eq, example_dot_fin5]; decide
    · change exampleNotTriorthogonalMatrix.row 2 ⬝ᵥ 1 = 0
      rw [example_row2_eq, example_dot_fin5]; decide
  have hdual : exampleNotTriorthogonalCode.euclideanDual =
      Submodule.span (ZMod 2) {![1, 1, 1, 0, 0], ![0, 0, 0, 1, 1]} := by
    apply le_antisymm
    · intro x hx
      rw [exampleNotTriorthogonalCode, generatedBy_eq_span_rows, mem_euclideanDual_span] at hx
      have h01 : x 0 + x 1 = 0 := by
        have h := hx ⟨0, rfl⟩
        rw [example_row0_eq, example_dot_fin5] at h
        simpa [add_comm] using h
      have h12 : x 1 + x 2 = 0 := by
        have h := hx ⟨1, rfl⟩
        rw [example_row1_eq, example_dot_fin5] at h
        simpa [add_comm] using h
      have h34 : x 3 + x 4 = 0 := by
        have h := hx ⟨2, rfl⟩
        rw [example_row2_eq, example_dot_fin5] at h
        simpa [add_comm] using h
      have hx1 : x 1 = x 0 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 0) with h0 | h0 <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 1) with h1 | h1 <;> simp_all
      have hx2 : x 2 = x 0 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 1) with h1 | h1 <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 2) with h2 | h2 <;> simp_all
      have hx4 : x 4 = x 3 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 3) with h3 | h3 <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 4) with h4 | h4 <;> simp_all
      have hx_eq : x = x 0 • ![1, 1, 1, 0, 0] + x 3 • ![0, 0, 0, 1, 1] := by
        ext j
        fin_cases j <;> simp [hx1, hx2, hx4]
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      intro w hw
      rw [SetLike.mem_coe, exampleNotTriorthogonalCode, generatedBy_eq_span_rows,
        mem_euclideanDual_span]
      rintro _ ⟨i, rfl⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · fin_cases i
        · change exampleNotTriorthogonalMatrix.row 0 ⬝ᵥ ![1, 1, 1, 0, 0] = 0
          rw [example_row0_eq, example_dot_fin5]; decide
        · change exampleNotTriorthogonalMatrix.row 1 ⬝ᵥ ![1, 1, 1, 0, 0] = 0
          rw [example_row1_eq, example_dot_fin5]; decide
        · change exampleNotTriorthogonalMatrix.row 2 ⬝ᵥ ![1, 1, 1, 0, 0] = 0
          rw [example_row2_eq, example_dot_fin5]; decide
      · rw [Set.mem_singleton_iff.mp hw']
        fin_cases i
        · change exampleNotTriorthogonalMatrix.row 0 ⬝ᵥ ![0, 0, 0, 1, 1] = 0
          rw [example_row0_eq, example_dot_fin5]; decide
        · change exampleNotTriorthogonalMatrix.row 1 ⬝ᵥ ![0, 0, 0, 1, 1] = 0
          rw [example_row1_eq, example_dot_fin5]; decide
        · change exampleNotTriorthogonalMatrix.row 2 ⬝ᵥ ![0, 0, 0, 1, 1] = 0
          rw [example_row2_eq, example_dot_fin5]; decide
  have hhull : exampleNotTriorthogonalCode.hull =
      Submodule.span (ZMod 2) {![0, 0, 0, 1, 1]} := by
    apply le_antisymm
    · intro x hx
      rcases mem_hull_iff.mp hx with ⟨hxC, hxD⟩
      rw [hdual] at hxD
      have hone_orth : x ⬝ᵥ 1 = 0 := by
        have h1 := (BinaryCode.isEven_iff_one_mem_euclideanDual).mp heven
        rw [dotProduct_comm]
        exact (mem_euclideanDual'.mp h1) x hxC
      rcases Submodule.mem_span_pair.mp hxD with ⟨a, b, rfl⟩
      have ha0 : a = 0 := by
        rw [example_dot_fin5] at hone_orth
        have h : a + a + a + b + b = 0 := by simpa using hone_orth
        exact (by decide : ∀ x y : ZMod 2, x + x + x + y + y = 0 → x = 0) a b h
      subst ha0
      rw [zero_smul, zero_add]
      exact Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, mem_hull_iff, hdual]
      refine ⟨?_, Submodule.subset_span (by simp)⟩
      rw [exampleNotTriorthogonalCode, ← example_row2_eq]
      exact Matrix.row_mem_generatedBy exampleNotTriorthogonalMatrix 2
  have hsq : exampleNotTriorthogonalCode.schurSquare =
      Submodule.span (ZMod 2)
        {![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 1]} := by
    rw [exampleNotTriorthogonalCode_schurSquare_eq, hdual]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [exampleNotTriorthogonalCode, generatedBy_eq_span_rows, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · change exampleNotTriorthogonalMatrix.row 0 ∈ _
          rw [example_row0_eq]
          have hsum : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) =
              ![1, 0, 0, 0, 0] + ![0, 1, 0, 0, 0] := by decide
          rw [hsum]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
        · change exampleNotTriorthogonalMatrix.row 1 ∈ _
          rw [example_row1_eq]
          have hsum : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) =
              ![0, 1, 0, 0, 0] + ![0, 0, 1, 0, 0] := by decide
          rw [hsum]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
        · change exampleNotTriorthogonalMatrix.row 2 ∈ _
          rw [example_row2_eq]
          exact Submodule.subset_span (by simp)
      · rw [Submodule.span_le]
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · have hsum : (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2) =
              ![1, 0, 0, 0, 0] + ![0, 1, 0, 0, 0] + ![0, 0, 1, 0, 0] := by decide
          rw [hsum]
          exact Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.subset_span (by simp))
              (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
        · rw [Set.mem_singleton_iff.mp hw']
          exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      have hr0 : (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) ∈ exampleNotTriorthogonalCode := by
        rw [exampleNotTriorthogonalCode, ← example_row0_eq]
        exact Matrix.row_mem_generatedBy _ 0
      have hr1 : (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈ exampleNotTriorthogonalCode := by
        rw [exampleNotTriorthogonalCode, ← example_row1_eq]
        exact Matrix.row_mem_generatedBy _ 1
      have hr2 : (![0, 0, 0, 1, 1] : Fin 5 → ZMod 2) ∈ exampleNotTriorthogonalCode := by
        rw [exampleNotTriorthogonalCode, ← example_row2_eq]
        exact Matrix.row_mem_generatedBy _ 2
      have hd0 : (![1, 1, 1, 0, 0] : Fin 5 → ZMod 2) ∈
          Submodule.span (ZMod 2) {![1, 1, 1, 0, 0], ![0, 0, 0, 1, 1]} :=
        Submodule.subset_span (by simp)
      rintro w (rfl | rfl | rfl | hw)
      · have h : (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) =
            ![0, 1, 1, 0, 0] + ![1, 1, 1, 0, 0] := by decide
        rw [h]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hr1) (Submodule.mem_sup_right hd0)
      · have h : (![0, 1, 0, 0, 0] : Fin 5 → ZMod 2) =
            (![1, 1, 0, 0, 0] + ![0, 1, 1, 0, 0]) + ![1, 1, 1, 0, 0] := by decide
        rw [h]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.add_mem _ hr0 hr1))
          (Submodule.mem_sup_right hd0)
      · have h : (![0, 0, 1, 0, 0] : Fin 5 → ZMod 2) =
            ![1, 1, 0, 0, 0] + ![1, 1, 1, 0, 0] := by decide
        rw [h]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hr0) (Submodule.mem_sup_right hd0)
      · rw [Set.mem_singleton_iff.mp hw]
        exact Submodule.mem_sup_left hr2
  exact ⟨heven, hdual, hsq, hhull⟩

/-- The `[5, 3]` code `exampleNotTriorthogonalCode` is not triorthogonal (`dim C = 3` and `C` is
even, whereas any even triorthogonal code satisfies `C = C.hull`, which would force
`2 * 3 ≤ 5`). -/
theorem not_isTriorthogonalCode_exampleNotTriorthogonalCode :
    ¬ IsTriorthogonalCode exampleNotTriorthogonalCode := by
  intro htri
  have heven : BinaryCode.IsEven exampleNotTriorthogonalCode :=
    exampleNotTriorthogonalCode_submodules.1
  have hli : LinearIndependent (ZMod 2) exampleNotTriorthogonalMatrix.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrFun ha 0
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    simp only [Finset.sum_apply, Pi.smul_apply, example_row0_eq, example_row1_eq,
      example_row2_eq, Fin.sum_univ_three] at h0 h2 h3
    fin_cases i
    · simpa using h0
    · simpa using h2
    · simpa using h3
  have hdim : Module.finrank (ZMod 2) exampleNotTriorthogonalCode = 3 := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy exampleNotTriorthogonalMatrix) hli
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  rcases htri.exists_splitGenerator with ⟨k₁, k₀, G₁, G₀, hsplit⟩
  have hodd := hsplit.2.2.2.1
  have hk₁ : k₁ = 0 := by
    by_contra hk₁_ne
    have hpos : 0 < k₁ := Nat.pos_of_ne_zero hk₁_ne
    have hmem : G₁.row ⟨0, hpos⟩ ∈ exampleNotTriorthogonalCode := by
      rw [← (LinearCode.isGeneratorMatrix_def _ _).mp hsplit.1]
      exact Matrix.row_mem_generatedBy (Matrix.fromRows G₁ G₀) (Sum.inl ⟨0, hpos⟩)
    have hev := BinaryCode.isEven_iff.mp heven (G₁.row ⟨0, hpos⟩) hmem
    exact Nat.not_even_iff_odd.mpr (hodd ⟨0, hpos⟩) hev
  obtain ⟨_, hdimC, hdimH⟩ := hsplit.generatedBy_even_eq_hull
  have hself : exampleNotTriorthogonalCode.IsSelfOrthogonal := by
    rw [isSelfOrthogonal_iff_hull_eq_left]
    apply Submodule.eq_of_le_of_finrank_eq (hull_le_left _)
    omega
  have hle5 := hself.two_mul_finrank_le_card
  rw [hdim, Fintype.card_fin] at hle5
  omega

end CounterexampleNotTriorthogonal

end Papers.arxiv_2408_02916
