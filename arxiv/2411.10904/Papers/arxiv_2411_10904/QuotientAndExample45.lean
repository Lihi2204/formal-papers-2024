module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2411_10904.ColoringVectors
public import Papers.arxiv_2411_10904.Defs
public import Papers.arxiv_2411_10904.InvariantPolydiagonal
public import Papers.arxiv_2411_10904.PolydiagonalBasis
public import Papers.arxiv_2411_10904.TaggedPartitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 4.5 and Quotient Matrix Theory

This module formalizes the weighted-digraph worked example (Example 4.5, Figure 1) and the
quotient matrix theory $M_c = D_c^+ M D_c$ with its polydiagonal subspace lattice isomorphism
(Example 7.3) from Neuberger, Sieben, and Swift, *Invariant Polydiagonal Subspaces of Matrices
and Constraint Programming* (`arXiv:2411.10904`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_10904.example45MatrixInt`, `Papers.arxiv_2411_10904.example45Matrix`,
  `Papers.arxiv_2411_10904.ex45Col0`–`Papers.arxiv_2411_10904.ex45Col5`,
  `Papers.arxiv_2411_10904.example45_invariant_coloringVec_iff`,
  `Papers.arxiv_2411_10904.example45_synchrony_iff`,
  `Papers.arxiv_2411_10904.example45_hasse_cover_iff`: complete classification, synchrony
  identification, and Hasse covering relations for Example 4.5 (Figure 1).
- `Papers.arxiv_2411_10904.quotientMatrix`,
  `Papers.arxiv_2411_10904.mul_basisMatrix_eq_basisMatrix_mul_quotientMatrix`,
  `Papers.arxiv_2411_10904.quotientMatrix_adjMatrix_eq_card`: quotient matrix $M_c = D_c^+ M D_c$,
  intertwining identity $M D_c = D_c M_c$, and quotient digraph in-adjacency weight formula.
- `Papers.arxiv_2411_10904.liftLinearMap`, `Papers.arxiv_2411_10904.projLinearMap`,
  `Papers.arxiv_2411_10904.isMatrixInvariant_map_liftLinearMap_iff`,
  `Papers.arxiv_2411_10904.liftColoringVec`,
  `Papers.arxiv_2411_10904.map_liftLinearMap_colorPolydiagonalSubspace`,
  `Papers.arxiv_2411_10904.isPolydiagonalSubspace_map_projLinearMap`,
  `Papers.arxiv_2411_10904.quotientPolydiagonalOrderIso`: polydiagonal subspace lattice order
  isomorphism for quotient matrices.

## Source correspondence

- Example 4.5 & Figure 1 (`\label{fig:example}`, `poly.tex:421-465`):
  `example45MatrixInt`–`example45_hasse_cover_iff`
- Example 7.3 (`\label{exa:Bucky}`, `poly.tex:828-834`):
  `quotientMatrix`–`quotientPolydiagonalOrderIso`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix

variable {n : ℕ}

/-! ### Example 4.5: Weighted digraph, invariant coloring vectors, and Hasse diagram -/

/-- The integer in-adjacency matrix of the weighted digraph in Example 4.5 (`poly.tex:437-440`). -/
def example45MatrixInt : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 2; 0, -1, 0; 2, -1, 0]

theorem example45MatrixInt_def : example45MatrixInt = !![0, -1, 2; 0, -1, 0; 2, -1, 0] := by rfl

/-- The real in-adjacency matrix of the weighted digraph in Example 4.5 (`poly.tex:437-440`). -/
def example45Matrix : Matrix (Fin 3) (Fin 3) ℝ := example45MatrixInt.map Int.cast

theorem example45Matrix_def : example45Matrix = example45MatrixInt.map Int.cast := by rfl

@[simp]
theorem example45Matrix_apply (i j : Fin 3) :
    example45Matrix i j = (example45MatrixInt i j : ℝ) := by rfl

/-- Coloring vector $(0, 0, 0)$ (zero subspace) in Figure 1 (`poly.tex:444`). -/
def ex45Col0 : Fin 3 → ℤ := ![0, 0, 0]
theorem ex45Col0_def : ex45Col0 = ![0, 0, 0] := by rfl

/-- Coloring vector $(1, 0, -1)$ in Figure 1 (`poly.tex:445`). -/
def ex45Col1 : Fin 3 → ℤ := ![1, 0, -1]
theorem ex45Col1_def : ex45Col1 = ![1, 0, -1] := by rfl

/-- Coloring vector $(1, 0, 1)$ in Figure 1 (`poly.tex:446`). -/
def ex45Col2 : Fin 3 → ℤ := ![1, 0, 1]
theorem ex45Col2_def : ex45Col2 = ![1, 0, 1] := by rfl

/-- Coloring vector $(1, 0, 2)$ in Figure 1 (`poly.tex:447`). -/
def ex45Col3 : Fin 3 → ℤ := ![1, 0, 2]
theorem ex45Col3_def : ex45Col3 = ![1, 0, 2] := by rfl

/-- Synchrony coloring vector $(1, 2, 1)$ in Figure 1 (`poly.tex:448`). -/
def ex45Col4 : Fin 3 → ℤ := ![1, 2, 1]
theorem ex45Col4_def : ex45Col4 = ![1, 2, 1] := by rfl

/-- Synchrony coloring vector $(1, 2, 3)$ (full space $\mathbb{R}^3$) in Figure 1
(`poly.tex:449`). -/
def ex45Col5 : Fin 3 → ℤ := ![1, 2, 3]
theorem ex45Col5_def : ex45Col5 = ![1, 2, 3] := by rfl

/-- First basis vector $b^{(1)} = (1, 0, 1)$ for $c = (1, 2, 1)$ (`poly.tex:425`). -/
theorem example45_basisVec_one :
    basisVec ex45Col4 1 = ![1, 0, 1] := by
  funext i
  fin_cases i <;> simp [basisVec_apply, ex45Col4_def, signedDelta_def]

/-- Second basis vector $b^{(2)} = (0, 1, 0)$ for $c = (1, 2, 1)$ (`poly.tex:425`). -/
theorem example45_basisVec_two :
    basisVec ex45Col4 2 = ![0, 1, 0] := by
  funext i
  fin_cases i <;> simp [basisVec_apply, ex45Col4_def, signedDelta_def]

/-- Action $w^{(1)} = M b^{(1)} = (2, 0, 2)$ for $c = (1, 2, 1)$ (`poly.tex:426`). -/
theorem example45_mulVec_basisVec_one :
    example45Matrix.mulVec (basisVec ex45Col4 1) = ![2, 0, 2] := by
  rw [example45_basisVec_one]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example45Matrix_def,
      example45MatrixInt_def]

/-- Action $w^{(2)} = M b^{(2)} = (-1, -1, -1)$ for $c = (1, 2, 1)$ (`poly.tex:426`). -/
theorem example45_mulVec_basisVec_two :
    example45Matrix.mulVec (basisVec ex45Col4 2) = ![-1, -1, -1] := by
  rw [example45_basisVec_two]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example45Matrix_def,
      example45MatrixInt_def]

/-- Parametric characterization $\Delta_{\mathcal{P}_{(1,2,1)}} = \{(a, b, a) \mid a, b \in
\mathbb{R}\}$ (`poly.tex:427`). -/
theorem example45_mem_colorPolydiagonalSubspace_ex45Col4_iff (v : Fin 3 → ℝ) :
    v ∈ colorPolydiagonalSubspace ex45Col4 ↔ ∃ a b : ℝ, v = ![a, b, a] := by
  rw [mem_colorPolydiagonalSubspace_iff_three_conds]
  constructor
  · rintro ⟨h1, _, _⟩
    refine ⟨v 0, v 1, ?_⟩
    have hv2 : v 2 = v 0 := h1 2 0 (by decide) rfl
    funext i
    fin_cases i <;> simp [hv2]
  · rintro ⟨a, b, rfl⟩
    refine ⟨fun i j _ hij ↦ ?_, fun i j _ hij ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ex45Col4_def] at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [ex45Col4_def] at hij
    · fin_cases i <;> simp [ex45Col4_def] at hi

/-- Coloring preorder check $c \le w^{(1)} = M b^{(1)}$ for $c = (1, 2, 1)$ (`poly.tex:426`). -/
theorem example45_coloringPreorder_one :
    ColoringPreorder (fun i ↦ (ex45Col4 i : ℝ))
      (example45Matrix.mulVec (basisVec ex45Col4 1)) := by
  rw [← mem_colorPolydiagonalSubspace_iff_coloringPreorder, example45_mulVec_basisVec_one,
    example45_mem_colorPolydiagonalSubspace_ex45Col4_iff]
  exact ⟨2, 0, rfl⟩

/-- Coloring preorder check $c \le w^{(2)} = M b^{(2)}$ for $c = (1, 2, 1)$ (`poly.tex:426`). -/
theorem example45_coloringPreorder_two :
    ColoringPreorder (fun i ↦ (ex45Col4 i : ℝ))
      (example45Matrix.mulVec (basisVec ex45Col4 2)) := by
  rw [← mem_colorPolydiagonalSubspace_iff_coloringPreorder, example45_mulVec_basisVec_two,
    example45_mem_colorPolydiagonalSubspace_ex45Col4_iff]
  exact ⟨-1, -1, rfl⟩

/-- Verification that $\Delta_{\mathcal{P}_{(1,2,1)}}$ is invariant under $M$
(`poly.tex:427-428`). -/
theorem example45_isMatrixInvariant_ex45Col4 :
    IsMatrixInvariant example45Matrix (colorPolydiagonalSubspace ex45Col4) := by
  rw [isMatrixInvariant_iff]
  intro v hv
  obtain ⟨a, b, rfl⟩ := (example45_mem_colorPolydiagonalSubspace_ex45Col4_iff v).mp hv
  rw [example45_mem_colorPolydiagonalSubspace_ex45Col4_iff]
  refine ⟨2 * a - b, -b, ?_⟩
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, example45Matrix_def,
      example45MatrixInt_def] <;>
    ring

private theorem int_map_mulVec_basisVec (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) (k : ℤ)
    (i : Fin n) :
    (M.map (Int.cast (R := ℝ))).mulVec (basisVec c k) i =
      ((M.mulVec (basisVecInt c k) i : ℤ) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, basisVec_apply, basisVecInt_apply,
    Int.cast_sum, Int.cast_mul, signedDelta_cast]

private theorem coloringPreorder_int_cast_iff (c w : Fin n → ℤ) :
    ColoringPreorder (fun i ↦ (c i : ℝ)) (fun i ↦ (w i : ℝ)) ↔ ColoringPreorder c w := by
  simp only [coloringPreorder_iff, ← Int.cast_neg, Int.cast_inj, Int.cast_eq_zero]

private theorem isMatrixInvariant_intMap_iff_forall_colorSet (M : Matrix (Fin n) (Fin n) ℤ)
    (c : Fin n → ℤ) :
    IsMatrixInvariant (M.map (Int.cast (R := ℝ))) (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ colorSet c, ColoringPreorder c (M.mulVec (basisVecInt c k)) := by
  have hcast : ∀ k : ℤ,
      (M.map (Int.cast (R := ℝ))).mulVec (basisVec c k) =
        fun i ↦ ((M.mulVec (basisVecInt c k) i : ℤ) : ℝ) :=
    fun k ↦ funext (int_map_mulVec_basisVec M c k)
  constructor
  · intro hinv k hk
    have hmem : basisVec c k ∈ colorPolydiagonalSubspace c :=
      basisVec_mem_colorPolydiagonalSubspace c (ne_of_gt (pos_of_mem_colorSet hk))
    have hmv := (isMatrixInvariant_iff _ _).mp hinv _ hmem
    rw [mem_colorPolydiagonalSubspace_iff_coloringPreorder, hcast k,
      coloringPreorder_int_cast_iff] at hmv
    exact hmv
  · intro hpre
    rw [isMatrixInvariant_iff]
    intro v hv
    rw [← span_basisSet_eq_colorPolydiagonalSubspace] at hv
    refine Submodule.span_induction (p := fun w _ ↦
      (M.map (Int.cast (R := ℝ))).mulVec w ∈ colorPolydiagonalSubspace c) ?_ ?_ ?_ ?_ hv
    · intro b hb
      obtain ⟨k, hk, rfl⟩ := (mem_basisSet_iff c b).mp hb
      rw [mem_colorPolydiagonalSubspace_iff_coloringPreorder, hcast k,
        coloringPreorder_int_cast_iff]
      exact hpre k hk
    · rw [Matrix.mulVec_zero]; exact (colorPolydiagonalSubspace c).zero_mem
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact (colorPolydiagonalSubspace c).add_mem hx hy
    · intro r x _ hx; rw [Matrix.mulVec_smul]; exact (colorPolydiagonalSubspace c).smul_mem r hx

private theorem example45_exhaustive_candidates :
    ∀ a ∈ Finset.Icc (0 : ℤ) 1,
      ∀ b ∈ Finset.Icc (-1 : ℤ) 2,
        ∀ d ∈ Finset.Icc (-2 : ℤ) 3,
          IsColoringVecAlt (![a, b, d] : Fin 3 → ℤ) →
            (∀ k ∈ colorSet (![a, b, d] : Fin 3 → ℤ),
              ColoringPreorder (![a, b, d] : Fin 3 → ℤ)
                (example45MatrixInt.mulVec (basisVecInt ![a, b, d] k))) →
            (![a, b, d] : Fin 3 → ℤ) = ex45Col0 ∨
              (![a, b, d] : Fin 3 → ℤ) = ex45Col1 ∨
              (![a, b, d] : Fin 3 → ℤ) = ex45Col2 ∨
              (![a, b, d] : Fin 3 → ℤ) = ex45Col3 ∨
              (![a, b, d] : Fin 3 → ℤ) = ex45Col4 ∨
              (![a, b, d] : Fin 3 → ℤ) = ex45Col5 := by
  simp only [isColoringVecAlt_iff, colorSet_def, colorSetLiteral_def, basisVecInt_def,
    signedDeltaInt_def, coloringPreorder_iff, example45MatrixInt_def, ex45Col0_def,
    ex45Col1_def, ex45Col2_def, ex45Col3_def, ex45Col4_def, ex45Col5_def]
  decide

/-- Complete classification for Example 4.5 (`poly.tex:421-465`): a vector $c \in \mathbb{Z}^3$ is
a coloring vector whose polydiagonal subspace is invariant under $M$ if and only if $c$ is one of
the six coloring vectors displayed in Figure 1. -/
theorem example45_invariant_coloringVec_iff (c : Fin 3 → ℤ) :
    IsColoringVec c ∧ IsMatrixInvariant example45Matrix (colorPolydiagonalSubspace c) ↔
      c = ex45Col0 ∨ c = ex45Col1 ∨ c = ex45Col2 ∨
        c = ex45Col3 ∨ c = ex45Col4 ∨ c = ex45Col5 := by
  rw [example45Matrix_def, isMatrixInvariant_intMap_iff_forall_colorSet]
  constructor
  · rintro ⟨hc, hinv⟩
    have hceq : c = ![c 0, c 1, c 2] := by
      funext i
      fin_cases i <;> rfl
    have h0 := hc.component_bounds 0
    have h1 := hc.component_bounds 1
    have h2 := hc.component_bounds 2
    rw [isColoringVec_iff_isColoringVecAlt] at hc
    rw [hceq] at hc hinv ⊢
    exact example45_exhaustive_candidates (c 0) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (c 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (c 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hc hinv
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (rw [isColoringVec_iff_isColoringVecAlt]
       simp only [isColoringVecAlt_iff, colorSet_def, colorSetLiteral_def, basisVecInt_def,
         signedDeltaInt_def, coloringPreorder_iff, example45MatrixInt_def, ex45Col0_def,
         ex45Col1_def, ex45Col2_def, ex45Col3_def, ex45Col4_def, ex45Col5_def]
       decide)

/-- Among the six $M$-invariant coloring vectors of Example 4.5, precisely $(1, 2, 1)$ and
$(1, 2, 3)$ are synchrony coloring vectors (the shaded nodes in Figure 1, `poly.tex:448-449,
462-463`). -/
theorem example45_synchrony_iff (c : Fin 3 → ℤ) :
    IsSynchronyColoringVec c ∧ IsMatrixInvariant example45Matrix (colorPolydiagonalSubspace c) ↔
      c = ex45Col4 ∨ c = ex45Col5 := by
  constructor
  · rintro ⟨hsyn, hinv⟩
    have hc : IsColoringVec c :=
      ((isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony c).mp hsyn).1
    have hpos : ∀ i : Fin 3, 0 < c i := (isSynchronyColoringVec_iff_all_pos hc).mp hsyn
    have hmem := (example45_invariant_coloringVec_iff c).mp ⟨hc, hinv⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hpos (by simp only [ex45Col0_def]; decide)
    · exact absurd hpos (by simp only [ex45Col1_def]; decide)
    · exact absurd hpos (by simp only [ex45Col2_def]; decide)
    · exact absurd hpos (by simp only [ex45Col3_def]; decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · have h := (example45_invariant_coloringVec_iff ex45Col4).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      exact ⟨(isSynchronyColoringVec_iff_all_pos h.1).mpr (by simp only [ex45Col4_def]; decide),
        h.2⟩
    · have h := (example45_invariant_coloringVec_iff ex45Col5).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      exact ⟨(isSynchronyColoringVec_iff_all_pos h.1).mpr (by simp only [ex45Col5_def]; decide),
        h.2⟩

/-- The seven order relations corresponding to the edges of the Hasse diagram in Figure 1
(`poly.tex:450-456`). -/
theorem example45_hasse_edges :
    ColoringPreorder ex45Col5 ex45Col3 ∧
      ColoringPreorder ex45Col5 ex45Col4 ∧
      ColoringPreorder ex45Col3 ex45Col1 ∧
      ColoringPreorder ex45Col3 ex45Col2 ∧
      ColoringPreorder ex45Col4 ex45Col2 ∧
      ColoringPreorder ex45Col1 ex45Col0 ∧
      ColoringPreorder ex45Col2 ex45Col0 := by
  decide

/-- The non-comparabilities between pairs of nodes in Figure 1 (`poly.tex:443-457`). -/
theorem example45_hasse_noncomparabilities :
    ¬ ColoringPreorder ex45Col4 ex45Col1 ∧
      ¬ ColoringPreorder ex45Col1 ex45Col4 ∧
      ¬ ColoringPreorder ex45Col3 ex45Col4 ∧
      ¬ ColoringPreorder ex45Col4 ex45Col3 ∧
      ¬ ColoringPreorder ex45Col1 ex45Col2 ∧
      ¬ ColoringPreorder ex45Col2 ex45Col1 := by
  decide

/-- The set of the six $M$-invariant coloring vectors of Example 4.5. -/
def ex45InvSet : Finset (Fin 3 → ℤ) :=
  {ex45Col0, ex45Col1, ex45Col2, ex45Col3, ex45Col4, ex45Col5}

theorem ex45InvSet_def :
    ex45InvSet = {ex45Col0, ex45Col1, ex45Col2, ex45Col3, ex45Col4, ex45Col5} := by rfl

private def ex45Vec : Fin 6 → Fin 3 → ℤ :=
  ![ex45Col0, ex45Col1, ex45Col2, ex45Col3, ex45Col4, ex45Col5]

private theorem ex45Vec_injective : Function.Injective ex45Vec := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (exfalso; have h0 := congr_fun hab 0; have h1 := congr_fun hab 1;
       have h2 := congr_fun hab 2
       simp [ex45Vec, ex45Col0_def, ex45Col1_def, ex45Col2_def, ex45Col3_def,
         ex45Col4_def, ex45Col5_def] at h0 h1 h2)

private theorem mem_ex45InvSet_iff (c : Fin 3 → ℤ) :
    c ∈ ex45InvSet ↔ ∃ a : Fin 6, ex45Vec a = c := by
  simp only [ex45InvSet_def, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
  · rintro ⟨a, rfl⟩; fin_cases a <;> simp [ex45Vec]

private theorem ex45_hasse_cover_fin6 :
    ∀ a b : Fin 6,
      (ColoringPreorder (ex45Vec a) (ex45Vec b) ∧ a ≠ b ∧
          ∀ k : Fin 6, ColoringPreorder (ex45Vec a) (ex45Vec k) →
            ColoringPreorder (ex45Vec k) (ex45Vec b) → k = a ∨ k = b) ↔
        (a = 5 ∧ b = 3) ∨ (a = 5 ∧ b = 4) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨
          (a = 4 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) := by
  decide

/-- Exact Hasse diagram covering relations of Figure 1 (`poly.tex:443-457`): a pair $(c_1, c_2)$
of $M$-invariant coloring vectors is a covering relation in the coloring preorder if and only if
it is one of the seven edges drawn in Figure 1. -/
theorem example45_hasse_cover_iff (c₁ c₂ : Fin 3 → ℤ)
    (h₁ : c₁ ∈ ex45InvSet) (h₂ : c₂ ∈ ex45InvSet) :
    (ColoringPreorder c₁ c₂ ∧ c₁ ≠ c₂ ∧
        ∀ c₃ ∈ ex45InvSet, ColoringPreorder c₁ c₃ → ColoringPreorder c₃ c₂ →
          c₃ = c₁ ∨ c₃ = c₂) ↔
      (c₁ = ex45Col5 ∧ c₂ = ex45Col3) ∨ (c₁ = ex45Col5 ∧ c₂ = ex45Col4) ∨
        (c₁ = ex45Col3 ∧ c₂ = ex45Col1) ∨ (c₁ = ex45Col3 ∧ c₂ = ex45Col2) ∨
        (c₁ = ex45Col4 ∧ c₂ = ex45Col2) ∨ (c₁ = ex45Col1 ∧ c₂ = ex45Col0) ∨
        (c₁ = ex45Col2 ∧ c₂ = ex45Col0) := by
  obtain ⟨a, rfl⟩ := (mem_ex45InvSet_iff c₁).mp h₁
  obtain ⟨b, rfl⟩ := (mem_ex45InvSet_iff c₂).mp h₂
  have hinj : ∀ x y : Fin 6, ex45Vec x = ex45Vec y ↔ x = y :=
    fun x y ↦ ex45Vec_injective.eq_iff
  have hall : (∀ c₃ ∈ ex45InvSet, ColoringPreorder (ex45Vec a) c₃ →
      ColoringPreorder c₃ (ex45Vec b) → c₃ = ex45Vec a ∨ c₃ = ex45Vec b) ↔
      ∀ k : Fin 6, ColoringPreorder (ex45Vec a) (ex45Vec k) →
        ColoringPreorder (ex45Vec k) (ex45Vec b) → k = a ∨ k = b :=
    ⟨fun h k h1 h2 ↦ by
        simpa only [hinj] using h (ex45Vec k) ((mem_ex45InvSet_iff _).mpr ⟨k, rfl⟩) h1 h2,
      fun h c₃ hc₃ h1 h2 ↦ by
        obtain ⟨k, rfl⟩ := (mem_ex45InvSet_iff c₃).mp hc₃
        simpa only [hinj] using h k h1 h2⟩
  rw [ne_eq, hinj, hall, ex45_hasse_cover_fin6 a b]
  change _ ↔ (ex45Vec a = ex45Vec 5 ∧ ex45Vec b = ex45Vec 3) ∨
    (ex45Vec a = ex45Vec 5 ∧ ex45Vec b = ex45Vec 4) ∨
    (ex45Vec a = ex45Vec 3 ∧ ex45Vec b = ex45Vec 1) ∨
    (ex45Vec a = ex45Vec 3 ∧ ex45Vec b = ex45Vec 2) ∨
    (ex45Vec a = ex45Vec 4 ∧ ex45Vec b = ex45Vec 2) ∨
    (ex45Vec a = ex45Vec 1 ∧ ex45Vec b = ex45Vec 0) ∨
    (ex45Vec a = ex45Vec 2 ∧ ex45Vec b = ex45Vec 0)
  simp only [hinj]

/-! ### Quotient matrix theory and polydiagonal subspace lattice isomorphism -/

/-- The quotient matrix $M_c := D_c^+ M D_c \in \mathbb{R}^{|K_c| \times |K_c|}$ associated with
a matrix $M \in \mathbb{R}^{n \times n}$ and a coloring vector $c \in \mathbb{Z}^n$
(`poly.tex:830-831`). -/
noncomputable def quotientMatrix (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    Matrix (Fin (colorDim c)) (Fin (colorDim c)) ℝ :=
  basisMatrixPinv c * M * basisMatrix c

theorem quotientMatrix_def (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    quotientMatrix M c = basisMatrixPinv c * M * basisMatrix c := by rfl

/-- Intertwining identity $M D_c = D_c M_c$ whenever $c$ is a coloring vector whose polydiagonal
subspace $\Delta_{\mathcal{P}_c}$ is invariant under $M$. -/
theorem mul_basisMatrix_eq_basisMatrix_mul_quotientMatrix
    {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hc : IsColoringVec c) (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c)) :
    M * basisMatrix c = basisMatrix c * quotientMatrix M c := by
  ext i j
  have hv_mem : M.mulVec (basisVec c ((j.val : ℤ) + 1)) ∈ colorPolydiagonalSubspace c :=
    (isMatrixInvariant_iff _ _).mp hinv _ (basisVec_mem_colorPolydiagonalSubspace c (by omega))
  have hproj := congr_fun (basisMatrix_mulVec_basisMatrixPinv_mulVec hc hv_mem) i
  have hmul : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A * basisMatrix c) i j = A.mulVec (basisVec c ((j.val : ℤ) + 1)) i := fun A ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, basisMatrix_apply]
  rw [hmul M, quotientMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hproj]

private theorem basisMatrix_mul_eq_of_eq_pos {c : Fin n → ℤ} {d : ℕ}
    (A : Matrix (Fin (colorDim c)) (Fin d) ℝ) {v : Fin n} {j : Fin (colorDim c)}
    (hv : c v = (j.val : ℤ) + 1) (i : Fin d) :
    (basisMatrix c * A) v i = A j i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [basisMatrix_apply, basisVec_apply, signedDelta_def, hv]
  · intro k _ hkj
    have hval : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
    simp only [basisMatrix_apply, basisVec_apply, signedDelta_def, hv]
    split_ifs <;> first | omega | ring
  · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot

/-- Quotient digraph in-adjacency formula (`poly.tex:828-830`): for a simple graph $G$ and a
synchrony coloring vector $c$ whose polydiagonal subspace is invariant under the adjacency matrix
of $G$, the $(j, i)$ entry of the quotient matrix $M_c$ equals the number of color-$i$ neighbors
of any vertex $v$ of color $j$. -/
theorem quotientMatrix_adjMatrix_eq_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin n → ℤ} (hsyn : IsSynchronyColoringVec c)
    (hinv : IsMatrixInvariant (G.adjMatrix ℝ) (colorPolydiagonalSubspace c))
    (i j : Fin (colorDim c)) {v : Fin n} (hv : c v = (j.val : ℤ) + 1) :
    quotientMatrix (G.adjMatrix ℝ) c j i =
      ((Finset.univ.filter fun u : Fin n ↦ G.Adj v u ∧ c u = (i.val : ℤ) + 1).card : ℝ) := by
  have hc : IsColoringVec c :=
    ((isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony c).mp hsyn).1
  have hpos : ∀ u : Fin n, 0 < c u := (isSynchronyColoringVec_iff_all_pos hc).mp hsyn
  have hint := congr_fun (congr_fun (mul_basisMatrix_eq_basisMatrix_mul_quotientMatrix hc hinv) v) i
  rw [basisMatrix_mul_eq_of_eq_pos (quotientMatrix (G.adjMatrix ℝ) c) hv i] at hint
  rw [← hint, Matrix.mul_apply]
  have hterm : ∀ u : Fin n,
      G.adjMatrix ℝ v u * basisMatrix c u i =
        if G.Adj v u ∧ c u = (i.val : ℤ) + 1 then (1 : ℝ) else 0 := by
    intro u
    have hcu : 0 < c u := hpos u
    simp only [SimpleGraph.adjMatrix_apply, basisMatrix_apply, basisVec_apply, signedDelta_def]
    by_cases hadj : G.Adj v u <;>
      simp only [hadj, ↓reduceIte, true_and, false_and, zero_mul, one_mul]
    split_ifs <;> first | rfl | omega
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- The linear lifting map $D_c : \mathbb{R}^{|K_c|} \to \mathbb{R}^n$ given by multiplication by
the polydiagonal basis matrix. -/
def liftLinearMap (c : Fin n → ℤ) : (Fin (colorDim c) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (basisMatrix c).mulVecLin

theorem liftLinearMap_def (c : Fin n → ℤ) : liftLinearMap c = (basisMatrix c).mulVecLin := by rfl

@[simp]
theorem liftLinearMap_apply (c : Fin n → ℤ) (u : Fin (colorDim c) → ℝ) :
    liftLinearMap c u = (basisMatrix c).mulVec u := by rfl

/-- The linear projection map $D_c^+ : \mathbb{R}^n \to \mathbb{R}^{|K_c|}$ given by
multiplication by the pseudoinverse $D_c^+$. -/
noncomputable def projLinearMap (c : Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (colorDim c) → ℝ) :=
  (basisMatrixPinv c).mulVecLin

theorem projLinearMap_def (c : Fin n → ℤ) :
    projLinearMap c = (basisMatrixPinv c).mulVecLin := by rfl

@[simp]
theorem projLinearMap_apply (c : Fin n → ℤ) (v : Fin n → ℝ) :
    projLinearMap c v = (basisMatrixPinv c).mulVec v := by rfl

/-- For a coloring vector $c$, `projLinearMap c` is a left inverse to `liftLinearMap c`. -/
theorem projLinearMap_liftLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    (u : Fin (colorDim c) → ℝ) : projLinearMap c (liftLinearMap c u) = u := by
  simp only [projLinearMap_apply, liftLinearMap_apply, Matrix.mulVec_mulVec,
    basisMatrixPinv_mul_basisMatrix hc, Matrix.one_mulVec]

/-- For a coloring vector $c$, the linear lifting map `liftLinearMap c` is injective. -/
theorem liftLinearMap_injective {c : Fin n → ℤ} (hc : IsColoringVec c) :
    Function.Injective (liftLinearMap c) :=
  Function.LeftInverse.injective (projLinearMap_liftLinearMap hc)

/-- For a coloring vector $c$, `liftLinearMap c` and `projLinearMap c` are mutual inverses on
$\Delta_{\mathcal{P}_c}$. -/
theorem liftLinearMap_projLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    {v : Fin n → ℝ} (hv : v ∈ colorPolydiagonalSubspace c) :
    liftLinearMap c (projLinearMap c v) = v :=
  basisMatrix_mulVec_basisMatrixPinv_mulVec hc hv

/-- The image of any subspace under `liftLinearMap c` is contained in $\Delta_{\mathcal{P}_c}$. -/
theorem map_liftLinearMap_le (c : Fin n → ℤ) (U : Submodule ℝ (Fin (colorDim c) → ℝ)) :
    U.map (liftLinearMap c) ≤ colorPolydiagonalSubspace c := by
  rintro _ ⟨u, _, rfl⟩; exact basisMatrix_mulVec_mem u

/-- Projecting a lifted subspace recovers it identically: $D_c^+(D_c U) = U$. -/
theorem map_projLinearMap_map_liftLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    (U : Submodule ℝ (Fin (colorDim c) → ℝ)) :
    (U.map (liftLinearMap c)).map (projLinearMap c) = U := by
  ext u; simp only [Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hwu⟩ ↦ by rw [projLinearMap_liftLinearMap hc] at hwu; rwa [← hwu],
    fun hu ↦ ⟨liftLinearMap c u, ⟨u, hu, rfl⟩, projLinearMap_liftLinearMap hc u⟩⟩

/-- Lifting a projected subspace of $\Delta_{\mathcal{P}_c}$ recovers it identically:
$D_c(D_c^+ V) = V$ whenever $V \le \Delta_{\mathcal{P}_c}$. -/
theorem map_liftLinearMap_map_projLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    {V : Submodule ℝ (Fin n → ℝ)} (hV : V ≤ colorPolydiagonalSubspace c) :
    (V.map (projLinearMap c)).map (liftLinearMap c) = V := by
  ext v; simp only [Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hwv⟩ ↦ by
      rw [liftLinearMap_projLinearMap hc (hV hw)] at hwv; rwa [← hwv],
    fun hv ↦ ⟨projLinearMap c v, ⟨v, hv, rfl⟩, liftLinearMap_projLinearMap hc (hV hv)⟩⟩

/-- For an $M$-invariant polydiagonal subspace $\Delta_{\mathcal{P}_c}$, a subspace
$U \le \mathbb{R}^{|K_c|}$ is $M_c$-invariant if and only if its lift $D_c U$ is $M$-invariant. -/
theorem isMatrixInvariant_map_liftLinearMap_iff {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hc : IsColoringVec c) (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c))
    (U : Submodule ℝ (Fin (colorDim c) → ℝ)) :
    IsMatrixInvariant M (U.map (liftLinearMap c)) ↔ IsMatrixInvariant (quotientMatrix M c) U := by
  have hintertwine : ∀ u : Fin (colorDim c) → ℝ,
      M.mulVec (liftLinearMap c u) = liftLinearMap c ((quotientMatrix M c).mulVec u) := fun u ↦ by
    simp only [liftLinearMap_apply, Matrix.mulVec_mulVec,
      mul_basisMatrix_eq_basisMatrix_mul_quotientMatrix hc hinv]
  simp only [isMatrixInvariant_iff, Submodule.mem_map]
  constructor
  · intro hM u hu
    obtain ⟨w, hw, hweq⟩ := hM (liftLinearMap c u) ⟨u, hu, rfl⟩
    rw [hintertwine u] at hweq
    rwa [← liftLinearMap_injective hc hweq]
  · rintro hQ _ ⟨u, hu, rfl⟩
    exact ⟨(quotientMatrix M c).mulVec u, hQ u hu, (hintertwine u).symm⟩

/-- Lifting a quotient coloring vector $c' \in \mathbb{Z}^{|K_c|}$ along $c \in \mathbb{Z}^n$
to a vector in $\mathbb{Z}^n$: entries where $c_i = 0$ stay $0$, entries where $c_i = j + 1 > 0$
receive $c'_j$, and entries where $c_i = -(j + 1) < 0$ receive $-c'_j$. -/
def liftColoringVec (c : Fin n → ℤ) (c' : Fin (colorDim c) → ℤ) : Fin n → ℤ :=
  fun i ↦
    if c i = 0 then 0
    else if 0 < c i then
      if hlt : (c i - 1).toNat < colorDim c then c' ⟨(c i - 1).toNat, hlt⟩ else 0
    else
      if hlt : (-c i - 1).toNat < colorDim c then -c' ⟨(-c i - 1).toNat, hlt⟩ else 0

theorem liftColoringVec_def (c : Fin n → ℤ) (c' : Fin (colorDim c) → ℤ) :
    liftColoringVec c c' = fun i ↦
      if c i = 0 then 0
      else if 0 < c i then
        if hlt : (c i - 1).toNat < colorDim c then c' ⟨(c i - 1).toNat, hlt⟩ else 0
      else
        if hlt : (-c i - 1).toNat < colorDim c then -c' ⟨(-c i - 1).toNat, hlt⟩ else 0 := by rfl

private theorem liftColoringVec_of_zero (c : Fin n → ℤ) (c' : Fin (colorDim c) → ℤ) {i : Fin n}
    (hi : c i = 0) : liftColoringVec c c' i = 0 := by simp [liftColoringVec_def, hi]

private theorem liftColoringVec_of_pos (c : Fin n → ℤ) (c' : Fin (colorDim c) → ℤ) {i : Fin n}
    {j : Fin (colorDim c)} (hi : c i = (j.val : ℤ) + 1) : liftColoringVec c c' i = c' j := by
  have hne : c i ≠ 0 := by omega
  have hpos : 0 < c i := by omega
  have hlt : (c i - 1).toNat < colorDim c := by omega
  have hfin : (⟨(c i - 1).toNat, hlt⟩ : Fin (colorDim c)) = j := Fin.ext (by dsimp only; omega)
  simp only [liftColoringVec_def, hne, ↓reduceIte, hpos, hlt, ↓reduceDIte, hfin]

private theorem liftColoringVec_of_neg (c : Fin n → ℤ) (c' : Fin (colorDim c) → ℤ) {i : Fin n}
    {j : Fin (colorDim c)} (hi : c i = -((j.val : ℤ) + 1)) : liftColoringVec c c' i = -c' j := by
  have hne : c i ≠ 0 := by omega
  have hnotpos : ¬ (0 < c i) := by omega
  have hlt : (-c i - 1).toNat < colorDim c := by omega
  have hfin : (⟨(-c i - 1).toNat, hlt⟩ : Fin (colorDim c)) = j := Fin.ext (by dsimp only; omega)
  simp only [liftColoringVec_def, hne, ↓reduceIte, hnotpos, hlt, ↓reduceDIte, hfin]

private theorem liftLinearMap_apply_of_zero (c : Fin n → ℤ) (u : Fin (colorDim c) → ℝ) {i : Fin n}
    (hi : c i = 0) : liftLinearMap c u i = 0 := by
  simp only [liftLinearMap_apply, Matrix.mulVec, dotProduct, basisMatrix_apply, basisVec_apply,
    hi]
  apply Finset.sum_eq_zero
  intro j _
  have h1 : (j.val : ℤ) + 1 ≠ 0 := by omega
  simp [signedDelta_def, h1]

private theorem liftLinearMap_apply_of_pos (c : Fin n → ℤ) (u : Fin (colorDim c) → ℝ) {i : Fin n}
    {j : Fin (colorDim c)} (hi : c i = (j.val : ℤ) + 1) :
    liftLinearMap c u i = u j := by
  simp only [liftLinearMap_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [basisMatrix_apply, basisVec_apply, signedDelta_def, hi]
  · intro k _ hkj
    have hval : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
    simp only [basisMatrix_apply, basisVec_apply, signedDelta_def, hi]
    split_ifs <;> first | omega | ring
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private theorem liftLinearMap_apply_of_neg (c : Fin n → ℤ) (u : Fin (colorDim c) → ℝ) {i : Fin n}
    {j : Fin (colorDim c)} (hi : c i = -((j.val : ℤ) + 1)) :
    liftLinearMap c u i = -u j := by
  simp only [liftLinearMap_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp only [basisMatrix_apply, basisVec_apply, signedDelta_def, hi]
    split_ifs <;> first | omega | ring
  · intro k _ hkj
    have hval : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
    simp only [basisMatrix_apply, basisVec_apply, signedDelta_def, hi]
    split_ifs <;> first | omega | ring
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

private theorem trichotomy_colorVec {c : Fin n → ℤ} (hc : IsColoringVec c) (i : Fin n) :
    c i = 0 ∨ (∃ j : Fin (colorDim c), c i = (j.val : ℤ) + 1) ∨
      (∃ j : Fin (colorDim c), c i = -((j.val : ℤ) + 1)) := by
  by_cases h0 : c i = 0
  · exact Or.inl h0
  · have hmem : |c i| ∈ colorSet c := (mem_colorSet_iff c _).mpr ⟨abs_ne_zero.mpr h0, i, rfl⟩
    rw [colorSet_eq_Icc hc, Finset.mem_Icc] at hmem
    let j : Fin (colorDim c) := ⟨(|c i| - 1).toNat, by omega⟩
    have hj : (j.val : ℤ) + 1 = |c i| := by
      dsimp only [j]
      omega
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · right; right
      exact ⟨j, by rw [abs_of_neg hneg] at hj; omega⟩
    · right; left
      exact ⟨j, by rw [abs_of_pos hpos] at hj; omega⟩

private theorem lift_coord_spec {c : Fin n → ℤ} (hc : IsColoringVec c)
    (c' : Fin (colorDim c) → ℤ) (u : Fin (colorDim c) → ℝ) (i : Fin n) :
    (liftColoringVec c c' i = 0 ∧ liftLinearMap c u i = 0) ∨
      ∃ (j : Fin (colorDim c)) (s : ℤ), (s = 1 ∨ s = -1) ∧
        liftColoringVec c c' i = s * c' j ∧ liftLinearMap c u i = (s : ℝ) * u j := by
  rcases trichotomy_colorVec hc i with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨liftColoringVec_of_zero c c' h0, liftLinearMap_apply_of_zero c u h0⟩
  · exact Or.inr ⟨j, 1, Or.inl rfl, by simp [liftColoringVec_of_pos c c' hj],
      by simp [liftLinearMap_apply_of_pos c u hj]⟩
  · exact Or.inr ⟨j, -1, Or.inr rfl, by simp [liftColoringVec_of_neg c c' hj],
      by simp [liftLinearMap_apply_of_neg c u hj]⟩

private theorem liftLinearMap_eq_smul_of_liftColoringVec_eq {c : Fin n → ℤ} (hc : IsColoringVec c)
    {c' : Fin (colorDim c) → ℤ} {u : Fin (colorDim c) → ℝ}
    (hu : u ∈ colorPolydiagonalSubspace c') {s₀ : ℤ} (hs₀ : s₀ = 1 ∨ s₀ = -1) {i₁ i₂ : Fin n}
    (hij : liftColoringVec c c' i₁ = s₀ * liftColoringVec c c' i₂) :
    liftLinearMap c u i₁ = (s₀ : ℝ) * liftLinearMap c u i₂ := by
  have hu3 := (mem_colorPolydiagonalSubspace_iff_three_conds c' u).mp hu
  rw [mem_colorPolydiagonalSubspace_iff] at hu
  rcases lift_coord_spec hc c' u i₁ with ⟨hl1, hv1⟩ | ⟨j₁, s₁, hs₁, hl1, hv1⟩ <;>
    rcases lift_coord_spec hc c' u i₂ with ⟨hl2, hv2⟩ | ⟨j₂, s₂, hs₂, hl2, hv2⟩
  · rw [hv1, hv2, mul_zero]
  · rw [hl1, hl2] at hij
    have hc2 : c' j₂ = 0 := by rcases hs₀ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
    rw [hv1, hv2, hu3.2.2 j₂ hc2, mul_zero, mul_zero]
  · rw [hl1, hl2] at hij
    have hc1 : c' j₁ = 0 := by rcases hs₁ with rfl | rfl <;> omega
    rw [hv1, hv2, hu3.2.2 j₁ hc1, mul_zero, mul_zero]
  · rw [hl1, hl2] at hij
    rw [hv1, hv2]
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    all_goals first
      | (have := hu.1 j₁ j₂ (by omega); norm_num; linarith)
      | (have := hu.2 j₁ j₂ (by omega); norm_num; linarith)

private theorem liftLinearMap_mem_liftColoringVec_iff {c : Fin n → ℤ} (hc : IsColoringVec c)
    (c' : Fin (colorDim c) → ℤ) (u : Fin (colorDim c) → ℝ) :
    liftLinearMap c u ∈ colorPolydiagonalSubspace (liftColoringVec c c') ↔
      u ∈ colorPolydiagonalSubspace c' := by
  constructor
  · intro hmem
    rw [mem_colorPolydiagonalSubspace_iff] at hmem ⊢
    have hrep : ∀ j : Fin (colorDim c), ∃ i : Fin n, c i = (j.val : ℤ) + 1 := fun j ↦
      exists_eq_of_mem_colorSet hc (by rw [colorSet_eq_Icc hc, Finset.mem_Icc]; omega)
    refine ⟨fun j₁ j₂ hj ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
    · obtain ⟨i₁, hi₁⟩ := hrep j₁
      obtain ⟨i₂, hi₂⟩ := hrep j₂
      have hl : liftColoringVec c c' i₁ = liftColoringVec c c' i₂ := by
        rw [liftColoringVec_of_pos c c' hi₁, liftColoringVec_of_pos c c' hi₂, hj]
      have hv := hmem.1 i₁ i₂ hl
      rwa [liftLinearMap_apply_of_pos c u hi₁, liftLinearMap_apply_of_pos c u hi₂] at hv
    · obtain ⟨i₁, hi₁⟩ := hrep j₁
      obtain ⟨i₂, hi₂⟩ := hrep j₂
      have hl : liftColoringVec c c' i₁ = -liftColoringVec c c' i₂ := by
        rw [liftColoringVec_of_pos c c' hi₁, liftColoringVec_of_pos c c' hi₂, hj]
      have hv := hmem.2 i₁ i₂ hl
      rwa [liftLinearMap_apply_of_pos c u hi₁, liftLinearMap_apply_of_pos c u hi₂] at hv
  · intro hu
    rw [mem_colorPolydiagonalSubspace_iff]
    refine ⟨fun i₁ i₂ hij ↦ ?_, fun i₁ i₂ hij ↦ ?_⟩
    · simpa using liftLinearMap_eq_smul_of_liftColoringVec_eq hc hu (s₀ := 1) (Or.inl rfl)
        (by simpa using hij)
    · simpa using liftLinearMap_eq_smul_of_liftColoringVec_eq hc hu (s₀ := -1) (Or.inr rfl)
        (by simpa using hij)

private theorem colorPolydiagonalSubspace_liftColoringVec_le {c : Fin n → ℤ} (hc : IsColoringVec c)
    (c' : Fin (colorDim c) → ℤ) :
    colorPolydiagonalSubspace (liftColoringVec c c') ≤ colorPolydiagonalSubspace c := by
  rw [← coloringPreorder_iff_subspace_le, coloringPreorder_iff]
  refine ⟨fun i₁ i₂ _ hij ↦ ?_, fun i₁ i₂ _ hij ↦ ?_, fun i hi ↦ liftColoringVec_of_zero c c' hi⟩
  · simp [liftColoringVec_def, hij]
  · rcases trichotomy_colorVec hc i₂ with h2 | ⟨j, h2⟩ | ⟨j, h2⟩
    · have h1 : c i₁ = 0 := by omega
      rw [liftColoringVec_of_zero c c' h1, liftColoringVec_of_zero c c' h2, neg_zero]
    · have h1 : c i₁ = -((j.val : ℤ) + 1) := by omega
      rw [liftColoringVec_of_neg c c' h1, liftColoringVec_of_pos c c' h2]
    · have h1 : c i₁ = (j.val : ℤ) + 1 := by omega
      rw [liftColoringVec_of_pos c c' h1, liftColoringVec_of_neg c c' h2, neg_neg]

/-- Lifting the polydiagonal subspace $\Delta_{\mathcal{P}_{c'}}$ along $D_c$ yields the
polydiagonal subspace of the lifted coloring vector `liftColoringVec c c'`. -/
theorem map_liftLinearMap_colorPolydiagonalSubspace {c : Fin n → ℤ} (hc : IsColoringVec c)
    (c' : Fin (colorDim c) → ℤ) :
    (colorPolydiagonalSubspace c').map (liftLinearMap c) =
      colorPolydiagonalSubspace (liftColoringVec c c') := by
  ext v
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (liftLinearMap_mem_liftColoringVec_iff hc c' u).mpr hu
  · intro hv
    have hvc : v ∈ colorPolydiagonalSubspace c :=
      colorPolydiagonalSubspace_liftColoringVec_le hc c' hv
    have hproj : liftLinearMap c (projLinearMap c v) = v := liftLinearMap_projLinearMap hc hvc
    refine ⟨projLinearMap c v, ?_, hproj⟩
    rw [← liftLinearMap_mem_liftColoringVec_iff hc c', hproj]
    exact hv

/-- Lifting a polydiagonal subspace of $\mathbb{R}^{|K_c|}$ along $D_c$ yields a polydiagonal
subspace of $\mathbb{R}^n$. -/
theorem isPolydiagonalSubspace_map_liftLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    {U : Submodule ℝ (Fin (colorDim c) → ℝ)} (hU : IsPolydiagonalSubspace U) :
    IsPolydiagonalSubspace (U.map (liftLinearMap c)) := by
  obtain ⟨P, rfl⟩ := (isPolydiagonalSubspace_iff U).mp hU
  let c' := coloringVecOfTaggedPartition P
  have hP : polydiagonalSubspace P = colorPolydiagonalSubspace c' := by
    rw [← polydiagonalSubspace_taggedPartitionOfVec c',
      taggedPartitionOfVec_coloringVecOfTaggedPartition P]
  rw [hP, map_liftLinearMap_colorPolydiagonalSubspace hc c',
    ← polydiagonalSubspace_taggedPartitionOfVec]
  exact (isPolydiagonalSubspace_iff _).mpr ⟨taggedPartitionOfVec (liftColoringVec c c'), rfl⟩

/-- Projecting a polydiagonal subspace $V \le \Delta_{\mathcal{P}_c}$ via $D_c^+$ yields a
polydiagonal subspace of $\mathbb{R}^{|K_c|}$. -/
theorem isPolydiagonalSubspace_map_projLinearMap {c : Fin n → ℤ} (hc : IsColoringVec c)
    {V : Submodule ℝ (Fin n → ℝ)} (hVle : V ≤ colorPolydiagonalSubspace c)
    (hV : IsPolydiagonalSubspace V) :
    IsPolydiagonalSubspace (V.map (projLinearMap c)) := by
  obtain ⟨P, rfl⟩ := (isPolydiagonalSubspace_iff V).mp hV
  let d := coloringVecOfTaggedPartition P
  have hP : polydiagonalSubspace P = colorPolydiagonalSubspace d := by
    rw [← polydiagonalSubspace_taggedPartitionOfVec d,
      taggedPartitionOfVec_coloringVecOfTaggedPartition P]
  rw [hP] at hVle ⊢
  have hpre := (coloringPreorder_iff c d).mp ((coloringPreorder_iff_subspace_le c d).mpr hVle)
  have hrep : ∀ j : Fin (colorDim c), ∃ i : Fin n, c i = (j.val : ℤ) + 1 := fun j ↦
    exists_eq_of_mem_colorSet hc (by rw [colorSet_eq_Icc hc, Finset.mem_Icc]; omega)
  let d' : Fin (colorDim c) → ℤ := fun j ↦ d (Classical.choose (hrep j))
  have hlift : liftColoringVec c d' = d := by
    funext i
    rcases trichotomy_colorVec hc i with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [liftColoringVec_of_zero c d' h0, hpre.2.2 i h0]
    · rw [liftColoringVec_of_pos c d' hj]
      dsimp only [d']
      have hspec : c (Classical.choose (hrep j)) = (j.val : ℤ) + 1 :=
        Classical.choose_spec (hrep j)
      by_cases heq : Classical.choose (hrep j) = i
      · rw [heq]
      · exact hpre.1 _ i heq (by omega)
    · rw [liftColoringVec_of_neg c d' hj]
      dsimp only [d']
      have hspec : c (Classical.choose (hrep j)) = (j.val : ℤ) + 1 :=
        Classical.choose_spec (hrep j)
      have hne : Classical.choose (hrep j) ≠ i := fun heq ↦ by rw [heq] at hspec; omega
      have hneg := hpre.2.1 _ i hne (by omega)
      omega
  have hmap :
      (colorPolydiagonalSubspace d').map (liftLinearMap c) = colorPolydiagonalSubspace d := by
    rw [map_liftLinearMap_colorPolydiagonalSubspace hc d', hlift]
  rw [← hmap, map_projLinearMap_map_liftLinearMap hc, ← polydiagonalSubspace_taggedPartitionOfVec]
  exact (isPolydiagonalSubspace_iff _).mpr ⟨taggedPartitionOfVec d', rfl⟩

/-- Order isomorphism between the lattice of $M_c$-invariant polydiagonal subspaces of
$\mathbb{R}^{|K_c|}$ and the lattice of $M$-invariant polydiagonal subspaces of $\mathbb{R}^n$
contained in $\Delta_{\mathcal{P}_c}$ (`poly.tex:833`). -/
noncomputable def quotientPolydiagonalOrderIso
    {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hc : IsColoringVec c) (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c)) :
    {U : Submodule ℝ (Fin (colorDim c) → ℝ) //
      IsPolydiagonalSubspace U ∧ IsMatrixInvariant (quotientMatrix M c) U} ≃o
    {V : Submodule ℝ (Fin n → ℝ) //
      V ≤ colorPolydiagonalSubspace c ∧ IsPolydiagonalSubspace V ∧ IsMatrixInvariant M V} where
  toFun U :=
    ⟨U.1.map (liftLinearMap c),
      map_liftLinearMap_le c U.1,
      isPolydiagonalSubspace_map_liftLinearMap hc U.2.1,
      (isMatrixInvariant_map_liftLinearMap_iff hc hinv U.1).mpr U.2.2⟩
  invFun V :=
    ⟨V.1.map (projLinearMap c),
      isPolydiagonalSubspace_map_projLinearMap hc V.2.1 V.2.2.1,
      (isMatrixInvariant_map_liftLinearMap_iff hc hinv (V.1.map (projLinearMap c))).mp
        (by rw [map_liftLinearMap_map_projLinearMap hc V.2.1]; exact V.2.2.2)⟩
  left_inv U := Subtype.ext (map_projLinearMap_map_liftLinearMap hc U.1)
  right_inv V := Subtype.ext (map_liftLinearMap_map_projLinearMap hc V.2.1)
  map_rel_iff' := by
    intro U₁ U₂
    change U₁.1.map (liftLinearMap c) ≤ U₂.1.map (liftLinearMap c) ↔ U₁.1 ≤ U₂.1
    constructor
    · intro hle
      have hmap := Submodule.map_mono (f := projLinearMap c) hle
      rwa [map_projLinearMap_map_liftLinearMap hc U₁.1,
        map_projLinearMap_map_liftLinearMap hc U₂.1] at hmap
    · exact Submodule.map_mono

@[simp]
theorem quotientPolydiagonalOrderIso_apply_val
    {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hc : IsColoringVec c) (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c))
    (U : {U : Submodule ℝ (Fin (colorDim c) → ℝ) //
      IsPolydiagonalSubspace U ∧ IsMatrixInvariant (quotientMatrix M c) U}) :
    (quotientPolydiagonalOrderIso hc hinv U).1 = U.1.map (liftLinearMap c) := by
  rfl

@[simp]
theorem quotientPolydiagonalOrderIso_symm_apply_val
    {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hc : IsColoringVec c) (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c))
    (V : {V : Submodule ℝ (Fin n → ℝ) //
      V ≤ colorPolydiagonalSubspace c ∧ IsPolydiagonalSubspace V ∧ IsMatrixInvariant M V}) :
    ((quotientPolydiagonalOrderIso hc hinv).symm V).1 = V.1.map (projLinearMap c) := by
  rfl

end Papers.arxiv_2411_10904
