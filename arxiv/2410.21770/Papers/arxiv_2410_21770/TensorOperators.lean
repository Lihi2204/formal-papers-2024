module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brij Nandan Tripathi, Hanumant Singh
   Shekhawat, Seip Weiland, "Tensor-based empirical interpolation method and its application in
   model reduction", arXiv:2410.21770, https://arxiv.org/abs/2410.21770. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.TensorDeimFactor

/-!
# Tensor Mode Operators, Matrix Masking, and Khatri–Rao Vectorization

Formalization of Sections 1.1 and 2 of Tripathi, Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Vectorization, unstacking, diagonal extraction, and POD synthesis** (Section 1.1, Section 2):
   `vecd`, `vecUnstack`, `podBasisSynthesisOp`, `podBasisSynthesisOp_eq_sum`, the matrix masking
   operator `maskOp` (Definition 1) together with `definition1_display_counterexample`, vectorized
   masking via `maskSelectorMatrix`, and the consistency/oblique-projection laws
   (`obliqueMaskProjector`, `maskOp_obliqueMaskProjector`, `obliqueMaskProjector_synthesis`).
2. **Order-3 tensor modal decomposition and tensor POD synthesis** (Section 2.1):
   `orderThreeModalTensor`, `orderThreeModalTensor_slice_eq`, and `tensorPodSynthesisOp`.
3. **Bilinear mode contraction, synthesis simplification, and Khatri–Rao operator representation**
   (Section 2.2–2.3):
   `bilinearModeOp`, the repaired contraction identity `bilinearModeOp_eq_mul` together with
   `lemma1_unrepaired_counterexample`, `tensorPodSynthesisOp_eq_mul`,
   `vec_maskOp_tensorPodSynthesisOp`, and the inverse operator `(M 𝒰)⁻¹` (`invMaskSynthesisOp`,
   `vec_invMaskSynthesisOp`, `vec_inv_maskOp_tensorPodSynthesisOp`).

## Source correspondence

* Section 1.1, eq. (1): `vecd`, `vecUnstack`, `vecUnstack_vec`, `vec_vecUnstack`.
* Section 2, eqs. `\label{eq21}`–`\label{eq24}`: `podBasisSynthesisOp`,
  `podBasisSynthesisOp_eq_sum`.
* Section 2, Definition 1 and eq. `\label{eq11}`: `maskOp`, `maskOp_apply`,
  `definition1_display_counterexample`, `maskSelectorMatrix`, `vec_maskOp_eq_transpose_mulVec`,
  `maskSelectorMatrix_eq_khatriRao`.
* Section 2, eqs. `\label{eq:eq139}`, `\label{eq116}`: `obliqueMaskProjector`,
  `maskOp_obliqueMaskProjector`, `obliqueMaskProjector_synthesis`.
* Section 2.1, eqs. `\label{eq12}`, `\label{eq13}`: `orderThreeModalTensor`,
  `orderThreeModalTensor_slice_eq`, `tensorPodSynthesisOp`.
* Section 2.2, Lemma 1 (`\label{thm:4.2}`, repaired) & Corollary 1 (`\label{thm:thm1}`, eq.
  `\label{eq321}`): `bilinearModeOp`, `bilinearModeOp_eq_mul`, `lemma1_unrepaired_counterexample`,
  `tensorPodSynthesisOp_eq_mul`.
* Section 2.3, Lemma 2 (`\label{lem:lem41}`, eq. `\label{eq27}`) & Lemma 3:
  `rowSelectorMatrix`, `colSelectorMatrix`, `maskedSynthesisMatrix`,
  `vec_maskOp_tensorPodSynthesisOp`, `vec_maskOp_tensorPodSynthesisOp_eq`,
  `invMaskSynthesisOp`, `vec_invMaskSynthesisOp`, `vec_inv_maskOp_tensorPodSynthesisOp`.

## Formalization Notes

* Definition 1 defines `M : ℝ^{n₁ × n₂} → ℝ^{m₁ × m₂}` but displays an `m₂ × m₁`
  row-major array `M_display X b a = X (pts (b * m₁ + a))`, which has transposed shape `3 × 2`
  when `(m₁, m₂) = (2, 3)` and disagrees with both `maskOp` and eq. `\label{eq11}`
  (`definition1_display_counterexample`).
* Lemma 1 states `T X = U₁ * V₂ * X * V₁ᵀ * U₂ᵀ` without transposing `X`,
  which is non-conformable when `m₁ ≠ m₂` and false for general orthonormal matrices; the sharp
  repaired identity is `T X = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ` (`bilinearModeOp_eq_mul`, with formal
  disproof `lemma1_unrepaired_counterexample`).
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2410_21770

/-! ### 1. Diagonal Extraction, Column Unstacking, and General POD Synthesis -/

section BasicOperators

variable {R : Type*} {m₁ m₂ n₁ n₂ : ℕ}

/-- Diagonal extraction operator `vecd(A) = [a₁₁, a₂₂, ..., aₘₘ]ᵀ` (Section 1.1, eq. (1)). -/
def vecd (A : Matrix (Fin m₁) (Fin m₁) R) : Fin m₁ → R :=
  Matrix.diag A

/-- Definitional expansion of `vecd`. -/
theorem vecd_def (A : Matrix (Fin m₁) (Fin m₁) R) : vecd A = Matrix.diag A := rfl

/-- Entrywise evaluation of `vecd`. -/
@[simp, grind =]
theorem vecd_apply (A : Matrix (Fin m₁) (Fin m₁) R) (i : Fin m₁) : vecd A i = A i i := rfl

/-- Column-wise matrix unstacking `vec_{m₁ m₂}⁻¹` mapping a vector in `R^(m₁ * m₂)` to an
`m₁ × m₂` matrix (Section 1.1). -/
def vecUnstack (m₁ m₂ : ℕ) (v : Fin (m₁ * m₂) → R) : Matrix (Fin m₁) (Fin m₂) R :=
  Matrix.of fun i j ↦ v (Matrix.maskIndexEquiv m₁ m₂ (j, i))

/-- Definitional expansion of `vecUnstack`. -/
theorem vecUnstack_def (m₁ m₂ : ℕ) (v : Fin (m₁ * m₂) → R) :
    vecUnstack m₁ m₂ v = Matrix.of fun i j ↦ v (Matrix.maskIndexEquiv m₁ m₂ (j, i)) := rfl

/-- Entrywise evaluation of `vecUnstack`. -/
@[simp, grind =]
theorem vecUnstack_apply (m₁ m₂ : ℕ) (v : Fin (m₁ * m₂) → R) (i : Fin m₁) (j : Fin m₂) :
    vecUnstack m₁ m₂ v i j = v (Matrix.maskIndexEquiv m₁ m₂ (j, i)) := rfl

/-- `vecUnstack m₁ m₂` is a left inverse to column-major vectorization `X.vec`. -/
@[simp]
theorem vecUnstack_vec (X : Matrix (Fin m₁) (Fin m₂) R) :
    vecUnstack m₁ m₂ (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) = X := by
  ext i j
  simp

/-- `vecUnstack m₁ m₂` is a right inverse to column-major vectorization. -/
@[simp]
theorem vec_vecUnstack (v : Fin (m₁ * m₂) → R) :
    (vecUnstack m₁ m₂ v).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm = v := by
  ext s
  simp

/-- General POD basis synthesis operator
`𝒰(C) = ∑ s, ⟨C, vec_{m₁ m₂}⁻¹(e_s)⟩_F • U_s` on `Matrix (Fin m₁) (Fin m₂) ℝ`
(eqs. `\label{eq21}`–`\label{eq24}`). -/
def podBasisSynthesisOp (U : Fin (m₁ * m₂) → Matrix (Fin n₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₁) (Fin m₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  ∑ s : Fin (m₁ * m₂),
    Matrix.matFrobeniusInner C (vecUnstack m₁ m₂ (Pi.single s (1 : ℝ))) • U s

/-- Definitional expansion of `podBasisSynthesisOp`. -/
theorem podBasisSynthesisOp_def (U : Fin (m₁ * m₂) → Matrix (Fin n₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₁) (Fin m₂) ℝ) :
    podBasisSynthesisOp U C = ∑ s : Fin (m₁ * m₂),
      Matrix.matFrobeniusInner C (vecUnstack m₁ m₂ (Pi.single s (1 : ℝ))) • U s := rfl

/-- Coordinate extraction equivalence between eq. `\label{eq24}` and eq. `\label{eq21}`:
`⟨C, vec_{m₁ m₂}⁻¹(e_s)⟩_F` equals the scalar coordinate `C_{i, j}` indexed by `s`. -/
theorem podBasisSynthesisOp_eq_sum (U : Fin (m₁ * m₂) → Matrix (Fin n₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₁) (Fin m₂) ℝ) :
    podBasisSynthesisOp U C =
      ∑ s : Fin (m₁ * m₂), C ((Matrix.maskIndexEquiv m₁ m₂).symm s).2
        ((Matrix.maskIndexEquiv m₁ m₂).symm s).1 • U s := by
  classical
  rw [podBasisSynthesisOp_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [Matrix.matFrobeniusInner_apply]
  have hsingle : ∀ (i : Fin m₁) (j : Fin m₂),
      C i j * vecUnstack m₁ m₂ (Pi.single s (1 : ℝ)) i j =
        if (j, i) = (Matrix.maskIndexEquiv m₁ m₂).symm s then C i j else 0 := fun i j ↦ by
    rw [vecUnstack_apply, Pi.single_apply]
    by_cases h : Matrix.maskIndexEquiv m₁ m₂ (j, i) = s
    · have h' : (j, i) = (Matrix.maskIndexEquiv m₁ m₂).symm s :=
        (Equiv.eq_symm_apply _).mpr h
      simp [h']
    · have h' : (j, i) ≠ (Matrix.maskIndexEquiv m₁ m₂).symm s :=
        fun heq ↦ h ((Equiv.eq_symm_apply _).mp heq)
      simp [h, h']
  simp_rw [hsingle, ← Fintype.sum_prod_type']
  have hswap : (∑ x : Fin m₁ × Fin m₂,
      if (x.2, x.1) = (Matrix.maskIndexEquiv m₁ m₂).symm s then C x.1 x.2 else 0) =
      ∑ y : Fin m₂ × Fin m₁,
        if y = (Matrix.maskIndexEquiv m₁ m₂).symm s then C y.2 y.1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin m₁) (Fin m₂)) _ _ fun ⟨i, j⟩ ↦ rfl
  rw [hswap]
  simp

end BasicOperators

/-! ### 2. Matrix Masking Operator, Vectorization, and Consistency Projector -/

section MatrixMasking

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- Matrix masking operator `M : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin m₁) (Fin m₂) ℝ`
packing the `m₁ * m₂` samples `X (pts s).1 (pts s).2` column-by-column into an `m₁ × m₂`
matrix (Definition 1). -/
def maskOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin m₁) (Fin m₂) ℝ :=
  Matrix.matrixMask pts X

/-- Definitional expansion of `maskOp`. -/
theorem maskOp_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskOp pts X = Matrix.matrixMask pts X := rfl

/-- Entrywise evaluation of `maskOp` matching Definition 1. -/
@[simp, grind =]
theorem maskOp_apply (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin m₁) (b : Fin m₂) :
    maskOp pts X a b =
      X (pts (Matrix.maskIndexEquiv m₁ m₂ (b, a))).1
        (pts (Matrix.maskIndexEquiv m₁ m₂ (b, a))).2 :=
  Matrix.matrixMask_apply pts X a b

/-- Standard basis selection matrix `P ∈ ℝ^{(n₁ n₂) × (m₁ m₂)}` whose `s`-th column is the unit
basis vector picking entry `(pts s)` in column-major vectorization (eq. `\label{eq11}`). -/
def maskSelectorMatrix (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    Matrix (Fin n₂ × Fin n₁) (Fin (m₁ * m₂)) ℝ :=
  Matrix.deimSelectionMatrix fun s ↦ ((pts s).2, (pts s).1)

/-- Definitional expansion of `maskSelectorMatrix`. -/
theorem maskSelectorMatrix_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    maskSelectorMatrix pts = Matrix.deimSelectionMatrix fun s ↦ ((pts s).2, (pts s).1) := rfl

/-- Entrywise evaluation of `maskSelectorMatrix`. -/
@[simp, grind =]
theorem maskSelectorMatrix_apply (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (ji : Fin n₂ × Fin n₁) (s : Fin (m₁ * m₂)) :
    maskSelectorMatrix pts ji s = if ji = ((pts s).2, (pts s).1) then 1 else 0 :=
  Matrix.deimSelectionMatrix_apply (fun s ↦ ((pts s).2, (pts s).1)) ji s

/-- **Row-selection matrix `P₁`** whose transpose selects the row indices `(pts s).1`
(Lemma 2). -/
def rowSelectorMatrix (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    Matrix (Fin (m₁ * m₂)) (Fin n₁) ℝ :=
  (Matrix.deimSelectionMatrix fun s : Fin (m₁ * m₂) ↦ (pts s).1)ᵀ

/-- Definitional expansion of `rowSelectorMatrix`. -/
theorem rowSelectorMatrix_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    rowSelectorMatrix pts =
      (Matrix.deimSelectionMatrix fun s : Fin (m₁ * m₂) ↦ (pts s).1)ᵀ := rfl

/-- Entrywise evaluation of `rowSelectorMatrix`: `(P₁) s i = 1` iff `i = (pts s).1`. -/
@[simp, grind =]
theorem rowSelectorMatrix_apply (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (s : Fin (m₁ * m₂)) (i : Fin n₁) :
    rowSelectorMatrix pts s i = if i = (pts s).1 then 1 else 0 := by
  simp [rowSelectorMatrix_def]

/-- **Column-selection matrix `P₂`** whose transpose selects the column indices `(pts s).2`
(Lemma 2). -/
def colSelectorMatrix (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    Matrix (Fin (m₁ * m₂)) (Fin n₂) ℝ :=
  (Matrix.deimSelectionMatrix fun s : Fin (m₁ * m₂) ↦ (pts s).2)ᵀ

/-- Definitional expansion of `colSelectorMatrix`. -/
theorem colSelectorMatrix_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    colSelectorMatrix pts =
      (Matrix.deimSelectionMatrix fun s : Fin (m₁ * m₂) ↦ (pts s).2)ᵀ := rfl

/-- Entrywise evaluation of `colSelectorMatrix`: `(P₂) s j = 1` iff `j = (pts s).2`. -/
@[simp, grind =]
theorem colSelectorMatrix_apply (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (s : Fin (m₁ * m₂)) (j : Fin n₂) :
    colSelectorMatrix pts s j = if j = (pts s).2 then 1 else 0 := by
  simp [colSelectorMatrix_def]

/-- **Khatri–Rao identity for `maskSelectorMatrix`**:
`P = P₂ᵀ ⊙ₖᵣ P₁ᵀ` (reindexed to row-major grid coordinates on the `m₁ * m₂` columns). -/
theorem maskSelectorMatrix_eq_khatriRao (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂) :
    (maskSelectorMatrix pts).submatrix id finProdFinEquiv =
      ((colSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ ⊙ₖᵣ
        ((rowSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ := by
  ext ⟨j, i⟩ kl
  simp only [submatrix_apply, transpose_apply, id_eq, maskSelectorMatrix_apply,
    Matrix.khatriRao_apply, colSelectorMatrix_apply, rowSelectorMatrix_apply]
  by_cases hj : j = (pts (finProdFinEquiv kl)).2 <;>
    by_cases hi : i = (pts (finProdFinEquiv kl)).1 <;>
    simp [Prod.ext_iff, hj, hi]

/-- **Vectorized masking identity** (eq. `\label{eq11}`):
for every `X : Matrix (Fin n₁) (Fin n₂) ℝ`, `(M(X)).vec = Pᵀ *ᵥ X.vec` (up to column-major
vs. row-major reindexing of the `m₁ * m₂` sample tuple). -/
theorem vec_maskOp_eq_transpose_mulVec (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ((maskOp pts X).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      (maskSelectorMatrix pts)ᵀ *ᵥ X.vec := by
  ext s
  simp only [Function.comp_apply, Matrix.vec, maskOp_apply,
    mulVec, dotProduct, transpose_apply, maskSelectorMatrix_apply]
  have hsum : (∑ x : Fin n₂ × Fin n₁,
      (if x = ((pts s).2, (pts s).1) then (1 : ℝ) else 0) * X x.2 x.1) =
      ∑ x : Fin n₂ × Fin n₁,
        if x = ((pts s).2, (pts s).1) then X x.2 x.1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  simp

/-- **Counterexample to the literal matrix display in Definition 1**:
eq. `\label{eq10}` displays `M(X)` with rows indexed by the `m₂` blocks and columns indexed by
`1, ..., m₁` (an `m₂ × m₁` row-major array
`M_display X b a = X (pts (b * m₁ + a)).1 (pts (b * m₁ + a)).2`), which has transposed shape
`3 × 2 ≠ 2 × 3` when `(m₁, m₂) = (2, 3)` and disagrees with both `maskOp pts X` and eq.
`\label{eq11}` (`vec(M(X)) = Pᵀ *ᵥ vec(X)`) even when `m₁ = m₂ = 2`. -/
theorem definition1_display_counterexample :
    let pts : Fin (2 * 2) → Fin 2 × Fin 2 := finProdFinEquiv.symm
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    let M_display : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun b a ↦ X (pts (Matrix.maskIndexEquiv 2 2 (b, a))).1
        (pts (Matrix.maskIndexEquiv 2 2 (b, a))).2
    M_display ≠ maskOp pts X ∧
      (M_display.vec ∘ (Matrix.maskIndexEquiv 2 2).symm) ≠
        (maskSelectorMatrix pts)ᵀ *ᵥ X.vec := by
  intro pts X M_display
  have hidx : Matrix.maskIndexEquiv 2 2 ((0 : Fin 2), (1 : Fin 2)) = ⟨1, by decide⟩ := rfl
  have hidx10 : Matrix.maskIndexEquiv 2 2 ((1 : Fin 2), (0 : Fin 2)) = ⟨2, by decide⟩ := rfl
  have hpt : pts ⟨1, by decide⟩ = (0, 1) := by decide
  have hpt2 : pts ⟨2, by decide⟩ = (1, 0) := by decide
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp only [M_display, maskOp_apply, of_apply] at h01
    rw [hidx, hidx10, hpt, hpt2] at h01
    simp [X] at h01
  · intro h
    rw [← vec_maskOp_eq_transpose_mulVec] at h
    have h1 := congrFun h ⟨1, by decide⟩
    have hsymm : (Matrix.maskIndexEquiv 2 2).symm ⟨1, by decide⟩ = (0, 1) := by decide
    simp only [Function.comp_apply, Matrix.vec] at h1
    rw [hsymm] at h1
    simp only [M_display, of_apply, maskOp_apply] at h1
    rw [hidx10, hidx, hpt2, hpt] at h1
    simp [X] at h1

/-- General oblique mask-interpolation operator `Â = 𝒰((M ∘ₗ 𝒰)⁻¹ (M A))`
(eqs. `\label{eq:eq139}` and `\label{eq116}`). -/
noncomputable def obliqueMaskProjector
    (M : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] Matrix (Fin m₁) (Fin m₂) ℝ)
    (U : Matrix (Fin m₁) (Fin m₂) ℝ →ₗ[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  U (Function.invFun (M.comp U) (M A))

/-- Definitional expansion of `obliqueMaskProjector`. -/
theorem obliqueMaskProjector_def
    (M : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] Matrix (Fin m₁) (Fin m₂) ℝ)
    (U : Matrix (Fin m₁) (Fin m₂) ℝ →ₗ[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    obliqueMaskProjector M U A = U (Function.invFun (M.comp U) (M A)) := rfl

/-- **Consistency condition** (eq. `\label{eq:eq139}`): whenever `M ∘ₗ U` is bijective,
`M(Â) = M(A)` for every `A`. -/
theorem maskOp_obliqueMaskProjector
    (M : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] Matrix (Fin m₁) (Fin m₂) ℝ)
    (U : Matrix (Fin m₁) (Fin m₂) ℝ →ₗ[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ)
    (hInv : Function.Bijective (M.comp U)) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    M (obliqueMaskProjector M U A) = M A := by
  rw [obliqueMaskProjector_def]
  change (M.comp U) (Function.invFun (M.comp U) (M A)) = M A
  exact Function.rightInverse_invFun hInv.surjective (M A)

/-- **Subspace reproduction** (eq. `\label{eq116}`): whenever `M ∘ₗ U` is bijective,
`obliqueMaskProjector M U (U c) = U c` for every `c`. -/
theorem obliqueMaskProjector_synthesis
    (M : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] Matrix (Fin m₁) (Fin m₂) ℝ)
    (U : Matrix (Fin m₁) (Fin m₂) ℝ →ₗ[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ)
    (hInv : Function.Bijective (M.comp U)) (c : Matrix (Fin m₁) (Fin m₂) ℝ) :
    obliqueMaskProjector M U (U c) = U c := by
  rw [obliqueMaskProjector_def]
  change U (Function.invFun (M.comp U) ((M.comp U) c)) = U c
  rw [Function.leftInverse_invFun hInv.injective c]

end MatrixMasking

/-! ### 3. Order-3 Modal Decomposition and Bilinear Mode Contraction -/

section TensorModalAndBilinear

variable {m₁ m₂ n₁ n₂ r₁ r₂ L₁ L₂ L₃ : ℕ}

/-- Order-3 tensor modal-rank decomposition
`T(i, j, k) = ∑ l₁, ∑ l₂, ∑ l₃, σ l₁ l₂ l₃ * u₁ l₁ i * u₂ l₂ j * u₃ l₃ k`
(Section 2.1, eq. `\label{eq12}`). -/
def orderThreeModalTensor (σ : Fin L₁ → Fin L₂ → Fin L₃ → ℝ)
    (u₁ : Fin L₁ → Fin n₁ → ℝ) (u₂ : Fin L₂ → Fin n₂ → ℝ) (u₃ : Fin L₃ → Fin r₁ → ℝ)
    (i : Fin n₁) (j : Fin n₂) (k : Fin r₁) : ℝ :=
  ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₃ : Fin L₃, σ l₁ l₂ l₃ * u₁ l₁ i * u₂ l₂ j * u₃ l₃ k

/-- Definitional expansion of `orderThreeModalTensor`. -/
theorem orderThreeModalTensor_def (σ : Fin L₁ → Fin L₂ → Fin L₃ → ℝ)
    (u₁ : Fin L₁ → Fin n₁ → ℝ) (u₂ : Fin L₂ → Fin n₂ → ℝ) (u₃ : Fin L₃ → Fin r₁ → ℝ)
    (i : Fin n₁) (j : Fin n₂) (k : Fin r₁) :
    orderThreeModalTensor σ u₁ u₂ u₃ i j k =
      ∑ l₁ : Fin L₁, ∑ l₂ : Fin L₂, ∑ l₃ : Fin L₃,
        σ l₁ l₂ l₃ * u₁ l₁ i * u₂ l₂ j * u₃ l₃ k := rfl

/-- Time-slice representation of `orderThreeModalTensor` as a two-mode tensor synthesis
`U₁ * C(k) * U₂ᵀ` where `C(k)_{l₁, l₂} = ∑ l₃, σ_{l₁, l₂, l₃} u₃^{(l₃)}_k`
(Section 2.1, eq. `\label{eq12}`). -/
theorem orderThreeModalTensor_slice_eq (σ : Fin L₁ → Fin L₂ → Fin L₃ → ℝ)
    (U₁ : Matrix (Fin n₁) (Fin L₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin L₂) ℝ)
    (U₃ : Matrix (Fin r₁) (Fin L₃) ℝ) (k : Fin r₁) :
    Matrix.of (fun i j ↦ orderThreeModalTensor σ U₁.col U₂.col U₃.col i j k) =
      Matrix.tensorSynthesisOp U₁ U₂
        (Matrix.of fun l₁ l₂ ↦ ∑ l₃ : Fin L₃, σ l₁ l₂ l₃ * U₃ k l₃) := by
  ext i j
  rw [of_apply, orderThreeModalTensor_def, Matrix.tensorSynthesisOp_def]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, col_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
    Finset.sum_congr rfl fun l₃ _ ↦ ?_
  ring

/-- Tensor-basis synthesis operator
`𝒰(X) = ∑ i, ∑ j, ⟨X, e₁^{(i)} ⊗ e₂^{(j)}⟩_F • (u₁^{(i)} ⊗ u₂^{(j)})`
(Section 2.1, eq. `\label{eq13}`). -/
def tensorPodSynthesisOp (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  ∑ i : Fin m₁, ∑ j : Fin m₂,
    Matrix.matFrobeniusInner X (vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))) •
      vecMulVec (U₁ᵀ i) (U₂ᵀ j)

/-- Definitional expansion of `tensorPodSynthesisOp`. -/
theorem tensorPodSynthesisOp_def (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    tensorPodSynthesisOp U₁ U₂ X = ∑ i : Fin m₁, ∑ j : Fin m₂,
      Matrix.matFrobeniusInner X (vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))) •
        vecMulVec (U₁ᵀ i) (U₂ᵀ j) := rfl

/-- Two-mode bilinear tensor contraction operator
`T(X) = ∑ i, ∑ j, ⟨X, v₁^{(i)} ⊗ v₂^{(j)}⟩_F • (u₁^{(i)} ⊗ u₂^{(j)})`
(Lemma 1). -/
def bilinearModeOp (U₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (V₁ : Matrix (Fin m₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r₂) ℝ) (V₂ : Matrix (Fin m₂) (Fin r₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.tensorBilinearOp U₁ V₁ U₂ V₂ X

/-- Definitional expansion of `bilinearModeOp`. -/
theorem bilinearModeOp_def (U₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (V₁ : Matrix (Fin m₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r₂) ℝ) (V₂ : Matrix (Fin m₂) (Fin r₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    bilinearModeOp U₁ V₁ U₂ V₂ X = Matrix.tensorBilinearOp U₁ V₁ U₂ V₂ X := rfl

/-- **Repaired Lemma 1**: for arbitrary mode matrices
`U₁ ∈ ℝ^{n₁ × r₁}`, `V₁ ∈ ℝ^{m₁ × r₁}`, `U₂ ∈ ℝ^{n₂ × r₂}`, `V₂ ∈ ℝ^{m₂ × r₂}` and
`X ∈ ℝ^{m₁ × m₂}`,
`bilinearModeOp U₁ V₁ U₂ V₂ X = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ`. -/
theorem bilinearModeOp_eq_mul (U₁ : Matrix (Fin n₁) (Fin r₁) ℝ) (V₁ : Matrix (Fin m₁) (Fin r₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin r₂) ℝ) (V₂ : Matrix (Fin m₂) (Fin r₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    bilinearModeOp U₁ V₁ U₂ V₂ X = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ :=
  Matrix.tensorBilinearOp_eq_mul U₁ V₁ U₂ V₂ X

/-- **Formal counterexample disproving the literal un-transposed formula in Lemma 1**: on `Fin 2
× Fin 2` with orthonormal basis matrices `U₁ = U₂ = V₁ = I₂`
and `V₂ = !![0, 1; 1, 0]` (a reflection/permutation matrix with orthonormal columns) and
`X = !![1, 2; 3, 4]`, the true contraction `T(X) = X * V₂` has `(0, 0)` entry `2`, whereas
`U₁ * V₂ * X * V₁ᵀ * U₂ᵀ = V₂ * X` has `(0, 0)` entry `3 ≠ 2` (and when `m₁ ≠ m₂`,
`V₂ * X` is not even conformable). -/
theorem lemma1_unrepaired_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)
    (U₁ᵀ * U₁ = 1 ∧ U₂ᵀ * U₂ = 1 ∧ V₁ᵀ * V₁ = 1 ∧ V₂ᵀ * V₂ = 1) ∧
      bilinearModeOp U₁ V₁ U₂ V₂ X ≠ U₁ * V₂ * X * V₁ᵀ * U₂ᵀ := by
  intro U₁ U₂ V₁ V₂ X
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [U₁]
  · simp [U₂]
  · simp [V₁]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V₂, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [bilinearModeOp_eq_mul] at h00
    simp [U₁, U₂, V₁, V₂, X, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **Corollary 1** (`\label{thm:thm1}`, eq. `\label{eq321}`): the tensor synthesis operator of
eq. `\label{eq13}` reduces to two-sided matrix multiplication `𝒰(X) = U₁ * X * U₂ᵀ`. -/
theorem tensorPodSynthesisOp_eq_mul (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    tensorPodSynthesisOp U₁ U₂ X = U₁ * X * U₂ᵀ := by
  classical
  have h := bilinearModeOp_eq_mul U₁ (1 : Matrix (Fin m₁) (Fin m₁) ℝ)
    U₂ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) X
  rw [transpose_one, Matrix.mul_one, Matrix.mul_one] at h
  rw [tensorPodSynthesisOp_def, ← h, bilinearModeOp_def, Matrix.tensorBilinearOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Matrix.matFrobeniusInner_apply, vecMulVec_apply, transpose_one, Matrix.one_apply,
    Pi.single_apply, eq_comm]

/-- **Lemma 2** (`\label{lem:lem41}`, eq. `\label{eq27}`): applying the masking operator `M` to
`𝒰(X) = U₁ * X * U₂ᵀ` yields the vectorized Khatri–Rao representation
`vec(M(U₁ * X * U₂ᵀ)) = ((P₂ * U₂)ᵀ ⊙ₖᵣ (P₁ * U₁)ᵀ)ᵀ *ᵥ vec(X)`. -/
theorem vec_maskOp_tensorPodSynthesisOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    let P₁ := (rowSelectorMatrix pts).submatrix finProdFinEquiv id
    let P₂ := (colSelectorMatrix pts).submatrix finProdFinEquiv id
    Matrix.maskVec (maskOp pts (tensorPodSynthesisOp U₁ U₂ X)) =
      ((P₂ * U₂)ᵀ ⊙ₖᵣ (P₁ * U₁)ᵀ)ᵀ *ᵥ X.vec := by
  dsimp only
  rw [maskOp_def, tensorPodSynthesisOp_eq_mul, ← Matrix.tensorSynthesisOp_def]
  have h1 : (Matrix.deimSelectionMatrix fun kl : Fin m₁ × Fin m₂ ↦
      (pts (finProdFinEquiv kl)).1)ᵀ =
      (rowSelectorMatrix pts).submatrix finProdFinEquiv id := by
    ext kl i; simp
  have h2 : (Matrix.deimSelectionMatrix fun kl : Fin m₁ × Fin m₂ ↦
      (pts (finProdFinEquiv kl)).2)ᵀ =
      (colSelectorMatrix pts).submatrix finProdFinEquiv id := by
    ext kl j; simp
  simpa only [h1, h2] using Matrix.maskVec_matrixMask_tensorSynthesisOp pts U₁ U₂ X

/-- Square `(m₁ * m₂) × (m₁ * m₂)` Khatri–Rao operator matrix
`M_u = ((P₂ * U₂)ᵀ ⊙ₖᵣ (P₁ * U₁)ᵀ)ᵀ` reindexed to `Fin (m₁ * m₂)` (Lemma 3).
-/
def maskedSynthesisMatrix (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) ℝ :=
  let P₁ := (rowSelectorMatrix pts).submatrix finProdFinEquiv id
  let P₂ := (colSelectorMatrix pts).submatrix finProdFinEquiv id
  (((P₂ * U₂)ᵀ ⊙ₖᵣ (P₁ * U₁)ᵀ)ᵀ).submatrix
    finProdFinEquiv.symm (Matrix.maskIndexEquiv m₁ m₂).symm

/-- Definitional expansion of `maskedSynthesisMatrix`. -/
theorem maskedSynthesisMatrix_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    maskedSynthesisMatrix pts U₁ U₂ =
      ((((colSelectorMatrix pts).submatrix finProdFinEquiv id * U₂)ᵀ ⊙ₖᵣ
        ((rowSelectorMatrix pts).submatrix finProdFinEquiv id * U₁)ᵀ)ᵀ).submatrix
        finProdFinEquiv.symm (Matrix.maskIndexEquiv m₁ m₂).symm := rfl

/-- Entrywise evaluation of `maskedSynthesisMatrix`. -/
@[simp, grind =]
theorem maskedSynthesisMatrix_apply (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (a b : Fin (m₁ * m₂)) :
    maskedSynthesisMatrix pts U₁ U₂ a b =
      U₂ (pts (finProdFinEquiv (finProdFinEquiv.symm a))).2
        ((Matrix.maskIndexEquiv m₁ m₂).symm b).1 *
      U₁ (pts (finProdFinEquiv (finProdFinEquiv.symm a))).1
        ((Matrix.maskIndexEquiv m₁ m₂).symm b).2 := by
  simp [maskedSynthesisMatrix_def, Matrix.mul_apply]

/-- Forward vectorized action of `maskedSynthesisMatrix` on column-stacked `Fin (m₁ * m₂)` vectors
(Lemma 2). -/
theorem vec_maskOp_tensorPodSynthesisOp_eq (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    ((maskOp pts (tensorPodSynthesisOp U₁ U₂ X)).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      maskedSynthesisMatrix pts U₁ U₂ *ᵥ (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  ext s
  have hcongr := congrFun (vec_maskOp_tensorPodSynthesisOp pts U₁ U₂ X) (finProdFinEquiv.symm s)
  rw [Matrix.maskVec_def, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    at hcongr
  simp only [maskedSynthesisMatrix_def, Function.comp_apply, mulVec, dotProduct, submatrix_apply]
  rw [hcongr, mulVec, dotProduct]
  refine (Fintype.sum_equiv (Matrix.maskIndexEquiv m₁ m₂).symm
    (fun b : Fin (m₁ * m₂) ↦
      ((((colSelectorMatrix pts).submatrix finProdFinEquiv id * U₂)ᵀ ⊙ₖᵣ
        ((rowSelectorMatrix pts).submatrix finProdFinEquiv id * U₁)ᵀ)ᵀ)
        (finProdFinEquiv.symm s) ((Matrix.maskIndexEquiv m₁ m₂).symm b) *
      X.vec ((Matrix.maskIndexEquiv m₁ m₂).symm b))
    (fun lk : Fin m₂ × Fin m₁ ↦
      ((((colSelectorMatrix pts).submatrix finProdFinEquiv id * U₂)ᵀ ⊙ₖᵣ
        ((rowSelectorMatrix pts).submatrix finProdFinEquiv id * U₁)ᵀ)ᵀ)
        (finProdFinEquiv.symm s) lk * X.vec lk)
    fun _ ↦ rfl).symm

/-- Explicit inverse operator `(M 𝒰)⁻¹` mapping `Y : Matrix (Fin m₁) (Fin m₂) ℝ` to
`vec_{m₁ m₂}⁻¹(M_u⁻¹ *ᵥ vec(Y))` where `M_u = maskedSynthesisMatrix pts U₁ U₂`
(Lemma 3). -/
noncomputable def invMaskSynthesisOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (Y : Matrix (Fin m₁) (Fin m₂) ℝ) : Matrix (Fin m₁) (Fin m₂) ℝ :=
  vecUnstack m₁ m₂
    ((maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
      (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm))

/-- Definitional expansion of `invMaskSynthesisOp`. -/
theorem invMaskSynthesisOp_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (Y : Matrix (Fin m₁) (Fin m₂) ℝ) :
    invMaskSynthesisOp pts U₁ U₂ Y =
      vecUnstack m₁ m₂
        ((maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
          (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm)) := rfl

/-- Left-inverse property of `invMaskSynthesisOp` for
`X ↦ maskOp pts (tensorPodSynthesisOp U₁ U₂ X)` whenever `maskedSynthesisMatrix pts U₁ U₂` is
invertible. -/
theorem invMaskSynthesisOp_maskOp_tensorPodSynthesisOp
    (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hInv : IsUnit (maskedSynthesisMatrix pts U₁ U₂)) (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    invMaskSynthesisOp pts U₁ U₂ (maskOp pts (tensorPodSynthesisOp U₁ U₂ X)) = X := by
  let M_u := maskedSynthesisMatrix pts U₁ U₂
  rw [invMaskSynthesisOp_def, vec_maskOp_tensorPodSynthesisOp_eq]
  change vecUnstack m₁ m₂ (M_u⁻¹ *ᵥ (M_u *ᵥ (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm))) = X
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul M_u ((Matrix.isUnit_iff_isUnit_det M_u).mp hInv),
    one_mulVec, vecUnstack_vec]

/-- Right-inverse property of `invMaskSynthesisOp` for
`X ↦ maskOp pts (tensorPodSynthesisOp U₁ U₂ X)` whenever `maskedSynthesisMatrix pts U₁ U₂` is
invertible. -/
theorem maskOp_tensorPodSynthesisOp_invMaskSynthesisOp
    (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hInv : IsUnit (maskedSynthesisMatrix pts U₁ U₂)) (Y : Matrix (Fin m₁) (Fin m₂) ℝ) :
    maskOp pts (tensorPodSynthesisOp U₁ U₂ (invMaskSynthesisOp pts U₁ U₂ Y)) = Y := by
  let M_u := maskedSynthesisMatrix pts U₁ U₂
  let y_vec : Fin (m₁ * m₂) → ℝ := Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm
  have hvec :
      ((maskOp pts (tensorPodSynthesisOp U₁ U₂ (invMaskSynthesisOp pts U₁ U₂ Y))).vec ∘
        (Matrix.maskIndexEquiv m₁ m₂).symm) = y_vec := by
    rw [vec_maskOp_tensorPodSynthesisOp_eq, invMaskSynthesisOp_def]
    change M_u *ᵥ ((vecUnstack m₁ m₂ (M_u⁻¹ *ᵥ y_vec)).vec ∘
      (Matrix.maskIndexEquiv m₁ m₂).symm) = y_vec
    rw [vec_vecUnstack, mulVec_mulVec,
      Matrix.mul_nonsing_inv M_u ((Matrix.isUnit_iff_isUnit_det M_u).mp hInv), one_mulVec]
  ext a b
  have hpt := congrFun hvec (Matrix.maskIndexEquiv m₁ m₂ (b, a))
  simp only [Function.comp_apply, Matrix.vec, Equiv.symm_apply_apply, y_vec] at hpt
  exact hpt

/-- **Lemma 3** (`\label{lem:lem42}`, operator form): for every `Y : Matrix (Fin m₁) (Fin m₂) ℝ`,
`vec((M 𝒰)⁻¹ Y) = (((P₂ U₂)ᵀ ⊙ₖᵣ (P₁ U₁)ᵀ)ᵀ)⁻¹ *ᵥ vec(Y)`. -/
theorem vec_invMaskSynthesisOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (Y : Matrix (Fin m₁) (Fin m₂) ℝ) :
    ((invMaskSynthesisOp pts U₁ U₂ Y).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      (maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
        (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  rw [invMaskSynthesisOp_def, vec_vecUnstack]

/-- **Lemma 3** (`\label{lem:lem42}`, relational form): whenever
`M_u = maskedSynthesisMatrix pts U₁ U₂` is invertible (`IsUnit M_u`), if
`M(U₁ * X * U₂ᵀ) = Y`, then `vec(X) = M_u⁻¹ *ᵥ vec(Y)`. -/
theorem vec_inv_maskOp_tensorPodSynthesisOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hInv : IsUnit (maskedSynthesisMatrix pts U₁ U₂))
    (X Y : Matrix (Fin m₁) (Fin m₂) ℝ)
    (hXY : maskOp pts (tensorPodSynthesisOp U₁ U₂ X) = Y) :
    (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      (maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
        (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  have hinv : invMaskSynthesisOp pts U₁ U₂ Y = X := by
    rw [← hXY, invMaskSynthesisOp_maskOp_tensorPodSynthesisOp pts hInv X]
  rw [← hinv, vec_invMaskSynthesisOp]

end TensorModalAndBilinear

end Papers.arxiv_2410_21770
