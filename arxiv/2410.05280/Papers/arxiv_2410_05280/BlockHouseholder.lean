module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Brooks, "Sampling Spiked Wishart
   Eigenvalues", arXiv:2410.05280 (v1), https://arxiv.org/abs/2410.05280v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05280.Householder
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Matrix Product Measures and Block-Embedded Householder Pushforwards

This module formalizes the product-measure infrastructure on matrices and block-embedded
Householder transformations used in the inductive $(k+1)$-diagonal reduction of Section 3
(`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 319–374) of Thomas G. Brooks,
*Sampling Spiked Wishart Eigenvalues*, `arXiv:2410.05280v1`:

1. **Product probability measures on matrices (`matrixPiMeasure`)**:
   * `matrixPiMeasure μ`: product measure on `Matrix (Fin m) (Fin n) ℝ` with independent entries
     `G r c ~ μ r c`, its characterization via `iIndepFun` and entrywise `HasLaw`, and its behavior
     under matrix transposition `Matrix.transpose`.
2. **Block-embedded Householder transformations**:
   * `extractTailVec` and `blockDiagOneTail`: embedding a $(d + 1) \times (d + 1)$ orthogonal matrix
     into the bottom-right corner of an $N \times N$ orthogonal matrix $\begin{bmatrix} I & 0 \\
     0 & Q \end{bmatrix} \in O(N)$.
   * `map_pivot_tail_householder_pi`: unified product-measure pushforward theorem for a block-tail
     Householder alignment pivoting on row/column $p$ from tail index $t$, simultaneously showing
     that the pivot tail transforms to $(\sigma_0 \chi_{N-t}, 0, \dots, 0)$ while independent
     isotropic Gaussian and already-zeroed rows/columns preserve their joint product law.

## Main declarations

* `Papers.arxiv_2410_05280.matrixPiMeasure`,
  `Papers.arxiv_2410_05280.hasLaw_matrixPiMeasure_iff`,
  `Papers.arxiv_2410_05280.map_transpose_matrixPiMeasure`: product measure on matrices, entrywise
  independence equivalence, and transposition law.
* `Papers.arxiv_2410_05280.extractTailVec`, `Papers.arxiv_2410_05280.blockDiagOneTail`,
  `Papers.arxiv_2410_05280.blockDiagOneTail_mem_orthogonalGroup`: block-embedded tail orthogonal
  transformations.
* `Papers.arxiv_2410_05280.map_vecMul_blockDiagOneTail_householderAlign_self`,
  `Papers.arxiv_2410_05280.map_pivot_tail_householder_pi`: product-measure pushforward under
  self-aligned and row-coupled block-tail Householder reflections.

## Source correspondence

* `sampling_spiked_wishart_eigenvalues.tex` (`arXiv:2410.05280v1`):
  * Section `Sampling eigenvalues of the k spiked Wishart`
    (`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 321–350):
    `blockDiagOneTail`, `map_vecMul_blockDiagOneTail_of_tail_dirac`,
    `map_vecMul_blockDiagOneTail_of_tail_gaussian`,
    `map_vecMul_blockDiagOneTail_householderAlign_self`, `map_pivot_tail_householder_pi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2410_05280

/-! ### 1. Product measures on matrices and entrywise independence -/

section MatrixPiMeasure

variable {m n : ℕ}

/-- The product measure on `Matrix (Fin m) (Fin n) ℝ` (`= Fin m → Fin n → ℝ`) with independent
entries `(r, c)` distributed according to `μ r c`. -/
def matrixPiMeasure (μ : Fin m → Fin n → Measure ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  Measure.pi fun r : Fin m ↦ Measure.pi fun c : Fin n ↦ μ r c

theorem matrixPiMeasure_def (μ : Fin m → Fin n → Measure ℝ) :
    matrixPiMeasure μ = Measure.pi fun r : Fin m ↦ Measure.pi fun c : Fin n ↦ μ r c := rfl

instance isProbabilityMeasure_matrixPiMeasure (μ : Fin m → Fin n → Measure ℝ)
    [∀ r c, IsProbabilityMeasure (μ r c)] :
    IsProbabilityMeasure (matrixPiMeasure μ) := by
  let _ : ∀ r, IsProbabilityMeasure (Measure.pi fun c ↦ μ r c) :=
    fun r ↦ Measure.pi.instIsProbabilityMeasure (μ r)
  exact Measure.pi.instIsProbabilityMeasure (fun r ↦ Measure.pi fun c ↦ μ r c)

/-- Measurable equivalence between uncurried entry arrays `(Fin m × Fin n) → ℝ` and matrices
`Matrix (Fin m) (Fin n) ℝ`. -/
def uncurryMatrixEquiv (m n : ℕ) :
    ((Fin m × Fin n) → ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin m) × Fin n ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm).trans
    (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin n) ↦ ℝ))

@[simp]
theorem uncurryMatrixEquiv_apply (f : (Fin m × Fin n) → ℝ) (r : Fin m) (c : Fin n) :
    uncurryMatrixEquiv m n f r c = f (r, c) := rfl

@[simp]
theorem uncurryMatrixEquiv_symm_apply (G : Matrix (Fin m) (Fin n) ℝ) (idx : Fin m × Fin n) :
    (uncurryMatrixEquiv m n).symm G idx = G idx.1 idx.2 := rfl

/-- `uncurryMatrixEquiv m n` is measure-preserving from `Measure.pi (fun idx ↦ μ idx.1 idx.2)` to
`matrixPiMeasure μ`. -/
theorem measurePreserving_uncurryMatrixEquiv (μ : Fin m → Fin n → Measure ℝ)
    [∀ r c, SigmaFinite (μ r c)] :
    MeasurePreserving (uncurryMatrixEquiv m n)
      (Measure.pi fun idx : Fin m × Fin n ↦ μ idx.1 idx.2) (matrixPiMeasure μ) := by
  unfold uncurryMatrixEquiv matrixPiMeasure
  exact (measurePreserving_piCurry (fun (r : Fin m) (c : Fin n) ↦ μ r c)).comp
    (measurePreserving_piCongrLeft (fun p : (_ : Fin m) × Fin n ↦ μ p.1 p.2)
      (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm)

/-- A random matrix `G : Ω → Matrix (Fin m) (Fin n) ℝ` has law `matrixPiMeasure μ` (for probability
measures `μ r c`) if and only if all entries of `G` are mutually independent and each entry `G r c`
has law `μ r c`. -/
theorem hasLaw_matrixPiMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (μ : Fin m → Fin n → Measure ℝ)
    [∀ r c, IsProbabilityMeasure (μ r c)] :
    HasLaw G (matrixPiMeasure μ) P ↔
      iIndepFun (fun (idx : Fin m × Fin n) ω ↦ G ω idx.1 idx.2) P ∧
        ∀ r c, HasLaw (fun ω ↦ G ω r c) (μ r c) P := by
  have hmp := measurePreserving_uncurryMatrixEquiv μ
  have hpi_iff :
      HasLaw G (matrixPiMeasure μ) P ↔
        HasLaw (fun ω (idx : Fin m × Fin n) ↦ G ω idx.1 idx.2)
          (Measure.pi fun idx : Fin m × Fin n ↦ μ idx.1 idx.2) P := by
    constructor
    · intro hG
      have hsymm : MeasurePreserving (uncurryMatrixEquiv m n).symm
          (matrixPiMeasure μ) (Measure.pi fun idx : Fin m × Fin n ↦ μ idx.1 idx.2) :=
        hmp.symm (uncurryMatrixEquiv m n)
      exact (HasLaw.mk hsymm.measurable.aemeasurable hsymm.map_eq).fun_comp hG
    · intro hF
      exact (HasLaw.mk hmp.measurable.aemeasurable hmp.map_eq).fun_comp hF
  rw [hpi_iff]
  constructor
  · intro hF
    let _ : IsProbabilityMeasure P := hF.isProbabilityMeasure
    have hcoord : ∀ idx : Fin m × Fin n,
        HasLaw (fun ω ↦ G ω idx.1 idx.2) (μ idx.1 idx.2) P := fun idx ↦
      ((measurePreserving_eval (fun p : Fin m × Fin n ↦ μ p.1 p.2) idx).hasLaw).fun_comp hF
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hcoord).mpr hF, fun r c ↦ hcoord (r, c)⟩
  · rintro ⟨hindep, hcoord⟩
    exact hindep.hasLaw_pi fun idx ↦ hcoord idx.1 idx.2

/-- Transposing a matrix pushes `matrixPiMeasure μ` forward to
`matrixPiMeasure (fun c r ↦ μ r c)`. -/
theorem map_transpose_matrixPiMeasure (μ : Fin m → Fin n → Measure ℝ)
    [∀ r c, SigmaFinite (μ r c)] :
    (matrixPiMeasure μ).map Matrix.transpose = matrixPiMeasure (fun c r ↦ μ r c) := by
  have hmp1 := (measurePreserving_uncurryMatrixEquiv μ).symm (uncurryMatrixEquiv m n)
  have hmp2 := measurePreserving_piCongrLeft (fun idx : Fin n × Fin m ↦ μ idx.2 idx.1)
    (Equiv.prodComm (Fin m) (Fin n))
  have hmp3 := measurePreserving_uncurryMatrixEquiv (fun c r ↦ μ r c)
  have hcomp := (hmp3.comp hmp2).comp hmp1
  have hfun : (uncurryMatrixEquiv n m ∘
      MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin m ↦ ℝ) (Equiv.prodComm (Fin m) (Fin n)) ∘
      (uncurryMatrixEquiv m n).symm) = (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → _) := by
    funext G
    ext c r
    rfl
  rw [← hfun]
  exact hcomp.map_eq

end MatrixPiMeasure

/-! ### 2. Block-embedded tail orthogonal transformations and product-measure pushforward -/

section BlockTailHouseholder

variable {N t : ℕ}

/-- Extract the tail subvector of `v : Fin N → ℝ` starting at index `t < N`, indexed by
`Fin ((N - 1 - t) + 1)`. -/
def extractTailVec (ht : t < N) (v : Fin N → ℝ) : Fin ((N - 1 - t) + 1) → ℝ :=
  fun a ↦ v ⟨t + a.val, by omega⟩

@[simp]
theorem extractTailVec_apply (ht : t < N) (v : Fin N → ℝ) (a : Fin ((N - 1 - t) + 1)) :
    extractTailVec ht v a = v ⟨t + a.val, by omega⟩ := rfl

@[simp]
theorem extractTailVec_zero (ht : t < N) :
    extractTailVec ht (0 : Fin N → ℝ) = 0 := rfl

@[fun_prop]
theorem measurable_extractTailVec (ht : t < N) :
    Measurable (extractTailVec ht) :=
  measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (⟨t + a.val, by omega⟩ : Fin N)

/-- Equivalence between `Fin ((N - 1 - t) + 1)` and the tail subtype `{j : Fin N // t ≤ j.val}`. -/
def tailFinEquiv (ht : t < N) : Fin ((N - 1 - t) + 1) ≃ {j : Fin N // t ≤ j.val} where
  toFun a := ⟨⟨t + a.val, by omega⟩, by dsimp; omega⟩
  invFun j := ⟨j.1.val - t, by have := j.1.isLt; have := j.2; omega⟩
  left_inv a := Fin.ext (by dsimp; omega)
  right_inv j := Subtype.ext (Fin.ext (by dsimp; have := j.2; omega))

/-- Embed a `(N - t) × (N - t)` matrix `Q` into the bottom-right block of an `N × N` matrix
$\begin{bmatrix} I_t & 0 \\ 0 & Q \end{bmatrix}$. -/
def blockDiagOneTail (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hi : t ≤ i.val then
      if hj : t ≤ j.val then
        Q ⟨i.val - t, by omega⟩ ⟨j.val - t, by omega⟩
      else 0
    else if i = j then 1 else 0

@[simp]
theorem blockDiagOneTail_one (ht : t < N) :
    blockDiagOneTail ht
      (1 : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) = 1 := by
  ext i j
  simp only [blockDiagOneTail, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : t ≤ i.val <;> by_cases hj : t ≤ j.val
  · have hiff : (⟨i.val - t, by omega⟩ : Fin ((N - 1 - t) + 1)) =
        ⟨j.val - t, by omega⟩ ↔ i = j := by
      constructor
      · intro h
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · rintro rfl; rfl
    simp [hi, hj, hiff]
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hne]
  · simp [hi]

@[simp]
theorem blockDiagOneTail_transpose (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) :
    (blockDiagOneTail ht Q)ᵀ = blockDiagOneTail ht Qᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiagOneTail, Matrix.of_apply]
  by_cases hi : t ≤ i.val <;> by_cases hj : t ≤ j.val
  · simp [hi, hj]
  · have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hj, hne]
  · simp [hi, hj, eq_comm]

/-- Right action `v ᵥ* blockDiagOneTail ht Q` on prefix indices `j.val < t` fixes `v j`. -/
theorem vecMul_blockDiagOneTail_of_lt (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ)
    (v : Fin N → ℝ) {j : Fin N} (hj : ¬ t ≤ j.val) :
    (v ᵥ* blockDiagOneTail ht Q) j = v j := by
  simp only [Matrix.vecMul, dotProduct, blockDiagOneTail, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro i _ hij
    by_cases hi : t ≤ i.val
    · simp [hi, hj]
    · simp [hi, hij]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Right action `v ᵥ* blockDiagOneTail ht Q` on tail indices `t ≤ j.val` acts by `Q` on
`extractTailVec ht v`. -/
theorem vecMul_blockDiagOneTail_of_le (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ)
    (v : Fin N → ℝ) {j : Fin N} (hj : t ≤ j.val) :
    (v ᵥ* blockDiagOneTail ht Q) j =
      (extractTailVec ht v ᵥ* Q) ⟨j.val - t, by omega⟩ := by
  simp only [Matrix.vecMul, dotProduct, blockDiagOneTail, Matrix.of_apply, extractTailVec]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin N ↦ t ≤ i.val))
    (Finset.subset_univ _)]
  · refine Finset.sum_nbij (fun i : Fin N ↦ (⟨i.val - t, by omega⟩ : Fin ((N - 1 - t) + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun a _ ↦ ⟨⟨t + a.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi ↦ ?_)
    have hi' : t ≤ i.val := (Finset.mem_filter.mp hi).2
    simp only [hi', hj, dite_true]
    congr 2
    exact Fin.ext (by dsimp; omega)
  · intro i _ hi
    have hi' : ¬ t ≤ i.val := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : i ≠ j := fun h ↦ hi' (h ▸ hj)
    simp [hi', hne]

/-- Extracting the tail of `v ᵥ* blockDiagOneTail ht Q` gives `extractTailVec ht v ᵥ* Q`. -/
@[simp]
theorem extractTailVec_vecMul_blockDiagOneTail (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) (v : Fin N → ℝ) :
    extractTailVec ht (v ᵥ* blockDiagOneTail ht Q) = extractTailVec ht v ᵥ* Q := by
  ext a
  rw [extractTailVec_apply,
    vecMul_blockDiagOneTail_of_le ht Q v (by dsimp; omega : t ≤ (⟨t + a.val, _⟩ : Fin N).val)]
  congr 1
  exact Fin.ext (by dsimp; omega)

/-- Multiplicativity of `blockDiagOneTail`:
`blockDiagOneTail ht Q₁ * blockDiagOneTail ht Q₂ = blockDiagOneTail ht (Q₁ * Q₂)`. -/
@[simp]
theorem blockDiagOneTail_mul (ht : t < N)
    (Q₁ Q₂ : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) :
    blockDiagOneTail ht Q₁ * blockDiagOneTail ht Q₂ = blockDiagOneTail ht (Q₁ * Q₂) := by
  ext i j
  change ((blockDiagOneTail ht Q₁ i) ᵥ* blockDiagOneTail ht Q₂) j =
    blockDiagOneTail ht (Q₁ * Q₂) i j
  by_cases hj : t ≤ j.val
  · rw [vecMul_blockDiagOneTail_of_le ht Q₂ _ hj]
    by_cases hi : t ≤ i.val
    · have hex : extractTailVec ht (blockDiagOneTail ht Q₁ i) =
          Q₁ ⟨i.val - t, by omega⟩ := by
        ext a
        simp only [extractTailVec_apply, blockDiagOneTail, Matrix.of_apply, hi,
          show t ≤ (⟨t + a.val, by omega⟩ : Fin N).val by dsimp; omega, dite_true]
        congr 1
        exact Fin.ext (by dsimp; omega)
      rw [hex]
      simp [blockDiagOneTail, hi, hj, Matrix.vecMul, Matrix.mul_apply, dotProduct]
    · have hex : extractTailVec ht (blockDiagOneTail ht Q₁ i) = 0 := by
        ext a
        have hne : i ≠ ⟨t + a.val, by omega⟩ := fun h ↦ hi (by rw [h]; dsimp; omega)
        simp [extractTailVec_apply, blockDiagOneTail, hi, hne]
      rw [hex, Matrix.zero_vecMul, Pi.zero_apply]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [blockDiagOneTail, hi, hne]
  · rw [vecMul_blockDiagOneTail_of_lt ht Q₂ _ hj]
    by_cases hi : t ≤ i.val
    · simp [blockDiagOneTail, hi, hj]
    · simp [blockDiagOneTail, hi]

/-- If `Q` is orthogonal, then `blockDiagOneTail ht Q` lies in
`Matrix.orthogonalGroup (Fin N) ℝ`. -/
theorem blockDiagOneTail_mem_orthogonalGroup (ht : t < N)
    {Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin ((N - 1 - t) + 1)) ℝ) :
    blockDiagOneTail ht Q ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, blockDiagOneTail_transpose,
    blockDiagOneTail_mul]
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hQ
  rw [hQ1, blockDiagOneTail_one]

/-- Measurability of `Q ↦ blockDiagOneTail ht Q`. -/
@[fun_prop]
theorem measurable_blockDiagOneTail (ht : t < N) :
    Measurable (blockDiagOneTail ht) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [blockDiagOneTail, Matrix.of_apply]
  split_ifs with hi hj
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

/-- Measurable equivalence splitting `Fin N → ℝ` into its tail `Fin ((N - 1 - t) + 1) → ℝ`
and its prefix `{j : Fin N // ¬ t ≤ j.val} → ℝ`. -/
def splitTailMeasurableEquiv (ht : t < N) :
    (Fin N → ℝ) ≃ᵐ (Fin ((N - 1 - t) + 1) → ℝ) × ({j : Fin N // ¬ t ≤ j.val} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (fun j : Fin N ↦ t ≤ j.val)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (tailFinEquiv ht)).symm
      (MeasurableEquiv.refl _))

@[simp]
theorem splitTailMeasurableEquiv_fst (ht : t < N) (v : Fin N → ℝ) :
    (splitTailMeasurableEquiv ht v).1 = extractTailVec ht v := rfl

@[simp]
theorem splitTailMeasurableEquiv_snd (ht : t < N) (v : Fin N → ℝ)
    (j : {j : Fin N // ¬ t ≤ j.val}) :
    (splitTailMeasurableEquiv ht v).2 j = v j.1 := rfl

/-- `splitTailMeasurableEquiv ht` is measure-preserving on any product measure `Measure.pi ν`. -/
theorem measurePreserving_splitTailMeasurableEquiv (ht : t < N)
    (ν : Fin N → Measure ℝ) [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (splitTailMeasurableEquiv ht) (Measure.pi ν)
      ((Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩).prod
        (Measure.pi fun j : {j : Fin N // ¬ t ≤ j.val} ↦ ν j.1)) := by
  unfold splitTailMeasurableEquiv
  have h1 := measurePreserving_piEquivPiSubtypeProd ν (fun j : Fin N ↦ t ≤ j.val)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (tailFinEquiv ht)).symm
      (Measure.pi fun j : {j : Fin N // t ≤ j.val} ↦ ν j.1)
      (Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩) :=
    (measurePreserving_piCongrLeft (fun j : {j : Fin N // t ≤ j.val} ↦ ν j.1)
      (tailFinEquiv ht)).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (tailFinEquiv ht))
  exact (h2.prod (MeasurePreserving.id _)).comp h1

/-- Under `splitTailMeasurableEquiv ht`, right-multiplying by `blockDiagOneTail ht Q` acts as
`w ↦ w ᵥ* Q` on the tail component and `id` on the prefix component. -/
theorem splitTailMeasurableEquiv_vecMul_blockDiagOneTail (ht : t < N)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) (v : Fin N → ℝ) :
    splitTailMeasurableEquiv ht (v ᵥ* blockDiagOneTail ht Q) =
      Prod.map (fun w ↦ w ᵥ* Q) id (splitTailMeasurableEquiv ht v) := by
  refine Prod.ext (extractTailVec_vecMul_blockDiagOneTail ht Q v) (funext fun j ↦ ?_)
  exact vecMul_blockDiagOneTail_of_lt ht Q v j.2

/-- If `ν j = Measure.dirac 0` for all `t ≤ j.val`, then right multiplication by
`blockDiagOneTail ht Q` preserves `Measure.pi ν` for any matrix `Q`. -/
theorem map_vecMul_blockDiagOneTail_of_tail_dirac (ht : t < N)
    (ν : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hdirac : ∀ j : Fin N, t ≤ j.val → ν j = Measure.dirac 0)
    (Q : Matrix (Fin ((N - 1 - t) + 1)) (Fin ((N - 1 - t) + 1)) ℝ) :
    (Measure.pi ν).map (fun v ↦ v ᵥ* blockDiagOneTail ht Q) = Measure.pi ν := by
  have hae : ∀ᵐ v ∂(Measure.pi ν), v ᵥ* blockDiagOneTail ht Q = v := by
    have hcoord : ∀ j : Fin N, t ≤ j.val → ∀ᵐ v ∂(Measure.pi ν), v j = 0 := fun j hj ↦ by
      have hlaw : HasLaw (fun v : Fin N → ℝ ↦ v j) (Measure.dirac 0) (Measure.pi ν) := by
        rw [← hdirac j hj]
        exact (measurePreserving_eval ν j).hasLaw
      exact (hlaw.ae_iff (by fun_prop : Measurable fun x : ℝ ↦ x = 0)).mpr (by simp)
    have hall : ∀ᵐ v ∂(Measure.pi ν), ∀ j : Fin N, t ≤ j.val → v j = 0 :=
      eventually_all.mpr fun j ↦ eventually_imp_distrib_left.mpr (hcoord j)
    filter_upwards [hall] with v hv
    have htail0 : extractTailVec ht v = 0 :=
      funext fun a ↦ hv ⟨t + a.val, by omega⟩ (by dsimp; omega)
    ext j
    by_cases hj : t ≤ j.val
    · rw [vecMul_blockDiagOneTail_of_le ht Q v hj, htail0, Matrix.zero_vecMul, Pi.zero_apply,
        hv j hj]
    · exact vecMul_blockDiagOneTail_of_lt ht Q v hj
  calc (Measure.pi ν).map (fun v ↦ v ᵥ* blockDiagOneTail ht Q)
      = (Measure.pi ν).map id := Measure.map_congr hae
    _ = Measure.pi ν := Measure.map_id

/-- If `ν j = gaussianReal 0 (gaussianVar σ)` for all `t ≤ j.val`, then right multiplication by
`blockDiagOneTail ht Q.1` preserves `Measure.pi ν` for any orthogonal matrix `Q`. -/
theorem map_vecMul_blockDiagOneTail_of_tail_gaussian (ht : t < N)
    (ν : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (σ : ℝ)
    (hgauss : ∀ j : Fin N, t ≤ j.val → ν j = gaussianReal 0 (gaussianVar σ))
    (Q : Matrix.orthogonalGroup (Fin ((N - 1 - t) + 1)) ℝ) :
    (Measure.pi ν).map (fun v ↦ v ᵥ* blockDiagOneTail ht Q.1) = Measure.pi ν := by
  let e := splitTailMeasurableEquiv ht
  have hmp := measurePreserving_splitTailMeasurableEquiv ht ν
  have htail_eq :
      (fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩) =
        fun _ ↦ gaussianReal 0 (gaussianVar σ) :=
    funext fun a ↦ hgauss ⟨t + a.val, by omega⟩ (by dsimp; omega)
  have htail_pres : MeasurePreserving (fun w : Fin ((N - 1 - t) + 1) → ℝ ↦ w ᵥ* Q.1)
      (Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩)
      (Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩) :=
    ⟨(continuous_id.matrix_vecMul continuous_const).measurable, by
      rw [htail_eq, map_vecMul_orthogonal_pi_gaussianReal σ Q]⟩
  have hcomp := (hmp.symm e).comp
    ((htail_pres.prod (MeasurePreserving.id
      (Measure.pi fun j : {j : Fin N // ¬ t ≤ j.val} ↦ ν j.1))).comp hmp)
  have hfun : (e.symm ∘ Prod.map (fun w ↦ w ᵥ* Q.1) id ∘ e) =
      (fun v : Fin N → ℝ ↦ v ᵥ* blockDiagOneTail ht Q.1) := by
    funext v
    change e.symm (Prod.map (fun w ↦ w ᵥ* Q.1) id (e v)) = v ᵥ* blockDiagOneTail ht Q.1
    rw [← splitTailMeasurableEquiv_vecMul_blockDiagOneTail ht Q.1 v,
      MeasurableEquiv.symm_apply_apply]
  rw [← hfun]
  exact hcomp.map_eq

/-- Pushing a probability measure `η` on `ℝ` forward by `r ↦ r • Pi.single 0 1` in
`Fin (d + 1) → ℝ` produces `Measure.pi (fun a ↦ if a = 0 then η else Measure.dirac 0)`. -/
theorem map_smul_single_zero_eq_pi {d : ℕ} (η : Measure ℝ) [IsProbabilityMeasure η] :
    η.map (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ)) =
      Measure.pi (fun a : Fin (d + 1) ↦ if a = 0 then η else Measure.dirac 0) := by
  let μ : Fin (d + 1) → Measure ℝ := fun a ↦ if a = 0 then η else Measure.dirac 0
  have : ∀ a, IsProbabilityMeasure (μ a) := fun a ↦ by
    dsimp [μ]; split_ifs <;> infer_instance
  have hf_meas : Measurable (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ)) :=
    (continuous_id.smul continuous_const).measurable
  refine (Measure.pi_eq (μ := μ) fun s hs ↦ ?_).symm
  rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
  simp only [μ, ite_true]
  by_cases hall : ∀ a : Fin (d + 1), a ≠ 0 → (0 : ℝ) ∈ s a
  · have hpre : (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ)) ⁻¹' Set.univ.pi s =
        s 0 := by
      ext r
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Pi.smul_apply,
        smul_eq_mul]
      refine ⟨fun h ↦ by simpa using h 0, fun hr a ↦ ?_⟩
      by_cases ha : a = 0
      · subst ha; simpa using hr
      · simpa [Pi.single_eq_of_ne ha] using hall a ha
    have hprod1 : ∏ x ∈ Finset.univ.erase 0,
        (if x = 0 then η else Measure.dirac 0) (s x) = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [ite_eq_right ha0, Measure.dirac_apply' _ (hs a), Set.indicator_of_mem (hall a ha0),
        Pi.one_apply]
    rw [hpre, hprod1, mul_one]
  · push Not at hall
    rcases hall with ⟨a₀, ha₀_ne, ha₀_notMem⟩
    have hpre : (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ)) ⁻¹' Set.univ.pi s =
        ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_empty_iff_false,
        iff_false, not_forall]
      refine ⟨a₀, ?_⟩
      simpa [Pi.single_eq_of_ne ha₀_ne] using ha₀_notMem
    have hprod0 : ∏ x ∈ Finset.univ.erase 0,
        (if x = 0 then η else Measure.dirac 0) (s x) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha₀_ne, Finset.mem_univ a₀⟩) ?_
      rw [ite_eq_right ha₀_ne, Measure.dirac_apply' _ (hs a₀), Set.indicator_of_notMem ha₀_notMem]
    rw [hpre, measure_empty, hprod0, mul_zero]

/-- On the pivot row (where `ν j = gaussianReal 0 (gaussianVar σ₀)` for all `t ≤ j.val` with
`0 < σ₀`), the self-aligned Householder transformation
`v ↦ v ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht v))` pushes `Measure.pi ν`
forward to `Measure.pi ν'`, where `ν' j = ν j` for `j.val < t`,
`ν' ⟨t, ht⟩ = chiMeasure ((N - t : ℕ) : ℝ) σ₀`, and `ν' j = Measure.dirac 0` for `t < j.val`. -/
theorem map_vecMul_blockDiagOneTail_householderAlign_self (ht : t < N)
    (ν : Fin N → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hgauss : ∀ j : Fin N, t ≤ j.val → ν j = gaussianReal 0 (gaussianVar σ₀)) :
    (Measure.pi ν).map
        (fun v ↦ v ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht v))) =
      Measure.pi (fun j : Fin N ↦
        if j.val < t then ν j
        else if j.val = t then chiMeasure ((N - t : ℕ) : ℝ) σ₀
        else Measure.dirac 0) := by
  let ν' : Fin N → Measure ℝ := fun j ↦
    if j.val < t then ν j
    else if j.val = t then chiMeasure ((N - t : ℕ) : ℝ) σ₀
    else Measure.dirac 0
  have : ∀ j, IsProbabilityMeasure (ν' j) := fun j ↦ by
    dsimp [ν']
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (N - t)) hσ₀
    · infer_instance
  let e := splitTailMeasurableEquiv ht
  have hmp := measurePreserving_splitTailMeasurableEquiv ht ν
  have hmp' := measurePreserving_splitTailMeasurableEquiv ht ν'
  have htail_eq :
      (fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩) =
        fun _ ↦ gaussianReal 0 (gaussianVar σ₀) :=
    funext fun a ↦ hgauss ⟨t + a.val, by omega⟩ (by dsimp; omega)
  have htail'_eq :
      (fun a : Fin ((N - 1 - t) + 1) ↦ ν' ⟨t + a.val, by omega⟩) =
        fun a ↦ if a = 0 then chiMeasure ((N - t : ℕ) : ℝ) σ₀ else Measure.dirac 0 := by
    funext a
    dsimp [ν']
    have hnotlt : ¬ (t + a.val < t) := by omega
    rw [ite_eq_right hnotlt]
    by_cases ha : a = 0
    · subst ha; simp
    · have hne : t + a.val ≠ t := by
        have : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
        omega
      rw [ite_eq_right hne, ite_eq_right ha]
  have hpref'_eq :
      (fun j : {j : Fin N // ¬ t ≤ j.val} ↦ ν' j.1) = fun j ↦ ν j.1 := by
    funext j
    dsimp [ν']
    have hlt : j.1.val < t := Nat.lt_of_not_le j.2
    exact ite_eq_left hlt
  have hsmul_meas :
      Measurable (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin ((N - 1 - t) + 1) → ℝ)) :=
    (continuous_id.smul continuous_const).measurable
  have hmeas_align : Measurable fun w : Fin ((N - 1 - t) + 1) → ℝ ↦ w ᵥ* householderAlign w := by
    rw [funext vecMul_householderAlign]
    exact hsmul_meas.comp measurable_euclidNorm
  have htail_pres : MeasurePreserving
      (fun w : Fin ((N - 1 - t) + 1) → ℝ ↦ w ᵥ* householderAlign w)
      (Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν ⟨t + a.val, by omega⟩)
      (Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν' ⟨t + a.val, by omega⟩) := by
    refine ⟨hmeas_align, ?_⟩
    rw [htail_eq, htail'_eq]
    have hfn : (fun w : Fin ((N - 1 - t) + 1) → ℝ ↦ w ᵥ* householderAlign w) =
        (fun r : ℝ ↦ r • (Pi.single 0 (1 : ℝ) : Fin ((N - 1 - t) + 1) → ℝ)) ∘ euclidNorm :=
      funext vecMul_householderAlign
    have hNt : (((N - 1 - t) + 1 : ℕ) : ℝ) = ((N - t : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 1 - t) + 1 = N - t by omega)
    let _ : IsProbabilityMeasure (chiMeasure ((N - t : ℕ) : ℝ) σ₀) :=
      isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (N - t)) hσ₀
    rw [hfn, ← Measure.map_map hsmul_meas measurable_euclidNorm,
      map_euclidNorm_pi_gaussianReal hσ₀, hNt, map_smul_single_zero_eq_pi]
  have hmp'_symm : MeasurePreserving e.symm
      ((Measure.pi fun a : Fin ((N - 1 - t) + 1) ↦ ν' ⟨t + a.val, by omega⟩).prod
        (Measure.pi fun j : {j : Fin N // ¬ t ≤ j.val} ↦ ν j.1))
      (Measure.pi ν') := by
    have h := hmp'.symm e
    rwa [hpref'_eq] at h
  have hcomp := hmp'_symm.comp
    ((htail_pres.prod (MeasurePreserving.id
      (Measure.pi fun j : {j : Fin N // ¬ t ≤ j.val} ↦ ν j.1))).comp hmp)
  have hfun : (e.symm ∘ Prod.map (fun w ↦ w ᵥ* householderAlign w) id ∘ e) =
      (fun v : Fin N → ℝ ↦ v ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht v))) := by
    funext v
    have h1 : e (v ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht v))) =
        Prod.map (fun w ↦ w ᵥ* householderAlign w) id (e v) :=
      splitTailMeasurableEquiv_vecMul_blockDiagOneTail ht
        (householderAlign (extractTailVec ht v)) v
    change e.symm (Prod.map (fun w ↦ w ᵥ* householderAlign w) id (e v)) =
      v ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht v))
    rw [← h1, MeasurableEquiv.symm_apply_apply]
  rw [← hfun]
  exact hcomp.map_eq

/-- Measurable equivalence splitting off pivot row `p : Fin M` of a matrix
`Matrix (Fin M) (Fin N) ℝ`. -/
def splitRowMeasurableEquiv {M N : ℕ} (p : Fin M) :
    Matrix (Fin M) (Fin N) ℝ ≃ᵐ (Fin N → ℝ) × ({i : Fin M // i ≠ p} → Fin N → ℝ) :=
  let _ : Unique {i : Fin M // i = p} := ⟨⟨⟨p, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ Fin N → ℝ) (· = p)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piUnique fun _ : {i : Fin M // i = p} ↦ Fin N → ℝ)
      (MeasurableEquiv.refl _))

@[simp]
theorem splitRowMeasurableEquiv_fst {M N : ℕ} (p : Fin M) (X : Matrix (Fin M) (Fin N) ℝ) :
    (splitRowMeasurableEquiv p X).1 = X p := rfl

@[simp]
theorem splitRowMeasurableEquiv_snd {M N : ℕ} (p : Fin M) (X : Matrix (Fin M) (Fin N) ℝ)
    (i : {i : Fin M // i ≠ p}) :
    (splitRowMeasurableEquiv p X).2 i = X i.1 := rfl

theorem measurePreserving_splitRowMeasurableEquiv {M N : ℕ} (p : Fin M)
    (μ : Fin M → Fin N → Measure ℝ) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (splitRowMeasurableEquiv p) (matrixPiMeasure μ)
      ((Measure.pi (μ p)).prod (Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1))) := by
  have : ∀ i : Fin M, SigmaFinite (Measure.pi (μ i)) := fun _ ↦ inferInstance
  exact measurePreserving_piSplitAt (fun i : Fin M ↦ Measure.pi (μ i)) p

/-- Right-multiply every row of `X : Matrix (Fin M) (Fin N) ℝ` by the block-embedded Householder
alignment of the tail of pivot row `X p` starting at index `t < N`. -/
def pivotTailHouseholder {M N t : ℕ} (p : Fin M) (ht : t < N)
    (X : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  fun i ↦ X i ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht (X p)))

@[simp]
theorem pivotTailHouseholder_apply {M N t : ℕ} (p : Fin M) (ht : t < N)
    (X : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) :
    pivotTailHouseholder p ht X i =
      X i ᵥ* blockDiagOneTail ht (householderAlign (extractTailVec ht (X p))) := rfl

@[fun_prop]
theorem measurable_pivotTailHouseholder {M N t : ℕ} (p : Fin M) (ht : t < N) :
    Measurable (pivotTailHouseholder p ht) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hB : Measurable fun X : Matrix (Fin M) (Fin N) ℝ ↦
      blockDiagOneTail ht (householderAlign (extractTailVec ht (X p))) :=
    (measurable_blockDiagOneTail ht).comp
      (measurable_householderAlign.comp
        ((measurable_extractTailVec ht).comp (measurable_pi_apply p)))
  exact (continuous_fst.matrix_vecMul continuous_snd).measurable.comp
    ((measurable_pi_apply i).prodMk hB)

/-- **Unified product-measure pushforward theorem for a pivot-tail Householder step.**
Let `μ : Fin M → Fin N → Measure ℝ` be probability measures, `p : Fin M` a pivot row, and
`ht : t < N` a tail index such that:
1. on row `p`, `μ p j = gaussianReal 0 (gaussianVar σ₀)` for all `t ≤ j.val` (`0 < σ₀`), and
2. on every row `i ≠ p`, either `μ i j = Measure.dirac 0` for all `t ≤ j.val`, or there is some
   `σ_i` with `μ i j = gaussianReal 0 (gaussianVar σ_i)` for all `t ≤ j.val`.
Then `pivotTailHouseholder p ht` pushes `matrixPiMeasure μ` forward to `matrixPiMeasure μ'`,
where `μ'` updates only row `p` on `t ≤ j.val` to
`(chiMeasure ((N - t : ℕ) : ℝ) σ₀, dirac 0, ..., dirac 0)`. -/
theorem map_pivot_tail_householder_pi {M N t : ℕ} (p : Fin M) (ht : t < N)
    (μ : Fin M → Fin N → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)]
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hp : ∀ j : Fin N, t ≤ j.val → μ p j = gaussianReal 0 (gaussianVar σ₀))
    (hother : ∀ i : Fin M, i ≠ p →
      (∀ j : Fin N, t ≤ j.val → μ i j = Measure.dirac 0) ∨
      (∃ σ_i : ℝ, ∀ j : Fin N, t ≤ j.val → μ i j = gaussianReal 0 (gaussianVar σ_i))) :
    (matrixPiMeasure μ).map (pivotTailHouseholder p ht) =
      matrixPiMeasure (fun i j ↦
        if i = p then
          if j.val < t then μ p j
          else if j.val = t then chiMeasure ((N - t : ℕ) : ℝ) σ₀
          else Measure.dirac 0
        else μ i j) := by
  let μ' : Fin M → Fin N → Measure ℝ := fun i j ↦
    if i = p then
      if j.val < t then μ p j
      else if j.val = t then chiMeasure ((N - t : ℕ) : ℝ) σ₀
      else Measure.dirac 0
    else μ i j
  have : ∀ i j, IsProbabilityMeasure (μ' i j) := fun i j ↦ by
    dsimp [μ']
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (N - t)) hσ₀
    · infer_instance
    · infer_instance
  have : ∀ i : {i : Fin M // i ≠ p}, SigmaFinite (Measure.pi (μ i.1)) := fun _ ↦ inferInstance
  let e := splitRowMeasurableEquiv (N := N) p
  have hsplit := measurePreserving_splitRowMeasurableEquiv p μ
  have hsplit'_symm : MeasurePreserving e.symm
      ((Measure.pi (μ' p)).prod (Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1)))
      (matrixPiMeasure μ') := by
    have h1 := (measurePreserving_splitRowMeasurableEquiv p μ').symm e
    have hrest : (fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ' i.1)) =
        fun i ↦ Measure.pi (μ i.1) := by
      funext i; congr 1; funext j; dsimp [μ']; exact ite_eq_right i.2
    rwa [hrest] at h1
  let Qmap : (Fin N → ℝ) → Matrix.orthogonalGroup (Fin ((N - 1 - t) + 1)) ℝ :=
    fun v ↦ householderAlignOrthogonal (extractTailVec ht v)
  have hQ_meas : Measurable Qmap :=
    measurable_householderAlignOrthogonal.comp (measurable_extractTailVec ht)
  let f : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun v ↦ v ᵥ* blockDiagOneTail ht (Qmap v).1
  have hf_meas : Measurable f :=
    (continuous_fst.matrix_vecMul continuous_snd).measurable.comp
      (measurable_id.prodMk
        ((measurable_blockDiagOneTail ht).comp (continuous_subtype_val.measurable.comp hQ_meas)))
  let T : (Fin N → ℝ) → ({i : Fin M // i ≠ p} → Fin N → ℝ) →
      ({i : Fin M // i ≠ p} → Fin N → ℝ) :=
    fun v Y i ↦ Y i ᵥ* blockDiagOneTail ht (Qmap v).1
  have hT_meas : Measurable (Function.uncurry T) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hYi : Measurable fun q : (Fin N → ℝ) × ({i : Fin M // i ≠ p} → Fin N → ℝ) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hBv : Measurable fun q : (Fin N → ℝ) × ({i : Fin M // i ≠ p} → Fin N → ℝ) ↦
        blockDiagOneTail ht (Qmap q.1).1 :=
      (measurable_blockDiagOneTail ht).comp
        ((continuous_subtype_val.measurable.comp hQ_meas).comp measurable_fst)
    exact (continuous_fst.matrix_vecMul continuous_snd).measurable.comp (hYi.prodMk hBv)
  have hT_pres : ∀ v : Fin N → ℝ,
      (Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1)).map (T v) =
        Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1) := fun v ↦ by
    have hrow : ∀ i : {i : Fin M // i ≠ p},
        MeasurePreserving (fun w ↦ w ᵥ* blockDiagOneTail ht (Qmap v).1)
          (Measure.pi (μ i.1)) (Measure.pi (μ i.1)) := fun i ↦ by
      refine ⟨(continuous_id.matrix_vecMul continuous_const).measurable, ?_⟩
      rcases hother i.1 i.2 with hdirac | ⟨σ_i, hgauss⟩
      · exact map_vecMul_blockDiagOneTail_of_tail_dirac ht (μ i.1) hdirac (Qmap v).1
      · exact map_vecMul_blockDiagOneTail_of_tail_gaussian ht (μ i.1) σ_i hgauss (Qmap v)
    exact (measurePreserving_pi _ _ hrow).map_eq
  have hf_pres : MeasurePreserving f (Measure.pi (μ p)) (Measure.pi (μ' p)) := by
    refine ⟨hf_meas, ?_⟩
    have hp' : μ' p = fun j : Fin N ↦
        if j.val < t then μ p j
        else if j.val = t then chiMeasure ((N - t : ℕ) : ℝ) σ₀
        else Measure.dirac 0 := by
      funext j; dsimp [μ']; exact ite_eq_left rfl
    rw [hp']
    exact map_vecMul_blockDiagOneTail_householderAlign_self ht (μ p) hσ₀ hp
  have hfiber_pres : MeasurePreserving (fun q ↦ (q.1, T q.1 q.2))
      ((Measure.pi (μ p)).prod (Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1)))
      ((Measure.pi (μ p)).prod (Measure.pi fun i : {i : Fin M // i ≠ p} ↦ Measure.pi (μ i.1))) :=
    ⟨measurable_fst.prodMk hT_meas, map_prod_fiber_measurePreserving _ _ hT_meas hT_pres⟩
  have hcomp := hsplit'_symm.comp
    (((hf_pres.prod (MeasurePreserving.id _)).comp hfiber_pres).comp hsplit)
  have hfun : (e.symm ∘ Prod.map f id ∘ (fun q ↦ (q.1, T q.1 q.2)) ∘ e) =
      pivotTailHouseholder p ht := by
    funext X
    have hconj : Prod.map f id ((fun q ↦ (q.1, T q.1 q.2)) (e X)) =
        e (pivotTailHouseholder p ht X) :=
      Prod.ext rfl (funext fun i ↦ rfl)
    exact (congrArg e.symm hconj).trans (e.symm_apply_apply (pivotTailHouseholder p ht X))
  rw [← hfun]
  exact hcomp.map_eq

end BlockTailHouseholder

end Papers.arxiv_2410_05280
