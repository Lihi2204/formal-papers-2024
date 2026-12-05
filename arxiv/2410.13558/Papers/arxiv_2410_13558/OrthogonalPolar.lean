module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import TauCeti.Data.Fin.Basic

/-!
# Polar Coordinates for Orthogonal Matrices

Formalizes Section 3.1 (lines 240–266, Theorem 3.1) of Haoming Wang, *An explicit formula for
zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.rot2`, `Papers.arxiv_2410_13558.givensRot`,
  `Papers.arxiv_2410_13558.coordRefl`: elementary `2 × 2` planar rotations, adjacent-plane Givens
  rotations `V_j(θ)` in `O(n)`, and coordinate reflections `U_i` in `O(n)`.
* `Papers.arxiv_2410_13558.givensRot_eq_matrix_givensMatrix`,
  `Papers.arxiv_2410_13558.coordRefl_eq_coe_orthogonalDiagonalReflection`,
  `Papers.arxiv_2410_13558.coordReflOrth_eq_orthogonalDiagonalReflection`,
  `Papers.arxiv_2410_13558.blockFront_eq_conj_blockSucc`: canonical bridges identifying
  `givensRot`, `coordRefl`/`coordReflOrth`, and `blockFront` with `Matrix.givensMatrix`,
  `TauCeti.orthogonalDiagonalReflection`, and `Matrix.blockSucc`.
* `Papers.arxiv_2410_13558.givensBlock`, `Papers.arxiv_2410_13558.orthogonalParamProd`,
  `Papers.arxiv_2410_13558.exists_orthogonal_givens_decomp`: Tumura's Givens–reflection
  factorization of any real orthogonal matrix `Γ ∈ O(n)`.
* `Papers.arxiv_2410_13558.erratum_thm3_1_literal_index_counterexample`: counterexample at
  `n = 3` showing that writing `V_i(θ_{ij})` instead of `V_j(θ_{ij})` in Eq. (3.1) fails to
  represent cyclic orthogonal matrices in `SO(3) ⊆ O(3)`.

## Source correspondence

* `inventiones.tex` Section 3 (lines 240–266):
  * Eq. (3.1) / Theorem 3.1: `rot2`, `givensRot`,
    `coordRefl`, `givensBlock`, `orthogonalParamProd`, `exists_orthogonal_givens_decomp`.

## Formalization notes

* In `inventiones.tex` Theorem 3.1 (line 252), the inner product is written
  `∏_{j=i}^{n-1} V_i(θ_{ij})` with the outer index `i` on `V_i` rather than `V_j` (and uses
  descending plane order `V_{n-2}(θ_{i,n-2}) ⋯ V_i(θ_{i,i})` in 0-indexed coordinates so that
  `V_i(θ_{ii})` acts first on the `i`-th basis vector; see `exists_orthogonal_givens_decomp`). At
  `n = 3`, the literal `V_i` product has `(2, 0)`-entry identically `0` for all parameters and
  therefore misses the cyclic permutation matrix in `SO(3) ⊆ O(3)`
  (`erratum_thm3_1_literal_index_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2410_13558

open scoped Matrix

/-! ### Section 1: Elementary rotations, Givens rotations, and coordinate reflections -/

section ElementaryOps

/-- Elementary `2 × 2` planar rotation matrix `V(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
    else (if j = 0 then -Real.sin θ else Real.cos θ)

@[simp]
theorem rot2_apply_zero_zero (θ : ℝ) : rot2 θ 0 0 = Real.cos θ := rfl

@[simp]
theorem rot2_apply_zero_one (θ : ℝ) : rot2 θ 0 1 = Real.sin θ := rfl

@[simp]
theorem rot2_apply_one_zero (θ : ℝ) : rot2 θ 1 0 = -Real.sin θ := rfl

@[simp]
theorem rot2_apply_one_one (θ : ℝ) : rot2 θ 1 1 = Real.cos θ := rfl

/-- Evaluating `rot2` at angle `0` yields the `2 × 2` identity matrix. -/
@[simp]
theorem rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

/-- The transpose of `rot2 θ` is `rot2 (-θ)`. -/
@[simp]
theorem rot2_transpose (θ : ℝ) : (rot2 θ)ᵀ = rot2 (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

/-- Determinant of the `2 × 2` rotation `rot2 θ` equals `1`. -/
@[simp]
theorem det_rot2 (θ : ℝ) : (rot2 θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2_apply_zero_zero, rot2_apply_one_one, rot2_apply_zero_one, rot2_apply_one_zero,
    mul_neg, sub_neg_eq_add, ← sq]
  exact Real.cos_sq_add_sin_sq θ

/-- Adjacent-plane Givens rotation `V_i(θ)` rotating by angle `θ` in the `(i, i + 1)`-plane of
`ℝⁿ`. -/
noncomputable def givensRot (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = i.1 ∧ c.1 = i.1 then Real.cos θ
    else if r.1 = i.1 ∧ c.1 = i.1 + 1 then Real.sin θ
    else if r.1 = i.1 + 1 ∧ c.1 = i.1 then -Real.sin θ
    else if r.1 = i.1 + 1 ∧ c.1 = i.1 + 1 then Real.cos θ
    else if r = c then 1 else 0

/-- Bridge identifying `givensRot n i θ` with `Matrix.givensMatrix` on adjacent indices
`(i, i + 1)` with parameters `(cos θ, sin θ)`. -/
theorem givensRot_eq_matrix_givensMatrix (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) :
    givensRot n i θ =
      Matrix.givensMatrix (⟨i.1, by omega⟩ : Fin n) ⟨i.1 + 1, by omega⟩
        (Real.cos θ) (Real.sin θ) := by
  ext r c
  rw [Matrix.givensMatrix_def]
  simp only [givensRot, Matrix.of_apply, star_trivial, Fin.ext_iff]
  have hi := i.2
  split_ifs <;> first | rfl | omega

/-- Givens rotation by angle `0` is the identity matrix. -/
@[simp]
theorem givensRot_zero (n : ℕ) (i : Fin (n - 1)) : givensRot n i 0 = 1 := by
  ext r c
  simp only [givensRot, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff]
  omega

/-- The transpose of `givensRot n i θ` is `givensRot n i (-θ)`. -/
@[simp]
theorem givensRot_transpose (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) :
    (givensRot n i θ)ᵀ = givensRot n i (-θ) := by
  ext r c
  simp only [Matrix.transpose_apply, givensRot, Matrix.of_apply, Real.cos_neg, Real.sin_neg]
  split_ifs <;> first | rfl | omega | ring

private lemma givensRot_mulVec_apply (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) (v : Fin n → ℝ) (r : Fin n) :
    (givensRot n i θ *ᵥ v) r =
      if r.1 = i.1 then Real.cos θ * v ⟨i.1, by omega⟩ + Real.sin θ * v ⟨i.1 + 1, by omega⟩
      else if r.1 = i.1 + 1 then
        -Real.sin θ * v ⟨i.1, by omega⟩ + Real.cos θ * v ⟨i.1 + 1, by omega⟩
      else v r := by
  let i₀ : Fin n := ⟨i.1, by omega⟩
  let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rw [Matrix.mulVec, dotProduct]
  by_cases hr0 : r.1 = i.1
  · simp only [hr0, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have h0 : givensRot n i θ r i₀ * v i₀ = Real.cos θ * v i₀ := by
      simp [givensRot, i₀, hr0]
    have h1 : givensRot n i θ r i₁ * v i₁ = Real.sin θ * v i₁ := by
      simp [givensRot, i₁, hr0]
    have hrest : ∑ c ∈ (Finset.univ.erase i₀).erase i₁, givensRot n i θ r c * v c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc1 : c ≠ i₁ := (Finset.mem_erase.mp hc).1
      have hc0 : c ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hc0' : c.1 ≠ i.1 := fun h ↦ hc0 (Fin.ext h)
      have hc1' : c.1 ≠ i.1 + 1 := fun h ↦ hc1 (Fin.ext h)
      have hrc : r ≠ c := fun h ↦ hc0 (h ▸ Fin.ext hr0)
      simp [givensRot, hr0, hc0', hc1', hrc]
    rw [h0, h1, hrest, add_zero]
  · by_cases hr1 : r.1 = i.1 + 1
    · have hne1 : i.1 + 1 ≠ i.1 := by omega
      simp only [hr1, hne1, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
      have h0 : givensRot n i θ r i₀ * v i₀ = -Real.sin θ * v i₀ := by
        simp [givensRot, i₀, hr1]
      have h1 : givensRot n i θ r i₁ * v i₁ = Real.cos θ * v i₁ := by
        simp [givensRot, i₁, hr1]
      have hrest : ∑ c ∈ (Finset.univ.erase i₀).erase i₁, givensRot n i θ r c * v c = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc1 : c ≠ i₁ := (Finset.mem_erase.mp hc).1
        have hc0 : c ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hc0' : c.1 ≠ i.1 := fun h ↦ hc0 (Fin.ext h)
        have hc1' : c.1 ≠ i.1 + 1 := fun h ↦ hc1 (Fin.ext h)
        have hrc : r ≠ c := fun h ↦ hc1 (h ▸ Fin.ext hr1)
        simp [givensRot, hr1, hc0', hc1', hrc]
      rw [h0, h1, hrest, add_zero]
    · simp only [hr0, hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [givensRot, hr0, hr1]
      · intro c _ hcr
        have hrc : r ≠ c := Ne.symm hcr
        simp [givensRot, hr0, hr1, hrc]
      · intro hr
        exact absurd (Finset.mem_univ r) hr

/-- Angle-addition law `V_i(θ₁ + θ₂) = V_i(θ₁) * V_i(θ₂)` for Givens rotations. -/
theorem givensRot_add (n : ℕ) (i : Fin (n - 1)) (θ₁ θ₂ : ℝ) :
    givensRot n i (θ₁ + θ₂) = givensRot n i θ₁ * givensRot n i θ₂ := by
  ext r c
  change givensRot n i (θ₁ + θ₂) r c =
    (givensRot n i θ₁ *ᵥ fun k ↦ givensRot n i θ₂ k c) r
  rw [givensRot_mulVec_apply]
  have hne1 : i.1 + 1 ≠ i.1 := by omega
  by_cases hr0 : r.1 = i.1
  · simp only [hr0, ↓reduceIte]
    by_cases hc0 : c.1 = i.1
    · simp [givensRot, hr0, hc0, Real.cos_add]; ring
    · by_cases hc1 : c.1 = i.1 + 1
      · simp [givensRot, hr0, hc1, Real.sin_add]; ring
      · simp [givensRot, hr0, hc0, hc1, Ne.symm hc0, Ne.symm hc1, Fin.ext_iff]
  · by_cases hr1 : r.1 = i.1 + 1
    · simp only [hr1, hne1, ↓reduceIte]
      by_cases hc0 : c.1 = i.1
      · simp [givensRot, hr1, hc0, Real.sin_add]; ring
      · by_cases hc1 : c.1 = i.1 + 1
        · simp [givensRot, hr1, hc1, Real.cos_add]; ring
        · simp [givensRot, hr1, hc0, hc1, Ne.symm hc0, Ne.symm hc1, Fin.ext_iff]
    · simp only [hr0, hr1, ↓reduceIte]
      by_cases hrc : r = c
      · subst hrc; simp [givensRot, hr0, hr1]
      · simp [givensRot, hr0, hr1, hrc]

/-- Every adjacent-plane Givens rotation belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem givensRot_mem_orthogonalGroup (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) :
    givensRot n i θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  change (givensRot n i θ)ᵀ * givensRot n i θ = 1
  rw [givensRot_transpose, ← givensRot_add, neg_add_cancel, givensRot_zero]

/-- Coordinate reflection `U_i = diag(1, ..., -1, ..., 1)` negating coordinate `i`. -/
def coordRefl (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ if j = i then (-1 : ℝ) else 1

/-- Every coordinate reflection squares to the identity matrix. -/
@[simp]
theorem coordRefl_mul_self (n : ℕ) (i : Fin n) : coordRefl n i * coordRefl n i = 1 := by
  rw [coordRefl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext j; split_ifs <;> norm_num

/-- Every coordinate reflection belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem coordRefl_mem_orthogonalGroup (n : ℕ) (i : Fin n) :
    coordRefl n i ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  change (coordRefl n i)ᵀ * coordRefl n i = 1
  rw [coordRefl, Matrix.diagonal_transpose]
  exact coordRefl_mul_self n i

/-- Every coordinate reflection has determinant `-1`. -/
theorem det_coordRefl (n : ℕ) (i : Fin n) : (coordRefl n i).det = -1 := by
  rw [coordRefl, Matrix.det_diagonal, Finset.prod_ite_eq']; simp

/-- Adjacent-plane Givens rotation bundled as an element of `Matrix.orthogonalGroup (Fin n) ℝ`. -/
noncomputable def givensRotOrth (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨givensRot n i θ, givensRot_mem_orthogonalGroup n i θ⟩

/-- Coordinate reflection bundled as an element of `Matrix.orthogonalGroup (Fin n) ℝ`. -/
def coordReflOrth (n : ℕ) (i : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨coordRefl n i, coordRefl_mem_orthogonalGroup n i⟩

/-- Bridge identifying `coordRefl n i` with the underlying matrix of
`TauCeti.orthogonalDiagonalReflection ℝ i`. -/
theorem coordRefl_eq_coe_orthogonalDiagonalReflection (n : ℕ) (i : Fin n) :
    coordRefl n i =
      (TauCeti.orthogonalDiagonalReflection ℝ i : Matrix (Fin n) (Fin n) ℝ) := by
  rw [TauCeti.coe_orthogonalDiagonalReflection, coordRefl]
  congr 1; ext j
  simp [Function.update_apply]

/-- Bridge identifying `coordReflOrth n i` with `TauCeti.orthogonalDiagonalReflection ℝ i`. -/
theorem coordReflOrth_eq_orthogonalDiagonalReflection (n : ℕ) (i : Fin n) :
    coordReflOrth n i = TauCeti.orthogonalDiagonalReflection ℝ i :=
  Subtype.ext (coordRefl_eq_coe_orthogonalDiagonalReflection n i)

end ElementaryOps

/-! ### Section 2: Givens–reflection decomposition of `O(n)` (Theorem 3.1) -/

section GivensDecomp

/-- Spherical polar angle box `[0, π)^{m - 1} × [0, 2π)` for the unit sphere `Sᵐ ⊆ ℝᵐ⁺¹`. -/
def sphereAngleBox (m : ℕ) : Set (Fin m → ℝ) :=
  {φ | ∀ j : Fin m,
    if j.1 + 1 < m then φ j ∈ Set.Ico 0 Real.pi
    else φ j ∈ Set.Ico 0 (2 * Real.pi)}

/-- Closed polar angle box `[0, π]^{m - 1} × [0, 2π)` covering all unit vectors on `Sᵐ`. -/
def sphereAngleClosedBox (m : ℕ) : Set (Fin m → ℝ) :=
  {φ | ∀ j : Fin m,
    if j.1 + 1 < m then φ j ∈ Set.Icc 0 Real.pi
    else φ j ∈ Set.Ico 0 (2 * Real.pi)}

/-- Tumura's polar angle box `[0, π)^{n(n-1)/2 - (n-1)} × [0, 2π)^{n-1}` embedded in
`Fin n → Fin n → ℝ`: active polar angles `θ i j` (`i ≤ j < n - 2`) lie in `[0, π)`, active
azimuthal angles `θ i ⟨n - 2, _⟩` (`i ≤ n - 2`, for `n ≥ 2`) lie in `[0, 2π)`, and unused entries
lie in `[0, 1)`. -/
def tumuraAngleBox (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {θ | ∀ i j : Fin n,
    if i.1 ≤ j.1 ∧ j.1 + 1 < n - 1 then θ i j ∈ Set.Ico 0 Real.pi
    else if i.1 ≤ j.1 ∧ j.1 + 1 = n - 1 then θ i j ∈ Set.Ico 0 (2 * Real.pi)
    else θ i j ∈ Set.Ico 0 1}

/-- Inner Givens rotation product `V_{n-2}(θ_{i,n-2}) ⋯ V_i(θ_{i,i})` for row `i`, preceded by
the coordinate reflection `U_i` when `εᵢ = true`. -/
noncomputable def givensBlock (n : ℕ) (i : Fin n) (εᵢ : Bool) (θ : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (if εᵢ then coordRefl n i else 1) *
    ((List.finRange (n - 1)).drop i.1).foldr
      (fun j acc ↦ acc * givensRot n j (θ i ⟨j.1, by omega⟩)) 1

/-- Tumura's Givens–reflection product
`∏_{i=0}^{n-1} U_i^{ε_i} V_{n-2}(θ_{i,n-2}) ⋯ V_i(θ_{i,i})` in `O(n)`. -/
noncomputable def orthogonalParamProd (n : ℕ) (ε : Fin n → Bool) (θ : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (List.finRange n).foldl (fun acc i ↦ acc * givensBlock n i (ε i) θ) 1

private lemma foldr_givensRot_mem_orthogonalGroup {n : ℕ} (i : Fin n) (θ : Fin n → Fin n → ℝ)
    (l : List (Fin (n - 1))) :
    l.foldr (fun j acc ↦ acc * givensRot n j (θ i ⟨j.1, by omega⟩)) 1 ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Submonoid.mul_mem _ ih (givensRot_mem_orthogonalGroup n _ _)

/-- Each Givens–reflection block `givensBlock n i εᵢ θ` is an orthogonal matrix. -/
theorem givensBlock_mem_orthogonalGroup (n : ℕ) (i : Fin n) (εᵢ : Bool)
    (θ : Fin n → Fin n → ℝ) :
    givensBlock n i εᵢ θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  unfold givensBlock
  refine Submonoid.mul_mem _ ?_ (foldr_givensRot_mem_orthogonalGroup i θ _)
  split_ifs
  · exact coordRefl_mem_orthogonalGroup n i
  · exact Submonoid.one_mem _

private lemma foldl_givensBlock_mem_orthogonalGroup {n : ℕ} (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) (l : List (Fin n)) (init : Matrix (Fin n) (Fin n) ℝ)
    (hinit : init ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    l.foldl (fun acc i ↦ acc * givensBlock n i (ε i) θ) init ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih _ (Submonoid.mul_mem _ hinit (givensBlock_mem_orthogonalGroup n a (ε a) θ))

/-- Every Tumura Givens–reflection product lies in `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem orthogonalParamProd_mem_orthogonalGroup (n : ℕ) (ε : Fin n → Bool)
    (θ : Fin n → Fin n → ℝ) :
    orthogonalParamProd n ε θ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  foldl_givensBlock_mem_orthogonalGroup ε θ (List.finRange n) 1 (Submonoid.one_mem _)

/-- Tumura's Givens–reflection product bundled as an element of `Matrix.orthogonalGroup (Fin n) ℝ`.
-/
noncomputable def orthogonalParamProdOrth (n : ℕ) (ε : Fin n → Bool) (θ : Fin n → Fin n → ℝ) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨orthogonalParamProd n ε θ, orthogonalParamProd_mem_orthogonalGroup n ε θ⟩

/-- Upper-left `1`-bordered block embedding `M ↦ diag(1, M)` from `n × n` to `(n + 1) × (n + 1)`
matrices. -/
def blockFront {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun r' ↦ Fin.cases 0 (fun c' ↦ M r' c') c) r

/-- Bridge relating `blockFront M` to `Matrix.blockSucc M` via conjugation by the cyclic
shift permutation matrix `(finRotate (n + 1)).symm.permMatrix ℝ`. -/
theorem blockFront_eq_conj_blockSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    blockFront M =
      Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm * Matrix.blockSucc M *
        (Equiv.Perm.permMatrix ℝ (finRotate (n + 1)).symm)ᵀ := by
  let σ : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm
  have hconj : ∀ r c : Fin (n + 1),
      (σ.permMatrix ℝ * Matrix.blockSucc M * (σ.permMatrix ℝ)ᵀ) r c =
        Matrix.blockSucc M (σ r) (σ c) := by
    intro r c
    rw [Matrix.mul_apply, Matrix.transpose_permMatrix]
    have hmul : ∀ k : Fin (n + 1),
        (σ.permMatrix ℝ * Matrix.blockSucc M) r k = Matrix.blockSucc M (σ r) k := by
      intro k
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
      rfl
    have hperm : ∀ k : Fin (n + 1),
        (σ⁻¹.permMatrix ℝ) k c = if k = σ c then 1 else 0 := by
      intro k
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      simp only [Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    simp_rw [hmul, hperm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hσ0 : σ 0 = Fin.last n := Fin.finRotate_symm_zero
  have hσs : ∀ i : Fin n, σ i.succ = i.castSucc := fun i ↦ Fin.finRotate_symm_succ i
  ext r c
  rw [hconj]
  refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c
  · simp [blockFront, hσ0, Matrix.blockSucc_last_last]
  · simp [blockFront, hσ0, hσs, Matrix.blockSucc_last_castSucc]
  · simp [blockFront, hσ0, hσs, Matrix.blockSucc_castSucc_last]
  · simp [blockFront, hσs, Matrix.blockSucc_castSucc_castSucc]

@[simp]
private lemma blockFront_one (n : ℕ) : blockFront (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext r c; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp [blockFront, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

private lemma blockFront_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockFront (A * B) = blockFront A * blockFront B := by
  ext r c; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp [blockFront, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockFront_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (blockFront A)ᵀ = blockFront Aᵀ := by
  ext r c; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp [blockFront]

private lemma blockFront_mem_orthogonalGroup_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    blockFront M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↔
      M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff']
  change (blockFront M)ᵀ * blockFront M = 1 ↔ Mᵀ * M = 1
  rw [blockFront_transpose, ← blockFront_mul, ← blockFront_one]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg blockFront h⟩
  ext i j; simpa [blockFront] using congrFun (congrFun h i.succ) j.succ

private lemma blockFront_coordRefl (n : ℕ) (i : Fin n) :
    blockFront (coordRefl n i) = coordRefl (n + 1) i.succ := by
  ext r c; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp [blockFront, coordRefl, Matrix.diagonal_apply, Fin.succ_ne_zero, eq_comm]

private lemma blockFront_givensRot (n : ℕ) (j : Fin (n - 1)) (θ : ℝ) :
    blockFront (givensRot n j θ) = givensRot (n + 1) ⟨j.1 + 1, by omega⟩ θ := by
  ext r c
  have hj := j.2
  refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
    simp only [blockFront, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, givensRot]
  · simp
  · have hc := c'.2
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero] at * <;> omega
  · have hr := r'.2
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero] at * <;> omega
  · have hr := r'.2; have hc := c'.2
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ] at * <;> omega

/-- Every adjacent-plane Givens rotation has determinant `1`. -/
theorem det_givensRot (n : ℕ) (i : Fin (n - 1)) (θ : ℝ) :
    (givensRot n i θ).det = 1 := by
  rw [givensRot_eq_matrix_givensMatrix]
  refine Matrix.det_givensMatrix (by simp [Fin.ext_iff]) ?_
  simp [Real.cos_sq_add_sin_sq]

private lemma drop_finRange_succ (m i : ℕ) :
    (List.finRange (m + 1)).drop (i + 1) =
      ((List.finRange m).drop i).map Fin.succ := by
  rw [List.finRange_succ, List.drop_succ_cons]
  induction (List.finRange m) generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.drop_succ_cons, List.map_cons, ih]

private lemma blockFront_givensBlock {n : ℕ} (i : Fin n) (εᵢ : Bool)
    (θ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    blockFront (givensBlock n i εᵢ (fun a b ↦ θ a.succ b.succ)) =
      givensBlock (n + 1) i.succ εᵢ θ := by
  unfold givensBlock
  rw [blockFront_mul]
  congr 1
  · split_ifs
    · exact blockFront_coordRefl n i
    · exact blockFront_one n
  · cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      change blockFront (((List.finRange m).drop i.1).foldr
          (fun j acc ↦ acc * givensRot (m + 1) j (θ i.succ ⟨j.1 + 1, by omega⟩)) 1) =
        ((List.finRange (m + 1)).drop (i.1 + 1)).foldr
          (fun j acc ↦ acc * givensRot (m + 2) j (θ i.succ ⟨j.1, by omega⟩)) 1
      rw [drop_finRange_succ m i.1, List.foldr_map]
      generalize hl : (List.finRange m).drop i.1 = l
      clear hl
      induction l with
      | nil => simp [blockFront_one]
      | cons a t ih =>
        simp only [List.foldr_cons, blockFront_mul, ih, blockFront_givensRot]
        rfl

private lemma foldl_mul_eq_init_mul {n : ℕ} {α : Type*} (f : α → Matrix (Fin n) (Fin n) ℝ)
    (l : List α) (init : Matrix (Fin n) (Fin n) ℝ) :
    l.foldl (fun acc x ↦ acc * f x) init = init * l.foldl (fun acc x ↦ acc * f x) 1 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * f a), ih (f a), mul_assoc]

lemma orthogonalParamProd_succ (n : ℕ) (ε : Fin (n + 1) → Bool)
    (θ : Fin (n + 1) → Fin (n + 1) → ℝ) :
    orthogonalParamProd (n + 1) ε θ =
      givensBlock (n + 1) 0 (ε 0) θ *
        blockFront (orthogonalParamProd n (fun i ↦ ε i.succ) (fun i j ↦ θ i.succ j.succ)) := by
  unfold orthogonalParamProd
  rw [List.finRange_succ, List.foldl_cons, one_mul, foldl_mul_eq_init_mul, List.foldl_map]
  congr 1
  generalize hl : List.finRange n = l
  clear hl
  induction l with
  | nil => simp [blockFront_one]
  | cons a t ih =>
    simp only [List.foldl_cons, one_mul]
    rw [foldl_mul_eq_init_mul (fun i : Fin n ↦ givensBlock (n + 1) i.succ (ε i.succ) θ),
      foldl_mul_eq_init_mul
        (fun i : Fin n ↦ givensBlock n i (ε i.succ) (fun a b ↦ θ a.succ b.succ)),
      blockFront_mul, ih, blockFront_givensBlock]

/-- Standard spherical unit vector in `ℝᵐ⁺¹` parametrized by `φ : Fin m → ℝ`:
`(cos φ₀, -sin φ₀ cos φ₁, sin φ₀ sin φ₁ cos φ₂, ..., (-1)ᵐ sin φ₀ ⋯ sin φ_{m-1})`. -/
noncomputable def sphVec : (m : ℕ) → (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  | 0, _ => fun _ ↦ 1
  | m + 1, φ =>
    Fin.cases (Real.cos (φ 0)) (fun r' ↦ -Real.sin (φ 0) * sphVec m (fun j ↦ φ j.succ) r')

lemma givensBlock_zero_false_succ (m : ℕ) (φ : Fin (m + 1) → ℝ)
    (θ : Fin (m + 2) → Fin (m + 2) → ℝ) (hθ : ∀ j : Fin (m + 1), θ 0 j.castSucc = φ j) :
    givensBlock (m + 2) 0 false θ =
      blockFront (givensBlock (m + 1) 0 false
        (fun a b ↦ if ha : a = 0 then
          (if hb : b.1 < m then φ ⟨b.1 + 1, by omega⟩ else 0) else 0)) *
        givensRot (m + 2) ⟨0, by omega⟩ (φ 0) := by
  unfold givensBlock
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Fin.val_zero, List.drop_zero]
  change List.foldr (fun j acc ↦ acc * givensRot (m + 2) ⟨j.1, by omega⟩ (θ 0 ⟨j.1, by omega⟩)) 1
      (List.finRange (m + 1)) =
    blockFront (List.foldr (fun j acc ↦ acc * givensRot (m + 1) ⟨j.1, by omega⟩
      (if ha : (0 : Fin (m + 1)) = 0 then (if hb : j.1 < m then φ ⟨j.1 + 1, by omega⟩ else 0)
        else 0)) 1 (List.finRange m)) *
      givensRot (m + 2) ⟨0, by omega⟩ (φ 0)
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rw [show (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
    hθ 0]
  congr 1
  generalize hl : List.finRange m = l
  clear hl
  induction l with
  | nil => simp [blockFront_one]
  | cons a t ih =>
    rw [List.foldr_cons, List.foldr_cons, blockFront_mul, ih, blockFront_givensRot]
    simp only [a.2, ↓reduceDIte]
    have hθa : θ 0 ⟨a.succ.1, by omega⟩ = φ ⟨a.1 + 1, by omega⟩ := hθ a.succ
    rw [hθa]
    rfl

lemma givensBlock_zero_mulVec_single_zero (m : ℕ) (ε₀ : Bool)
    (θ : Fin (m + 1) → Fin (m + 1) → ℝ) :
    givensBlock (m + 1) 0 ε₀ θ *ᵥ Pi.single 0 (1 : ℝ) =
      (if ε₀ then coordRefl (m + 1) 0 else 1) *ᵥ sphVec m (fun j ↦ θ 0 j.castSucc) := by
  have hfalse : ∀ (k : ℕ) (ψ : Fin (k + 1) → Fin (k + 1) → ℝ),
      givensBlock (k + 1) 0 false ψ *ᵥ Pi.single 0 (1 : ℝ) =
        sphVec k (fun j ↦ ψ 0 j.castSucc) := by
    intro k
    induction k with
    | zero =>
      intro ψ; ext r; fin_cases r; simp [givensBlock, sphVec]
    | succ k ih =>
      intro ψ
      let φ : Fin (k + 1) → ℝ := fun j ↦ ψ 0 j.castSucc
      rw [givensBlock_zero_false_succ k φ ψ (fun _ ↦ rfl), ← Matrix.mulVec_mulVec]
      have hrot : givensRot (k + 2) ⟨0, by omega⟩ (φ 0) *ᵥ Pi.single 0 (1 : ℝ) =
          Fin.cases (Real.cos (φ 0))
            (fun r' : Fin (k + 1) ↦
              -Real.sin (φ 0) * ((Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) r')) := by
        ext r; rw [givensRot_mulVec_apply]
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp [Pi.single_apply]
        · simp only [Fin.cases_succ, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_zero,
            Fin.val_mk]
          by_cases hr0 : r'.1 = 0
          · simp [hr0]
          · simp [hr0]
      rw [hrot]; ext r
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · simp [blockFront, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sphVec, φ]
      · have hrow : (blockFront (givensBlock (k + 1) 0 false
            (fun a b ↦ if ha : a = 0 then (if hb : b.1 < k then φ ⟨b.1 + 1, by omega⟩ else 0)
              else 0)) *ᵥ
            Fin.cases (Real.cos (φ 0))
              (fun j' : Fin (k + 1) ↦
                -Real.sin (φ 0) * ((Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) j')))
            r'.succ =
            -Real.sin (φ 0) * (givensBlock (k + 1) 0 false
              (fun a b ↦ if ha : a = 0 then (if hb : b.1 < k then φ ⟨b.1 + 1, by omega⟩ else 0)
                else 0) *ᵥ Pi.single 0 (1 : ℝ)) r' := by
          simp only [blockFront, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply,
            Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
          rw [mul_add, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hfn : (fun j : Fin k ↦
            if ha : (0 : Fin (k + 1)) = 0 then
              (if hb : j.castSucc.1 < k then φ ⟨j.castSucc.1 + 1, by omega⟩ else 0)
            else 0) = fun j : Fin k ↦ ψ 0 j.castSucc.succ := by
          ext j; simp only [Fin.val_castSucc, j.2, ↓reduceDIte, φ]
          exact congrArg (ψ 0) (Fin.ext rfl)
        rw [hrow, ih, hfn]; simp [sphVec, φ]
  unfold givensBlock
  rw [← Matrix.mulVec_mulVec]
  have hbase := hfalse m θ
  unfold givensBlock at hbase
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hbase
  rw [hbase]

private lemma exists_sphVec_eq_of_unit {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → ℝ}
    (hv : ∑ r : Fin (m + 1), (v r) ^ 2 = 1) :
    ∃ φ ∈ sphereAngleClosedBox m, sphVec m φ = v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    let z : ℂ := (v 0 : ℂ) - (v 1 : ℂ) * Complex.I
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hv
        simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
          Complex.mul_im, zero_sub]
        linarith
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    let a := Complex.arg z
    let φ₀ := if 0 ≤ a then a else a + 2 * Real.pi
    have hφ₀ : φ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [φ₀]; split_ifs with ha
      · exact ⟨ha, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · push Not at ha; exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcos : Real.cos φ₀ = v 0 := by
      have hc : Real.cos a = v 0 := by
        have := Complex.cos_arg hz0; rw [hnorm, div_one] at this; simpa [z] using this
      dsimp only [φ₀]; split_ifs; · exact hc
      · rw [Real.cos_add_two_pi, hc]
    have hsin : Real.sin φ₀ = -v 1 := by
      have hs : Real.sin a = -v 1 := by
        have := Complex.sin_arg z; rw [hnorm, div_one] at this; simpa [z] using this
      dsimp only [φ₀]; split_ifs; · exact hs
      · rw [Real.sin_add_two_pi, hs]
    refine ⟨fun _ ↦ φ₀, fun j ↦ ?_, ?_⟩
    · fin_cases j; simpa [sphereAngleClosedBox] using hφ₀
    · ext r; fin_cases r
      · simp [sphVec, hcos]
      · simp only [sphVec, hsin, mul_one, neg_neg]
        rw [show (⟨1, by omega⟩ : Fin (0 + 1 + 1)) = (0 : Fin 1).succ from rfl, Fin.cases_succ]
        rfl
  | succ k ih =>
    let tailSq := ∑ r' : Fin (k + 2), (v r'.succ) ^ 2
    have hv_split : (v 0) ^ 2 + tailSq = 1 := by simpa [Fin.sum_univ_succ, tailSq] using hv
    have htail_nonneg : 0 ≤ tailSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbounds : -1 ≤ v 0 ∧ v 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    let φ₀ := Real.arccos (v 0)
    have hcos0 : Real.cos φ₀ = v 0 := Real.cos_arccos hbounds.1 hbounds.2
    have hsin0 : Real.sin φ₀ = Real.sqrt tailSq := by
      rw [Real.sin_arccos, show 1 - (v 0) ^ 2 = tailSq by linarith]
    by_cases hρ : tailSq = 0
    · have hv_tail : ∀ r' : Fin (k + 2), v r'.succ = 0 := by
        intro r'
        have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i.succ)) (Finset.mem_univ r')
        dsimp only [tailSq] at hρ
        rw [hρ] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      refine ⟨Fin.cases φ₀ (fun _ ↦ 0), fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [φ₀, Real.arccos_nonneg, Real.arccos_le_pi]
        · simp only [Fin.cases_succ]; split_ifs
          · exact ⟨le_rfl, Real.pi_nonneg⟩
          · exact ⟨le_rfl, by positivity⟩
      · ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> simp [sphVec, hcos0, hsin0, hρ, hv_tail]
    · have hρ_pos : 0 < Real.sqrt tailSq :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne htail_nonneg (Ne.symm hρ))
      let u : Fin (k + 2) → ℝ := fun r' ↦ -v r'.succ / Real.sqrt tailSq
      have hu_unit : ∑ r' : Fin (k + 2), (u r') ^ 2 = 1 := by
        simp only [u, div_pow, neg_sq, Real.sq_sqrt htail_nonneg, ← Finset.sum_div]
        exact div_self hρ
      obtain ⟨φ', hφ'_box, hφ'_eq⟩ := ih hu_unit
      refine ⟨Fin.cases φ₀ φ', fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [φ₀, Real.arccos_nonneg, Real.arccos_le_pi]
        · simpa [sphereAngleClosedBox] using hφ'_box j'
      · ext r; refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp [sphVec, hcos0]
        · have hrow := congrFun hφ'_eq r'
          rw [sphVec]; simp only [Fin.cases_zero, Fin.cases_succ, hrow, hsin0]
          dsimp only [u]; field_simp [hρ_pos.ne']

private lemma exists_blockFront_of_mulVec_single_zero {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hcol : M *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    ∃ K : Matrix (Fin n) (Fin n) ℝ,
      K ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ blockFront K = M := by
  have hcol0 : ∀ r : Fin (n + 1), M r 0 = if r = 0 then 1 else 0 := fun r ↦ by
    simpa [Matrix.mulVec_single_one, Pi.single_apply] using congrFun hcol r
  have horth := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).1 hM
  change M * Mᵀ = 1 at horth
  have h00 := congrFun (congrFun horth 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hcol0 0, ↓reduceIte,
    mul_one, Matrix.one_apply_eq, add_eq_left] at h00
  have hrow0 : ∀ c : Fin n, M 0 c.succ = 0 := fun c ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (M 0 j.succ)) (Finset.mem_univ c)
    rw [h00] at hle; exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  have hbf : blockFront (M.submatrix Fin.succ Fin.succ) = M := by
    ext r c; refine Fin.cases ?_ (fun r' ↦ ?_) r <;> refine Fin.cases ?_ (fun c' ↦ ?_) c <;>
      simp [blockFront, hcol0, hrow0]
  exact ⟨M.submatrix Fin.succ Fin.succ, blockFront_mem_orthogonalGroup_iff.mp (hbf ▸ hM), hbf⟩

/-- **Givens–reflection decomposition of `O(n)`**: every real orthogonal matrix
`Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ` decomposes as a product
`∏_{i=0}^{n-1} U_i^{ε_i} V_{n-2}(θ_{i,n-2}) ⋯ V_i(θ_{i,i})` of adjacent-plane Givens rotations and
coordinate reflections. -/
theorem exists_orthogonal_givens_decomp (n : ℕ) {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (ε : Fin n → Bool) (θ : Fin n → Fin n → ℝ),
      Γ = orthogonalParamProd n ε θ := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ false, fun _ _ ↦ 0, ?_⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    let v : Fin (m + 1) → ℝ := Γ *ᵥ Pi.single 0 1
    have hv_unit : ∑ r : Fin (m + 1), (v r) ^ 2 = 1 := by
      have horth := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).1 hΓ
      change Γᵀ * Γ = 1 at horth
      simpa [v, Matrix.mul_apply, Matrix.mulVec_single_one, sq] using congrFun (congrFun horth 0) 0
    have hstep : ∃ (ε₀ : Bool) (φ : Fin m → ℝ),
        (if ε₀ then coordRefl (m + 1) 0 else 1) *ᵥ sphVec m φ = v := by
      cases m with
      | zero =>
        rcases sq_eq_one_iff.mp (by simpa using hv_unit : (v 0) ^ 2 = 1) with h1 | hm1
        · exact ⟨false, fun _ ↦ 0, by ext r; fin_cases r; simp [sphVec, h1]⟩
        · exact ⟨true, fun _ ↦ 0, by
            ext r; fin_cases r; simp [coordRefl, Matrix.mulVec_diagonal, sphVec, hm1]⟩
      | succ k =>
        obtain ⟨φ, _, hφ⟩ := exists_sphVec_eq_of_unit (by omega : 1 ≤ k + 1) hv_unit
        exact ⟨false, φ, by simpa using hφ⟩
    obtain ⟨ε₀, φ, hφ⟩ := hstep
    let θ₀ : Fin (m + 1) → Fin (m + 1) → ℝ :=
      fun i j ↦ if hi : i = 0 then (if hj : j.1 < m then φ ⟨j.1, hj⟩ else 0) else 0
    let B₀ := givensBlock (m + 1) 0 ε₀ θ₀
    have hB₀ : B₀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
      givensBlock_mem_orthogonalGroup (m + 1) 0 ε₀ θ₀
    have hB₀_col : B₀ *ᵥ Pi.single 0 1 = v := by
      dsimp only [B₀]; rw [givensBlock_zero_mulVec_single_zero]
      have hφ' : (fun j : Fin m ↦ θ₀ 0 j.castSucc) = φ := by ext j; simp [θ₀]
      rw [hφ', hφ]
    have hB₀T_mem : B₀ᵀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      simpa using (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).1 hB₀
    let M := B₀ᵀ * Γ
    have hM_col : M *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      dsimp only [M]; rw [← Matrix.mulVec_mulVec]
      have hΓ0 : Γ *ᵥ Pi.single 0 1 = v := rfl
      rw [hΓ0, ← hB₀_col, Matrix.mulVec_mulVec]
      have hB₀T : B₀ᵀ * B₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).1 hB₀
      rw [hB₀T, Matrix.one_mulVec]
    obtain ⟨K, hK, hKM⟩ := exists_blockFront_of_mulVec_single_zero
      (Submonoid.mul_mem _ hB₀T_mem hΓ) hM_col
    obtain ⟨ε', θ', hK_decomp⟩ := ih hK
    let ε : Fin (m + 1) → Bool := Fin.cases ε₀ ε'
    let θ : Fin (m + 1) → Fin (m + 1) → ℝ :=
      Fin.cases (fun j ↦ if hj : j.1 < m then φ ⟨j.1, hj⟩ else 0)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ θ' i' j'))
    refine ⟨ε, θ, ?_⟩
    rw [orthogonalParamProd_succ]
    have hB₀_eq : givensBlock (m + 1) 0 (ε 0) θ = B₀ := by
      unfold B₀ givensBlock; congr 2
    have hrest_eq : (fun i j ↦ θ i.succ j.succ) = θ' := by ext i j; simp [θ]
    have hε_eq : (fun i ↦ ε i.succ) = ε' := by ext i; simp [ε]
    rw [hB₀_eq, hε_eq, hrest_eq, ← hK_decomp, hKM]
    dsimp only [M] at *
    rw [← mul_assoc]
    have hB₀B₀T : B₀ * B₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).1 hB₀
    rw [hB₀B₀T, one_mul]

/-- Counterexample to the literal inner-product index in the Givens–reflection decomposition:
at `n = 3`, writing `V_i(θ_{ij})` instead of `V_j(θ_{ij})` in
`∏_{i=1}^3 U_i^{ε_i} ∏_{j=i}^2 V_i(θ_{ij})` forces the `(2, 0)`-entry of the product to vanish for
all reflection exponents `ε` and angles `θ`, so the cyclic rotation matrix `P ∈ SO(3) ⊆ O(3)` with
`P 2 0 = 1` does not admit that literal factorization. -/
theorem erratum_thm3_1_literal_index_counterexample :
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if i + 1 = j then 1 else 0
    P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    P.det = 1 ∧
    ∀ (ε : Fin 3 → Bool) (θ : Fin 3 → Fin 3 → ℝ),
      let literalProd : Matrix (Fin 3) (Fin 3) ℝ :=
        ((if ε 0 then coordRefl 3 0 else 1) *
            (givensRot 3 ⟨0, by decide⟩ (θ 0 0) * givensRot 3 ⟨0, by decide⟩ (θ 0 1))) *
          ((if ε 1 then coordRefl 3 1 else 1) * givensRot 3 ⟨1, by decide⟩ (θ 1 1)) *
          (if ε 2 then coordRefl 3 2 else 1)
      literalProd 2 0 = 0 ∧ P ≠ literalProd := by
  intro P
  refine ⟨?_, ?_, fun ε θ ↦ ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [P, Matrix.det_fin_three]
  · intro literalProd
    have hzero : literalProd 2 0 = 0 := by
      let A : Matrix (Fin 3) (Fin 3) ℝ :=
        (if ε 0 then coordRefl 3 0 else 1) * givensRot 3 ⟨0, by decide⟩ (θ 0 0 + θ 0 1)
      let B : Matrix (Fin 3) (Fin 3) ℝ :=
        ((if ε 1 then coordRefl 3 1 else 1) * givensRot 3 ⟨1, by decide⟩ (θ 1 1)) *
          (if ε 2 then coordRefl 3 2 else 1)
      have hAB : literalProd = A * B := by
        dsimp only [literalProd, A, B]
        rw [← givensRot_add, mul_assoc]
      have hA20 : A 2 0 = 0 := by
        dsimp only [A]
        cases ε 0 <;> simp [Matrix.mul_apply, Fin.sum_univ_three, coordRefl, givensRot]
      have hA21 : A 2 1 = 0 := by
        dsimp only [A]
        cases ε 0 <;> simp [Matrix.mul_apply, Fin.sum_univ_three, coordRefl, givensRot]
      have hB20 : B 2 0 = 0 := by
        dsimp only [B]
        cases ε 1 <;> cases ε 2 <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, coordRefl, givensRot]
      rw [hAB, Matrix.mul_apply, Fin.sum_univ_three, hA20, hA21, hB20]
      ring
    refine ⟨hzero, fun hEq ↦ ?_⟩
    have h20 := congrFun (congrFun hEq 2) 0
    have hP20 : P 2 0 = 1 := by simp [P]
    linarith [h20, hP20, hzero]

end GivensDecomp

end Papers.arxiv_2410_13558
