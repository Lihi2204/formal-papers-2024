module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Xiong, Jianzhou Liu, "The Role of
   Tensor-Generated Matrices in Analyzing Spin State Classicality and Tensor H-Eigenvalue
   Distributions", arXiv:2410.18592, https://arxiv.org/abs/2410.18592. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.NonnegativeTensor.Digraph
public import PaperLib.LinearAlgebra.NonnegativeTensor.Inverse

/-!
# Core Definitions for Tensor-Generated Matrices, H-Tensors, and Diagonal Dominance

This module introduces the paper-specific definitions from Sections 2–5 of
Xiong and Liu, *The Role of Tensor-Generated Matrices in Analyzing Spin State Classicality
and Tensor H-Eigenvalue Distributions* (`arXiv:2410.18592`), built directly on the canonical
shared carriers `Hypermatrix` and `Matrix`.

## Main declarations

* `offDiagSliceSum`, `IsDiagDominantTensor`, `IsStrictlyDiagDominantTensor`, `strictDiagDomSet`:
  deleted slice sums `r_i(𝒜)`, (strictly) diagonally dominant tensors, and `J(𝒜)` (Definition 2).
* `IsHTensor`, `zero_not_isEigenvalue_of_isHTensor`: `H`-tensors (§2) and nonvanishing of `0`
  in the spectrum.
* `diagMulTensor`, `IsPositiveSemidefiniteTensor`: tensor-diagonal product `𝒜 D^{m-1}` and
  positive semidefinite even-order tensors (§2).
* `tgmWeight`, `tensorGeneratedMatrix`, `sum_tgmWeight_eq_offDiagSliceSum`, `tgmWeight_shift_diag`:
  the weights `s_{ij}(𝒜)` and tensor-generated matrix `A` (Definition 1, Remark 1).
* `IsDoublyDiagDominant`, `IsStrictlyDoublyDiagDominant`, `IsGammaDiagDominant`,
  `IsStrictlyGammaDiagDominant`, `IsProdGammaDiagDominant`, `IsStrictlyProdGammaDiagDominant`,
  `IsGenDiagDominant`, `IsGenGammaDiagDominant`, `IsGenProdGammaDiagDominant`:
  matrix diagonal dominance classes (§3.1).
* `repMatrix`, `matrixDigraph`, `HasDirectedWalk`,
  `IsWeaklyChainedDiagDominantTensor`: representation matrix `R(|𝒜|)` (Definition 4),
  directed walks on `Hypermatrix.digraph` (Definition 5), and weakly chained diagonal dominance
  (Definition 6).
* `IsStronglySymmetric`, `IsHierarchicallyDominatedNonneg`: strong symmetry (Definition 7)
  and Qi–Xu–Xu strongly symmetric hierarchically dominated nonnegative tensors (§4.2).
* `offDiagRowSumS`, `offDiagRowSumComplS`, `IsStrictlySDiagDominant`: `S`-type row sums and
  strict `S`-diagonal dominance (Definition 8).
* `eigenvalueSet`, `hEigenvalueSet`: complex eigenvalue and real `H`-eigenvalue spectra (§2).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_18592

section TensorBasics

variable {m : ℕ} {V R : Type*}

/-- Predicate stating that all coordinates of a multi-index `idx : Fin m → V` are equal
(i.e. `δ_{i_1 ⋯ i_m} = 1`). -/
def IsDiagIndex (idx : Fin m → V) : Prop :=
  ∀ j k : Fin m, idx j = idx k

theorem isDiagIndex_def (idx : Fin m → V) :
    IsDiagIndex idx ↔ ∀ j k : Fin m, idx j = idx k := by rfl

@[simp]
theorem isDiagIndex_const (i : V) : IsDiagIndex (fun _ : Fin m ↦ i) :=
  fun _ _ ↦ rfl

theorem isDiagIndex_iff_eq_const (hm : 0 < m) (idx : Fin m → V) :
    IsDiagIndex idx ↔ idx = fun _ ↦ idx ⟨0, hm⟩ := by
  constructor
  · intro h; funext j; exact h j ⟨0, hm⟩
  · intro h j k; rw [h]

instance instDecidableIsDiagIndex [DecidableEq V] (idx : Fin m → V) :
    Decidable (IsDiagIndex idx) :=
  inferInstanceAs (Decidable (∀ j k : Fin m, idx j = idx k))

/-- Product of a tensor `𝒜` and a diagonal matrix `D = diag(d)` given by
`(𝒜 D^{m-1})_{i_1 i_2 ⋯ i_m} = a_{i_1 i_2 ⋯ i_m} d_{i_2} ⋯ d_{i_m}` (§2). -/
def diagMulTensor [CommSemiring R] (hm : 0 < m) (A : Hypermatrix m V R) (d : V → R) :
    Hypermatrix m V R :=
  fun idx ↦ A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, d (idx k)

theorem diagMulTensor_def [CommSemiring R] (hm : 0 < m) (A : Hypermatrix m V R) (d : V → R) :
    diagMulTensor hm A d = fun idx ↦ A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, d (idx k) := by
  rfl

@[simp]
theorem diagMulTensor_apply [CommSemiring R] (hm : 0 < m) (A : Hypermatrix m V R) (d : V → R)
    (idx : Fin m → V) :
    diagMulTensor hm A d idx = A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, d (idx k) := by rfl

/-- Complex (or general-field) eigenvalue spectrum `σ(𝒜)` of a hypermatrix `𝒜`. -/
def eigenvalueSet [Fintype V] [CommSemiring R] (A : Hypermatrix m V R) : Set R :=
  {lam : R | A.IsEigenvalue lam}

theorem eigenvalueSet_def [Fintype V] [CommSemiring R] (A : Hypermatrix m V R) :
    eigenvalueSet A = {lam : R | A.IsEigenvalue lam} := by rfl

@[simp]
theorem mem_eigenvalueSet_iff [Fintype V] [CommSemiring R] {A : Hypermatrix m V R} {lam : R} :
    lam ∈ eigenvalueSet A ↔ A.IsEigenvalue lam := by rfl

/-- Real `H`-eigenvalue spectrum `σ_H(𝒜)` of a real hypermatrix `𝒜` (§2). -/
def hEigenvalueSet [Fintype V] (A : Hypermatrix m V ℝ) : Set ℝ :=
  {lam : ℝ | A.IsEigenvalue lam}

theorem hEigenvalueSet_def [Fintype V] (A : Hypermatrix m V ℝ) :
    hEigenvalueSet A = {lam : ℝ | A.IsEigenvalue lam} := by rfl

@[simp]
theorem mem_hEigenvalueSet_iff [Fintype V] {A : Hypermatrix m V ℝ} {lam : ℝ} :
    lam ∈ hEigenvalueSet A ↔ A.IsEigenvalue lam := by rfl

/-- Positive semidefiniteness of a real tensor `𝒜`: `𝒜 x^m ≥ 0` for all `x : V → ℝ` (§2). -/
def IsPositiveSemidefiniteTensor [Fintype V] (A : Hypermatrix m V ℝ) : Prop :=
  ∀ x : V → ℝ, 0 ≤ A.eval x

theorem isPositiveSemidefiniteTensor_def [Fintype V] (A : Hypermatrix m V ℝ) :
    IsPositiveSemidefiniteTensor A ↔ ∀ x : V → ℝ, 0 ≤ A.eval x := by rfl

@[simp]
theorem isPositiveSemidefiniteTensor_iff [Fintype V] {A : Hypermatrix m V ℝ} :
    IsPositiveSemidefiniteTensor A ↔ ∀ x : V → ℝ, 0 ≤ A.eval x := by rfl

end TensorBasics

section OffDiagAndHTensor

variable {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]

/-- Deleted `i`-th slice sum `r_i(𝒜) = ∑_{i_2,…,i_m, δ_{i i_2⋯i_m}=0} |a_{i i_2⋯i_m}|`
(Definition 2). -/
noncomputable def offDiagSliceSum [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) (i : V) : ℝ :=
  ∑ idx : Fin m → V, if idx ⟨0, hm⟩ = i ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0

theorem offDiagSliceSum_def [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) (i : V) :
    offDiagSliceSum hm A i =
      ∑ idx : Fin m → V, if idx ⟨0, hm⟩ = i ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 := by rfl

theorem offDiagSliceSum_nonneg [SeminormedAddCommGroup R] (hm : 0 < m)
    (A : Hypermatrix m V R) (i : V) : 0 ≤ offDiagSliceSum hm A i := by
  rw [offDiagSliceSum_def]
  exact Finset.sum_nonneg fun idx _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl]

/-- A tensor `𝒜` is diagonally dominant if `|a_{i⋯i}| ≥ r_i(𝒜)` for all `i` (Definition 2). -/
def IsDiagDominantTensor [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) : Prop :=
  ∀ i : V, offDiagSliceSum hm A i ≤ ‖A (fun _ ↦ i)‖

theorem isDiagDominantTensor_def [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) :
    IsDiagDominantTensor hm A ↔ ∀ i : V, offDiagSliceSum hm A i ≤ ‖A (fun _ ↦ i)‖ := by rfl

@[simp]
theorem isDiagDominantTensor_iff [Norm R] (hm : 0 < m) {A : Hypermatrix m V R} :
    IsDiagDominantTensor hm A ↔ ∀ i : V, offDiagSliceSum hm A i ≤ ‖A (fun _ ↦ i)‖ := by rfl

/-- A tensor `𝒜` is strictly diagonally dominant if `|a_{i⋯i}| > r_i(𝒜)` for all `i`
(Definition 2). -/
def IsStrictlyDiagDominantTensor [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) : Prop :=
  ∀ i : V, offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖

theorem isStrictlyDiagDominantTensor_def [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) :
    IsStrictlyDiagDominantTensor hm A ↔
      ∀ i : V, offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖ := by rfl

@[simp]
theorem isStrictlyDiagDominantTensor_iff [Norm R] (hm : 0 < m) {A : Hypermatrix m V R} :
    IsStrictlyDiagDominantTensor hm A ↔
      ∀ i : V, offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖ := by rfl

/-- The strictly diagonally dominant index set `J(𝒜) = {i | |a_{i⋯i}| > r_i(𝒜)}`
(Definition 2). -/
def strictDiagDomSet [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) : Set V :=
  {i : V | offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖}

theorem strictDiagDomSet_def [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) :
    strictDiagDomSet hm A = {i : V | offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖} := by rfl

@[simp]
theorem mem_strictDiagDomSet_iff [Norm R] (hm : 0 < m) {A : Hypermatrix m V R} {i : V} :
    i ∈ strictDiagDomSet hm A ↔ offDiagSliceSum hm A i < ‖A (fun _ ↦ i)‖ := by rfl

/-- A tensor `𝒜` is an `H`-tensor if there exists an entrywise positive vector `x : V → ℝ`
such that for all `i`,
`∑_{i_2,…,i_m, δ_{i i_2⋯i_m}=0} |a_{i i_2⋯i_m}| x_{i_2}⋯x_{i_m} < |a_{i⋯i}| x_i^{m-1}` (§2). -/
def IsHTensor [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) : Prop :=
  ∃ x : V → ℝ, (∀ i : V, 0 < x i) ∧
    ∀ i : V,
      (∑ idx : Fin m → V,
        if idx ⟨0, hm⟩ = i ∧ ¬ IsDiagIndex idx then
          ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
        else 0) < ‖A (fun _ ↦ i)‖ * x i ^ (m - 1)

theorem isHTensor_def [Norm R] (hm : 0 < m) (A : Hypermatrix m V R) :
    IsHTensor hm A ↔
      ∃ x : V → ℝ, (∀ i : V, 0 < x i) ∧
        ∀ i : V,
          (∑ idx : Fin m → V,
            if idx ⟨0, hm⟩ = i ∧ ¬ IsDiagIndex idx then
              ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
            else 0) < ‖A (fun _ ↦ i)‖ * x i ^ (m - 1) := by rfl

/-- Every strictly diagonally dominant tensor is an `H`-tensor (take `x = 1`). -/
theorem IsStrictlyDiagDominantTensor.isHTensor [Norm R] (hm : 0 < m)
    {A : Hypermatrix m V R} (hA : IsStrictlyDiagDominantTensor hm A) :
    IsHTensor hm A := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
  simpa [offDiagSliceSum_def] using hA i

/-- If `𝒜` is an `H`-tensor over a normed field, then `0 ∉ σ(𝒜)` (§2, line 241). -/
theorem zero_not_isEigenvalue_of_isHTensor {K : Type*} [NormedField K]
    (hm : 0 < m) {A : Hypermatrix m V K} (hH : IsHTensor hm A) :
    ¬ A.IsEigenvalue 0 := by
  rintro ⟨y, hy0, hAy⟩
  obtain ⟨x, hxpos, hdom⟩ := hH
  have hex : ∃ i : V, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy0 (funext h)
  have hne : (Finset.univ : Finset V).Nonempty := let ⟨i, _⟩ := hex; ⟨i, Finset.mem_univ i⟩
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun k ↦ ‖y k‖ / x k) hne
  have hrat_pos : 0 < ‖y i₀‖ / x i₀ := by
    obtain ⟨j, hj⟩ := hex
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hxpos j)) (hi₀max j (Finset.mem_univ j))
  have hcontract0 : A.contract y i₀ = 0 := by
    have := congrFun hAy i₀; simpa using this
  rw [Hypermatrix.contract_apply_of_pos hm] at hcontract0
  let diagIdx : Fin m → V := fun _ ↦ i₀
  have hdiag_split :
      A diagIdx * (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (diagIdx k)) +
        ∑ idx ∈ Finset.univ.erase diagIdx,
          (if idx ⟨0, hm⟩ = i₀ then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (idx k) else 0) =
        0 := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun idx : Fin m → V ↦
        if idx ⟨0, hm⟩ = i₀ then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (idx k) else 0)
      (Finset.mem_univ diagIdx)
    simp only [diagIdx, ↓reduceIte] at h1
    rw [h1, hcontract0]
  have hdiag_eq :
      A diagIdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (diagIdx k) =
        -(∑ idx ∈ Finset.univ.erase diagIdx,
          if idx ⟨0, hm⟩ = i₀ then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (idx k) else 0) :=
    eq_neg_of_add_eq_zero_left hdiag_split
  have hnorm_lhs :
      ‖A diagIdx‖ * ‖y i₀‖ ^ (m - 1) =
        ‖A diagIdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (diagIdx k)‖ := by
    rw [norm_mul, norm_prod]
    simp only [diagIdx, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have hnorm_le :
      ‖A diagIdx‖ * ‖y i₀‖ ^ (m - 1) ≤
        ∑ idx : Fin m → V,
          if idx ⟨0, hm⟩ = i₀ ∧ ¬ IsDiagIndex idx then
            ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖
          else 0 := by
    rw [hnorm_lhs, hdiag_eq, norm_neg]
    calc
      ‖∑ idx ∈ Finset.univ.erase diagIdx,
          if idx ⟨0, hm⟩ = i₀ then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (idx k) else 0‖
        ≤ ∑ idx ∈ Finset.univ.erase diagIdx,
            ‖if idx ⟨0, hm⟩ = i₀ then
              A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, y (idx k) else 0‖ := norm_sum_le _ _
      _ = ∑ idx : Fin m → V,
            if idx ⟨0, hm⟩ = i₀ ∧ ¬ IsDiagIndex idx then
              ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖
            else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ diagIdx)]
        have hdiag_zero :
            (if diagIdx ⟨0, hm⟩ = i₀ ∧ ¬ IsDiagIndex diagIdx then
              ‖A diagIdx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (diagIdx k)‖ else 0) = 0 := by
          simp [diagIdx]
        rw [hdiag_zero, zero_add]
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        have hne_diag : idx ≠ diagIdx := (Finset.mem_erase.mp hidx).1
        by_cases h0 : idx ⟨0, hm⟩ = i₀
        · have hnot : ¬ IsDiagIndex idx := by
            intro hd
            apply hne_diag
            rw [(isDiagIndex_iff_eq_const hm idx).mp hd, h0]
          simp [h0, hnot, norm_mul, norm_prod]
        · simp [h0]
  have hprod_le :
      ∀ idx : Fin m → V,
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖ ≤
          (‖y i₀‖ / x i₀) ^ (m - 1) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) := by
    intro idx
    have hcard : (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hle1 :
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖ ≤
          ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ((‖y i₀‖ / x i₀) * x (idx k)) :=
      Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg (y (idx k))) fun k _ ↦
        (div_le_iff₀ (hxpos (idx k))).mp (hi₀max (idx k) (Finset.mem_univ _))
    calc
      ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖
        ≤ ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ((‖y i₀‖ / x i₀) * x (idx k)) := hle1
      _ = (‖y i₀‖ / x i₀) ^ (m - 1) * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsum_le :
      (∑ idx : Fin m → V,
        if idx ⟨0, hm⟩ = i₀ ∧ ¬ IsDiagIndex idx then
          ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ‖y (idx k)‖
        else 0) ≤
        (‖y i₀‖ / x i₀) ^ (m - 1) *
          (∑ idx : Fin m → V,
            if idx ⟨0, hm⟩ = i₀ ∧ ¬ IsDiagIndex idx then
              ‖A idx‖ * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)
            else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    split_ifs
    · have h1 := mul_le_mul_of_nonneg_left (hprod_le idx) (norm_nonneg (A idx))
      linarith
    · simp
  have hpow_pos : 0 < (‖y i₀‖ / x i₀) ^ (m - 1) := pow_pos hrat_pos _
  have hstrict := mul_lt_mul_of_pos_left (hdom i₀) hpow_pos
  have hEq :
      (‖y i₀‖ / x i₀) ^ (m - 1) * (‖A diagIdx‖ * x i₀ ^ (m - 1)) =
        ‖A diagIdx‖ * ‖y i₀‖ ^ (m - 1) := by
    have hxi : x i₀ ≠ 0 := (hxpos i₀).ne'
    rw [div_pow]
    field_simp [hxi]
  linarith [hnorm_le.trans hsum_le]

end OffDiagAndHTensor

section TensorGeneratedMatrix

variable {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]

/-- The weight `s_{ij}(𝒜)` defined in Section 3 (line 328):
`s_{ij}(𝒜) = (1 / (m - 1)) ∑_{k=2}^m ∑_{idx: idx 0 = i, idx k = j, ¬IsDiagIndex idx} |a_{idx}|`.
-/
noncomputable def tgmWeight [Norm R] (hm : 2 ≤ m) (A : Hypermatrix m V R) (i j : V) : ℝ :=
  (1 / ((m - 1 : ℕ) : ℝ)) *
    ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
      ∑ idx : Fin m → V,
        if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0

theorem tgmWeight_def [Norm R] (hm : 2 ≤ m) (A : Hypermatrix m V R) (i j : V) :
    tgmWeight hm A i j =
      (1 / ((m - 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          ∑ idx : Fin m → V,
            if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 := by
  rfl

theorem tgmWeight_nonneg [SeminormedAddCommGroup R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i j : V) : 0 ≤ tgmWeight hm A i j := by
  rw [tgmWeight_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun idx _ ↦ ?_)
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- Remark 1: `∑_j s_{ij}(𝒜) = r_i(𝒜)`, equivalently
`r_i(𝒜) = s_{ii}(𝒜) + ∑_{j ≠ i} s_{ij}(𝒜)`. -/
theorem sum_tgmWeight_eq_offDiagSliceSum [Norm R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i : V) :
    ∑ j : V, tgmWeight hm A i j = offDiagSliceSum (by omega) A i := by
  simp only [tgmWeight_def, offDiagSliceSum_def, ← Finset.mul_sum]
  have hcomm :
      ∑ j : V, ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
          ∑ idx : Fin m → V,
            (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) =
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), ∑ j : V,
          ∑ idx : Fin m → V,
            (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) :=
    Finset.sum_comm
  rw [hcomm]
  have hinner : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
      ∑ j : V, ∑ idx : Fin m → V,
          (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) =
        ∑ idx : Fin m → V,
          if idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0 := by
    intro k _
    have hcomm2 :
        ∑ j : V, ∑ idx : Fin m → V,
            (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) =
          ∑ idx : Fin m → V, ∑ j : V,
            (if idx ⟨0, by omega⟩ = i ∧ idx k = j ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) :=
      Finset.sum_comm
    rw [hcomm2]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h0 : idx ⟨0, by omega⟩ = i ∧ ¬ IsDiagIndex idx
    · rw [Finset.sum_eq_single (idx k)]
      · simp [h0]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2⟩ h0
      · rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show m - 1 ≠ 0 by omega)
  field_simp [hm1]

/-- Corollary of Remark 1: `r_i(𝒜) = s_{ii}(𝒜) + ∑_{j ≠ i} s_{ij}(𝒜)`. -/
theorem offDiagSliceSum_eq_tgmWeight_add_sum [Norm R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i : V) :
    offDiagSliceSum (by omega) A i =
      tgmWeight hm A i i + ∑ j ∈ Finset.univ.erase i, tgmWeight hm A i j := by
  rw [← sum_tgmWeight_eq_offDiagSliceSum hm A i,
    Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- For `m = 2`, the self-weight `s_{ii}(𝒜)` vanishes identically. -/
theorem tgmWeight_self_eq_zero_two [Norm R] (A : Hypermatrix 2 V R) (i : V) :
    tgmWeight (le_refl 2) A i i = 0 := by
  rw [tgmWeight_def]
  suffices h : ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 2),
      ∑ idx : Fin 2 → V,
        (if idx ⟨0, by omega⟩ = i ∧ idx k = i ∧ ¬ IsDiagIndex idx then ‖A idx‖ else 0) = 0 by
    rw [h, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
  have hk1 : k = ⟨1, by omega⟩ := by
    have hne : k ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hk).1
    fin_cases k
    · exact absurd rfl hne
    · rfl
  split_ifs with h
  · exfalso
    apply h.2.2
    intro a b
    have h0 : idx 0 = i := h.1
    have h1 : idx 1 = i := by simpa [hk1] using h.2.1
    fin_cases a <;> fin_cases b <;> simp [h0, h1]
  · rfl

/-- Shifting a tensor by a scalar multiple of the unit tensor leaves `s_{ij}` unchanged:
`s_{ij}(λ ℐ - 𝒜) = s_{ij}(𝒜)`. -/
theorem tgmWeight_shift_diag {K : Type*} [SeminormedRing K] [One K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (lam : K) (i j : V) :
    tgmWeight hm (lam • Hypermatrix.unitTensor m V - A) i j = tgmWeight hm A i j := by
  simp only [tgmWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with h
  · have hne : ∃ a b : Fin m, idx a ≠ idx b := by
      have := h.2.2; rw [isDiagIndex_def] at this; push Not at this; exact this
    obtain ⟨a, b, hab⟩ := hne
    have hu : (Hypermatrix.unitTensor m V : Hypermatrix m V K) idx = 0 := by
      rw [Hypermatrix.unitTensor_def]
      exact Hypermatrix.diagonalTensor_apply_of_ne _ hab
    rw [Pi.sub_apply, Pi.smul_apply, hu, smul_zero, zero_sub, norm_neg]
  · rfl

/-- Shifting a tensor by a scalar multiple of the unit tensor leaves `r_i` unchanged:
`r_i(λ ℐ - 𝒜) = r_i(𝒜)`. -/
theorem offDiagSliceSum_shift_diag {K : Type*} [SeminormedRing K] [One K] (hm : 2 ≤ m)
    (A : Hypermatrix m V K) (lam : K) (i : V) :
    offDiagSliceSum (by omega) (lam • Hypermatrix.unitTensor m V - A) i =
      offDiagSliceSum (by omega) A i := by
  rw [← sum_tgmWeight_eq_offDiagSliceSum hm, ← sum_tgmWeight_eq_offDiagSliceSum hm]
  exact Finset.sum_congr rfl fun j _ ↦ tgmWeight_shift_diag hm A lam i j

/-- The tensor-generated matrix `A ∈ ℝ^{V × V}` of a tensor `𝒜` (Definition 1):
`A_{ii} = |a_{i⋯i}| - s_{ii}(𝒜)` and `A_{ij} = s_{ij}(𝒜)` for `i ≠ j`. -/
noncomputable def tensorGeneratedMatrix [Norm R] (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    Matrix V V ℝ :=
  fun i j ↦ if i = j then ‖A (fun _ ↦ i)‖ - tgmWeight hm A i i else tgmWeight hm A i j

theorem tensorGeneratedMatrix_def [Norm R] (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    tensorGeneratedMatrix hm A =
      fun i j ↦ if i = j then ‖A (fun _ ↦ i)‖ - tgmWeight hm A i i else tgmWeight hm A i j := by
  rfl

@[simp]
theorem tensorGeneratedMatrix_apply_self [Norm R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i : V) :
    tensorGeneratedMatrix hm A i i = ‖A (fun _ ↦ i)‖ - tgmWeight hm A i i := by
  simp [tensorGeneratedMatrix_def]

@[simp]
theorem tensorGeneratedMatrix_apply_ne [Norm R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) {i j : V} (hij : i ≠ j) :
    tensorGeneratedMatrix hm A i j = tgmWeight hm A i j := by
  simp [tensorGeneratedMatrix_def, hij]

/-- Off-diagonal row sum `P_i(A)` of the tensor-generated matrix equals
`∑_{j ≠ i} s_{ij}(𝒜)`. -/
theorem offDiagRowSum_tensorGeneratedMatrix [SeminormedAddCommGroup R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i : V) :
    (tensorGeneratedMatrix hm A).offDiagRowSum i =
      ∑ j ∈ Finset.univ.erase i, tgmWeight hm A i j := by
  rw [Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [tensorGeneratedMatrix_apply_ne hm A hij, Real.norm_of_nonneg (tgmWeight_nonneg hm A i j)]

/-- Off-diagonal column sum `Q_i(A)` of the tensor-generated matrix equals
`∑_{j ≠ i} s_{ji}(𝒜)`. -/
theorem offDiagColSum_tensorGeneratedMatrix [SeminormedAddCommGroup R] (hm : 2 ≤ m)
    (A : Hypermatrix m V R) (i : V) :
    (tensorGeneratedMatrix hm A).offDiagColSum i =
      ∑ j ∈ Finset.univ.erase i, tgmWeight hm A j i := by
  rw [Matrix.offDiagColSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [tensorGeneratedMatrix_apply_ne hm A hji, Real.norm_of_nonneg (tgmWeight_nonneg hm A j i)]

end TensorGeneratedMatrix

section MatrixDominanceClasses

variable {n R : Type*}

/-- Doubly diagonally dominant matrix `DD_n` (§3.1, eq. `\eqref{defdd}`):
`P_i(A) P_j(A) ≤ ‖A i i‖ ‖A j j‖` for all `i ≠ j`. -/
def IsDoublyDiagDominant [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R) : Prop :=
  ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j ≤ ‖A i i‖ * ‖A j j‖

theorem isDoublyDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R) :
    IsDoublyDiagDominant A ↔
      ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j ≤ ‖A i i‖ * ‖A j j‖ := by rfl

@[simp]
theorem isDoublyDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {A : Matrix n n R} :
    IsDoublyDiagDominant A ↔
      ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j ≤ ‖A i i‖ * ‖A j j‖ := by rfl

/-- Strictly doubly diagonally dominant matrix `SDD_n` (§3.1). -/
def IsStrictlyDoublyDiagDominant [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R) : Prop :=
  ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖

theorem isStrictlyDoublyDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R) :
    IsStrictlyDoublyDiagDominant A ↔
      ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ := by rfl

@[simp]
theorem isStrictlyDoublyDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {A : Matrix n n R} :
    IsStrictlyDoublyDiagDominant A ↔
      ∀ i j : n, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ := by rfl

/-- `γ`-diagonally dominant matrix `D_n^γ` (§3.1, eq. `\eqref{defo1}`):
`γ P_i(A) + (1 - γ) Q_i(A) ≤ ‖A i i‖` for all `i`. -/
def IsGammaDiagDominant [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ) (A : Matrix n n R) : Prop :=
  ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i ≤ ‖A i i‖

theorem isGammaDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ) (A : Matrix n n R) :
    IsGammaDiagDominant γ A ↔
      ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i ≤ ‖A i i‖ := by rfl

@[simp]
theorem isGammaDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {γ : ℝ} {A : Matrix n n R} :
    IsGammaDiagDominant γ A ↔
      ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i ≤ ‖A i i‖ := by rfl

/-- Strictly `γ`-diagonally dominant matrix `SD_n^γ` (§3.1). -/
def IsStrictlyGammaDiagDominant [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) : Prop :=
  ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i < ‖A i i‖

theorem isStrictlyGammaDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) :
    IsStrictlyGammaDiagDominant γ A ↔
      ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i < ‖A i i‖ := by rfl

@[simp]
theorem isStrictlyGammaDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {γ : ℝ}
    {A : Matrix n n R} :
    IsStrictlyGammaDiagDominant γ A ↔
      ∀ i : n, γ * A.offDiagRowSum i + (1 - γ) * A.offDiagColSum i < ‖A i i‖ := by rfl

/-- Product `γ`-diagonally dominant matrix `PD_n^γ` (§3.1, eq. `\eqref{defo2}`):
`P_i(A)^γ Q_i(A)^{1-γ} ≤ ‖A i i‖` for all `i`. -/
def IsProdGammaDiagDominant [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) : Prop :=
  ∀ i : n, A.ostrowskiRadius γ i ≤ ‖A i i‖

theorem isProdGammaDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) :
    IsProdGammaDiagDominant γ A ↔ ∀ i : n, A.ostrowskiRadius γ i ≤ ‖A i i‖ := by rfl

@[simp]
theorem isProdGammaDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {γ : ℝ}
    {A : Matrix n n R} :
    IsProdGammaDiagDominant γ A ↔ ∀ i : n, A.ostrowskiRadius γ i ≤ ‖A i i‖ := by rfl

/-- Strictly product `γ`-diagonally dominant matrix `SPD_n^γ` (§3.1). -/
def IsStrictlyProdGammaDiagDominant [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) : Prop :=
  ∀ i : n, A.ostrowskiRadius γ i < ‖A i i‖

theorem isStrictlyProdGammaDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (γ : ℝ)
    (A : Matrix n n R) :
    IsStrictlyProdGammaDiagDominant γ A ↔ ∀ i : n, A.ostrowskiRadius γ i < ‖A i i‖ := by rfl

@[simp]
theorem isStrictlyProdGammaDiagDominant_iff [Fintype n] [DecidableEq n] [Norm R] {γ : ℝ}
    {A : Matrix n n R} :
    IsStrictlyProdGammaDiagDominant γ A ↔ ∀ i : n, A.ostrowskiRadius γ i < ‖A i i‖ := by rfl

/-- Generalized diagonally dominant matrix `GSD_n` (§3.1): exists positive diagonal `D` such
that `A D` is strictly row diagonally dominant. -/
def IsGenDiagDominant [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix n n 𝕜) : Prop :=
  ∃ d : n → ℝ, (∀ i, 0 < d i) ∧ (A * Matrix.diagonal fun i ↦ (d i : 𝕜)).IsStrictlyRowDiagDominant

theorem isGenDiagDominant_def [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix n n 𝕜) :
    IsGenDiagDominant A ↔
      ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
        (A * Matrix.diagonal fun i ↦ (d i : 𝕜)).IsStrictlyRowDiagDominant := by rfl

/-- Generalized `γ`-diagonally dominant matrix `GSD_n^γ` (§3.1). -/
def IsGenGammaDiagDominant [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (γ : ℝ)
    (A : Matrix n n 𝕜) : Prop :=
  ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
    IsStrictlyGammaDiagDominant γ (A * Matrix.diagonal fun i ↦ (d i : 𝕜))

theorem isGenGammaDiagDominant_def [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (γ : ℝ)
    (A : Matrix n n 𝕜) :
    IsGenGammaDiagDominant γ A ↔
      ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
        IsStrictlyGammaDiagDominant γ (A * Matrix.diagonal fun i ↦ (d i : 𝕜)) := by rfl

/-- Generalized product `γ`-diagonally dominant matrix `GSPD_n^γ` (§3.1). -/
def IsGenProdGammaDiagDominant [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (γ : ℝ)
    (A : Matrix n n 𝕜) : Prop :=
  ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
    IsStrictlyProdGammaDiagDominant γ (A * Matrix.diagonal fun i ↦ (d i : 𝕜))

theorem isGenProdGammaDiagDominant_def [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (γ : ℝ)
    (A : Matrix n n 𝕜) :
    IsGenProdGammaDiagDominant γ A ↔
      ∃ d : n → ℝ, (∀ i, 0 < d i) ∧
        IsStrictlyProdGammaDiagDominant γ (A * Matrix.diagonal fun i ↦ (d i : 𝕜)) := by rfl

/-- `S`-part of the deleted row sum `r_i^S(A) = ∑_{j ∈ S \ {i}} ‖A i j‖` (§5, line 1113). -/
noncomputable def offDiagRowSumS [DecidableEq n] [Norm R] (A : Matrix n n R)
    (S : Finset n) (i : n) : ℝ :=
  ∑ j ∈ S.erase i, ‖A i j‖

theorem offDiagRowSumS_def [DecidableEq n] [Norm R] (A : Matrix n n R)
    (S : Finset n) (i : n) :
    offDiagRowSumS A S i = ∑ j ∈ S.erase i, ‖A i j‖ := by rfl

theorem offDiagRowSumS_nonneg [DecidableEq n] [SeminormedAddCommGroup R]
    (A : Matrix n n R) (S : Finset n) (i : n) : 0 ≤ offDiagRowSumS A S i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Complement `S̄`-part of the deleted row sum `r_i^{S̄}(A) = ∑_{j ∈ Sᶜ \ {i}} ‖A i j‖` (§5). -/
noncomputable def offDiagRowSumComplS [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R)
    (S : Finset n) (i : n) : ℝ :=
  ∑ j ∈ Sᶜ.erase i, ‖A i j‖

theorem offDiagRowSumComplS_def [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R)
    (S : Finset n) (i : n) :
    offDiagRowSumComplS A S i = ∑ j ∈ Sᶜ.erase i, ‖A i j‖ := by rfl

theorem offDiagRowSumComplS_nonneg [Fintype n] [DecidableEq n] [SeminormedAddCommGroup R]
    (A : Matrix n n R) (S : Finset n) (i : n) : 0 ≤ offDiagRowSumComplS A S i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Partition identity `r_i(A) = r_i^S(A) + r_i^{S̄}(A)` (§5, line 1112). -/
theorem offDiagRowSumS_add_compl [Fintype n] [DecidableEq n] [Norm R] (A : Matrix n n R)
    (S : Finset n) (i : n) :
    offDiagRowSumS A S i + offDiagRowSumComplS A S i = A.offDiagRowSum i := by
  rw [offDiagRowSumS_def, offDiagRowSumComplS_def, Matrix.offDiagRowSum_def]
  have hdisj : Disjoint (S.erase i) (Sᶜ.erase i) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_compl.mp (Finset.mem_erase.mp hx2).2) (Finset.mem_erase.mp hx1).2
  rw [← Finset.sum_union hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
  tauto

/-- Strictly `S`-diagonally dominant matrix (Definition 8). -/
def IsStrictlySDiagDominant [Fintype n] [DecidableEq n] [Norm R] (S : Finset n)
    (A : Matrix n n R) : Prop :=
  (∀ i ∈ S, offDiagRowSumS A S i < ‖A i i‖) ∧
  (∀ i ∈ S, ∀ j ∈ Sᶜ,
    offDiagRowSumComplS A S i * offDiagRowSumS A S j <
      (‖A i i‖ - offDiagRowSumS A S i) * (‖A j j‖ - offDiagRowSumComplS A S j))

theorem isStrictlySDiagDominant_def [Fintype n] [DecidableEq n] [Norm R] (S : Finset n)
    (A : Matrix n n R) :
    IsStrictlySDiagDominant S A ↔
      (∀ i ∈ S, offDiagRowSumS A S i < ‖A i i‖) ∧
      (∀ i ∈ S, ∀ j ∈ Sᶜ,
        offDiagRowSumComplS A S i * offDiagRowSumS A S j <
          (‖A i i‖ - offDiagRowSumS A S i) * (‖A j j‖ - offDiagRowSumComplS A S j)) := by rfl

end MatrixDominanceClasses

section GraphAndWeaklyChained

variable {m : ℕ} {V R : Type*}

/-- Representation matrix `R(|𝒜|)` of a tensor `𝒜` (Definition 4, line 598):
`R(|𝒜|)_{ij} = ∑_{i_2,…,i_m : j ∈ {i_2,…,i_m}} |a_{i i_2⋯i_m}|`. -/
noncomputable def repMatrix [Fintype V] [DecidableEq V] [Norm R] (hm : 0 < m)
    (A : Hypermatrix m V R) : Matrix V V ℝ :=
  fun i j ↦
    ∑ idx : Fin m → V,
      if idx ⟨0, hm⟩ = i ∧ ∃ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), idx k = j then ‖A idx‖
      else 0

theorem repMatrix_def [Fintype V] [DecidableEq V] [Norm R] (hm : 0 < m)
    (A : Hypermatrix m V R) :
    repMatrix hm A = fun i j ↦
      ∑ idx : Fin m → V,
        if idx ⟨0, hm⟩ = i ∧ ∃ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), idx k = j then ‖A idx‖
        else 0 := by rfl

@[simp]
theorem repMatrix_apply [Fintype V] [DecidableEq V] [Norm R] (hm : 0 < m)
    (A : Hypermatrix m V R) (i j : V) :
    repMatrix hm A i j =
      ∑ idx : Fin m → V,
        if idx ⟨0, hm⟩ = i ∧ ∃ k ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), idx k = j then ‖A idx‖
        else 0 := by rfl

/-- Directed graph `graph M` of a square matrix `M`: `(i, j)` is an edge iff `M i j ≠ 0`. -/
def matrixDigraph [Zero R] (M : Matrix V V R) (i j : V) : Prop :=
  M i j ≠ 0

theorem matrixDigraph_def [Zero R] (M : Matrix V V R) (i j : V) :
    matrixDigraph M i j ↔ M i j ≠ 0 := by rfl

@[simp]
theorem matrixDigraph_iff [Zero R] {M : Matrix V V R} {i j : V} :
    matrixDigraph M i j ↔ M i j ≠ 0 := by rfl

/-- A nonempty directed walk from `i` to `j` in a directed graph `E` (Definition 5(ii)). -/
def HasDirectedWalk (E : V → V → Prop) (i j : V) : Prop :=
  Relation.TransGen E i j

theorem hasDirectedWalk_def (E : V → V → Prop) (i j : V) :
    HasDirectedWalk E i j ↔ Relation.TransGen E i j := by rfl

@[simp]
theorem hasDirectedWalk_iff {E : V → V → Prop} {i j : V} :
    HasDirectedWalk E i j ↔ Relation.TransGen E i j := by rfl

/-- Weakly chained diagonally dominant tensor (Definition 6), using the
canonical associated directed graph `Hypermatrix.digraph`. -/
def IsWeaklyChainedDiagDominantTensor [Fintype V] [DecidableEq V] [Norm R] [Zero R] (hm : 0 < m)
    (A : Hypermatrix m V R) : Prop :=
  IsDiagDominantTensor hm A ∧
  (strictDiagDomSet hm A).Nonempty ∧
  ∀ i : V, i ∉ strictDiagDomSet hm A →
    ∃ j ∈ strictDiagDomSet hm A, HasDirectedWalk A.digraph.Adj i j

theorem isWeaklyChainedDiagDominantTensor_def [Fintype V] [DecidableEq V] [Norm R] [Zero R]
    (hm : 0 < m) (A : Hypermatrix m V R) :
    IsWeaklyChainedDiagDominantTensor hm A ↔
      IsDiagDominantTensor hm A ∧
      (strictDiagDomSet hm A).Nonempty ∧
      ∀ i : V, i ∉ strictDiagDomSet hm A →
        ∃ j ∈ strictDiagDomSet hm A, HasDirectedWalk A.digraph.Adj i j := by rfl

end GraphAndWeaklyChained

section StrongSymmetry

variable {m : ℕ} {V R : Type*} [DecidableEq V]

/-- The support set `[(i_1 ⋯ i_m)]` of distinct indices appearing in a multi-index
(Definition 7, line 886). -/
def indexSupport (idx : Fin m → V) : Finset V :=
  Finset.univ.image idx

theorem indexSupport_def (idx : Fin m → V) :
    indexSupport idx = Finset.univ.image idx := by rfl

@[simp]
theorem mem_indexSupport_iff {idx : Fin m → V} {v : V} :
    v ∈ indexSupport idx ↔ ∃ k : Fin m, idx k = v := by
  simp [indexSupport_def]

/-- Strong symmetry of a tensor `𝒜` (Definition 7):
entries agree whenever their multi-indices have the same set of distinct elements. -/
def IsStronglySymmetric (A : Hypermatrix m V R) : Prop :=
  ∀ idx₁ idx₂ : Fin m → V, indexSupport idx₁ = indexSupport idx₂ → A idx₁ = A idx₂

theorem isStronglySymmetric_def (A : Hypermatrix m V R) :
    IsStronglySymmetric A ↔
      ∀ idx₁ idx₂ : Fin m → V, indexSupport idx₁ = indexSupport idx₂ → A idx₁ = A idx₂ := by rfl

/-- Every strongly symmetric tensor is symmetric. -/
theorem IsStronglySymmetric.isSymmetric {A : Hypermatrix m V R} (hA : IsStronglySymmetric A) :
    A.IsSymmetric := by
  intro σ idx
  apply hA
  ext v
  simp only [mem_indexSupport_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩

/-- A real tensor `𝒜` is a strongly symmetric hierarchically dominated nonnegative (HDN) tensor
(Qi–Xu–Xu 2014, `\cite{stronglysymmetric}`, §4.2 line 933) if it admits a nonnegative hierarchical
elimination (Möbius) representation
`A idx = ∑_{T : indexSupport idx ⊆ T ∧ T.card ≤ m} h T` with `h T ≥ 0`. -/
def IsHierarchicallyDominatedNonneg [Fintype V] (A : Hypermatrix m V ℝ) : Prop :=
  ∃ h : Finset V → ℝ, (∀ T : Finset V, 0 ≤ h T) ∧
    ∀ idx : Fin m → V,
      A idx =
        ∑ T ∈ Finset.univ.filter (fun T : Finset V ↦ indexSupport idx ⊆ T ∧ T.card ≤ m), h T

theorem isHierarchicallyDominatedNonneg_def [Fintype V] (A : Hypermatrix m V ℝ) :
    IsHierarchicallyDominatedNonneg A ↔
      ∃ h : Finset V → ℝ, (∀ T : Finset V, 0 ≤ h T) ∧
        ∀ idx : Fin m → V,
          A idx =
            ∑ T ∈ Finset.univ.filter (fun T : Finset V ↦ indexSupport idx ⊆ T ∧ T.card ≤ m),
              h T := by rfl

/-- Every strongly symmetric hierarchically dominated nonnegative tensor is entrywise
nonnegative. -/
theorem IsHierarchicallyDominatedNonneg.isNonneg [Fintype V] {A : Hypermatrix m V ℝ}
    (hA : IsHierarchicallyDominatedNonneg A) : A.IsNonneg := by
  obtain ⟨h, hh, hrep⟩ := hA
  intro idx
  rw [hrep idx]
  exact Finset.sum_nonneg fun T _ ↦ hh T

/-- Every strongly symmetric hierarchically dominated nonnegative tensor is strongly symmetric. -/
theorem IsHierarchicallyDominatedNonneg.isStronglySymmetric [Fintype V] {A : Hypermatrix m V ℝ}
    (hA : IsHierarchicallyDominatedNonneg A) : IsStronglySymmetric A := by
  obtain ⟨h, _, hrep⟩ := hA
  intro idx₁ idx₂ hsupp
  rw [hrep idx₁, hrep idx₂, hsupp]

/-- Hierarchical monotonicity: if `[(idx₁)] ⊆ [(idx₂)]`, then `A idx₂ ≤ A idx₁`. -/
theorem IsHierarchicallyDominatedNonneg.anti_of_subset [Fintype V] {A : Hypermatrix m V ℝ}
    (hA : IsHierarchicallyDominatedNonneg A) {idx₁ idx₂ : Fin m → V}
    (hsub : indexSupport idx₁ ⊆ indexSupport idx₂) : A idx₂ ≤ A idx₁ := by
  obtain ⟨h, hh, hrep⟩ := hA
  rw [hrep idx₁, hrep idx₂]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ ↦ hh T)
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
  exact ⟨hsub.trans hT.1, hT.2⟩

/-- Qi–Xu–Xu (2014) complete positivity of strongly symmetric hierarchically dominated nonnegative
tensors: `A idx = ∑_T h T * ∏ k, (1_T)(idx k)`, hence `A = ∑_k (u^{(k)})^{\otimes m}` with
entrywise nonnegative vectors `u^{(k)}` (when `1 ≤ m`). -/
theorem IsHierarchicallyDominatedNonneg.completelyPositive [Fintype V] (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : IsHierarchicallyDominatedNonneg A) :
    ∃ (r : ℕ) (u : Fin r → V → ℝ), (∀ t v, 0 ≤ u t v) ∧
      ∀ idx : Fin m → V, A idx = ∑ t : Fin r, ∏ k : Fin m, u t (idx k) := by
  obtain ⟨h, hh, hrep⟩ := hA
  let s : Finset (Finset V) := Finset.univ.filter (fun T : Finset V ↦ T.card ≤ m)
  let e : Fin s.card ≃ {T : Finset V // T ∈ s} := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨s.card,
    fun t v ↦ (h (e t).1) ^ ((1 : ℝ) / (m : ℝ)) * (if v ∈ (e t).1 then 1 else 0),
    fun t v ↦ mul_nonneg (Real.rpow_nonneg (hh _) _) (by split_ifs <;> norm_num),
    fun idx ↦ ?_⟩
  rw [hrep idx]
  have hprod : ∀ t : Fin s.card,
      ∏ k : Fin m, ((h (e t).1) ^ ((1 : ℝ) / (m : ℝ)) * (if idx k ∈ (e t).1 then 1 else 0)) =
        if indexSupport idx ⊆ (e t).1 then h (e t).1 else 0 := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hpow : ((h (e t).1) ^ ((1 : ℝ) / (m : ℝ))) ^ m = h (e t).1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hh _)]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hm0, Real.rpow_one]
    rw [hpow]
    by_cases hsub : indexSupport idx ⊆ (e t).1
    · have hall : ∀ k : Fin m, idx k ∈ (e t).1 := fun k ↦
        hsub (mem_indexSupport_iff.mpr ⟨k, rfl⟩)
      simp [hsub, hall]
    · have hex : ∃ k : Fin m, idx k ∉ (e t).1 := by
        by_contra hnone; push Not at hnone
        apply hsub; intro v hv
        obtain ⟨k, rfl⟩ := mem_indexSupport_iff.mp hv
        exact hnone k
      obtain ⟨k₀, hk₀⟩ := hex
      have hzero : (∏ k : Fin m, if idx k ∈ (e t).1 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
      simp [hsub, hzero]
  simp_rw [hprod]
  rw [Equiv.sum_comp e (fun T : {T : Finset V // T ∈ s} ↦
    if indexSupport idx ⊆ T.1 then h T.1 else 0)]
  rw [Finset.sum_coe_sort s (fun T : Finset V ↦ if indexSupport idx ⊆ T then h T else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Every even-order strongly symmetric hierarchically dominated nonnegative tensor is positive
semidefinite (`§4.2`, line 934). -/
theorem IsHierarchicallyDominatedNonneg.isPositiveSemidefiniteTensor [Fintype V]
    (hm : 1 ≤ m) (heven : Even m) {A : Hypermatrix m V ℝ}
    (hA : IsHierarchicallyDominatedNonneg A) : IsPositiveSemidefiniteTensor A := by
  obtain ⟨r, u, _, hcp⟩ := hA.completelyPositive hm
  intro x
  rw [Hypermatrix.eval_def]
  have hrew :
      ∑ idx : Fin m → V, A idx * ∏ k : Fin m, x (idx k) =
        ∑ t : Fin r, (∑ v : V, u t v * x v) ^ m := by
    simp_rw [hcp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hmul : ∀ idx : Fin m → V,
        (∏ k : Fin m, u t (idx k)) * (∏ k : Fin m, x (idx k)) =
          ∏ k : Fin m, (u t (idx k) * x (idx k)) := fun idx ↦ by
      rw [← Finset.prod_mul_distrib]
    simp_rw [hmul]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (v : V) ↦ u t v * x v)]
    simp [Finset.prod_const]
  rw [hrew]
  exact Finset.sum_nonneg fun t _ ↦ heven.pow_nonneg _

end StrongSymmetry

end Papers.arxiv_2410_18592
