module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Partial Matrix-Vector Products, Iteration Recurrences, and Spectral Bridges (`arXiv:2407.01098`)

Core deterministic definitions and algebraic/spectral infrastructure for straggler-tolerant
stationary iterative methods (`arXiv:2407.01098`):
1. Diagonal row-selection matrices `rowSelectionMatrix` ($D_{\mathcal{T}} = \sum_{i \in \mathcal{T}}
   e_i e_i^{\top}$), partial matrix-vector products `partialMatVec` ($A \times_{\mathcal{T}} f$),
   concrete $N = 4$ controller-worker examples (`cartoon1_partialMatVec`, `cartoon2_partialMatVec`),
   perturbation matrices `errMatrix` ($E_{\mathcal{T}} = \widehat{\omega}(I - D_{\mathcal{T}})A$),
   and rank-deficiency / unit-eigenvalue multiplicity when $|\mathcal{T}| < N$.
2. Right-to-left ordered matrix products `revProd`, time-inhomogeneous affine matrix recurrences
   `affineMatrixIter`, classical Richardson iterates `classicalRichardsonIter` (built on
   `Matrix.richardsonStep`), and straggler-tolerant Richardson iterates `stragglerRichardsonIter`.
3. Real-to-complex spectral-radius convergence bridges (`spectralRadius ℂ (G.map Complex.ofReal) <
   1` iff $G^m \to 0$, invertibility of $I - G$, and convergence of finite Neumann sums).

## Main declarations

- `Papers.arxiv_2407_01098.rowSelectionMatrix`, `Papers.arxiv_2407_01098.partialMatVec`,
  `Papers.arxiv_2407_01098.partialMatVec_eq_rowSelectionMatrix_mulVec`,
  `Papers.arxiv_2407_01098.cartoon1_partialMatVec`,
  `Papers.arxiv_2407_01098.cartoon2_partialMatVec`,
  `Papers.arxiv_2407_01098.errMatrix`,
  `Papers.arxiv_2407_01098.one_sub_smul_rowSelectionMatrix_mul_eq`.
- `Papers.arxiv_2407_01098.det_smul_rowSelectionMatrix_mul_eq_zero`,
  `Papers.arxiv_2407_01098.pow_X_sub_one_dvd_charpoly_one_sub_smul_rowSelectionMatrix_mul`,
  `Papers.arxiv_2407_01098.vecMul_single_one_sub_smul_rowSelectionMatrix_mul`,
  `Papers.arxiv_2407_01098.exists_eigenvector_one_of_card_lt`,
  `Papers.arxiv_2407_01098.sum_powersetCard_rowSelectionMatrix`.
- `Papers.arxiv_2407_01098.revProd`, `Papers.arxiv_2407_01098.affineMatrixIter`,
  `Papers.arxiv_2407_01098.affineMatrixIter_eq_revProd_add_sum`,
  `Papers.arxiv_2407_01098.classicalRichardsonIter`,
  `Papers.arxiv_2407_01098.stragglerRichardsonStep`,
  `Papers.arxiv_2407_01098.stragglerRichardsonIter`.
- `Papers.arxiv_2407_01098.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one`,
  `Papers.arxiv_2407_01098.isUnit_one_sub_of_spectralRadius_map_lt_one`,
  `Papers.arxiv_2407_01098.tendsto_geom_sum_of_spectralRadius_map_lt_one`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 2 and
Section 3 (`\label{eq:ric0}`, lines 295–399).

## Formalization Notes

None in the definitions and deterministic identities covered by this module.
-/

public section

namespace Papers.arxiv_2407_01098

open Filter Polynomial Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section PartialMatVecDefs

variable {ι R : Type*}

/-- Diagonal row-selection matrix $D_U = \sum_{i \in U} e_i e_i^{\top}$, whose diagonal entry is
`1` on `U` and `0` off `U`. -/
def rowSelectionMatrix [DecidableEq ι] [Zero R] [One R] (U : Finset ι) : Matrix ι ι R :=
  Matrix.diagonal fun i ↦ if i ∈ U then 1 else 0

/-- Definitional unfolding of `rowSelectionMatrix`. -/
theorem rowSelectionMatrix_def [DecidableEq ι] [Zero R] [One R] (U : Finset ι) :
    rowSelectionMatrix (R := R) U = Matrix.diagonal fun i ↦ if i ∈ U then 1 else 0 := by
  rfl

@[simp, grind =]
theorem rowSelectionMatrix_apply_eq [DecidableEq ι] [Zero R] [One R] (U : Finset ι) (i : ι) :
    rowSelectionMatrix (R := R) U i i = if i ∈ U then 1 else 0 := by
  simp [rowSelectionMatrix_def]

@[simp, grind =]
theorem rowSelectionMatrix_apply_ne [DecidableEq ι] [Zero R] [One R] (U : Finset ι)
    {i j : ι} (hij : i ≠ j) : rowSelectionMatrix (R := R) U i j = 0 := by
  simp [rowSelectionMatrix_def, hij]

@[simp, grind =]
theorem rowSelectionMatrix_univ [Fintype ι] [DecidableEq ι] [Zero R] [One R] :
    rowSelectionMatrix (R := R) (Finset.univ : Finset ι) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp, grind =]
theorem rowSelectionMatrix_empty [DecidableEq ι] [Zero R] [One R] :
    rowSelectionMatrix (R := R) (∅ : Finset ι) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem rowSelectionMatrix_transpose [DecidableEq ι] [Zero R] [One R] (U : Finset ι) :
    (rowSelectionMatrix (R := R) U)ᵀ = rowSelectionMatrix (R := R) U := by
  rw [rowSelectionMatrix_def, Matrix.diagonal_transpose]

/-- Left multiplication by `rowSelectionMatrix U` retains rows in `U`. -/
@[simp, grind =]
theorem rowSelectionMatrix_mul_apply_of_mem [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) {U : Finset ι} {i : ι} (hi : i ∈ U) (j : ι) :
    (rowSelectionMatrix (R := R) U * A) i j = A i j := by
  rw [rowSelectionMatrix_def, Matrix.diagonal_mul]
  simp [hi]

/-- Left multiplication by `rowSelectionMatrix U` zeroes rows outside `U`. -/
@[simp, grind =]
theorem rowSelectionMatrix_mul_apply_of_notMem [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) {U : Finset ι} {i : ι} (hi : i ∉ U) (j : ι) :
    (rowSelectionMatrix (R := R) U * A) i j = 0 := by
  rw [rowSelectionMatrix_def, Matrix.diagonal_mul]
  simp [hi]

/-- `rowSelectionMatrix U` equals the sum of canonical rank-one outer products
$\sum_{i \in U} e_i e_i^{\top}$. -/
theorem rowSelectionMatrix_eq_sum_vecMulVec [DecidableEq ι] [Semiring R] (U : Finset ι) :
    rowSelectionMatrix (R := R) U =
      ∑ i ∈ U, Matrix.vecMulVec (Pi.single i (1 : R)) (Pi.single i (1 : R)) := by
  ext r c
  rw [Matrix.sum_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [rowSelectionMatrix_apply_eq]
    by_cases hr : r ∈ U
    · simp only [hr, ↓reduceIte, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      symm
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr.symm]
      · intro hrU; exact (hrU hr).elim
    · simp only [hr, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : r ≠ k := fun h ↦ hr (h ▸ hk)
      simp [Matrix.vecMulVec_apply, hkr]
  · rw [rowSelectionMatrix_apply_ne U hrc]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkr : k = r
    · subst hkr; simp [Matrix.vecMulVec_apply, Ne.symm hrc]
    · simp [Matrix.vecMulVec_apply, hkr]

@[simp]
theorem rowSelectionMatrix_mul_self [Fintype ι] [DecidableEq ι] [Semiring R] (U : Finset ι) :
    rowSelectionMatrix (R := R) U * rowSelectionMatrix (R := R) U = rowSelectionMatrix U := by
  rw [rowSelectionMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; by_cases hi : i ∈ U <;> simp [hi]

/-- Every real row-selection matrix has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_rowSelectionMatrix_le_one [Fintype ι] [DecidableEq ι] (U : Finset ι) :
    ‖rowSelectionMatrix (R := ℝ) U‖ ≤ 1 := by
  rw [rowSelectionMatrix_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  by_cases hi : i ∈ U <;> simp [hi]

/-- Partial matrix-vector product $A \times_U f$ retaining rows indexed by `U` and setting rows
outside `U` to zero. -/
def partialMatVec [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (U : Finset ι) (f : ι → R) : ι → R :=
  fun i ↦ if i ∈ U then (A *ᵥ f) i else 0

/-- Definitional unfolding of `partialMatVec`. -/
theorem partialMatVec_def [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (U : Finset ι) (f : ι → R) :
    partialMatVec A U f = fun i ↦ if i ∈ U then (A *ᵥ f) i else 0 := by
  rfl

@[simp, grind =]
theorem partialMatVec_apply [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (U : Finset ι) (f : ι → R) (i : ι) :
    partialMatVec A U f i = if i ∈ U then (A *ᵥ f) i else 0 := by
  rfl

/-- Equivalence $A \times_U f = D_U A f$ between the entrywise partial matrix-vector product and
left multiplication by `rowSelectionMatrix U`. -/
theorem partialMatVec_eq_rowSelectionMatrix_mulVec [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) (U : Finset ι) (f : ι → R) :
    partialMatVec A U f = (rowSelectionMatrix (R := R) U * A) *ᵥ f := by
  ext i
  rw [partialMatVec_apply, ← Matrix.mulVec_mulVec, rowSelectionMatrix_def, Matrix.mulVec_diagonal]
  by_cases hi : i ∈ U <;> simp [hi]

/-- When all rows are observed (`U = Finset.univ`), $A \times_U f = A f$. -/
@[simp, grind =]
theorem partialMatVec_univ [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (f : ι → R) : partialMatVec A Finset.univ f = A *ᵥ f := by
  ext i; simp [partialMatVec_apply]

/-- Four-worker illustration for $\mathcal{T} = \{0, 3\}$ (corresponding to 1-indexed $\{1, 4\}$):
rows `0` and `3` of $A f$ are retained and rows `1` and `2` are zeroed. -/
theorem cartoon1_partialMatVec [Semiring R] (A : Matrix (Fin 4) (Fin 4) R) (f : Fin 4 → R) :
    partialMatVec A ({0, 3} : Finset (Fin 4)) f =
      ![(A *ᵥ f) 0, 0, 0, (A *ᵥ f) 3] := by
  ext i
  fin_cases i <;> simp [partialMatVec_apply]

/-- Four-worker illustration for $\mathcal{T} = \{2\}$ (corresponding to 1-indexed $\{3\}$):
only row `2` of $A f$ is retained and all other rows are zeroed. -/
theorem cartoon2_partialMatVec [Semiring R] (A : Matrix (Fin 4) (Fin 4) R) (f : Fin 4 → R) :
    partialMatVec A ({2} : Finset (Fin 4)) f =
      ![0, 0, (A *ᵥ f) 2, 0] := by
  ext i
  fin_cases i <;> simp [partialMatVec_apply]

/-- Perturbation matrix $E_U = \widehat{\omega}(I - D_U) A$. -/
def errMatrix [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) : Matrix ι ι R :=
  ω_hat • ((1 - rowSelectionMatrix (R := R) U) * A)

/-- Definitional unfolding of `errMatrix`. -/
theorem errMatrix_def [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) :
    errMatrix A ω_hat U = ω_hat • ((1 - rowSelectionMatrix (R := R) U) * A) := by
  rfl

/-- Splitting identity $I - \widehat{\omega} D_U A = I - \widehat{\omega} A + E_U$. -/
theorem one_sub_smul_rowSelectionMatrix_mul_eq [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) :
    1 - ω_hat • (rowSelectionMatrix (R := R) U * A) =
      1 - ω_hat • A + errMatrix A ω_hat U := by
  rw [errMatrix_def, Matrix.sub_mul, Matrix.one_mul, smul_sub]
  abel

end PartialMatVecDefs

section SpectralAndCombinatorics

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- For $|U| < |\iota|$, $\widehat{\omega} D_U A$ is singular (`det = 0`). -/
theorem det_smul_rowSelectionMatrix_mul_eq_zero [CommRing R] (A : Matrix ι ι R) (ω_hat : R)
    {U : Finset ι} (hU : U.card < Fintype.card ι) :
    (ω_hat • (rowSelectionMatrix (R := R) U * A)).det = 0 := by
  have hnot : U ≠ Finset.univ := fun h ↦ by subst h; simp at hU
  have hex : ∃ i₀ : ι, i₀ ∉ U := by
    by_contra h
    push Not at h
    exact hnot (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_]
  simp [hi₀]

/-- For any subset `U`, $(X - 1)^{|\iota| - |U|}$ divides the characteristic polynomial of
$I - \widehat{\omega} D_U A$, accounting for $N - |U|$ unit eigenvalues. -/
theorem pow_X_sub_one_dvd_charpoly_one_sub_smul_rowSelectionMatrix_mul [CommRing R]
    (A : Matrix ι ι R) (ω_hat : R) (U : Finset ι) :
    (Polynomial.X - Polynomial.C (1 : R)) ^ (Fintype.card ι - U.card) ∣
      Matrix.charpoly (1 - ω_hat • (rowSelectionMatrix (R := R) U * A)) := by
  let e : {i : ι // i ∈ U} ⊕ {i : ι // ¬ i ∈ U} ≃ ι := Equiv.sumCompl (· ∈ U)
  let M : Matrix ι ι R := 1 - ω_hat • (rowSelectionMatrix (R := R) U * A)
  let M₁₁ : Matrix {i : ι // i ∈ U} {i : ι // i ∈ U} R := fun a b ↦ M a.1 b.1
  let M₁₂ : Matrix {i : ι // i ∈ U} {i : ι // ¬ i ∈ U} R := fun a b ↦ M a.1 b.1
  have hre : Matrix.reindex e.symm e.symm M =
      Matrix.fromBlocks M₁₁ M₁₂ 0 (1 : Matrix {i : ι // ¬ i ∈ U} {i : ι // ¬ i ∈ U} R) := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · rfl
    · rfl
    · have ha : a.1 ∉ U := a.2
      have hne : a.1 ≠ b.1 := fun h ↦ ha (h ▸ b.2)
      simp [e, M, hne, ha]
    · have ha : a.1 ∉ U := a.2
      by_cases hab : a = b
      · subst hab; simp [e, M, ha]
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        simp [e, M, ha, hab, hne]
  have hchar : M.charpoly = M₁₁.charpoly *
      (1 : Matrix {i : ι // ¬ i ∈ U} {i : ι // ¬ i ∈ U} R).charpoly := by
    rw [← Matrix.charpoly_reindex e.symm M, hre, Matrix.charpoly_fromBlocks_zero₂₁]
  have hcard : Fintype.card {i : ι // ¬ i ∈ U} = Fintype.card ι - U.card := by
    simp [Fintype.card_coe]
  refine ⟨M₁₁.charpoly, ?_⟩
  rw [hchar, Matrix.charpoly_one, hcard, Polynomial.C_1, mul_comm]

/-- Any canonical basis vector $e_{i_0}$ with $i_0 \notin U$ is a left $1$-eigenvector of
$I - \widehat{\omega} D_U A$. -/
theorem vecMul_single_one_sub_smul_rowSelectionMatrix_mul [CommRing R]
    (A : Matrix ι ι R) (ω_hat : R) {U : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ U) :
    Pi.single i₀ (1 : R) ᵥ* (1 - ω_hat • (rowSelectionMatrix (R := R) U * A)) =
      Pi.single i₀ (1 : R) := by
  ext j
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single i₀]
  · simp only [Pi.single_eq_same, one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      rowSelectionMatrix_mul_apply_of_notMem A hi₀, mul_zero, sub_zero]
    by_cases hij : i₀ = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Ne.symm hij]
  · intro i _ hi; simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Over any field, when $|U| < |\iota|$, $I - \widehat{\omega} D_U A$ admits a nonzero right
eigenvector with eigenvalue `1`. -/
theorem exists_eigenvector_one_of_card_lt {K : Type*} [Field K] (A : Matrix ι ι K)
    (ω_hat : K) {U : Finset ι} (hU : U.card < Fintype.card ι) :
    ∃ v : ι → K, v ≠ 0 ∧ (1 - ω_hat • (rowSelectionMatrix (R := K) U * A)) *ᵥ v = v := by
  let M : Matrix ι ι K := 1 - ω_hat • (rowSelectionMatrix (R := K) U * A)
  have hdvd := pow_X_sub_one_dvd_charpoly_one_sub_smul_rowSelectionMatrix_mul A ω_hat U
  have hpos : 0 < Fintype.card ι - U.card := Nat.sub_pos_of_lt hU
  have hroot : M.charpoly.eval 1 = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow hpos.ne', zero_mul]
  rw [Matrix.eval_charpoly, show Matrix.scalar ι (1 : K) = (1 : Matrix ι ι K) by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]] at hroot
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
  exact hv_ker.symm

/-- Summing $D_U$ over all $t$-element subsets $U$ of $\iota$ yields $\binom{N - 1}{t - 1} I$
for $1 \le t$. -/
theorem sum_powersetCard_rowSelectionMatrix [CommSemiring R] {t : ℕ} (ht₁ : 1 ≤ t) :
    ∑ U ∈ (Finset.univ : Finset ι).powersetCard t, rowSelectionMatrix (R := R) U =
      (((Fintype.card ι - 1).choose (t - 1) : ℕ) : R) • (1 : Matrix ι ι R) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [rowSelectionMatrix_apply_eq, Matrix.one_apply_eq, mul_one]
    have hsum :
        (∑ U ∈ (Finset.univ : Finset ι).powersetCard t, if i ∈ U then (1 : R) else 0) =
          (((Finset.univ : Finset ι).powersetCard t |>.filter (i ∈ ·)).card : R) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    congr 1
    have hbij :
        ((Finset.univ : Finset ι).powersetCard t |>.filter (i ∈ ·)).card =
          ((Finset.univ.erase i : Finset ι).powersetCard (t - 1)).card := by
      refine Finset.card_bij (fun U _ ↦ U.erase i) ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          ?_⟩
        rw [Finset.card_erase_of_mem hU.2, hU.1.2]
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [Finset.mem_filter] at hU₁ hU₂
        rw [← Finset.insert_erase hU₁.2, ← Finset.insert_erase hU₂.2, heq]
      · intro V hV
        rw [Finset.mem_powersetCard] at hV
        have hiV : i ∉ V := fun h ↦ (Finset.mem_erase.mp (hV.1 h)).1 rfl
        refine ⟨insert i V, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i V⟩, Finset.erase_insert hiV⟩
        rw [Finset.card_insert_of_notMem hiV, hV.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
  · simp only [rowSelectionMatrix_apply_ne _ hij, Matrix.one_apply_ne hij, mul_zero,
      Finset.sum_const_zero]

end SpectralAndCombinatorics

section RevProdAndIterates

/-- Ordered right-to-left product $M(i + k - 1) \cdots M(i)$, representing sequential application
of operators $M(i), M(i + 1), \dots, M(i + k - 1)$. -/
def revProd {α : Type*} [Monoid α] (M : ℕ → α) : ℕ → ℕ → α
  | _, 0 => 1
  | i, k + 1 => M (i + k) * revProd M i k

/-- Definitional unfolding of `revProd`. -/
theorem revProd_def {α : Type*} [Monoid α] (M : ℕ → α) (i k : ℕ) :
    revProd M i k = match k with
      | 0 => 1
      | k + 1 => M (i + k) * revProd M i k := by
  cases k <;> rfl

@[simp, grind =]
theorem revProd_zero {α : Type*} [Monoid α] (M : ℕ → α) (i : ℕ) :
    revProd M i 0 = 1 := by
  rfl

@[simp, grind =]
theorem revProd_succ {α : Type*} [Monoid α] (M : ℕ → α) (i k : ℕ) :
    revProd M i (k + 1) = M (i + k) * revProd M i k := by
  rfl

/-- Single-factor specialization `revProd M i 1 = M i`. -/
theorem revProd_one {α : Type*} [Monoid α] (M : ℕ → α) (i : ℕ) :
    revProd M i 1 = M i := by
  simp

/-- Left-peeling identity `revProd M i (k + 1) = revProd M (i + 1) k * M i`. -/
theorem revProd_succ_left {α : Type*} [Monoid α] (M : ℕ → α) (i k : ℕ) :
    revProd M i (k + 1) = revProd M (i + 1) k * M i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [revProd_succ, ih, revProd_succ, show i + (k + 1) = i + 1 + k by omega, mul_assoc]

/-- For a constant sequence `fun _ ↦ C`, `revProd` reduces to `C ^ k`. -/
theorem revProd_const {α : Type*} [Monoid α] (C : α) (i k : ℕ) :
    revProd (fun _ ↦ C) i k = C ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [revProd_succ, ih, pow_succ']

/-- Congruence of `revProd` for sequences agreeing on `Finset.Ico i (i + k)`. -/
theorem revProd_congr {α : Type*} [Monoid α] {M N : ℕ → α} {i k : ℕ}
    (h : ∀ j ∈ Finset.Ico i (i + k), M j = N j) :
    revProd M i k = revProd N i k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [revProd_succ, revProd_succ,
      h (i + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
      ih fun j hj ↦ h j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)]

/-- Time-inhomogeneous affine matrix iteration $x_0 = d_0$, $x_{m+1} = M(m) x_m + b$. -/
def affineMatrixIter {κ R : Type*} [Fintype κ] [Semiring R]
    (M : ℕ → Matrix κ κ R) (b d₀ : κ → R) : ℕ → κ → R
  | 0 => d₀
  | m + 1 => M m *ᵥ affineMatrixIter M b d₀ m + b

@[simp, grind =]
theorem affineMatrixIter_zero {κ R : Type*} [Fintype κ] [Semiring R]
    (M : ℕ → Matrix κ κ R) (b d₀ : κ → R) :
    affineMatrixIter M b d₀ 0 = d₀ := by
  rfl

@[simp, grind =]
theorem affineMatrixIter_succ {κ R : Type*} [Fintype κ] [Semiring R]
    (M : ℕ → Matrix κ κ R) (b d₀ : κ → R) (m : ℕ) :
    affineMatrixIter M b d₀ (m + 1) = M m *ᵥ affineMatrixIter M b d₀ m + b := by
  rfl

/-- Closed-form expansion of `affineMatrixIter`:
$x_m = (\mathrm{revProd}\,M\,0\,m) d_0 +
\left(\sum_{k=0}^{m-1} \mathrm{revProd}\,M\,(m - k)\,k\right) b$. -/
theorem affineMatrixIter_eq_revProd_add_sum {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (M : ℕ → Matrix κ κ R) (b d₀ : κ → R) (m : ℕ) :
    affineMatrixIter M b d₀ m =
      revProd M 0 m *ᵥ d₀ +
        (∑ k ∈ Finset.range m, revProd M (m - k) k) *ᵥ b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [affineMatrixIter_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      revProd_succ M 0 m, zero_add, add_assoc]
    congr 1
    rw [Finset.sum_range_succ', Matrix.add_mulVec, revProd_zero, Matrix.one_mulVec]
    congr 1
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [Matrix.mulVec_mulVec, show m + 1 - (k + 1) = m - k by omega,
      revProd_succ M (m - k) k, show m - k + k = m by omega]

/-- Constant-operator specialization of `affineMatrixIter_eq_revProd_add_sum`:
$x_m = C^m d_0 + \left(\sum_{k=0}^{m-1} C^k\right) b$. -/
theorem affineMatrixIter_const_eq_pow_add_sum {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (C : Matrix κ κ R) (b d₀ : κ → R) (m : ℕ) :
    affineMatrixIter (fun _ ↦ C) b d₀ m =
      (C ^ m) *ᵥ d₀ + (∑ k ∈ Finset.range m, C ^ k) *ᵥ b := by
  rw [affineMatrixIter_eq_revProd_add_sum, revProd_const]
  simp_rw [revProd_const]

/-- Classical stationary Richardson iterate $z_m = (A.\mathrm{richardsonStep}\,\omega\,v)^{[m]} z_0$
solving $A z = v$. -/
def classicalRichardsonIter {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) (m : ℕ) : ι → R :=
  (A.richardsonStep ω v)^[m] z₀

/-- Definitional unfolding of `classicalRichardsonIter`. -/
theorem classicalRichardsonIter_def {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ m = (A.richardsonStep ω v)^[m] z₀ := by
  rfl

@[simp, grind =]
theorem classicalRichardsonIter_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) :
    classicalRichardsonIter A ω v z₀ 0 = z₀ := by
  rfl

@[simp, grind =]
theorem classicalRichardsonIter_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ (m + 1) =
      (1 - ω • A) *ᵥ classicalRichardsonIter A ω v z₀ m + ω • v := by
  rw [classicalRichardsonIter_def, Function.iterate_succ_apply',
    Matrix.richardsonStep_eq_one_sub_smul_mulVec_add, ← classicalRichardsonIter_def]

/-- Residual-form classical Richardson recurrence $z_{m+1} = z_m + \omega (v - A z_m)$. -/
theorem classicalRichardsonIter_succ_eq_add_smul_sub {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ (m + 1) =
      classicalRichardsonIter A ω v z₀ m +
        ω • (v - A *ᵥ classicalRichardsonIter A ω v z₀ m) := by
  rw [classicalRichardsonIter_def, Function.iterate_succ_apply', Matrix.richardsonStep_def,
    ← classicalRichardsonIter_def]

/-- `classicalRichardsonIter` coincides with `affineMatrixIter` for the constant iteration matrix
$I - \omega A$ and shift $\omega v$. -/
theorem classicalRichardsonIter_eq_affineMatrixIter {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (ω : R) (v z₀ : ι → R) (m : ℕ) :
    classicalRichardsonIter A ω v z₀ m =
      affineMatrixIter (fun _ ↦ 1 - ω • A) (ω • v) z₀ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [classicalRichardsonIter_succ, affineMatrixIter_succ, ih]

/-- Single step of the straggler-tolerant Richardson scheme:
$\widehat{z}_+ = (I - \widehat{\omega} D_U A) \widehat{z} + \omega v$. -/
def stragglerRichardsonStep {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : Finset ι) (z : ι → R) : ι → R :=
  (1 - ω_hat • (rowSelectionMatrix (R := R) U * A)) *ᵥ z + ω • v

/-- Definitional unfolding of `stragglerRichardsonStep`. -/
theorem stragglerRichardsonStep_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : Finset ι) (z : ι → R) :
    stragglerRichardsonStep A ω_hat ω v U z =
      (1 - ω_hat • (rowSelectionMatrix (R := R) U * A)) *ᵥ z + ω • v := by
  rfl

/-- Equivalent formulation of `stragglerRichardsonStep` directly in terms of `partialMatVec`:
$\widehat{z} - \widehat{\omega} (A \times_U \widehat{z}) + \omega v$. -/
theorem stragglerRichardsonStep_eq_partialMatVec {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : Finset ι) (z : ι → R) :
    stragglerRichardsonStep A ω_hat ω v U z =
      z - ω_hat • partialMatVec A U z + ω • v := by
  rw [stragglerRichardsonStep_def, partialMatVec_eq_rowSelectionMatrix_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Straggler-tolerant Richardson iterate $\widehat{z}_m$ driven by row-subset sequence `U`
(`U 0, ..., U (m - 1)` corresponding to 1-indexed $\mathcal{T}_1, \dots, \mathcal{T}_m$). -/
def stragglerRichardsonIter {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (z₀ : ι → R) (m : ℕ) :
    ι → R :=
  affineMatrixIter (fun i ↦ 1 - ω_hat • (rowSelectionMatrix (R := R) (U i) * A)) (ω • v) z₀ m

/-- Definitional unfolding of `stragglerRichardsonIter`. -/
theorem stragglerRichardsonIter_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (z₀ : ι → R) (m : ℕ) :
    stragglerRichardsonIter A ω_hat ω v U z₀ m =
      affineMatrixIter (fun i ↦ 1 - ω_hat • (rowSelectionMatrix (R := R) (U i) * A))
        (ω • v) z₀ m := by
  rfl

@[simp, grind =]
theorem stragglerRichardsonIter_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (z₀ : ι → R) :
    stragglerRichardsonIter A ω_hat ω v U z₀ 0 = z₀ := by
  rfl

@[simp, grind =]
theorem stragglerRichardsonIter_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (ω_hat ω : R) (v : ι → R) (U : ℕ → Finset ι) (z₀ : ι → R) (m : ℕ) :
    stragglerRichardsonIter A ω_hat ω v U z₀ (m + 1) =
      stragglerRichardsonStep A ω_hat ω v (U m) (stragglerRichardsonIter A ω_hat ω v U z₀ m) := by
  rfl

end RevProdAndIterates

section RealSpectralRadiusBridge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma mapMatrix_ofReal_eq (G : Matrix κ κ ℝ) :
    Complex.ofRealHom.mapMatrix G = G.map Complex.ofReal := by
  ext i j; rfl

private lemma map_ofReal_pow (G : Matrix κ κ ℝ) (m : ℕ) :
    (G ^ m).map Complex.ofReal = (G.map Complex.ofReal) ^ m := by
  rw [← mapMatrix_ofReal_eq, ← mapMatrix_ofReal_eq, RingHom.map_pow]

/-- For a real square matrix `G`, `G ^ m → 0` as `m → ∞` if and only if the complex spectral
radius of `G.map Complex.ofReal` is strictly less than `1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one (G : Matrix κ κ ℝ) :
    Tendsto (fun m : ℕ ↦ G ^ m) atTop (𝓝 0) ↔
      spectralRadius ℂ (G.map Complex.ofReal) < 1 := by
  rw [← Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one (G.map Complex.ofReal)]
  simp_rw [← map_ofReal_pow]
  let toComplexLM : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℂ :=
    { toFun := fun M ↦ M.map Complex.ofReal
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp }
  let toRealLM : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℝ :=
    { toFun := fun M ↦ M.map Complex.re
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp }
  have hcontC : Continuous toComplexLM := LinearMap.continuous_of_finiteDimensional toComplexLM
  have hcontR : Continuous toRealLM := LinearMap.continuous_of_finiteDimensional toRealLM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := (hcontC.tendsto 0).comp h
    simpa [toComplexLM, Function.comp_def] using hc
  · have hr := (hcontR.tendsto 0).comp h
    have hcomp : (fun m : ℕ ↦ toRealLM ((G ^ m).map Complex.ofReal)) = fun m ↦ G ^ m := by
      funext m; ext i j; simp [toRealLM]
    simpa [Function.comp_def, hcomp, toRealLM] using hr

/-- Telescoping identity $(1 - G) \sum_{k=0}^{m-1} G^k = 1 - G^m$. -/
theorem one_sub_mul_geom_sum (G : Matrix κ κ ℝ) (m : ℕ) :
    (1 - G) * (∑ k ∈ Finset.range m, G ^ k) = 1 - G ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

/-- If `spectralRadius ℂ (G.map Complex.ofReal) < 1`, then `1 - G` is nonsingular (`IsUnit`). -/
theorem isUnit_one_sub_of_spectralRadius_map_lt_one {G : Matrix κ κ ℝ}
    (hrho : spectralRadius ℂ (G.map Complex.ofReal) < 1) :
    IsUnit (1 - G) := by
  have hres : (1 : ℂ) ∈ resolventSet ℂ (G.map Complex.ofReal) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho)
  have hunitC : IsUnit ((1 : Matrix κ κ ℂ) - G.map Complex.ofReal) := by
    simpa [resolventSet, spectrum, Algebra.algebraMap_eq_smul_one] using hres
  have hdetC : ((1 - G).map Complex.ofReal).det ≠ 0 := by
    have heq : (1 - G).map Complex.ofReal = (1 : Matrix κ κ ℂ) - G.map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunitC |>.ne_zero
  have hdetR : (1 - G).det ≠ 0 := by
    intro h0
    apply hdetC
    rw [← mapMatrix_ofReal_eq, ← RingHom.map_det Complex.ofRealHom (1 - G)]
    simp [h0]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR)

/-- Closed-form Neumann partial sum: when `IsUnit (1 - G)`,
$\sum_{k=0}^{m-1} G^k = (1 - G)^{-1} (1 - G^m)$. -/
theorem geom_sum_eq_inv_one_sub_mul {G : Matrix κ κ ℝ} (hUnit : IsUnit (1 - G)) (m : ℕ) :
    ∑ k ∈ Finset.range m, G ^ k = (1 - G)⁻¹ * (1 - G ^ m) := by
  have hdet : IsUnit (1 - G).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [← one_sub_mul_geom_sum G m, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul]

/-- Convergence of the matrix Neumann series $\sum_{k=0}^{m-1} G^k \to (1 - G)^{-1}$ when
`spectralRadius ℂ (G.map Complex.ofReal) < 1`. -/
theorem tendsto_geom_sum_of_spectralRadius_map_lt_one {G : Matrix κ κ ℝ}
    (hrho : spectralRadius ℂ (G.map Complex.ofReal) < 1) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, G ^ k) atTop (𝓝 (1 - G)⁻¹) := by
  have hUnit := isUnit_one_sub_of_spectralRadius_map_lt_one hrho
  have hpow := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_map_lt_one G).mpr hrho
  simp_rw [geom_sum_eq_inv_one_sub_mul hUnit]
  have hsub : Tendsto (fun m : ℕ ↦ (1 : Matrix κ κ ℝ) - G ^ m) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hcont : Continuous (fun X : Matrix κ κ ℝ ↦ (1 - G)⁻¹ * X) :=
    continuous_const.mul continuous_id
  simpa [Function.comp_def] using (hcont.tendsto (1 : Matrix κ κ ℝ)).comp hsub

end RealSpectralRadiusBridge

end Papers.arxiv_2407_01098
