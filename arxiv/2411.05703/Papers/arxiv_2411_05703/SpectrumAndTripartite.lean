module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v2), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2411_05703.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases

/-!
# Bipartite SVD Universality, Subsystem Spectra (Theorem 1), Tripartite Criterion (Theorem 2), and W

Formalizes the universality of bipartite Schmidt decomposition (`\label{eq:bischmidt}`), the
spectral decomposition and nonzero-eigenvalue invariance of reduced density matrices of multipartite
Schmidt decomposable states (**Theorem 1**, its equal-dimension full-spectrum corollary, and the
3-qubit GHZ zero-eigenvalue counterexample), the repaired tripartite Schmidt decomposability
criterion (**Theorem 2**, `\label{thm:tripartite}`, positive commutativity, and the two
counterexamples to the unedited statement), and the properties of the 3-qubit $\lvert W\rangle$
state (`main.tex`, lines 124–242) for Mithilesh Kumar, *"On properties of Schmidt Decomposition"*,
`arXiv:2411.05703v2`.

## Main declarations

- `Papers.«arxiv-2411.05703».exists_bipartite_schmidt_ketProd`,
  `bipartite_hasSchmidtRank`, `bipartite_isSchmidtDecomposable`: universality of bipartite Schmidt
  decomposition (`\label{eq:bischmidt}`, lines 124–128, 143).
- `Papers.«arxiv-2411.05703».subPiKet`, `orthonormal_subPiKet`,
  `reducedDensityMatrix_of_isSchmidtDecomposition`,
  `eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition`,
  `nonzeroEigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition`,
  `nonzeroEigenvalues_reducedDensityMatrix_eq`, `eigenvalues_reducedDensityMatrix_eq_of_card_eq`,
  `ghzState`, `errata_thm1_ghz_zero_eigenvalue_counterexample`: **Theorem 1** (lines 144–161),
  equal-dimension corollary, and GHZ zero-eigenvalue counterexample.
- `Papers.«arxiv-2411.05703».tripartiteSlice`, `CommutesPositively`, `IsRectDiagonal`,
  `diagColMatrix`, `commutesPositively_of_tripartite_isSchmidtDecomposable`,
  `tripartite_isSchmidtDecomposable_iff`: **Theorem 2** (`\label{thm:tripartite}`, lines 167–226).
- `Papers.«arxiv-2411.05703».wState`, `isNormalizedState_wState`,
  `wState_singleSite_reducedDensityMatrix`, `eigenvalues_singleSite_reducedDensityMatrix_wState_eq`,
  `not_isSchmidtDecomposable_wState`, `errata_thm2_wState_commutesPositively_no_simulDiag`,
  `errata_thm2_unequal_schmidt_not_scalar_unitary`: $\lvert W\rangle$ analysis (lines 163–241) and
  Theorem 2 errata counterexamples.

## Source correspondence

- `main.tex`, Section I (`\label{eq:bischmidt}`, lines 124–128) and
  Section II (`\label{sec:schmidtBases}`, Theorem 1, Theorem 2, and $\lvert W\rangle$,
  lines 142–242).

## Formalization notes

See `README.md#formalization-notes` for Theorem 1
(`errata_thm1_ghz_zero_eigenvalue_counterexample`) and Theorem 2
(`errata_thm2_wState_commutesPositively_no_simulDiag` and
`errata_thm2_unequal_schmidt_not_scalar_unitary`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Matrix
open QuantumInformation (IsNormalizedState isNormalizedState_iff)
open scoped ComplexInnerProductSpace ComplexOrder

universe u

private lemma euclidean_sum_apply {α κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℂ α) (x : α) : (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma orthonormal_cols_of_conjTranspose_mul_eq_one {α : Type*} [Fintype α] {r m : ℕ}
    (eα : α ≃ Fin m) {U : Matrix (Fin m) (Fin r) ℂ} (hU : Uᴴ * U = 1) :
    Orthonormal ℂ (fun l : Fin r ↦ WithLp.toLp 2 (fun a : α ↦ U (eα a) l)) := by
  rw [orthonormal_iff_ite]; intro l₁ l₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (∑ a : α, star (U (eα a) l₁) * U (eα a) l₂) = if l₁ = l₂ then 1 else 0
  rw [Equiv.sum_comp eα fun i ↦ star (U i l₁) * U i l₂]
  have hentry : (Uᴴ * U) l₁ l₂ = (1 : Matrix (Fin r) (Fin r) ℂ) l₁ l₂ := by rw [hU]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry

private lemma orthonormal_conjCols_of_conjTranspose_mul_eq_one {β : Type*} [Fintype β] {r n : ℕ}
    (eβ : β ≃ Fin n) {V : Matrix (Fin n) (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    Orthonormal ℂ (fun l : Fin r ↦ WithLp.toLp 2 (fun b : β ↦ star (V (eβ b) l))) := by
  rw [orthonormal_iff_ite]; intro l₁ l₂
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ b : β, star (V (eβ b) l₂) * star (star (V (eβ b) l₁))) = if l₁ = l₂ then 1 else 0
  simp_rw [star_star]
  rw [Equiv.sum_comp eβ fun j ↦ star (V j l₂) * V j l₁]
  have hentry : (Vᴴ * V) l₂ l₁ = (1 : Matrix (Fin r) (Fin r) ℂ) l₂ l₁ := by rw [hV]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using hentry

/-! ### 1. Universality of Bipartite Schmidt Decomposition (`\label{eq:bischmidt}`) -/

section BipartiteSVD

/-- Every bipartite pure state $\lvert\psi\rangle \in \mathbb{C}^{\alpha \times \beta}$ admits a
positive-coefficient Schmidt expansion $\sum_{\ell < r} \lambda_\ell \lvert u_\ell\rangle \otimes
\lvert v_\ell\rangle$ of rank $r = \mathrm{rank}(A)$ (`\label{eq:bischmidt}`, lines 124–128). -/
theorem exists_bipartite_schmidt_ketProd {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    ∃ (lam : Fin (coeffMatrix ψ).rank → ℝ)
      (u : Fin (coeffMatrix ψ).rank → EuclideanSpace ℂ α)
      (v : Fin (coeffMatrix ψ).rank → EuclideanSpace ℂ β),
      (∀ l, 0 < lam l) ∧ Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
        ψ = ∑ l, (lam l : ℂ) • ketProd (u l) (v l) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let M := (coeffMatrix ψ).submatrix eα.symm eβ.symm
  have hrank : M.rank = (coeffMatrix ψ).rank := Matrix.rank_submatrix _ eα.symm eβ.symm
  obtain ⟨U₁, V₁, σ₁, hSVD, _⟩ := Matrix.exists_unitary_reduced_svd M
  obtain ⟨hU, hV, hpos, _, hM⟩ := Matrix.isUnitaryReducedSVD_iff.mp hSVD
  let castR : Fin (coeffMatrix ψ).rank ≃ Fin M.rank := finCongr hrank.symm
  let u₀ : Fin M.rank → EuclideanSpace ℂ α := fun l ↦ WithLp.toLp 2 (fun a ↦ U₁ (eα a) l)
  let v₀ : Fin M.rank → EuclideanSpace ℂ β := fun l ↦ WithLp.toLp 2 (fun b ↦ star (V₁ (eβ b) l))
  have hu₀ := orthonormal_cols_of_conjTranspose_mul_eq_one eα hU
  have hv₀ := orthonormal_conjCols_of_conjTranspose_mul_eq_one eβ hV
  refine ⟨σ₁ ∘ castR, u₀ ∘ castR, v₀ ∘ castR, fun l ↦ hpos (castR l),
    hu₀.comp castR castR.injective, hv₀.comp castR castR.injective, ?_⟩
  have hM' : M = (Matrix.of fun i l ↦ U₁ i l * (σ₁ l : ℂ)) * V₁ᴴ :=
    hM.trans (congrArg (· * V₁ᴴ) (Matrix.ext fun i l ↦
      by simp [Matrix.mul_apply, Matrix.diagonal_apply]))
  ext ⟨a, b⟩
  have hMab : ψ (a, b) = ∑ l : Fin M.rank, U₁ (eα a) l * (σ₁ l : ℂ) * star (V₁ (eβ b) l) := by
    have h1 : ψ (a, b) = M (eα a) (eβ b) := by simp [M, coeffMatrix_apply]
    have h2 := congrFun (congrFun hM' (eα a)) (eβ b)
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply] using h1.trans h2
  rw [hMab, euclidean_sum_apply]
  simp only [PiLp.smul_apply, ketProd_apply, Function.comp_apply, smul_eq_mul]
  rw [Equiv.sum_comp castR fun l ↦ (σ₁ l : ℂ) * (u₀ l a * v₀ l b)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change U₁ (eα a) l * (σ₁ l : ℂ) * star (V₁ (eβ b) l) =
    (σ₁ l : ℂ) * (U₁ (eα a) l * star (V₁ (eβ b) l))
  ring

/-- Every bipartite pure state has Schmidt rank equal to the rank of its coefficient matrix when
viewed as a 2-partite state (`\label{eq:bischmidt}`, `main.tex`, lines 124–128, 143). -/
theorem bipartite_hasSchmidtRank {α β : Type u} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    HasSchmidtRank (twoPartStateEquiv α β ψ) (coeffMatrix ψ).rank := by
  obtain ⟨lam, u, v, hpos, hu, hv, hψ⟩ := exists_bipartite_schmidt_ketProd ψ
  let e : ∀ k : Fin 2, Fin (coeffMatrix ψ).rank → EuclideanSpace ℂ (TwoPart α β k)
    | 0 => u
    | 1 => v
  refine hasSchmidtRank_iff.mpr ⟨lam, e, isSchmidtDecomposition_iff.mpr
    ⟨hpos, fun k ↦ by fin_cases k <;> assumption, ?_⟩⟩
  ext x
  have hx := congrArg (fun w : EuclideanSpace ℂ (α × β) ↦ w (x 0, x 1)) hψ
  rw [twoPartStateEquiv_apply, hx, euclidean_sum_apply, euclidean_sum_apply]
  simp only [PiLp.smul_apply, ketProd_apply, piKet_apply, Fin.prod_univ_two, smul_eq_mul, e]

/-- **Universality of Bipartite Schmidt Decomposition** (`main.tex`, lines 124–128, 143): every
bipartite pure state is Schmidt decomposable. -/
theorem bipartite_isSchmidtDecomposable {α β : Type u} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    IsSchmidtDecomposable (twoPartStateEquiv α β ψ) :=
  isSchmidtDecomposable_iff.mpr ⟨(coeffMatrix ψ).rank, bipartite_hasSchmidtRank ψ⟩

end BipartiteSVD

/-! ### 2. Theorem 1: Eigenvalues of Reduced Density Matrices of Multipartite Schmidt States -/

section Theorem1

/-- Subsystem product ket $\lvert \ell_S \rangle = \bigotimes_{i \in S} \lvert e_{i,\ell}\rangle$
on $S \subseteq \iota$ (`main.tex`, lines 158–160). -/
def subPiKet {ι : Type*} {α : ι → Type*} {r : ℕ}
    (S : Finset ι) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) (l : Fin r) :
    EuclideanSpace ℂ (∀ i : S, α i) :=
  piKet (fun i : S ↦ e i.1 l)

theorem subPiKet_def {ι : Type*} {α : ι → Type*} {r : ℕ}
    (S : Finset ι) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) (l : Fin r) :
    subPiKet S e l = piKet (fun i : S ↦ e i.1 l) := by rfl

@[simp]
theorem subPiKet_apply {ι : Type*} {α : ι → Type*} {r : ℕ}
    (S : Finset ι) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) (l : Fin r) (x : ∀ i : S, α i) :
    subPiKet S e l x = ∏ i : S, e i.1 l (x i) := by rw [subPiKet_def, piKet_apply]

/-- When $S$ is nonempty and each local family $e_i$ is orthonormal, `subPiKet S e` is orthonormal
(`main.tex`, lines 158–160). -/
theorem orthonormal_subPiKet {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ} {S : Finset ι}
    (hS : S.Nonempty) {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} (he : ∀ i, Orthonormal ℂ (e i)) :
    Orthonormal ℂ (subPiKet S e) := by
  have : Nonempty S := hS.to_subtype
  exact orthonormal_piKet_of_nonempty fun i : S ↦ he i.1

private lemma piKet_subsetSplit_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {r : ℕ} (S : Finset ι) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) (l : Fin r)
    (x : ∀ i : S, α i) (z : ∀ j : ↥Sᶜ, α j) :
    piKet (fun i ↦ e i l) ((subsetSplit S α).symm (x, z)) =
      subPiKet S e l x * subPiKet Sᶜ e l z := by
  rw [piKet_apply, subPiKet_apply, subPiKet_apply,
    ← Finset.prod_mul_prod_compl S (fun i ↦ e i l ((subsetSplit S α).symm (x, z) i)),
    ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [subsetSplit_symm_apply_mem S (x, z) i.2]
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [subsetSplit_symm_apply_notMem S (x, z) (Finset.mem_compl.mp j.2)]

/-- Explicit spectral outer-product expansion of $\rho^S = \mathrm{Tr}_{S^c}(\lvert\psi\rangle
\langle\psi\rvert)$ when $S^c \neq \emptyset$ (`main.tex`, Eq. (7), line 158). -/
theorem reducedDensityMatrix_of_isSchmidtDecomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} {S : Finset ι}
    (hψ : IsSchmidtDecomposition ψ lam e) (hSc : Sᶜ.Nonempty) :
    reducedDensityMatrix S (pureDensityMatrix ψ) =
      ∑ l : Fin r, ((lam l ^ 2 : ℝ) : ℂ) • pureDensityMatrix (subPiKet S e l) := by
  obtain ⟨_, he, hsum⟩ := isSchmidtDecomposition_iff.mp hψ
  have horthSc : Orthonormal ℂ (subPiKet Sᶜ e) := orthonormal_subPiKet hSc he
  ext x y
  rw [reducedDensityMatrix_apply, Matrix.sum_apply]
  simp only [pureDensityMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ z : ∀ j : ↥Sᶜ, α j,
      ψ ((subsetSplit S α).symm (x, z)) * star (ψ ((subsetSplit S α).symm (y, z))) =
        ∑ l : Fin r, ∑ m : Fin r,
          ((lam l : ℂ) * star (lam m : ℂ) * subPiKet S e l x * star (subPiKet S e m y)) *
            (subPiKet Sᶜ e l z * star (subPiKet Sᶜ e m z)) := fun z ↦ by
    rw [hsum, euclidean_sum_apply, euclidean_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, piKet_subsetSplit_symm S e _ x z,
      piKet_subsetSplit_symm S e _ y z, star_sum, star_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin r,
      (∑ z : ∀ j : ↥Sᶜ, α j, subPiKet Sᶜ e l z * star (subPiKet Sᶜ e m z)) =
        if m = l then 1 else 0 := fun m ↦ by
    have hm := orthonormal_iff_ite.mp horthSc m l
    rwa [EuclideanSpace.inner_eq_star_dotProduct] at hm
  simp_rw [← Finset.mul_sum, hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

/-- Hermitian witness for the subsystem reduced density matrix $\rho^S$ of a pure state. -/
theorem isHermitian_reducedDensityMatrix_pureDensityMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    (reducedDensityMatrix S (pureDensityMatrix ψ)).IsHermitian :=
  (posSemidef_reducedDensityMatrix S (posSemidef_pureDensityMatrix ψ)).isHermitian

/-- Full eigenvalue multiset (counting multiplicity) of $\rho^S$ for a proper nonempty subsystem
$S$: squared Schmidt coefficients $\lambda_\ell^2$ plus $\dim(\mathcal{H}_S) - r$ zeros. -/
theorem eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} {S : Finset ι}
    (hψ : IsSchmidtDecomposition ψ lam e) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Finset.univ.val.map (isHermitian_reducedDensityMatrix_pureDensityMatrix S ψ).eigenvalues =
      Multiset.replicate (Fintype.card (∀ i : S, α i) - r) 0 +
        (List.ofFn (fun l ↦ lam l ^ 2) : Multiset ℝ) := by
  open Polynomial in
  obtain ⟨_, he, _⟩ := isSchmidtDecomposition_iff.mp hψ
  have horthS : Orthonormal ℂ (subPiKet S e) := orthonormal_subPiKet hS he
  have hr_le : Fintype.card (Fin r) ≤ Fintype.card (∀ i : S, α i) := by
    simpa [finrank_euclideanSpace] using horthS.linearIndependent.fintype_card_le_finrank
  let W : Matrix (∀ i : S, α i) (Fin r) ℂ := Matrix.of fun x l ↦ (lam l : ℂ) * subPiKet S e l x
  have hWW_adj : reducedDensityMatrix S (pureDensityMatrix ψ) = W * Wᴴ := by
    rw [reducedDensityMatrix_of_isSchmidtDecomposition hψ hSc]; ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, pureDensityMatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.of_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hadj_WW : Wᴴ * W = Matrix.diagonal (fun l : Fin r ↦ ((lam l ^ 2 : ℝ) : ℂ)) := by
    ext l m
    trans (((lam l : ℂ) * (lam m : ℂ)) * ⟪subPiKet S e l, subPiKet S e m⟫)
    · rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply, star_mul, Complex.star_def,
        Complex.conj_ofReal, Pi.star_apply]; ring
    · rw [orthonormal_iff_ite.mp horthS l m]; by_cases hlm : l = m <;> simp [hlm, sq]
  have hchar : (reducedDensityMatrix S (pureDensityMatrix ψ)).charpoly =
      X ^ (Fintype.card (∀ i : S, α i) - r) * ∏ l : Fin r, (X - C ((lam l ^ 2 : ℝ) : ℂ)) := by
    rw [hWW_adj, Matrix.charpoly_mul_comm_of_le W Wᴴ hr_le, Fintype.card_fin, hadj_WW,
      Matrix.charpoly_diagonal]
  let hH := isHermitian_reducedDensityMatrix_pureDensityMatrix S ψ
  apply Multiset.map_injective Complex.ofReal_injective
  have hroots := hH.roots_charpoly_eq_eigenvalues
  change (reducedDensityMatrix S (pureDensityMatrix ψ)).charpoly.roots =
    Multiset.map (Complex.ofReal ∘ hH.eigenvalues) Finset.univ.val at hroots
  rw [Multiset.map_map, ← hroots, hchar]
  have hp_monic : (∏ l : Fin r, (X - C ((lam l ^ 2 : ℝ) : ℂ))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  rw [Polynomial.roots_mul (((monic_X_pow _).mul hp_monic).ne_zero), Polynomial.roots_X_pow,
    Polynomial.roots_prod _ _ hp_monic.ne_zero]
  have hofFn : (List.ofFn (fun l : Fin r ↦ lam l ^ 2) : Multiset ℝ) =
      Finset.univ.val.map (fun l : Fin r ↦ lam l ^ 2) := by simp [Fin.univ_val_map]
  rw [hofFn, Multiset.map_add, Multiset.map_replicate, Complex.ofReal_zero,
    Multiset.nsmul_singleton, Multiset.map_map]
  congr 1; simp_rw [Polynomial.roots_X_sub_C]
  exact Multiset.bind_singleton Finset.univ.val (fun a : Fin r ↦ ((lam a ^ 2 : ℝ) : ℂ))

/-- **Theorem 1 (Decomposition Form)** (`main.tex`, lines 144–161): for any proper nonempty
subsystem $S$, the multiset of nonzero eigenvalues of $\rho^S$ equals the multiset of squared
positive Schmidt coefficients $\lambda_\ell^2$. -/
theorem nonzeroEigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {lam : Fin r → ℝ}
    {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} {S : Finset ι}
    (hψ : IsSchmidtDecomposition ψ lam e) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix S ψ).eigenvalues).filter (· ≠ 0) =
      (List.ofFn (fun l ↦ lam l ^ 2) : Multiset ℝ) := by
  obtain ⟨hpos, _, _⟩ := isSchmidtDecomposition_iff.mp hψ
  rw [eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition hψ hS hSc, Multiset.filter_add]
  have hrep :
      (Multiset.replicate (Fintype.card (∀ i : S, α i) - r) (0 : ℝ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha hne ↦ hne (Multiset.mem_replicate.mp ha).2
  have hpos_sq : ((List.ofFn (fun l ↦ lam l ^ 2) : Multiset ℝ)).filter (· ≠ 0) =
      (List.ofFn (fun l ↦ lam l ^ 2) : Multiset ℝ) := by
    rw [Multiset.filter_eq_self]; intro a ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact pow_ne_zero 2 (hpos l).ne'
  rw [hrep, zero_add, hpos_sq]

/-- **Theorem 1 (Nonzero Eigenvalue Multiset Invariance)** (`main.tex`, lines 144–161): for any
multipartite Schmidt decomposable pure state $\lvert\psi\rangle$ and any two proper nonempty
subsystems $S_1, S_2 \subset \iota$, $\rho^{S_1}$ and $\rho^{S_2}$ have identical multisets of
nonzero eigenvalues. -/
theorem nonzeroEigenvalues_reducedDensityMatrix_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} (hψ : IsSchmidtDecomposable ψ)
    {S₁ S₂ : Finset ι} (hS₁ : S₁.Nonempty) (hS₁c : S₁ᶜ.Nonempty)
    (hS₂ : S₂.Nonempty) (hS₂c : S₂ᶜ.Nonempty) :
    (Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix S₁ ψ).eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix S₂ ψ).eigenvalues).filter (· ≠ 0) := by
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hψ
  obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  rw [nonzeroEigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS₁ hS₁c,
    nonzeroEigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS₂ hS₂c]

/-- **Corollary to Theorem 1 (Equal-Dimension Full Spectrum)**: when two proper nonempty subsystems
$S_1$ and $S_2$ have equal Hilbert-space dimension, $\rho^{S_1}$ and $\rho^{S_2}$ have identical
full eigenvalue multisets (including zero multiplicities). -/
theorem eigenvalues_reducedDensityMatrix_eq_of_card_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} (hψ : IsSchmidtDecomposable ψ)
    {S₁ S₂ : Finset ι} (hS₁ : S₁.Nonempty) (hS₁c : S₁ᶜ.Nonempty)
    (hS₂ : S₂.Nonempty) (hS₂c : S₂ᶜ.Nonempty)
    (hcard : Fintype.card (∀ i : S₁, α i) = Fintype.card (∀ i : S₂, α i)) :
    Finset.univ.val.map (isHermitian_reducedDensityMatrix_pureDensityMatrix S₁ ψ).eigenvalues =
      Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix S₂ ψ).eigenvalues := by
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hψ
  obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  rw [eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS₁ hS₁c,
    eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS₂ hS₂c, hcard]

/-- The 3-qubit GHZ state $\frac{1}{\sqrt{2}}(\lvert 000\rangle + \lvert 111\rangle)$. -/
def ghzState : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (piKet (fun _ ↦ stdKet 0) + piKet (fun _ ↦ stdKet 1))

theorem ghzState_def : ghzState = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (piKet (fun _ ↦ stdKet 0) + piKet (fun _ ↦ stdKet 1)) := by rfl

private lemma isSchmidtDecomposition_ghzState :
    IsSchmidtDecomposition ghzState (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) (fun _ l ↦ stdKet l) :=
  isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ by positivity, fun _ ↦ orthonormal_stdKet,
    by rw [ghzState_def, Fin.sum_univ_two, smul_add]⟩

/-- The 3-qubit GHZ state is normalized. -/
theorem isNormalizedState_ghzState : IsNormalizedState ghzState := by
  rw [isNormalizedState_iff, ghzState_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have horth : Orthonormal ℂ (fun l : Fin 2 ↦ piKet (fun _ : Fin 3 ↦ stdKet l)) :=
    orthonormal_piKet_of_nonempty fun _ ↦ orthonormal_stdKet
  have hsq : ‖piKet (fun _ : Fin 3 ↦ stdKet (0 : Fin 2)) +
      piKet (fun _ : Fin 3 ↦ stdKet (1 : Fin 2))‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, horth.1 0, horth.1 1, horth.2 (by decide : (0 : Fin 2) ≠ 1)]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg (piKet _ + piKet _)), hsq, one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The 3-qubit GHZ state is multipartite Schmidt decomposable. -/
theorem isSchmidtDecomposable_ghzState : IsSchmidtDecomposable ghzState :=
  isSchmidtDecomposable_iff.mpr ⟨2, hasSchmidtRank_iff.mpr ⟨_, _, isSchmidtDecomposition_ghzState⟩⟩

/-- **Errata Counterexample for Theorem 1** (`README.md#formalization-notes`): the normalized
Schmidt decomposable
3-qubit GHZ state has `0` as an eigenvalue of $\rho^{\{0,1\}}$ ($4 \times 4$, rank $2$), whereas
`0` is not an eigenvalue of $\rho^{\{2\}}$ ($2 \times 2$, $\frac{1}{2} I_2$). -/
theorem errata_thm1_ghz_zero_eigenvalue_counterexample :
    IsNormalizedState ghzState ∧ IsSchmidtDecomposable ghzState ∧
      (0 : ℝ) ∈ Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix
          ({0, 1} : Finset (Fin 3)) ghzState).eigenvalues ∧
      (0 : ℝ) ∉ Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix
          ({2} : Finset (Fin 3)) ghzState).eigenvalues := by
  refine ⟨isNormalizedState_ghzState, isSchmidtDecomposable_ghzState, ?_, ?_⟩
  · rw [eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition
      isSchmidtDecomposition_ghzState ⟨0, by decide⟩ ⟨2, by decide⟩]
    rw [show Fintype.card (∀ _ : ({0, 1} : Finset (Fin 3)), Fin 2) = 4 by decide]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))
  · rw [eigenvalues_reducedDensityMatrix_of_isSchmidtDecomposition
      isSchmidtDecomposition_ghzState ⟨2, by decide⟩ ⟨0, by decide⟩]
    rw [show Fintype.card (∀ _ : ({2} : Finset (Fin 3)), Fin 2) = 2 by decide]
    simp only [Nat.sub_self, Multiset.replicate_zero, zero_add, Multiset.mem_coe, List.mem_ofFn,
      not_exists]
    exact fun _ ↦ (by positivity : (0 : ℝ) < (1 / Real.sqrt 2) ^ 2).ne'

end Theorem1

/-! ### 3. Theorem 2 (`\label{thm:tripartite}`) and the 3-Qubit $\lvert W\rangle$ State -/

section Theorem2AndW

/-- Slice matrix $A_i \in \mathbb{C}^{\beta \times \gamma}$ of a tripartite pure state
$\lvert\psi\rangle \in \mathbb{C}^{\alpha \times \beta \times \gamma}$ (`main.tex`,
lines 174–183). -/
def tripartiteSlice {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) (i : α) : Matrix β γ ℂ :=
  Matrix.of fun j k ↦ ψ (i, j, k)

theorem tripartiteSlice_def {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) (i : α) :
    tripartiteSlice ψ i = Matrix.of fun j k ↦ ψ (i, j, k) := by rfl

@[simp]
theorem tripartiteSlice_apply {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ))
    (i : α) (j : β) (k : γ) : tripartiteSlice ψ i j k = ψ (i, j, k) := by rfl

/-- The slice family $\{A_i\}_{i \in \alpha}$ *commutes positively* if $\{A_i A_i^\dagger\}$ commute
pairwise and $\{A_i^\dagger A_i\}$ commute pairwise (`main.tex`, lines 184–195). -/
def CommutesPositively {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) : Prop :=
  ∀ i₁ i₂ : α,
    Commute (tripartiteSlice ψ i₁ * (tripartiteSlice ψ i₁)ᴴ)
      (tripartiteSlice ψ i₂ * (tripartiteSlice ψ i₂)ᴴ) ∧
    Commute ((tripartiteSlice ψ i₁)ᴴ * tripartiteSlice ψ i₁)
      ((tripartiteSlice ψ i₂)ᴴ * tripartiteSlice ψ i₂)

theorem commutesPositively_def {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) :
    CommutesPositively ψ = ∀ i₁ i₂ : α,
      Commute (tripartiteSlice ψ i₁ * (tripartiteSlice ψ i₁)ᴴ)
        (tripartiteSlice ψ i₂ * (tripartiteSlice ψ i₂)ᴴ) ∧
      Commute ((tripartiteSlice ψ i₁)ᴴ * tripartiteSlice ψ i₁)
        ((tripartiteSlice ψ i₂)ᴴ * tripartiteSlice ψ i₂) := by rfl

@[simp]
theorem commutesPositively_iff {α β γ : Type*} [Fintype β] [Fintype γ]
    {ψ : EuclideanSpace ℂ (α × β × γ)} :
    CommutesPositively ψ ↔ ∀ i₁ i₂ : α,
      Commute (tripartiteSlice ψ i₁ * (tripartiteSlice ψ i₁)ᴴ)
        (tripartiteSlice ψ i₂ * (tripartiteSlice ψ i₂)ᴴ) ∧
      Commute ((tripartiteSlice ψ i₁)ᴴ * tripartiteSlice ψ i₁)
        ((tripartiteSlice ψ i₂)ᴴ * tripartiteSlice ψ i₂) := by rfl

/-- A rectangular matrix $M \in \mathbb{C}^{m \times n}$ is *rectangular-diagonal* if $M_{jk} = 0$
whenever $j \neq k$ as natural numbers. -/
def IsRectDiagonal {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ (j : Fin m) (k : Fin n), (j : ℕ) ≠ (k : ℕ) → M j k = 0

theorem isRectDiagonal_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    IsRectDiagonal M = ∀ (j : Fin m) (k : Fin n), (j : ℕ) ≠ (k : ℕ) → M j k = 0 := by rfl

@[simp]
theorem isRectDiagonal_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} :
    IsRectDiagonal M ↔ ∀ (j : Fin m) (k : Fin n), (j : ℕ) ≠ (k : ℕ) → M j k = 0 := by rfl

/-- Diagonal-column matrix $S = [\mathrm{diag}(P^\dagger A_i Q^\dagger)] \in
\mathbb{C}^{\min(d_B, d_C) \times d_A}$ (`main.tex`, lines 171, 205–220). -/
def diagColMatrix {dA dB dC : ℕ} (ψ : EuclideanSpace ℂ (Fin dA × Fin dB × Fin dC))
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ) :
    Matrix (Fin (min dB dC)) (Fin dA) ℂ :=
  Matrix.of fun l i ↦
    ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteSlice ψ i * (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ)
      (Fin.castLE (min_le_left dB dC) l) (Fin.castLE (min_le_right dB dC) l)

theorem diagColMatrix_def {dA dB dC : ℕ} (ψ : EuclideanSpace ℂ (Fin dA × Fin dB × Fin dC))
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ) :
    diagColMatrix ψ P Q = Matrix.of fun l i ↦
      ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteSlice ψ i * (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ)
        (Fin.castLE (min_le_left dB dC) l) (Fin.castLE (min_le_right dB dC) l) := by rfl

@[simp]
theorem diagColMatrix_apply {dA dB dC : ℕ} (ψ : EuclideanSpace ℂ (Fin dA × Fin dB × Fin dC))
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ)
    (l : Fin (min dB dC)) (i : Fin dA) :
    diagColMatrix ψ P Q l i =
      ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteSlice ψ i * (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ)
        (Fin.castLE (min_le_left dB dC) l) (Fin.castLE (min_le_right dB dC) l) := by rfl

private def mkThreePart {α β γ : Type u} (i : α) (j : β) (k : γ) : ∀ p, ThreePart α β γ p
  | 0 => i
  | 1 => j
  | 2 => k

private lemma pureDensityMatrix_mul_of_orthonormal {β : Type*} [Fintype β] {r : ℕ}
    {u : Fin r → EuclideanSpace ℂ β} (hu : Orthonormal ℂ u) (t₁ t₂ : Fin r) :
    pureDensityMatrix (u t₁) * pureDensityMatrix (u t₂) =
      if t₁ = t₂ then pureDensityMatrix (u t₁) else 0 := by
  ext j₁ j₂; rw [Matrix.mul_apply]; simp only [pureDensityMatrix_apply]
  have hsum : (∑ j : β, u t₁ j₁ * star (u t₁ j) * (u t₂ j * star (u t₂ j₂))) =
      ⟪u t₁, u t₂⟫ * (u t₁ j₁ * star (u t₂ j₂)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change u t₁ j₁ * star (u t₁ j) * (u t₂ j * star (u t₂ j₂)) =
      u t₂ j * star (u t₁ j) * (u t₁ j₁ * star (u t₂ j₂)); ring
  rw [hsum, orthonormal_iff_ite.mp hu t₁ t₂]; by_cases ht : t₁ = t₂ <;> simp [ht]

private lemma commute_left_gram_of_biorthogonal {β γ : Type*} [Fintype β] [Fintype γ] {r : ℕ}
    {u : Fin r → EuclideanSpace ℂ β} {v : Fin r → EuclideanSpace ℂ γ}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (c₁ c₂ : Fin r → ℂ) :
    let M : (Fin r → ℂ) → Matrix β γ ℂ := fun c ↦ Matrix.of fun j k ↦ ∑ t, c t * u t j * v t k
    Commute (M c₁ * (M c₁)ᴴ) (M c₂ * (M c₂)ᴴ) := by
  intro M
  have hgram : ∀ c : Fin r → ℂ, M c * (M c)ᴴ =
      ∑ t : Fin r, (c t * star (c t)) • pureDensityMatrix (u t) := fun c ↦ by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [M, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      pureDensityMatrix_apply, smul_eq_mul, star_sum, star_mul]
    have hswap : (∑ k : γ, (∑ t₁ : Fin r, c t₁ * u t₁ j₁ * v t₁ k) *
          ∑ t₂ : Fin r, star (v t₂ k) * (star (u t₂ j₂) * star (c t₂))) =
        ∑ t₁ : Fin r, ∑ t₂ : Fin r,
          (c t₁ * star (c t₂) * u t₁ j₁ * star (u t₂ j₂)) * ∑ k : γ, v t₁ k * star (v t₂ k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    have hk : ∀ t₂ : Fin r, (∑ k : γ, v t₁ k * star (v t₂ k)) = if t₂ = t₁ then 1 else 0 :=
      fun t₂ ↦ by
        have h2 := orthonormal_iff_ite.mp hv t₂ t₁
        rwa [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simp_rw [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [Commute, SemiconjBy, hgram c₁, hgram c₂]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pureDensityMatrix_mul_of_orthonormal hu, smul_ite, smul_zero, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

private lemma orthonormal_star_vec {β : Type*} [Fintype β] {r : ℕ}
    {u : Fin r → EuclideanSpace ℂ β} (hu : Orthonormal ℂ u) :
    Orthonormal ℂ (fun t ↦ WithLp.toLp 2 (fun j ↦ star (u t j))) := by
  rw [orthonormal_iff_ite]; intro t₁ t₂
  have h := orthonormal_iff_ite.mp hu t₂ t₁
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h ⊢
  simpa only [dotProduct, Pi.star_apply, star_star, mul_comm, eq_comm] using h

/-- Every Schmidt decomposable tripartite state satisfies positive commutativity (`main.tex`,
Theorem 2 necessity of condition 1, lines 167–172). -/
theorem commutesPositively_of_tripartite_isSchmidtDecomposable
    {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ] {ψ : EuclideanSpace ℂ (α × β × γ)}
    (hψ : IsSchmidtDecomposable (threePartStateEquiv α β γ ψ)) :
    CommutesPositively ψ := by
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hψ
  obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  obtain ⟨_, he, hsum⟩ := isSchmidtDecomposition_iff.mp hdecomp
  let e0 : Fin r → EuclideanSpace ℂ α := e 0
  let e1 : Fin r → EuclideanSpace ℂ β := e 1
  let e2 : Fin r → EuclideanSpace ℂ γ := e 2
  let e1c : Fin r → EuclideanSpace ℂ β := fun t ↦ WithLp.toLp 2 (fun j ↦ star (e1 t j))
  let e2c : Fin r → EuclideanSpace ℂ γ := fun t ↦ WithLp.toLp 2 (fun k ↦ star (e2 t k))
  let c : α → Fin r → ℂ := fun i t ↦ (lam t : ℂ) * e0 t i
  have hslice : ∀ i : α, tripartiteSlice ψ i =
      Matrix.of fun j k ↦ ∑ t : Fin r, c i t * e1 t j * e2 t k := fun i ↦ by
    ext j k
    have hx := congrArg (fun v : EuclideanSpace ℂ (∀ p, ThreePart α β γ p) ↦
      v (mkThreePart i j k)) hsum
    rw [threePartStateEquiv_apply, euclidean_sum_apply] at hx
    simpa only [tripartiteSlice_apply, Matrix.of_apply, mkThreePart, PiLp.smul_apply, piKet_apply,
      Fin.prod_univ_three, Fin.isValue, smul_eq_mul, c, e0, e1, e2, mul_assoc] using hx
  have hslice_adj : ∀ i : α, (tripartiteSlice ψ i)ᴴ = Matrix.of fun k j ↦
      ∑ t : Fin r, star (c i t) * e2c t k * e1c t j := fun i ↦ by
    ext k j; rw [Matrix.conjTranspose_apply, hslice i]
    simp only [Matrix.of_apply, star_sum, star_mul, e1c, e2c]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [commutesPositively_iff]; intro i₁ i₂
  refine ⟨by rw [hslice i₁, hslice i₂]; exact commute_left_gram_of_biorthogonal (he 1) (he 2) _ _,
    ?_⟩
  have he1c : Orthonormal ℂ e1c := orthonormal_star_vec (u := e1) (he 1)
  have he2c : Orthonormal ℂ e2c := orthonormal_star_vec (u := e2) (he 2)
  have hcomm := commute_left_gram_of_biorthogonal he2c he1c
    (fun t ↦ star (c i₁ t)) (fun t ↦ star (c i₂ t))
  simpa only [← hslice_adj i₁, ← hslice_adj i₂, Matrix.conjTranspose_conjTranspose] using hcomm

private lemma exists_orthonormalBasis_extending_fin {r d : ℕ} (hrd : r ≤ d)
    {u : Fin r → EuclideanSpace ℂ (Fin d)} (hu : Orthonormal ℂ u) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      ∀ t : Fin r, b (Fin.castLE hrd t) = u t := by
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ if hj : (j : ℕ) < r then u ⟨j.1, hj⟩ else 0
  let s : Set (Fin d) := {j : Fin d | (j : ℕ) < r}
  let f : s → Fin r := fun j ↦ ⟨j.1.1, j.2⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Fin.ext (congrArg (fun x : Fin r ↦ (x : ℕ)) h))
  have hrestr : s.domRestrict v = u ∘ f := by
    ext ⟨j, hj⟩ x; have hj' : (j : ℕ) < r := hj; simp [Set.domRestrict, v, f, hj']
  have hv_orth : Orthonormal ℂ (s.domRestrict v) := hrestr ▸ hu.comp f hf_inj
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨b, fun t ↦ by rw [hb (Fin.castLE hrd t) t.2]; simp [v, t.2]⟩

private lemma colBasis_mem_unitaryGroup {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    (Matrix.of fun j j' : Fin d ↦ b j' j) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext j₁ j₂
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hb := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct] at hb
  simpa only [Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply] using hb

private lemma rowBasis_mem_unitaryGroup {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    (Matrix.of fun k' k : Fin d ↦ b k' k) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext k₁ k₂
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  have hb := orthonormal_iff_ite.mp b.orthonormal k₂ k₁
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hb
  simpa only [Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, eq_comm] using hb

private lemma eq_rectDiagMatrix_of_isRectDiagonal {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hM : IsRectDiagonal M) :
    M = Matrix.rectDiagMatrix (fun l : Fin (min m n) ↦
      M (Fin.castLE (min_le_left m n) l) (Fin.castLE (min_le_right m n) l)) := by
  ext j k; rw [Matrix.rectDiagMatrix_apply]
  by_cases hjk : (j : ℕ) = (k : ℕ)
  · simp only [hjk, ↓reduceDIte]
    exact congrArg (fun j' : Fin m ↦ M j' k) (Fin.ext hjk)
  · simp only [hjk, ↓reduceDIte]; exact isRectDiagonal_iff.mp hM j k hjk

private lemma mul_rectDiagMatrix_mul_apply {dB dC : ℕ}
    (P : Matrix (Fin dB) (Fin dB) ℂ) (Q : Matrix (Fin dC) (Fin dC) ℂ)
    (σ : Fin (min dB dC) → ℂ) (j : Fin dB) (k : Fin dC) :
    (P * Matrix.rectDiagMatrix σ * Q) j k = ∑ l : Fin (min dB dC),
      σ l * P j (Fin.castLE (min_le_left dB dC) l) * Q (Fin.castLE (min_le_right dB dC) l) k := by
  rw [Matrix.mul_apply]
  have hinner : ∀ k' : Fin dC, (P * Matrix.rectDiagMatrix σ) j k' * Q k' k =
      if hk' : (k' : ℕ) < min dB dC then
        σ ⟨k'.1, hk'⟩ * P j ⟨k'.1, (Nat.lt_min.mp hk').1⟩ * Q k' k else 0 := fun k' ↦ by
    rw [Matrix.mul_apply]
    by_cases hk' : (k' : ℕ) < min dB dC
    · simp only [hk', ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k'.1, (Nat.lt_min.mp hk').1⟩]
      · simp only [Matrix.rectDiagMatrix_apply, ↓reduceDIte]; ring
      · exact fun j' _ hj' ↦ by
          simp [Matrix.rectDiagMatrix_apply, show (j' : ℕ) ≠ (k' : ℕ) from fun h ↦ hj' (Fin.ext h)]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · simp only [hk', ↓reduceDIte]
      have hzero : (∑ j' : Fin dB, P j j' * Matrix.rectDiagMatrix σ j' k') = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by simp [Matrix.rectDiagMatrix_apply,
          show (j' : ℕ) ≠ (k' : ℕ) from fun h ↦ hk' (Nat.lt_min.mpr ⟨h ▸ j'.2, k'.2⟩)]
      rw [hzero, zero_mul]
  simp_rw [hinner]
  let emb : Fin (min dB dC) → Fin dC := Fin.castLE (min_le_right dB dC)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective (min_le_right dB dC) hab]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Fin.val_castLE, l.2, ↓reduceDIte]; rfl
  · intro k' _ hk'
    have hnot : ¬ (k' : ℕ) < min dB dC := fun hlt ↦
      hk' (Finset.mem_image.mpr ⟨⟨k'.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

/-- **Theorem 2 (Repaired)** (`\label{thm:tripartite}`, `main.tex`, lines 167–226): a tripartite
pure state $\lvert\psi\rangle \in \mathbb{C}^{d_A \times d_B \times d_C}$ is Schmidt decomposable if
and only if there exist unitaries $P \in U(d_B)$ and $Q \in U(d_C)$ that simultaneously
rectangular-diagonalize every slice $P^\dagger A_i Q^\dagger$ and yield an orthogonal-row diagonal
column matrix $S = [\mathrm{diag}(P^\dagger A_i Q^\dagger)]$ ($S S^\dagger$ diagonal, line 224). -/
theorem tripartite_isSchmidtDecomposable_iff {dA dB dC : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB × Fin dC)) :
    IsSchmidtDecomposable (threePartStateEquiv (Fin dA) (Fin dB) (Fin dC) ψ) ↔
      ∃ (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ),
        (∀ i : Fin dA, IsRectDiagonal ((P : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * tripartiteSlice ψ i *
          (Q : Matrix (Fin dC) (Fin dC) ℂ)ᴴ)) ∧
        (let S := diagColMatrix ψ P Q; ∀ l m : Fin (min dB dC), l ≠ m → (S * Sᴴ) l m = 0) := by
  constructor
  · intro hψ
    obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hψ
    obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
    obtain ⟨_, he, hsum⟩ := isSchmidtDecomposition_iff.mp hdecomp
    let e0 : Fin r → EuclideanSpace ℂ (Fin dA) := e 0
    let e1 : Fin r → EuclideanSpace ℂ (Fin dB) := e 1
    let e2 : Fin r → EuclideanSpace ℂ (Fin dC) := e 2
    have he0 : Orthonormal ℂ e0 := he 0
    have he1 : Orthonormal ℂ e1 := he 1
    have he2 : Orthonormal ℂ e2 := he 2
    have hrB : r ≤ dB := by
      simpa [finrank_euclideanSpace] using he1.linearIndependent.fintype_card_le_finrank
    have hrC : r ≤ dC := by
      simpa [finrank_euclideanSpace] using he2.linearIndependent.fintype_card_le_finrank
    have hrBC : r ≤ min dB dC := le_min hrB hrC
    obtain ⟨bB, hbB⟩ := exists_orthonormalBasis_extending_fin hrB he1
    obtain ⟨bC, hbC⟩ := exists_orthonormalBasis_extending_fin hrC he2
    let P : Matrix.unitaryGroup (Fin dB) ℂ := ⟨Matrix.of fun j j' ↦ bB j' j,
      colBasis_mem_unitaryGroup bB⟩
    let Q : Matrix.unitaryGroup (Fin dC) ℂ := ⟨Matrix.of fun k' k ↦ bC k' k,
      rowBasis_mem_unitaryGroup bC⟩
    let Pm : Matrix (Fin dB) (Fin dB) ℂ := P
    let Qm : Matrix (Fin dC) (Fin dC) ℂ := Q
    have hPP' : Pmᴴ * Pm = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp P.2
    have hQQ' : Qm * Qmᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp Q.2
    let d : Fin dA → Fin (min dB dC) → ℂ :=
      fun i l ↦ if hl : (l : ℕ) < r then (lam ⟨l.1, hl⟩ : ℂ) * e0 ⟨l.1, hl⟩ i else 0
    have hDi : ∀ i : Fin dA, Pmᴴ * tripartiteSlice ψ i * Qmᴴ = Matrix.rectDiagMatrix (d i) := by
      intro i
      have hAi : tripartiteSlice ψ i = Pm * Matrix.rectDiagMatrix (d i) * Qm := by
        ext j k
        have hx := congrArg (fun v : EuclideanSpace ℂ
          (∀ p, ThreePart (Fin dA) (Fin dB) (Fin dC) p) ↦ v (mkThreePart i j k)) hsum
        rw [threePartStateEquiv_apply, euclidean_sum_apply] at hx
        rw [tripartiteSlice_apply, mul_rectDiagMatrix_mul_apply]
        have hx' : ψ (i, j, k) = ∑ t : Fin r, (lam t : ℂ) * e0 t i * e1 t j * e2 t k := by
          simpa only [mkThreePart, PiLp.smul_apply, piKet_apply, Fin.prod_univ_three, Fin.isValue,
            smul_eq_mul, e0, e1, e2, mul_assoc] using hx
        rw [hx']
        let embR : Fin r → Fin (min dB dC) := Fin.castLE hrBC
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embR))]
        · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hrBC hab]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hB := congrArg (fun v : EuclideanSpace ℂ (Fin dB) ↦ v j) (hbB t)
          have hC := congrArg (fun v : EuclideanSpace ℂ (Fin dC) ↦ v k) (hbC t)
          dsimp only [embR]
          simp only [d, Fin.val_castLE, t.2, ↓reduceDIte, Fin.eta, Pm, Qm, P, Q, Matrix.of_apply]
          exact congrArg₂ (· * ·) (congrArg (((lam t : ℂ) * e0 t i) * ·) hB) hC
        · intro l _ hl
          have hnot : ¬ (l : ℕ) < r := fun hlt ↦
            hl (Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [d, hnot]
      calc
        Pmᴴ * tripartiteSlice ψ i * Qmᴴ = (Pmᴴ * Pm) * Matrix.rectDiagMatrix (d i) * (Qm * Qmᴴ) :=
          by rw [hAi]; simp only [Matrix.mul_assoc]
        _ = Matrix.rectDiagMatrix (d i) := by rw [hPP', hQQ', Matrix.one_mul, Matrix.mul_one]
    refine ⟨P, Q, fun i ↦ isRectDiagonal_iff.mpr fun j' k' hne ↦ ?_, fun l m hlm ↦ ?_⟩
    · change (Pmᴴ * tripartiteSlice ψ i * Qmᴴ) j' k' = 0
      rw [hDi i, Matrix.rectDiagMatrix_apply]; simp [hne]
    · have hS_val : ∀ (q : Fin (min dB dC)) (i : Fin dA), diagColMatrix ψ P Q q i = d i q :=
        fun q i ↦ by
          rw [diagColMatrix_apply]; change (Pmᴴ * tripartiteSlice ψ i * Qmᴴ) _ _ = d i q
          rw [hDi i, Matrix.rectDiagMatrix_apply]; simp [Fin.val_castLE]
      rw [Matrix.mul_apply]; simp_rw [Matrix.conjTranspose_apply, hS_val, d]
      by_cases hl : (l : ℕ) < r
      · by_cases hm : (m : ℕ) < r
        · trans (((lam ⟨l.1, hl⟩ : ℂ) * (lam ⟨m.1, hm⟩ : ℂ)) * ⟪e0 ⟨m.1, hm⟩, e0 ⟨l.1, hl⟩⟫)
          · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [hl, hm, ↓reduceDIte, Pi.star_apply, star_mul, Complex.star_def,
              Complex.conj_ofReal]; ring
          · rw [orthonormal_iff_ite.mp he0 ⟨m.1, hm⟩ ⟨l.1, hl⟩]
            simp [show (⟨m.1, hm⟩ : Fin r) ≠ ⟨l.1, hl⟩ from fun h ↦
              hlm (Fin.ext (congrArg Fin.val h).symm)]
        · simp [hm]
      · simp [hl]
  · rintro ⟨P, Q, hdiag, hSS⟩
    let Pm : Matrix (Fin dB) (Fin dB) ℂ := P
    let Qm : Matrix (Fin dC) (Fin dC) ℂ := Q
    let S := diagColMatrix ψ P Q
    have hPP : Pm * Pmᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp P.2
    have hQQ : Qmᴴ * Qm = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp Q.2
    have hPP' : Pmᴴ * Pm = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp P.2
    have hQQ' : Qm * Qmᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp Q.2
    have hA_rec : ∀ (i : Fin dA) (j : Fin dB) (k : Fin dC), ψ (i, j, k) = ∑ l : Fin (min dB dC),
        S l i * Pm j (Fin.castLE (min_le_left dB dC) l) *
          Qm (Fin.castLE (min_le_right dB dC) l) k := fun i j k ↦ by
      have hDi : Pmᴴ * tripartiteSlice ψ i * Qmᴴ = Matrix.rectDiagMatrix (fun l ↦ S l i) := by
        simpa only [S, Pm, Qm, diagColMatrix_apply] using
          eq_rectDiagMatrix_of_isRectDiagonal (hdiag i)
      have hAi : tripartiteSlice ψ i = Pm * Matrix.rectDiagMatrix (fun l ↦ S l i) * Qm := by
        calc
          tripartiteSlice ψ i = (Pm * Pmᴴ) * tripartiteSlice ψ i * (Qmᴴ * Qm) := by
            rw [hPP, hQQ, Matrix.one_mul, Matrix.mul_one]
          _ = Pm * (Pmᴴ * tripartiteSlice ψ i * Qmᴴ) * Qm := by simp only [Matrix.mul_assoc]
          _ = Pm * Matrix.rectDiagMatrix (fun l ↦ S l i) * Qm := by rw [hDi]
      rw [← tripartiteSlice_apply ψ i j k, hAi]; exact mul_rectDiagMatrix_mul_apply Pm Qm _ j k
    let rowVec : Fin (min dB dC) → EuclideanSpace ℂ (Fin dA) :=
      fun l ↦ WithLp.toLp 2 (fun i ↦ S l i)
    have hrow_orth : ∀ l m : Fin (min dB dC), l ≠ m → ⟪rowVec m, rowVec l⟫ = 0 := fun l m hlm ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowVec, dotProduct, Pi.star_apply]
        using hSS l m hlm
    let T : Finset (Fin (min dB dC)) := Finset.univ.filter (fun l ↦ rowVec l ≠ 0)
    let r : ℕ := T.card
    let eqv : Fin r ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let lam : Fin r → ℝ := fun t ↦ ‖rowVec (eqv t).1‖
    have hpos : ∀ t : Fin r, 0 < lam t := fun t ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp (eqv t).2).2
    let e0 : Fin r → EuclideanSpace ℂ (Fin dA) := fun t ↦ ((lam t : ℂ)⁻¹) • rowVec (eqv t).1
    let e1 : Fin r → EuclideanSpace ℂ (Fin dB) :=
      fun t ↦ WithLp.toLp 2 (fun j ↦ Pm j (Fin.castLE (min_le_left dB dC) (eqv t).1))
    let e2 : Fin r → EuclideanSpace ℂ (Fin dC) :=
      fun t ↦ WithLp.toLp 2 (fun k ↦ Qm (Fin.castLE (min_le_right dB dC) (eqv t).1) k)
    have he0 : Orthonormal ℂ e0 := by
      rw [orthonormal_iff_ite]; intro t₁ t₂
      by_cases ht : t₁ = t₂
      · subst ht
        have hnorm1 : ‖e0 t₁‖ = 1 := by
          simp only [e0, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos t₁).le]
          exact inv_mul_cancel₀ (hpos t₁).ne'
        simp [inner_self_eq_norm_sq_to_K, hnorm1]
      · simp only [ht, ↓reduceIte, e0, inner_smul_left, inner_smul_right]
        rw [hrow_orth (eqv t₂).1 (eqv t₁).1 (fun h ↦ ht (eqv.injective (Subtype.ext h.symm)))]; simp
    have he1 : Orthonormal ℂ e1 :=
      (orthonormal_cols_of_conjTranspose_mul_eq_one (Equiv.refl _) hPP').comp _
        ((Fin.castLE_injective _).comp (Subtype.val_injective.comp eqv.injective))
    have he2 : Orthonormal ℂ e2 := by
      have hcol := (orthonormal_conjCols_of_conjTranspose_mul_eq_one (Equiv.refl _)
        (by rwa [Matrix.conjTranspose_conjTranspose] : (Qmᴴ)ᴴ * Qmᴴ = 1)).comp _
        ((Fin.castLE_injective (min_le_right dB dC)).comp
          (Subtype.val_injective.comp eqv.injective))
      simpa only [Function.comp_def, Equiv.refl_apply, Matrix.conjTranspose_apply, star_star]
        using hcol
    let e : ∀ p : Fin 3, Fin r → EuclideanSpace ℂ (ThreePart (Fin dA) (Fin dB) (Fin dC) p)
      | 0 => e0
      | 1 => e1
      | 2 => e2
    refine isSchmidtDecomposable_iff.mpr ⟨r, hasSchmidtRank_iff.mpr ⟨lam, e,
      isSchmidtDecomposition_iff.mpr ⟨hpos, fun p ↦ by fin_cases p <;> assumption, ?_⟩⟩⟩
    ext x
    rw [threePartStateEquiv_apply, hA_rec (x 0) (x 1) (x 2), euclidean_sum_apply]
    simp only [PiLp.smul_apply, piKet_apply, Fin.prod_univ_three, Fin.isValue, smul_eq_mul, e]
    have hsub : (∑ l : Fin (min dB dC), S l (x 0) * Pm (x 1) (Fin.castLE (min_le_left dB dC) l) *
          Qm (Fin.castLE (min_le_right dB dC) l) (x 2)) =
        ∑ l ∈ T, S l (x 0) * Pm (x 1) (Fin.castLE (min_le_left dB dC) l) *
          Qm (Fin.castLE (min_le_right dB dC) l) (x 2) := by
      symm; refine Finset.sum_subset (Finset.subset_univ T) fun l _ hl ↦ ?_
      have hzero : rowVec l = 0 := by simpa [T] using hl
      have hS0 : S l (x 0) = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin dA) ↦ v (x 0)) hzero
      simp [hS0]
    rw [hsub, ← Finset.sum_coe_sort T, ← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he0_val : (lam t : ℂ) * e0 t (x 0) = S (eqv t).1 (x 0) := by
      change (lam t : ℂ) * ((lam t : ℂ)⁻¹ * S (eqv t).1 (x 0)) = S (eqv t).1 (x 0)
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos t).ne'), one_mul]
    change S (eqv t).1 (x 0) * Pm (x 1) (Fin.castLE (min_le_left dB dC) (eqv t).1) *
        Qm (Fin.castLE (min_le_right dB dC) (eqv t).1) (x 2) =
      (lam t : ℂ) * (e0 t (x 0) * Pm (x 1) (Fin.castLE (min_le_left dB dC) (eqv t).1) *
        Qm (Fin.castLE (min_le_right dB dC) (eqv t).1) (x 2))
    rw [← mul_assoc, ← mul_assoc, he0_val]

/-- The 3-qubit $\lvert W\rangle$ state $\frac{1}{\sqrt{3}}(\lvert 001\rangle + \lvert 010\rangle +
\lvert 100\rangle)$ (`main.tex`, line 164). -/
def wState : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (piKet ![stdKet 0, stdKet 0, stdKet 1] + piKet ![stdKet 0, stdKet 1, stdKet 0] +
      piKet ![stdKet 1, stdKet 0, stdKet 0])

theorem wState_def : wState = ((1 / Real.sqrt 3 : ℝ) : ℂ) •
    (piKet ![stdKet 0, stdKet 0, stdKet 1] + piKet ![stdKet 0, stdKet 1, stdKet 0] +
      piKet ![stdKet 1, stdKet 0, stdKet 0]) := by rfl

private def fin3VecEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private lemma wState_apply_vec (a b c : Fin 2) :
    wState ![a, b, c] =
      if (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) then
        ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0 := by
  rw [wState_def]
  simp only [PiLp.smul_apply, PiLp.add_apply, piKet_apply, Fin.prod_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, stdKet_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

private lemma inv_sqrt_three_mul_self :
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

private lemma one_div_sqrt_three_mul_star :
    (((1 / Real.sqrt 3 : ℝ) : ℂ) * star ((1 / Real.sqrt 3 : ℝ) : ℂ)) = (1 / 3 : ℂ) := by
  simp [inv_sqrt_three_mul_self]

/-- The $\lvert W\rangle$ state is normalized (`main.tex`, line 164). -/
theorem isNormalizedState_wState : IsNormalizedState wState := by
  rw [isNormalizedState_iff]
  have hsq : ‖wState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp fin3VecEquiv (fun x ↦ ‖wState x‖ ^ 2)]
    change (∑ p : Fin 2 × Fin 2 × Fin 2, ‖wState ![p.1, p.2.1, p.2.2]‖ ^ 2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, wState_apply_vec]
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, or_self,
      or_false, false_or, ↓reduceIte, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
    have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  nlinarith [norm_nonneg wState]

private lemma wState_pair_sum0 (a b : Fin 2) :
    (∑ p : Fin 2, ∑ q : Fin 2, wState ![a, p, q] * star (wState ![b, p, q])) =
      if a = b then (if a = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ)) else 0 := by
  simp_rw [Fin.sum_univ_two, wState_apply_vec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, star_zero, inv_sqrt_three_mul_self]; norm_num

private lemma wState_pair_sum1 (a b : Fin 2) :
    (∑ p : Fin 2, ∑ q : Fin 2, wState ![p, a, q] * star (wState ![p, b, q])) =
      if a = b then (if a = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ)) else 0 := by
  simp_rw [Fin.sum_univ_two, wState_apply_vec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, star_zero, inv_sqrt_three_mul_self]; norm_num

private lemma wState_pair_sum2 (a b : Fin 2) :
    (∑ p : Fin 2, ∑ q : Fin 2, wState ![p, q, a] * star (wState ![p, q, b])) =
      if a = b then (if a = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ)) else 0 := by
  simp_rw [Fin.sum_univ_two, wState_apply_vec]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.isValue, star_zero, inv_sqrt_three_mul_self]; norm_num

private def complSingletonEquiv {i j₁ j₂ : Fin 3} (hj₁ : j₁ ∈ ({i} : Finset (Fin 3))ᶜ)
    (hj₂ : j₂ ∈ ({i} : Finset (Fin 3))ᶜ)
    (hcover : ∀ j : Fin 3, j ∉ ({i} : Finset (Fin 3)) → j = j₁ ∨ j = j₂) (hne : j₁ ≠ j₂) :
    Fin 2 × Fin 2 ≃ (↥({i} : Finset (Fin 3))ᶜ → Fin 2) where
  toFun p j := if j.1 = j₁ then p.1 else p.2
  invFun z := (z ⟨j₁, hj₁⟩, z ⟨j₂, hj₂⟩)
  left_inv p := by simp [hne.symm]
  right_inv z := by
    funext ⟨j, hj⟩
    rcases hcover j (Finset.mem_compl.mp hj) with rfl | rfl <;> simp [hne.symm]

/-- Each single-qubit reduced density matrix $\rho^{\{i\}}$ of $\lvert W\rangle$ equals
$\frac{2}{3}\lvert 0\rangle\langle 0\rvert + \frac{1}{3}\lvert 1\rangle\langle 1\rvert$
(`main.tex`, lines 237–241). -/
theorem wState_singleSite_reducedDensityMatrix (i : Fin 3)
    (x y : ↥({i} : Finset (Fin 3)) → Fin 2) :
    reducedDensityMatrix {i} (pureDensityMatrix wState) x y =
      if x ⟨i, Finset.mem_singleton_self i⟩ = y ⟨i, Finset.mem_singleton_self i⟩ then
        if x ⟨i, Finset.mem_singleton_self i⟩ = 0 then (2 / 3 : ℂ) else (1 / 3 : ℂ)
      else 0 := by
  rw [reducedDensityMatrix_apply]; simp only [pureDensityMatrix_apply]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · let eqv := complSingletonEquiv (i := 0) (j₁ := 1) (j₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
    rw [← Equiv.sum_comp eqv]
    have hsub : ∀ (u : ↥({(0 : Fin 3)} : Finset (Fin 3)) → Fin 2) (p : Fin 2 × Fin 2),
        (subsetSplit ({(0 : Fin 3)} : Finset (Fin 3)) (fun _ ↦ Fin 2)).symm (u, eqv p) =
          ![u ⟨0, Finset.mem_singleton_self 0⟩, p.1, p.2] := fun u p ↦ by
      funext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact subsetSplit_symm_apply_mem _ _ (Finset.mem_singleton_self 0)
      · exact subsetSplit_symm_apply_notMem _ _ (by decide)
      · rw [subsetSplit_symm_apply_notMem _ _ (by decide)]; rfl
    simp_rw [hsub, Fintype.sum_prod_type]; exact wState_pair_sum0 _ _
  · let eqv := complSingletonEquiv (i := 1) (j₁ := 0) (j₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
    rw [← Equiv.sum_comp eqv]
    have hsub : ∀ (u : ↥({(1 : Fin 3)} : Finset (Fin 3)) → Fin 2) (p : Fin 2 × Fin 2),
        (subsetSplit ({(1 : Fin 3)} : Finset (Fin 3)) (fun _ ↦ Fin 2)).symm (u, eqv p) =
          ![p.1, u ⟨1, Finset.mem_singleton_self 1⟩, p.2] := fun u p ↦ by
      funext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact subsetSplit_symm_apply_notMem _ _ (by decide)
      · exact subsetSplit_symm_apply_mem _ _ (Finset.mem_singleton_self 1)
      · rw [subsetSplit_symm_apply_notMem _ _ (by decide)]; rfl
    simp_rw [hsub, Fintype.sum_prod_type]; exact wState_pair_sum1 _ _
  · let eqv := complSingletonEquiv (i := 2) (j₁ := 0) (j₂ := 1)
      (by decide) (by decide) (by decide) (by decide)
    rw [← Equiv.sum_comp eqv]
    have hsub : ∀ (u : ↥({(2 : Fin 3)} : Finset (Fin 3)) → Fin 2) (p : Fin 2 × Fin 2),
        (subsetSplit ({(2 : Fin 3)} : Finset (Fin 3)) (fun _ ↦ Fin 2)).symm (u, eqv p) =
          ![p.1, p.2, u ⟨2, Finset.mem_singleton_self 2⟩] := fun u p ↦ by
      funext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact subsetSplit_symm_apply_notMem _ _ (by decide)
      · rw [subsetSplit_symm_apply_notMem _ _ (by decide)]; rfl
      · exact subsetSplit_symm_apply_mem _ _ (Finset.mem_singleton_self 2)
    simp_rw [hsub, Fintype.sum_prod_type]; exact wState_pair_sum2 _ _

/-- All three single-qubit reduced density matrices of $\lvert W\rangle$ have identical eigenvalue
multisets (`main.tex`, line 241). -/
theorem eigenvalues_singleSite_reducedDensityMatrix_wState_eq (i₁ i₂ : Fin 3) :
    Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix {i₁} wState).eigenvalues =
      Finset.univ.val.map
        (isHermitian_reducedDensityMatrix_pureDensityMatrix {i₂} wState).eigenvalues := by
  let eqv : (↥({i₂} : Finset (Fin 3)) → Fin 2) ≃ (↥({i₁} : Finset (Fin 3)) → Fin 2) :=
    { toFun := fun u _ ↦ u ⟨i₂, Finset.mem_singleton_self i₂⟩
      invFun := fun v _ ↦ v ⟨i₁, Finset.mem_singleton_self i₁⟩
      left_inv := fun u ↦ by funext ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; rfl
      right_inv := fun v ↦ by funext ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; rfl }
  have hrel : reducedDensityMatrix {i₁} (pureDensityMatrix wState) =
      Matrix.reindex eqv eqv (reducedDensityMatrix {i₂} (pureDensityMatrix wState)) := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, wState_singleSite_reducedDensityMatrix,
      wState_singleSite_reducedDensityMatrix]
    rfl
  let h₁ := isHermitian_reducedDensityMatrix_pureDensityMatrix {i₁} wState
  let h₂ := isHermitian_reducedDensityMatrix_pureDensityMatrix {i₂} wState
  apply Multiset.map_injective Complex.ofReal_injective
  have hr₁ := h₁.roots_charpoly_eq_eigenvalues
  have hr₂ := h₂.roots_charpoly_eq_eigenvalues
  change (reducedDensityMatrix {i₁} (pureDensityMatrix wState)).charpoly.roots =
    Multiset.map (Complex.ofReal ∘ h₁.eigenvalues) Finset.univ.val at hr₁
  change (reducedDensityMatrix {i₂} (pureDensityMatrix wState)).charpoly.roots =
    Multiset.map (Complex.ofReal ∘ h₂.eigenvalues) Finset.univ.val at hr₂
  rw [Multiset.map_map, Multiset.map_map, ← hr₁, ← hr₂, hrel, Matrix.charpoly_reindex]

private lemma conj_slice_mul_conjTranspose {dB dC : ℕ}
    (P : Matrix.unitaryGroup (Fin dB) ℂ) (Q : Matrix.unitaryGroup (Fin dC) ℂ)
    (A B : Matrix (Fin dB) (Fin dC) ℂ) :
    let Pm : Matrix (Fin dB) (Fin dB) ℂ := P
    let Qm : Matrix (Fin dC) (Fin dC) ℂ := Q
    (Pmᴴ * A * Qmᴴ) * (Pmᴴ * B * Qmᴴ)ᴴ = Pmᴴ * (A * Bᴴ) * Pm := by
  intro Pm Qm
  have hQQ : Qmᴴ * Qm = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp Q.2
  calc
    (Pmᴴ * A * Qmᴴ) * (Pmᴴ * B * Qmᴴ)ᴴ = Pmᴴ * A * (Qmᴴ * Qm) * Bᴴ * Pm := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Pmᴴ * (A * Bᴴ) * Pm := by rw [hQQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma unitary_conj_cancel {d : ℕ} (P : Matrix.unitaryGroup (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (P : Matrix (Fin d) (Fin d) ℂ) * ((P : Matrix (Fin d) (Fin d) ℂ)ᴴ * X *
      (P : Matrix (Fin d) (Fin d) ℂ)) * (P : Matrix (Fin d) (Fin d) ℂ)ᴴ = X := by
  let Pm : Matrix (Fin d) (Fin d) ℂ := P
  have hPP : Pm * Pmᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp P.2
  calc
    Pm * (Pmᴴ * X * Pm) * Pmᴴ = (Pm * Pmᴴ) * X * (Pm * Pmᴴ) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hPP, Matrix.one_mul, Matrix.mul_one]

private lemma mul_conjTranspose_normal_of_isRectDiagonal
    {D₀ D₁ : Matrix (Fin 2) (Fin 2) ℂ} (h₀ : IsRectDiagonal D₀) (h₁ : IsRectDiagonal D₁) :
    (D₀ * D₁ᴴ) * (D₀ * D₁ᴴ)ᴴ = (D₀ * D₁ᴴ)ᴴ * (D₀ * D₁ᴴ) := by
  let N := D₀ * D₁ᴴ
  have hN01 : N 0 1 = 0 := by
    simp [N, Matrix.mul_apply, Fin.sum_univ_two,
      isRectDiagonal_iff.mp h₀ 0 1 (by decide), isRectDiagonal_iff.mp h₁ 1 0 (by decide)]
  have hN10 : N 1 0 = 0 := by
    simp [N, Matrix.mul_apply, Fin.sum_univ_two,
      isRectDiagonal_iff.mp h₀ 1 0 (by decide), isRectDiagonal_iff.mp h₁ 0 1 (by decide)]
  change N * Nᴴ = Nᴴ * N; ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j <;> fin_cases k <;> simp [hN01, hN10, mul_comm]

private lemma isSchmidtDecomposable_threePart_of_fin3 {d : ℕ}
    {φ : EuclideanSpace ℂ (Fin 3 → Fin d)} {ψ : EuclideanSpace ℂ (Fin d × Fin d × Fin d)}
    (hψφ : ∀ a b c : Fin d, ψ (a, b, c) = φ ![a, b, c]) (h : IsSchmidtDecomposable φ) :
    IsSchmidtDecomposable (threePartStateEquiv (Fin d) (Fin d) (Fin d) ψ) := by
  let L : ∀ p : Fin 3,
      EuclideanSpace ℂ (ThreePart (Fin d) (Fin d) (Fin d) p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)
    | 0 => LinearIsometryEquiv.refl ℂ _
    | 1 => LinearIsometryEquiv.refl ℂ _
    | 2 => LinearIsometryEquiv.refl ℂ _
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp h
  obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  obtain ⟨hpos, he, hsum⟩ := isSchmidtDecomposition_iff.mp hdecomp
  refine isSchmidtDecomposable_iff.mpr ⟨r, hasSchmidtRank_iff.mpr
    ⟨lam, fun p l ↦ (L p).symm (e p l), isSchmidtDecomposition_iff.mpr
      ⟨hpos, fun p ↦ (L p).symm.toLinearIsometry.orthonormal_comp_iff.mpr (he p), ?_⟩⟩⟩
  ext x
  have hx := congrArg (fun v : EuclideanSpace ℂ (Fin 3 → Fin d) ↦ v ![x 0, x 1, x 2]) hsum
  rw [threePartStateEquiv_apply, hψφ (x 0) (x 1) (x 2), hx, euclidean_sum_apply,
    euclidean_sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [PiLp.smul_apply, piKet_apply, Fin.prod_univ_three, Fin.isValue, L]; rfl

/-- **Errata Counterexample 1 for Theorem 2** (`README.md#formalization-notes`, `main.tex`, lines
174–214): the
tripartite $\lvert W\rangle$ state is normalized and its slices $\{A_0, A_1\}$ satisfy
`CommutesPositively`, yet no unitary pair $(P, Q) \in U(2) \times U(2)$ simultaneously diagonalizes
$A_0$ and $A_1$ (because $A_0 A_1^\dagger$ is not normal). -/
theorem errata_thm2_wState_commutesPositively_no_simulDiag :
    let ψW : EuclideanSpace ℂ (Fin 2 × Fin 2 × Fin 2) :=
      WithLp.toLp 2 (fun p ↦ wState ![p.1, p.2.1, p.2.2])
    IsNormalizedState wState ∧ CommutesPositively ψW ∧
      ¬ ∃ (P Q : Matrix.unitaryGroup (Fin 2) ℂ), ∀ i : Fin 2,
          IsRectDiagonal ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * tripartiteSlice ψW i *
            (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
  intro ψW
  have hψW : ∀ a b c : Fin 2, ψW (a, b, c) = wState ![a, b, c] := fun _ _ _ ↦ rfl
  have hA0_left : tripartiteSlice ψW 0 * (tripartiteSlice ψW 0)ᴴ =
      (1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext j k; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j <;> fin_cases k <;>
      simp [tripartiteSlice_apply, hψW, wState_apply_vec, star_zero, inv_sqrt_three_mul_self]
  have hA0_right : (tripartiteSlice ψW 0)ᴴ * tripartiteSlice ψW 0 =
      (1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext j k; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases j <;> fin_cases k <;>
      simp [tripartiteSlice_apply, hψW, wState_apply_vec, star_zero, inv_sqrt_three_mul_self,
        mul_comm]
  refine ⟨isNormalizedState_wState, commutesPositively_iff.mpr fun i₁ i₂ ↦ ?_, ?_⟩
  · rcases (by fin_cases i₁ <;> simp : i₁ = 0 ∨ i₁ = 1) with rfl | rfl <;>
      rcases (by fin_cases i₂ <;> simp : i₂ = 0 ∨ i₂ = 1) with rfl | rfl
    · exact ⟨Commute.refl _, Commute.refl _⟩
    · exact ⟨by rw [hA0_left]; exact (Commute.one_left _).smul_left _,
        by rw [hA0_right]; exact (Commute.one_left _).smul_left _⟩
    · exact ⟨by rw [hA0_left]; exact (Commute.one_right _).smul_right _,
        by rw [hA0_right]; exact (Commute.one_right _).smul_right _⟩
    · exact ⟨Commute.refl _, Commute.refl _⟩
  · rintro ⟨P, Q, hPQ⟩
    let Pm : Matrix (Fin 2) (Fin 2) ℂ := P
    have hPP : Pm * Pmᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp P.2
    let M := tripartiteSlice ψW 0 * (tripartiteSlice ψW 1)ᴴ
    have hN_normal := mul_conjTranspose_normal_of_isRectDiagonal (hPQ 0) (hPQ 1)
    rw [conj_slice_mul_conjTranspose P Q] at hN_normal
    have hconj_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        Pm * ((Pmᴴ * X * Pm) * (Pmᴴ * Y * Pm)) * Pmᴴ = X * Y := fun X Y ↦ by
      calc
        Pm * ((Pmᴴ * X * Pm) * (Pmᴴ * Y * Pm)) * Pmᴴ
            = (Pm * Pmᴴ) * X * (Pm * Pmᴴ) * Y * (Pm * Pmᴴ) := by simp only [Matrix.mul_assoc]
        _ = X * Y := by rw [hPP, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hradj : (Pmᴴ * M * Pm)ᴴ = Pmᴴ * Mᴴ * Pm := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hM_normal : M * Mᴴ = Mᴴ * M := by
      have hconj := congrArg (fun X ↦ Pm * X * Pmᴴ) hN_normal
      rwa [hradj, hconj_mul M Mᴴ, hconj_mul Mᴴ M] at hconj
    have hM00 : (M * Mᴴ) 0 0 = 0 := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, tripartiteSlice_apply, hψW, wState_apply_vec]
    have hM00' : (Mᴴ * M) 0 0 = (1 / 9 : ℂ) := by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        tripartiteSlice_apply, hψW, wState_apply_vec, Fin.isValue, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, or_false, false_or, ↓reduceIte, star_zero, mul_zero,
        zero_mul, add_zero, zero_add, one_div_sqrt_three_mul_star]; norm_num
    have hcontra : (0 : ℂ) = (1 / 9 : ℂ) := by rw [← hM00, hM_normal, hM00']
    norm_num at hcontra

/-- The 3-qubit $\lvert W\rangle$ state does not admit a multipartite Schmidt decomposition,
disproving the converse of Theorem 1 (`main.tex`, lines 166, 226, 241). -/
theorem not_isSchmidtDecomposable_wState : ¬ IsSchmidtDecomposable wState := fun hw ↦ by
  let ψW : EuclideanSpace ℂ (Fin 2 × Fin 2 × Fin 2) :=
    WithLp.toLp 2 (fun p ↦ wState ![p.1, p.2.1, p.2.2])
  obtain ⟨P, Q, hdiag, _⟩ := (tripartite_isSchmidtDecomposable_iff ψW).mp
    (isSchmidtDecomposable_threePart_of_fin3 (fun _ _ _ ↦ rfl) hw)
  exact errata_thm2_wState_commutesPositively_no_simulDiag.2.2 ⟨P, Q, hdiag⟩

/-- **Errata Counterexample 2 for Theorem 2** (`README.md#formalization-notes`, `main.tex`, line
171): the tripartite
pure state $\sqrt{2/3}\lvert 000\rangle + \sqrt{1/3}\lvert 111\rangle$ is normalized and Schmidt
decomposable, yet for every unitary pair $(P, Q) \in U(2) \times U(2)$ simultaneously diagonalizing
its slices, $S = [\mathrm{diag}(P^\dagger A_i Q^\dagger)]$ is *not* a scalar multiple of a unitary
matrix ($\neg \exists c \in \mathbb{C},\; S S^\dagger = c I_2$). -/
theorem errata_thm2_unequal_schmidt_not_scalar_unitary :
    ∃ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2 × Fin 2),
      IsNormalizedState (threePartStateEquiv (Fin 2) (Fin 2) (Fin 2) ψ) ∧
      IsSchmidtDecomposable (threePartStateEquiv (Fin 2) (Fin 2) (Fin 2) ψ) ∧
      ∀ (P Q : Matrix.unitaryGroup (Fin 2) ℂ),
        (∀ i : Fin 2, IsRectDiagonal ((P : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * tripartiteSlice ψ i *
          (Q : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)) →
        ¬ ∃ c : ℂ, diagColMatrix ψ P Q * (diagColMatrix ψ P Q)ᴴ =
            c • (1 : Matrix (Fin (min 2 2)) (Fin (min 2 2)) ℂ) := by
  let ψ₃ : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
    ((Real.sqrt (2 / 3) : ℝ) : ℂ) • piKet (fun _ ↦ stdKet 0) +
    ((Real.sqrt (1 / 3) : ℝ) : ℂ) • piKet (fun _ ↦ stdKet 1)
  let ψ : EuclideanSpace ℂ (Fin 2 × Fin 2 × Fin 2) :=
    WithLp.toLp 2 (fun p ↦ ψ₃ ![p.1, p.2.1, p.2.2])
  have hdecomp₃ : IsSchmidtDecomposition ψ₃
      (fun l : Fin 2 ↦ if l = 0 then Real.sqrt (2 / 3) else Real.sqrt (1 / 3))
      (fun _ l ↦ stdKet l) := isSchmidtDecomposition_iff.mpr
    ⟨fun l ↦ by fin_cases l <;> simp, fun _ ↦ orthonormal_stdKet, by
      rw [Fin.sum_univ_two]; simp [ψ₃]⟩
  have hnorm : IsNormalizedState (threePartStateEquiv (Fin 2) (Fin 2) (Fin 2) ψ) := by
    rw [isNormalizedState_iff, (threePartStateEquiv (Fin 2) (Fin 2) (Fin 2)).norm_map]
    have horth : Orthonormal ℂ (fun l : Fin 2 ↦ piKet (fun _ : Fin 3 ↦ stdKet l)) :=
      orthonormal_piKet_of_nonempty fun _ ↦ orthonormal_stdKet
    have hsq : ‖ψ‖ ^ 2 = ‖ψ₃‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp fin3VecEquiv (fun x ↦ ‖ψ₃ x‖ ^ 2)]; rfl
    have hsq3 : ‖ψ₃‖ ^ 2 = 1 := by
      dsimp only [ψ₃]
      rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right,
        horth.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_zero, RCLike.re_to_complex,
        Complex.zero_re, mul_zero, add_zero, norm_smul, norm_smul, horth.1 0, horth.1 1, mul_one,
        mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hnorm, isSchmidtDecomposable_threePart_of_fin3 (fun _ _ _ ↦ rfl)
    (isSchmidtDecomposable_iff.mpr ⟨2, hasSchmidtRank_iff.mpr ⟨_, _, hdecomp₃⟩⟩), ?_⟩
  rintro P Q hPQ ⟨c, hc⟩
  let Pm : Matrix (Fin 2) (Fin 2) ℂ := P
  let S := diagColMatrix ψ P Q
  let G := ∑ i : Fin 2, tripartiteSlice ψ i * (tripartiteSlice ψ i)ᴴ
  have hDi_eq : ∀ i : Fin 2, Pmᴴ * (tripartiteSlice ψ i * (tripartiteSlice ψ i)ᴴ) * Pm =
      Matrix.diagonal (fun l : Fin 2 ↦ S l i * star (S l i)) := fun i ↦ by
    rw [← conj_slice_mul_conjTranspose P Q, eq_rectDiagMatrix_of_isRectDiagonal (hPQ i),
      Matrix.rectDiagMatrix_mul_conjTranspose]
    congr 1; funext l; have hl : (l : ℕ) < min 2 2 := l.2; simp only [hl, ↓reduceDIte]; rfl
  have hPGP : Pmᴴ * G * Pm = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [G]
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl fun i _ ↦ hDi_eq i]; ext j k
    rw [Matrix.sum_apply]
    by_cases hjk : j = k
    · subst hjk
      simpa only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, S] using
        congrFun (congrFun hc j) j
    · simp [hjk]
  have hG : G = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← unitary_conj_cancel P G, hPGP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hPP : Pm * Pmᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp P.2
    rw [hPP]
  have hψ_apply : ∀ a b d : Fin 2, ψ (a, b, d) =
      if a = 0 ∧ b = 0 ∧ d = 0 then ((Real.sqrt (2 / 3) : ℝ) : ℂ)
      else if a = 1 ∧ b = 1 ∧ d = 1 then ((Real.sqrt (1 / 3) : ℝ) : ℂ) else 0 := fun a b d ↦ by
    change ψ₃ ![a, b, d] = _
    simp only [ψ₃, PiLp.add_apply, PiLp.smul_apply, piKet_apply, Fin.prod_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, stdKet_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp
  have hG00 : G 0 0 = (2 / 3 : ℂ) := by
    dsimp only [G]
    rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, tripartiteSlice_apply, hψ_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, star_zero, mul_zero,
      add_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
  have hG11 : G 1 1 = (1 / 3 : ℂ) := by
    dsimp only [G]
    rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, tripartiteSlice_apply, hψ_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, star_zero, mul_zero,
      zero_add, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
  have hc0 : G 0 0 = c := by simp [hG]
  have hc1 : G 1 1 = c := by simp [hG]
  have hcontra : (2 / 3 : ℂ) = (1 / 3 : ℂ) := by rw [← hG00, hc0, ← hc1, hG11]
  norm_num at hcontra

end Theorem2AndW

end Papers.arxiv_2411_05703
