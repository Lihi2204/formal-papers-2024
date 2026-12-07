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

public import PaperLib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2411_05703.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced Density Matrix Factorizations, Schmidt Rank Bounds, and Regrouped Tensor Products

Formalizes reduced density matrix factorizations for bipartite, tripartite, and multipartite pure
states, equality between Schmidt number and subsystem reduced density matrix rank, the
reverse-triangle Schmidt rank bound for linear combinations (with its nonzero-scalar errata repair
and 3-qutrit counterexample), non-closure of Schmidt decomposability under linear combinations, and
Schmidt dimensions of regrouped tensor products in Mithilesh Kumar, *"On properties of Schmidt
Decomposition"*, `arXiv:2411.05703v2`.

## Main declarations

- `Papers.«arxiv-2411.05703».bipartite_reducedDensityMatrices_eq`,
  `partialTraceRight_pureDensityMatrix_eq`, `partialTraceLeft_pureDensityMatrix_eq`,
  `transpose_mul_conjTranspose_eq`: bipartite reduced density matrix factorizations.
- `Papers.«arxiv-2411.05703».tripartiteMatrixA`, `tripartiteMatrixB`, `tripartiteReducedA`,
  `tripartiteReducedAB`, `tripartite_reducedDensityMatrices_eq`,
  `reducedDensityMatrix_pureDensityMatrix_eq_matricize_mul_conjTranspose`: tripartite and general
  $n$-partite reduced density matrix unfolding identities.
- `Papers.«arxiv-2411.05703».rank_reducedDensityMatrix_of_isSchmidtDecomposition`,
  `schmidtNumber_eq_of_hasSchmidtRank`, `schmidtNumber_eq_rank_reducedDensityMatrix`: uniqueness of
  Schmidt number and equality with subsystem reduced density matrix rank.
- `Papers.«arxiv-2411.05703».abs_sub_schmidtNumber_le`, `abs_ite_schmidtNumber_sub_le`,
  `errata_thm8_zero_coeff_counterexample`, `wStateThreeQubit`,
  `linear_combination_not_necessarily_schmidtDecomposable`,
  `two_term_linear_combination_not_schmidtDecomposable`: linear-combination rank bounds and
  counterexamples.
- `Papers.«arxiv-2411.05703».GroupedPart`, `regroupedTensorState`,
  `hasSchmidtDimension_regroupedTensorState`, `card_regroupings_eq_choose`,
  `regrouped_tensor_hasSchmidtDimension_and_card`: regrouped tensor product Schmidt dimensions and
  $\binom{m - 1}{n - 1}$ enumeration.

## Source correspondence

- `main.tex`, Section II: Theorem 5 (`\label{thm:reduced}`, lines
  301–327), Theorem 6 (`\label{thm:reducedTripartite}`, lines 329–362), Theorem 7 (lines 364–384),
  Theorem 8 (lines 386–411), Observation 4 (lines 413–415), and Theorem 9 (lines 420–442).

## Formalization notes

In `arXiv:2411.05703v2`, Theorem 8 (lines 386–391) omits the hypothesis $\alpha \neq 0, \beta \neq
0$ used at line 408 ($\mathrm{rank}(\alpha A_\phi) = \mathrm{rank}(A_\phi)$); when $\alpha = 0$ and
$\beta = 1$, normalized 3-qutrit states violate the unguarded bound
(`errata_thm8_zero_coeff_counterexample`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Matrix
open QuantumInformation (IsNormalizedState isNormalizedState_iff)
open scoped ComplexInnerProductSpace ComplexOrder

universe u

private lemma piLp_finset_sum_apply {ι κ : Type*} (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) (x : ι) : (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### 1. Bipartite Reduced Density Matrices (`\label{thm:reduced}`) -/

section BipartiteReduced

/-- For a bipartite pure state $\lvert\psi\rangle$ with coefficient matrix $A$,
$\rho^A = \mathrm{Tr}_B(\lvert\psi\rangle\langle\psi\rvert) = A A^\dagger$. -/
theorem partialTraceRight_pureDensityMatrix_eq {α β : Type*} [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    Matrix.partialTraceRight (pureDensityMatrix ψ) = coeffMatrix ψ * (coeffMatrix ψ)ᴴ := by
  ext i k; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

/-- For a bipartite pure state $\lvert\psi\rangle$ with $B = A^T$,
$\rho^B = \mathrm{Tr}_A(\lvert\psi\rangle\langle\psi\rvert) = B B^\dagger$. -/
theorem partialTraceLeft_pureDensityMatrix_eq {α β : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ (α × β)) :
    Matrix.partialTraceLeft (pureDensityMatrix ψ) = (coeffMatrix ψ)ᵀ * ((coeffMatrix ψ)ᵀ)ᴴ := by
  ext j l; simp [Matrix.partialTraceLeft_apply, Matrix.mul_apply]

/-- For any complex matrix $A$, $(A^T)(A^T)^\dagger = (A^\dagger A)^T$. -/
theorem transpose_mul_conjTranspose_eq {α β : Type*} [Fintype α] (A : Matrix α β ℂ) :
    Aᵀ * (Aᵀ)ᴴ = (Aᴴ * A)ᵀ := by
  ext j l; simp [Matrix.mul_apply, mul_comm]

/-- For any bipartite pure state $\lvert\psi\rangle \in \mathbb{C}^{\alpha \times \beta}$ with
$A = \mathrm{coeffMatrix}(\psi)$ and $B = A^T$, $\rho^A = A A^\dagger$, $\rho^B = B B^\dagger$, and
$B B^\dagger = (A^\dagger A)^T$. -/
theorem bipartite_reducedDensityMatrices_eq {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    Matrix.partialTraceRight (pureDensityMatrix ψ) = coeffMatrix ψ * (coeffMatrix ψ)ᴴ ∧
      Matrix.partialTraceLeft (pureDensityMatrix ψ) = (coeffMatrix ψ)ᵀ * ((coeffMatrix ψ)ᵀ)ᴴ ∧
      (coeffMatrix ψ)ᵀ * ((coeffMatrix ψ)ᵀ)ᴴ = ((coeffMatrix ψ)ᴴ * coeffMatrix ψ)ᵀ :=
  ⟨partialTraceRight_pureDensityMatrix_eq ψ, partialTraceLeft_pureDensityMatrix_eq ψ,
    transpose_mul_conjTranspose_eq (coeffMatrix ψ)⟩

end BipartiteReduced

/-! ### 2. Tripartite and General Multipartite Reduced Density Matrices -/

section TripartiteAndMultipartiteReduced

/-- One-level unfolding matrix $A_{i,(j,k)} = \psi(i, j, k)$ of a tripartite pure state. -/
def tripartiteMatrixA {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) : Matrix α (β × γ) ℂ :=
  Matrix.of fun i jk ↦ ψ (i, jk.1, jk.2)

theorem tripartiteMatrixA_def {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteMatrixA ψ = Matrix.of fun i jk ↦ ψ (i, jk.1, jk.2) := by rfl

@[simp]
theorem tripartiteMatrixA_apply {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ))
    (i : α) (jk : β × γ) : tripartiteMatrixA ψ i jk = ψ (i, jk.1, jk.2) := by rfl

/-- Two-level unfolding matrix $B_{(i,j),k} = \psi(i, j, k)$ of a tripartite pure state. -/
def tripartiteMatrixB {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) : Matrix (α × β) γ ℂ :=
  Matrix.of fun ij k ↦ ψ (ij.1, ij.2, k)

theorem tripartiteMatrixB_def {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteMatrixB ψ = Matrix.of fun ij k ↦ ψ (ij.1, ij.2, k) := by rfl

@[simp]
theorem tripartiteMatrixB_apply {α β γ : Type*} (ψ : EuclideanSpace ℂ (α × β × γ))
    (ij : α × β) (k : γ) : tripartiteMatrixB ψ ij k = ψ (ij.1, ij.2, k) := by rfl

/-- One-level reduced density matrix $\rho^A = \mathrm{Tr}_{BC}(\lvert\psi\rangle\langle\psi\rvert)$
of a tripartite pure state. -/
def tripartiteReducedA {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) : Matrix α α ℂ :=
  Matrix.partialTraceRight (pureDensityMatrix ψ)

theorem tripartiteReducedA_def {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteReducedA ψ = Matrix.partialTraceRight (pureDensityMatrix ψ) := by rfl

@[simp]
theorem tripartiteReducedA_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) (i l : α) :
    tripartiteReducedA ψ i l = ∑ jk : β × γ, ψ (i, jk.1, jk.2) * star (ψ (l, jk.1, jk.2)) := by
  simp [tripartiteReducedA_def, Matrix.partialTraceRight_apply]

/-- Two-level reduced density matrix $\rho^{AB} = \mathrm{Tr}_C(\lvert\psi\rangle\langle\psi\rvert)$
of a tripartite pure state, reassociating $\alpha \times (\beta \times \gamma)$ to
$(\alpha \times \beta) \times \gamma$ before tracing out $\gamma$. -/
def tripartiteReducedAB {α β γ : Type*} [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) : Matrix (α × β) (α × β) ℂ :=
  Matrix.partialTraceRight
    ((pureDensityMatrix ψ).submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ))

theorem tripartiteReducedAB_def {α β γ : Type*} [Fintype γ] (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteReducedAB ψ =
      Matrix.partialTraceRight
        ((pureDensityMatrix ψ).submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)) := by rfl

@[simp]
theorem tripartiteReducedAB_apply {α β γ : Type*} [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) (ij lm : α × β) :
    tripartiteReducedAB ψ ij lm = ∑ k : γ, ψ (ij.1, ij.2, k) * star (ψ (lm.1, lm.2, k)) := by
  simp [tripartiteReducedAB_def, Matrix.partialTraceRight_apply]

/-- Coordinate equivalence identifying the `{0}`-subsystem of `ThreePart α β γ` with `α`. -/
def threePartSubZeroEquiv (α β γ : Type u) :
    (∀ i : ({0} : Finset (Fin 3)), ThreePart α β γ i) ≃ α where
  toFun x := x ⟨0, by simp⟩
  invFun a | ⟨0, _⟩ => a | ⟨1, h⟩ => False.elim (by simp at h) | ⟨2, h⟩ => False.elim (by simp at h)
  left_inv x := by
    funext ⟨⟨i, hlt⟩, hi⟩; rcases i with _ | _ | _ | i <;> first | rfl | omega | simp at hi
  right_inv _ := rfl

/-- Coordinate equivalence identifying the `{0, 1}`-subsystem of `ThreePart α β γ` with `α × β`. -/
def threePartSubZeroOneEquiv (α β γ : Type u) :
    (∀ i : ({0, 1} : Finset (Fin 3)), ThreePart α β γ i) ≃ α × β where
  toFun x := (x ⟨0, by simp⟩, x ⟨1, by simp⟩)
  invFun p | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2 | ⟨2, h⟩ => False.elim (by simp at h)
  left_inv x := by
    funext ⟨⟨i, hlt⟩, hi⟩; rcases i with _ | _ | _ | i <;> first | rfl | omega | simp at hi
  right_inv _ := rfl

private def threePartComplZeroEquiv (α β γ : Type u) :
    (∀ j : ↥({0} : Finset (Fin 3))ᶜ, ThreePart α β γ j) ≃ β × γ where
  toFun z := (z ⟨1, by decide⟩, z ⟨2, by decide⟩)
  invFun jk | ⟨0, h⟩ => False.elim (by simp at h) | ⟨1, _⟩ => jk.1 | ⟨2, _⟩ => jk.2
  left_inv z := by
    funext ⟨⟨j, hlt⟩, hj⟩; rcases j with _ | _ | _ | j <;> first | rfl | omega | simp at hj
  right_inv _ := rfl

private def threePartComplZeroOneEquiv (α β γ : Type u) :
    (∀ j : ↥({0, 1} : Finset (Fin 3))ᶜ, ThreePart α β γ j) ≃ γ where
  toFun z := z ⟨2, by decide⟩
  invFun k | ⟨0, h⟩ => False.elim (by simp at h) | ⟨1, h⟩ => False.elim (by simp at h) | ⟨2, _⟩ => k
  left_inv z := by
    funext ⟨⟨j, hlt⟩, hj⟩; rcases j with _ | _ | _ | j <;> first | rfl | omega | simp at hj
  right_inv _ := rfl

/-- Compatibility between `reducedDensityMatrix {0}` on `ThreePart α β γ` and
`tripartiteReducedA`. -/
theorem reducedDensityMatrix_threePart_zero_eq {α β γ : Type u}
    [Fintype α] [Fintype β] [Fintype γ] (ψ : EuclideanSpace ℂ (α × β × γ)) :
    reducedDensityMatrix ({0} : Finset (Fin 3))
        (pureDensityMatrix (threePartStateEquiv α β γ ψ)) =
      (tripartiteReducedA ψ).submatrix
        (threePartSubZeroEquiv α β γ) (threePartSubZeroEquiv α β γ) := by
  ext x y
  rw [reducedDensityMatrix_apply, Matrix.submatrix_apply, tripartiteReducedA_apply]
  refine Fintype.sum_equiv (threePartComplZeroEquiv α β γ) _ _ fun z ↦ ?_
  have h0 := subsetSplit_symm_apply_mem ({0} : Finset (Fin 3)) (α := ThreePart α β γ)
  have hc := subsetSplit_symm_apply_notMem ({0} : Finset (Fin 3)) (α := ThreePart α β γ)
  simp only [pureDensityMatrix_apply, threePartStateEquiv_apply,
    h0 (x, z) (i := 0) (by simp), h0 (y, z) (i := 0) (by simp),
    hc (x, z) (i := 1) (by decide), hc (y, z) (i := 1) (by decide),
    hc (x, z) (i := 2) (by decide), hc (y, z) (i := 2) (by decide)]; rfl

/-- Compatibility between `reducedDensityMatrix {0, 1}` on `ThreePart α β γ` and
`tripartiteReducedAB`. -/
theorem reducedDensityMatrix_threePart_zero_one_eq {α β γ : Type u}
    [Fintype α] [Fintype β] [Fintype γ] (ψ : EuclideanSpace ℂ (α × β × γ)) :
    reducedDensityMatrix ({0, 1} : Finset (Fin 3))
        (pureDensityMatrix (threePartStateEquiv α β γ ψ)) =
      (tripartiteReducedAB ψ).submatrix
        (threePartSubZeroOneEquiv α β γ) (threePartSubZeroOneEquiv α β γ) := by
  ext x y
  rw [reducedDensityMatrix_apply, Matrix.submatrix_apply, tripartiteReducedAB_apply]
  refine Fintype.sum_equiv (threePartComplZeroOneEquiv α β γ) _ _ fun z ↦ ?_
  have hm := subsetSplit_symm_apply_mem ({0, 1} : Finset (Fin 3)) (α := ThreePart α β γ)
  have hc := subsetSplit_symm_apply_notMem ({0, 1} : Finset (Fin 3)) (α := ThreePart α β γ)
  simp only [pureDensityMatrix_apply, threePartStateEquiv_apply,
    hm (x, z) (i := 0) (by simp), hm (y, z) (i := 0) (by simp),
    hm (x, z) (i := 1) (by simp), hm (y, z) (i := 1) (by simp),
    hc (x, z) (i := 2) (by decide), hc (y, z) (i := 2) (by decide)]; rfl

/-- For a tripartite pure state $\lvert\psi\rangle$, $\rho^A = A A^\dagger$. -/
theorem tripartiteReducedA_eq {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteReducedA ψ = tripartiteMatrixA ψ * (tripartiteMatrixA ψ)ᴴ := by
  ext i l; simp [Matrix.mul_apply]

/-- For a tripartite pure state $\lvert\psi\rangle$, $\rho^{AB} = B B^\dagger$. -/
theorem tripartiteReducedAB_eq {α β γ : Type*} [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteReducedAB ψ = tripartiteMatrixB ψ * (tripartiteMatrixB ψ)ᴴ := by
  ext ij lm; simp [Matrix.mul_apply]

/-- For a tripartite pure state $\lvert\psi\rangle \in \mathbb{C}^{\alpha \times \beta \times
\gamma}$, $\rho^A = A A^\dagger$ and $\rho^{AB} = B B^\dagger$. -/
theorem tripartite_reducedDensityMatrices_eq {α β γ : Type*} [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) :
    tripartiteReducedA ψ = tripartiteMatrixA ψ * (tripartiteMatrixA ψ)ᴴ ∧
      tripartiteReducedAB ψ = tripartiteMatrixB ψ * (tripartiteMatrixB ψ)ᴴ :=
  ⟨tripartiteReducedA_eq ψ, tripartiteReducedAB_eq ψ⟩

/-- For any multipartite pure state $\lvert\psi\rangle$ and subsystem $S \subseteq \iota$,
$\rho^S = M_S M_S^\dagger$ where $M_S$ is `matricize S ψ`. -/
theorem reducedDensityMatrix_pureDensityMatrix_eq_matricize_mul_conjTranspose
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (S : Finset ι) (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    reducedDensityMatrix S (pureDensityMatrix ψ) = matricize S ψ * (matricize S ψ)ᴴ := by
  ext x y; simp [Matrix.mul_apply]

end TripartiteAndMultipartiteReduced

/-! ### 3. Schmidt Number Equals Rank of Subsystem Reduced Density Matrix -/

section SchmidtNumberRank

private lemma piKet_subsetSplit_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} (S : Finset ι) (f : ∀ i, EuclideanSpace ℂ (α i))
    (x : ∀ i : S, α i) (z : ∀ j : ↥Sᶜ, α j) :
    piKet f ((subsetSplit S α).symm (x, z)) =
      piKet (fun i : S ↦ f i.1) x * piKet (fun j : ↥Sᶜ ↦ f j.1) z := by
  rw [piKet_apply, piKet_apply, piKet_apply,
    ← (Finset.prod_compl_mul_prod S fun i ↦ f i ((subsetSplit S α).symm (x, z) i)), mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [subsetSplit_symm_apply_mem S (x, z) i.2]
  · rw [← Finset.prod_coe_sort Sᶜ]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [subsetSplit_symm_apply_notMem S (x, z) (Finset.mem_compl.mp j.2)]

/-- Given a Schmidt decomposition $\lvert\psi\rangle = \sum_{\ell < r} \lambda_\ell \bigotimes_i
\lvert e_{i,\ell}\rangle$ and $S^c \neq \emptyset$, $\rho^S = \sum_{\ell < r} \lambda_\ell^2
\lvert u_\ell\rangle\langle u_\ell\rvert$ with $\lvert u_\ell\rangle = \bigotimes_{i \in S}
\lvert e_{i,\ell}\rangle$. -/
theorem reducedDensityMatrix_pureDensityMatrix_of_isSchmidtDecomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {r : ℕ} {ψ : EuclideanSpace ℂ (∀ i, α i)}
    {lam : Fin r → ℝ} {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} {S : Finset ι}
    (hdecomp : IsSchmidtDecomposition ψ lam e) (hSc : Sᶜ.Nonempty) :
    reducedDensityMatrix S (pureDensityMatrix ψ) =
      ∑ l : Fin r, ((lam l ^ 2 : ℝ) : ℂ) • pureDensityMatrix (piKet (fun i : S ↦ e i.1 l)) := by
  classical
  obtain ⟨_, horth, hsum⟩ := isSchmidtDecomposition_iff.mp hdecomp
  have _ : Nonempty ↥Sᶜ := hSc.to_subtype
  let u : Fin r → EuclideanSpace ℂ (∀ i : S, α i) := fun l ↦ piKet (fun i : S ↦ e i.1 l)
  let v : Fin r → EuclideanSpace ℂ (∀ j : ↥Sᶜ, α j) := fun l ↦ piKet (fun j : ↥Sᶜ ↦ e j.1 l)
  have hv : Orthonormal ℂ v := orthonormal_piKet_of_nonempty fun j : ↥Sᶜ ↦ horth j.1
  ext x y; rw [reducedDensityMatrix_apply, Matrix.sum_apply]
  have hval : ∀ w : ∀ i, α i, ψ w = ∑ l : Fin r, (lam l : ℂ) * piKet (fun i ↦ e i l) w := fun w ↦ by
    rw [hsum, piLp_finset_sum_apply]; simp
  have hterm : ∀ z : ∀ j : ↥Sᶜ, α j,
      pureDensityMatrix ψ ((subsetSplit S α).symm (x, z)) ((subsetSplit S α).symm (y, z)) =
        ∑ l : Fin r, ∑ m : Fin r,
          (lam l : ℂ) * (lam m : ℂ) * u l x * star (u m y) * (v l z * star (v m z)) := fun z ↦ by
    rw [pureDensityMatrix_apply, hval, hval, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [piKet_subsetSplit_symm S _ x z, piKet_subsetSplit_symm S _ y z]
    have hstar : star ((lam m : ℝ) : ℂ) = ((lam m : ℝ) : ℂ) := by simp
    simp only [u, v, star_mul, hstar]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin r,
      ∑ z : ∀ j : ↥Sᶜ, α j, v l z * star (v m z) = if m = l then 1 else 0 := fun m ↦ by
    simpa [PiLp.inner_apply, RCLike.inner_apply] using orthonormal_iff_ite.mp hv m l
  simp_rw [← Finset.mul_sum, hinner]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, pureDensityMatrix_apply, smul_eq_mul, Complex.ofReal_pow, u]; ring

/-- For any $r$-term positive Schmidt decomposition of $\lvert\psi\rangle$ and proper nonempty
subsystem $S$ ($S \neq \emptyset$, $S^c \neq \emptyset$), $\mathrm{rank}(\rho^S) = r$. -/
theorem rank_reducedDensityMatrix_of_isSchmidtDecomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {r : ℕ} {ψ : EuclideanSpace ℂ (∀ i, α i)}
    {lam : Fin r → ℝ} {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} {S : Finset ι}
    (hdecomp : IsSchmidtDecomposition ψ lam e) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (reducedDensityMatrix S (pureDensityMatrix ψ)).rank = r := by
  classical
  obtain ⟨hpos, horth, _⟩ := isSchmidtDecomposition_iff.mp hdecomp
  have _ : Nonempty S := hS.to_subtype
  let u : Fin r → EuclideanSpace ℂ (∀ i : S, α i) := fun l ↦ piKet (fun i : S ↦ e i.1 l)
  have hu : Orthonormal ℂ u := orthonormal_piKet_of_nonempty fun i : S ↦ horth i.1
  let M := reducedDensityMatrix S (pureDensityMatrix ψ)
  have hM : M = ∑ l : Fin r, ((lam l ^ 2 : ℝ) : ℂ) • pureDensityMatrix (u l) :=
    reducedDensityMatrix_pureDensityMatrix_of_isSchmidtDecomposition hdecomp hSc
  have hmul : ∀ f : (∀ i : S, α i) → ℂ, M.mulVecLin f =
      ∑ l : Fin r, (((lam l ^ 2 : ℝ) : ℂ) * ∑ y, star (u l y) * f y) • (u l).ofLp := by
    intro f; ext x; rw [Matrix.mulVecLin_apply, hM, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      pureDensityMatrix_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hrange : LinearMap.range M.mulVecLin =
      Submodule.span ℂ (Set.range fun l : Fin r ↦ (u l).ofLp) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨f, rfl⟩; rw [hmul f]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨m, rfl⟩
      have hm_eval : M.mulVecLin (u m).ofLp = ((lam m ^ 2 : ℝ) : ℂ) • (u m).ofLp := by
        rw [hmul]
        have horth_m : ∀ l : Fin r,
            ∑ y : ∀ i : S, α i, star (u l y) * u m y = if l = m then 1 else 0 := fun l ↦ by
          simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using orthonormal_iff_ite.mp hu l m
        simp_rw [horth_m]; simp
      have hne : ((lam m ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (hpos m).ne'
      exact ⟨(((lam m ^ 2 : ℝ) : ℂ)⁻¹) • (u m).ofLp, by rw [map_smul, hm_eval, inv_smul_smul₀ hne]⟩
  have hli : LinearIndependent ℂ (fun l : Fin r ↦ (u l).ofLp) :=
    hu.linearIndependent.map' (WithLp.linearEquiv 2 ℂ ((∀ i : S, α i) → ℂ)).toLinearMap
      (WithLp.linearEquiv 2 ℂ ((∀ i : S, α i) → ℂ)).ker
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- On a composite system (`Nontrivial ι`), every positive Schmidt decomposition of
$\lvert\psi\rangle$ has `schmidtNumber ψ` terms. -/
theorem schmidtNumber_eq_of_hasSchmidtRank {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {ψ : EuclideanSpace ℂ (∀ i, α i)} {r : ℕ}
    (hr : HasSchmidtRank ψ r) : schmidtNumber ψ = r := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  have hS : ({i₀} : Finset ι).Nonempty := Finset.singleton_nonempty i₀
  have hSc : ({i₀} : Finset ι)ᶜ.Nonempty :=
    ⟨i₁, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne.symm)⟩
  obtain ⟨_, _, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  obtain ⟨_, _, hdecomp₀⟩ :=
    hasSchmidtRank_iff.mp (hasSchmidtRank_schmidtNumber (isSchmidtDecomposable_iff.mpr ⟨r, hr⟩))
  exact (rank_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp₀ hS hSc).symm.trans
    (rank_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS hSc)

/-- For any Schmidt decomposable multipartite state $\lvert\psi\rangle$ and proper nonempty
subsystem $S$, `schmidtNumber ψ` equals the rank of $\rho^S$. -/
theorem schmidtNumber_eq_rank_reducedDensityMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {S : Finset ι}
    (hψ : IsSchmidtDecomposable ψ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    schmidtNumber ψ = (reducedDensityMatrix S (pureDensityMatrix ψ)).rank := by
  obtain ⟨_, _, hdecomp⟩ := hasSchmidtRank_iff.mp (hasSchmidtRank_schmidtNumber hψ)
  exact (rank_reducedDensityMatrix_of_isSchmidtDecomposition hdecomp hS hSc).symm

/-- For any Schmidt decomposable multipartite state $\lvert\psi\rangle$ and proper nonempty
subsystem $S$, `schmidtNumber ψ` equals `(matricize S ψ).rank`. -/
theorem schmidtNumber_eq_rank_matricize
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {S : Finset ι}
    (hψ : IsSchmidtDecomposable ψ) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    schmidtNumber ψ = (matricize S ψ).rank := by
  rw [schmidtNumber_eq_rank_reducedDensityMatrix hψ hS hSc,
    reducedDensityMatrix_pureDensityMatrix_eq_matricize_mul_conjTranspose,
    Matrix.rank_self_mul_conjTranspose]

/-- For a bipartite pure state $\lvert\psi\rangle \in \mathbb{C}^{\alpha \times \beta}$, both
subsystem reduced density matrices have rank equal to `(coeffMatrix ψ).rank`. -/
theorem bipartite_rank_reduced_eq {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) :
    (Matrix.partialTraceRight (pureDensityMatrix ψ)).rank = (coeffMatrix ψ).rank ∧
      (Matrix.partialTraceLeft (pureDensityMatrix ψ)).rank = (coeffMatrix ψ).rank := by
  rw [partialTraceRight_pureDensityMatrix_eq, partialTraceLeft_pureDensityMatrix_eq,
    Matrix.rank_self_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose, Matrix.rank_transpose]
  exact ⟨rfl, rfl⟩

end SchmidtNumberRank

/-! ### 4. Schmidt Rank of Linear Combinations and Non-Closure -/

section LinearCombinations

private lemma rank_smul_eq_ite {m n : Type*} [Fintype n] (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).rank = if c = 0 then 0 else M.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Unconditional Schmidt rank inequality for $\lvert\psi\rangle = a\lvert\phi\rangle +
b\lvert\gamma\rangle$ on a composite system (`Nontrivial ι`), valid for all
$a, b \in \mathbb{C}$. -/
theorem abs_ite_schmidtNumber_sub_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {ψ φ γ : EuclideanSpace ℂ (∀ i, α i)} {a b : ℂ}
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ)
    (hγ : IsSchmidtDecomposable γ) (hlin : ψ = a • φ + b • γ) :
    |(if a = 0 then (0 : ℤ) else (schmidtNumber φ : ℤ)) -
        (if b = 0 then (0 : ℤ) else (schmidtNumber γ : ℤ))| ≤ (schmidtNumber ψ : ℤ) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let S : Finset ι := {i₀}
  have hS : S.Nonempty := Finset.singleton_nonempty i₀
  have hSc : Sᶜ.Nonempty := ⟨i₁, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne.symm)⟩
  rw [schmidtNumber_eq_rank_matricize hψ hS hSc, schmidtNumber_eq_rank_matricize hφ hS hSc,
    schmidtNumber_eq_rank_matricize hγ hS hSc]
  set Mψ := matricize S ψ; set Mφ := matricize S φ; set Mγ := matricize S γ
  have hM : Mψ = a • Mφ + b • Mγ := by
    dsimp [Mψ, Mφ, Mγ]; rw [hlin, matricize_add, matricize_smul, matricize_smul]
  have hφ_le : (a • Mφ).rank ≤ Mψ.rank + (b • Mγ).rank := by
    have heq : a • Mφ = Mψ + (-b) • Mγ := by rw [hM, neg_smul, add_neg_cancel_right]
    have hneg : ((-b) • Mγ).rank = (b • Mγ).rank := by simp [rank_smul_eq_ite]
    exact heq ▸ hneg ▸ Matrix.rank_add_le Mψ ((-b) • Mγ)
  have hγ_le : (b • Mγ).rank ≤ Mψ.rank + (a • Mφ).rank := by
    have heq : b • Mγ = Mψ + (-a) • Mφ := by
      rw [hM, neg_smul, add_comm (a • Mφ), add_neg_cancel_right]
    have hneg : ((-a) • Mφ).rank = (a • Mφ).rank := by simp [rank_smul_eq_ite]
    exact heq ▸ hneg ▸ Matrix.rank_add_le Mψ ((-a) • Mφ)
  rw [rank_smul_eq_ite, rank_smul_eq_ite] at hφ_le hγ_le
  rw [abs_le]; split_ifs at hφ_le hγ_le ⊢ <;> omega

/-- Reverse-triangle Schmidt rank bound: if $\lvert\psi\rangle$, $\lvert\phi\rangle$, and
$\lvert\gamma\rangle$ are Schmidt decomposable on `Nontrivial ι` and
$\lvert\psi\rangle = a\lvert\phi\rangle + b\lvert\gamma\rangle$ with $a \neq 0$ and $b \neq 0$, then
$\lvert \mathrm{Sch}(\phi) - \mathrm{Sch}(\gamma)\rvert \le \mathrm{Sch}(\psi)$. -/
theorem abs_sub_schmidtNumber_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {ψ φ γ : EuclideanSpace ℂ (∀ i, α i)} {a b : ℂ}
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ)
    (hγ : IsSchmidtDecomposable γ) (ha : a ≠ 0) (hb : b ≠ 0) (hlin : ψ = a • φ + b • γ) :
    |(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| ≤ (schmidtNumber ψ : ℤ) := by
  simpa [ha, hb] using abs_ite_schmidtNumber_sub_le hψ hφ hγ hlin

private lemma piKet_stdKet {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] (x : ∀ i, α i) :
    piKet (fun i ↦ stdKet (x i)) = stdKet x := by
  ext y; rw [piKet_apply, stdKet_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp only [hyx, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hyx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma hasSchmidtRank_one_stdKet {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [DecidableEq (∀ i, α i)] (x : ∀ i, α i) :
    HasSchmidtRank (stdKet x) 1 := by
  classical
  refine hasSchmidtRank_iff.mpr ⟨fun _ ↦ 1, fun i _ ↦ stdKet (x i),
    isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ zero_lt_one,
      fun i ↦ orthonormal_stdKet.comp (fun _ : Fin 1 ↦ x i) fun a b _ ↦ Subsingleton.elim a b, ?_⟩⟩
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul, piKet_stdKet]

private lemma isNormalizedState_sum_orthonormal {β : Type*} [Fintype β] {k : ℕ}
    {b : Fin k → EuclideanSpace ℂ β} (hb : Orthonormal ℂ b)
    {c : Fin k → ℝ} (hc : ∑ l, c l ^ 2 = 1) :
    IsNormalizedState (∑ l, (c l : ℂ) • b l) := by
  rw [isNormalizedState_iff]
  have hinner : ⟪∑ l, (c l : ℂ) • b l, ∑ m, (c m : ℂ) • b m⟫ = (1 : ℂ) := by
    rw [sum_inner]
    have hrow : ∀ l : Fin k, ⟪(c l : ℂ) • b l, ∑ m, (c m : ℂ) • b m⟫ = ((c l ^ 2 : ℝ) : ℂ) := by
      intro l; rw [inner_sum]
      have hterm : ∀ m : Fin k, ⟪(c l : ℂ) • b l, (c m : ℂ) • b m⟫ =
          if l = m then ((c l ^ 2 : ℝ) : ℂ) else 0 := fun m ↦ by
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hb l m]
        split_ifs with hlm
        · subst hlm; simp [sq]
        · simp
      simp_rw [hterm]; simp
    simp_rw [hrow, ← Complex.ofReal_sum, hc, Complex.ofReal_one]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; simp

/-- Normalized 3-qutrit counterexample showing $a \neq 0, b \neq 0$ cannot be omitted in
`abs_sub_schmidtNumber_le`: for $a = 0, b = 1$, $\lvert\phi\rangle = \frac{1}{\sqrt{3}}
(\lvert 000\rangle + \lvert 111\rangle + \lvert 222\rangle)$, and
$\lvert\gamma\rangle = \lvert\psi\rangle = \lvert 000\rangle$,
$\mathrm{Sch}(\psi) = 1 < 2 = \lvert\mathrm{Sch}(\phi) - \mathrm{Sch}(\gamma)\rvert$. -/
theorem errata_thm8_zero_coeff_counterexample :
    ∃ (ψ φ γ : EuclideanSpace ℂ (Fin 3 → Fin 3)) (a b : ℂ),
      IsNormalizedState ψ ∧ IsNormalizedState φ ∧ IsNormalizedState γ ∧
      IsSchmidtDecomposable ψ ∧ IsSchmidtDecomposable φ ∧ IsSchmidtDecomposable γ ∧
      ψ = a • φ + b • γ ∧
      (schmidtNumber ψ : ℤ) < |(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| := by
  let ψ : EuclideanSpace ℂ (Fin 3 → Fin 3) := stdKet (fun _ ↦ 0)
  let b_ghz : Fin 3 → EuclideanSpace ℂ (Fin 3 → Fin 3) := fun l ↦ piKet (fun _ ↦ stdKet l)
  let c : ℝ := (Real.sqrt 3)⁻¹
  let φ : EuclideanSpace ℂ (Fin 3 → Fin 3) := ∑ l : Fin 3, (c : ℂ) • b_ghz l
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc_sq : ∑ _ : Fin 3, c ^ 2 = 1 := by
    have h3 : c ^ 2 = 1 / 3 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    simp [h3]
  have hb_orth : Orthonormal ℂ b_ghz := orthonormal_piKet_of_nonempty fun _ ↦ orthonormal_stdKet
  have hφ_rank : HasSchmidtRank φ 3 :=
    hasSchmidtRank_iff.mpr ⟨fun _ ↦ c, fun _ l ↦ stdKet l,
      isSchmidtDecomposition_iff.mpr ⟨fun _ ↦ hc_pos, fun _ ↦ orthonormal_stdKet, rfl⟩⟩
  have hψ_rank : HasSchmidtRank ψ 1 := hasSchmidtRank_one_stdKet (fun _ ↦ 0)
  refine ⟨ψ, φ, ψ, 0, 1, isNormalizedState_stdKet _,
    isNormalizedState_sum_orthonormal hb_orth hc_sq, isNormalizedState_stdKet _,
    isSchmidtDecomposable_iff.mpr ⟨1, hψ_rank⟩, isSchmidtDecomposable_iff.mpr ⟨3, hφ_rank⟩,
    isSchmidtDecomposable_iff.mpr ⟨1, hψ_rank⟩, by simp, ?_⟩
  rw [schmidtNumber_eq_of_hasSchmidtRank hψ_rank, schmidtNumber_eq_of_hasSchmidtRank hφ_rank]
  decide

/-- Normalized three-qubit $W$ state
$\lvert W\rangle = \frac{1}{\sqrt{3}}(\lvert 001\rangle + \lvert 010\rangle +
\lvert 100\rangle)$. -/
def wStateThreeQubit : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (stdKet ![0, 0, 1] + stdKet ![0, 1, 0] + stdKet ![1, 0, 0])

theorem wStateThreeQubit_def :
    wStateThreeQubit = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) •
      (stdKet ![0, 0, 1] + stdKet ![0, 1, 0] + stdKet ![1, 0, 0]) := by rfl

/-- `wStateThreeQubit` is normalized ($\lVert W\rVert = 1$). -/
theorem isNormalizedState_wStateThreeQubit : IsNormalizedState wStateThreeQubit := by
  let idx : Fin 3 → (Fin 3 → Fin 2) := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  have horth : Orthonormal ℂ (fun l : Fin 3 ↦ stdKet (idx l)) :=
    orthonormal_stdKet.comp idx (by decide)
  let c : ℝ := (Real.sqrt 3)⁻¹
  have hc_sq : ∑ _ : Fin 3, c ^ 2 = 1 := by
    have h3 : c ^ 2 = 1 / 3 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    simp [h3]
  have heq : wStateThreeQubit = ∑ l : Fin 3, (c : ℂ) • stdKet (idx l) := by
    rw [wStateThreeQubit_def, Fin.sum_univ_three]; dsimp [c, idx]; rw [smul_add, smul_add]
  exact heq ▸ isNormalizedState_sum_orthonormal horth hc_sq

/-- `wStateThreeQubit` is not Schmidt decomposable. -/
theorem not_isSchmidtDecomposable_wStateThreeQubit : ¬ IsSchmidtDecomposable wStateThreeQubit := by
  intro hW
  obtain ⟨r, hr⟩ := isSchmidtDecomposable_iff.mp hW
  obtain ⟨lam, e, hdecomp⟩ := hasSchmidtRank_iff.mp hr
  obtain ⟨_, horth, hsum⟩ := isSchmidtDecomposition_iff.mp hdecomp
  let c : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)
  have hc : c ≠ 0 := by dsimp [c]; exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hw_sum : ∀ a b d : Fin 2, wStateThreeQubit ![a, b, d] =
      ∑ m : Fin r, (lam m : ℂ) * (e 0 m a * e 1 m b * e 2 m d) := fun a b d ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3 → Fin 2) ↦ v ![a, b, d]) hsum
    dsimp only at h1; rw [h1, piLp_finset_sum_apply]; simp [Fin.prod_univ_three]
  have he2_zero : ∀ l : Fin r, e 2 l 0 = 0 := by
    intro l
    let g : Fin 2 → Fin 2 → ℂ := fun a b ↦ ∑ d : Fin 2, wStateThreeQubit ![a, b, d] * star (e 2 l d)
    have hg_prod : ∀ a b : Fin 2, g a b = (lam l : ℂ) * e 0 l a * e 1 l b := by
      intro a b
      have h2 : ∀ m : Fin r,
          ∑ d : Fin 2, e 2 m d * star (e 2 l d) = if l = m then 1 else 0 := fun m ↦ by
        simpa [PiLp.inner_apply, RCLike.inner_apply] using orthonormal_iff_ite.mp (horth 2) l m
      have hrow : ∀ m : Fin r,
          (∑ d : Fin 2, (lam m : ℂ) * (e 0 m a * e 1 m b * e 2 m d) * star (e 2 l d)) =
            if l = m then (lam m : ℂ) * e 0 m a * e 1 m b else 0 := fun m ↦ by
        have hpull : (∑ d : Fin 2, (lam m : ℂ) * (e 0 m a * e 1 m b * e 2 m d) * star (e 2 l d)) =
            (lam m : ℂ) * e 0 m a * e 1 m b * ∑ d : Fin 2, e 2 m d * star (e 2 l d) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
        rw [hpull, h2 m]; split_ifs <;> ring
      calc g a b = ∑ m : Fin r, ∑ d : Fin 2,
              (lam m : ℂ) * (e 0 m a * e 1 m b * e 2 m d) * star (e 2 l d) := by
            dsimp [g]; simp_rw [hw_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ m : Fin r, if l = m then (lam m : ℂ) * e 0 m a * e 1 m b else 0 :=
            Finset.sum_congr rfl fun m _ ↦ hrow m
        _ = (lam l : ℂ) * e 0 l a * e 1 l b := by simp
    have hdet : g 0 0 * g 1 1 = g 0 1 * g 1 0 := by simp only [hg_prod]; ring
    have hg11 : g 1 1 = 0 := by
      dsimp [g]; rw [Fin.sum_univ_two]; simp [wStateThreeQubit_def, funext_iff, Fin.forall_fin_succ]
    have hg01 : g 0 1 = c * star (e 2 l 0) := by
      dsimp [g]; rw [Fin.sum_univ_two]
      simp [wStateThreeQubit_def, c, funext_iff, Fin.forall_fin_succ]
    have hg10 : g 1 0 = c * star (e 2 l 0) := by
      dsimp [g]; rw [Fin.sum_univ_two]
      simp [wStateThreeQubit_def, c, funext_iff, Fin.forall_fin_succ]
    rw [hg11, hg01, hg10, mul_zero] at hdet
    exact star_eq_zero.mp ((mul_eq_zero.mp (mul_self_eq_zero.mp hdet.symm)).resolve_left hc)
  have hw100_lhs : wStateThreeQubit ![1, 0, 0] = c := by
    simp [wStateThreeQubit_def, c, funext_iff, Fin.forall_fin_succ]
  have hw100_rhs : wStateThreeQubit ![1, 0, 0] = 0 := by rw [hw_sum 1 0 0]; simp [he2_zero]
  exact hc (hw100_lhs.symm.trans hw100_rhs)

/-- On `Fin 3 → Fin 2`, $\lvert 001\rangle$, $\lvert 010\rangle$, and $\lvert 100\rangle$ are each
normalized and Schmidt decomposable of Schmidt number `1`, whereas their normalized linear
combination `wStateThreeQubit` is normalized and not Schmidt decomposable. -/
theorem linear_combination_not_necessarily_schmidtDecomposable :
    let ψ₁ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 0, 1]
    let ψ₂ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 1, 0]
    let ψ₃ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![1, 0, 0]
    IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧ IsNormalizedState ψ₃ ∧
      IsSchmidtDecomposable ψ₁ ∧ IsSchmidtDecomposable ψ₂ ∧ IsSchmidtDecomposable ψ₃ ∧
      schmidtNumber ψ₁ = 1 ∧ schmidtNumber ψ₂ = 1 ∧ schmidtNumber ψ₃ = 1 ∧
      IsNormalizedState wStateThreeQubit ∧ ¬ IsSchmidtDecomposable wStateThreeQubit := by
  dsimp only
  have h1 := hasSchmidtRank_one_stdKet (![0, 0, 1] : Fin 3 → Fin 2)
  have h2 := hasSchmidtRank_one_stdKet (![0, 1, 0] : Fin 3 → Fin 2)
  have h3 := hasSchmidtRank_one_stdKet (![1, 0, 0] : Fin 3 → Fin 2)
  exact ⟨isNormalizedState_stdKet _, isNormalizedState_stdKet _, isNormalizedState_stdKet _,
    isSchmidtDecomposable_iff.mpr ⟨1, h1⟩, isSchmidtDecomposable_iff.mpr ⟨1, h2⟩,
    isSchmidtDecomposable_iff.mpr ⟨1, h3⟩, schmidtNumber_eq_of_hasSchmidtRank h1,
    schmidtNumber_eq_of_hasSchmidtRank h2, schmidtNumber_eq_of_hasSchmidtRank h3,
    isNormalizedState_wStateThreeQubit, not_isSchmidtDecomposable_wStateThreeQubit⟩

/-- Even the two-term normalized linear combination $\frac{1}{\sqrt{2}}(\lvert 001\rangle +
\lvert 010\rangle)$ of two normalized Schmidt decomposable three-qubit states fails to be Schmidt
decomposable, because its `{0}` and `{2}` unfoldings have distinct ranks `1` and `2`. -/
theorem two_term_linear_combination_not_schmidtDecomposable :
    let ψ₁ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 0, 1]
    let ψ₂ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 1, 0]
    let ψ : EuclideanSpace ℂ (Fin 3 → Fin 2) := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₁ + ψ₂)
    IsNormalizedState ψ₁ ∧ IsNormalizedState ψ₂ ∧
      IsSchmidtDecomposable ψ₁ ∧ IsSchmidtDecomposable ψ₂ ∧
      IsNormalizedState ψ ∧ ¬ IsSchmidtDecomposable ψ := by
  dsimp only
  let ψ₁ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 0, 1]
  let ψ₂ : EuclideanSpace ℂ (Fin 3 → Fin 2) := stdKet ![0, 1, 0]
  let c : ℝ := (Real.sqrt 2)⁻¹
  let ψ : EuclideanSpace ℂ (Fin 3 → Fin 2) := (c : ℂ) • (ψ₁ + ψ₂)
  have h1 := hasSchmidtRank_one_stdKet (![0, 0, 1] : Fin 3 → Fin 2)
  have h2 := hasSchmidtRank_one_stdKet (![0, 1, 0] : Fin 3 → Fin 2)
  have hnorm : IsNormalizedState ψ := by
    let idx : Fin 2 → (Fin 3 → Fin 2) := ![![0, 0, 1], ![0, 1, 0]]
    have horth : Orthonormal ℂ (fun l : Fin 2 ↦ stdKet (idx l)) :=
      orthonormal_stdKet.comp idx (by decide)
    have hc_sq : ∑ _ : Fin 2, c ^ 2 = 1 := by
      have hsq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
      simp [hsq]
    have heq : ψ = ∑ l : Fin 2, (c : ℂ) • stdKet (idx l) := by
      rw [Fin.sum_univ_two]; dsimp [ψ, ψ₁, ψ₂, idx]; rw [smul_add]
    exact heq ▸ isNormalizedState_sum_orthonormal horth hc_sq
  refine ⟨isNormalizedState_stdKet _, isNormalizedState_stdKet _,
    isSchmidtDecomposable_iff.mpr ⟨1, h1⟩, isSchmidtDecomposable_iff.mpr ⟨1, h2⟩, hnorm, ?_⟩
  change ¬ IsSchmidtDecomposable ψ; intro hdecomp
  have hr0 := schmidtNumber_eq_rank_matricize hdecomp (Finset.singleton_nonempty (0 : Fin 3))
    ⟨1, by decide⟩
  have hr2 := schmidtNumber_eq_rank_matricize hdecomp (Finset.singleton_nonempty (2 : Fin 3))
    ⟨0, by decide⟩
  have hle1 : (matricize ({0} : Finset (Fin 3)) ψ).rank ≤ 1 := by
    let row0 : ∀ i : ({0} : Finset (Fin 3)), Fin 2 := fun _ ↦ 0
    have hsupp : Function.support (matricize ({0} : Finset (Fin 3)) ψ).row ⊆
        (({row0} : Finset (∀ i : ({0} : Finset (Fin 3)), Fin 2)) : Set _) := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hne; apply hx; funext y
      have hx0 : x ⟨0, by simp⟩ = 1 := by
        have h0 : x ⟨0, by simp⟩ ≠ 0 := fun h ↦ hne (funext fun ⟨i, hi⟩ ↦ by
          rcases Finset.mem_singleton.mp hi with rfl; exact h)
        omega
      let w := (subsetSplit ({0} : Finset (Fin 3)) (fun _ ↦ Fin 2)).symm (x, y)
      have hw0 : w 0 = 1 := (subsetSplit_symm_apply_mem ({0} : Finset (Fin 3))
        (α := fun _ ↦ Fin 2) (x, y) (by simp)).trans hx0
      have hw_ne1 : w ≠ ![0, 0, 1] := fun h ↦ by simp [h] at hw0
      have hw_ne2 : w ≠ ![0, 1, 0] := fun h ↦ by simp [h] at hw0
      simp [Matrix.row_apply, matricize_apply, ψ, ψ₁, ψ₂, stdKet_apply, w, hw_ne1, hw_ne2]
    exact (Matrix.rank_le_card_of_support_subset _ {row0} hsupp).trans (by simp)
  have hge2 : 2 ≤ (matricize ({2} : Finset (Fin 3)) ψ).rank := by
    let rMap : Fin 2 → (∀ i : ({2} : Finset (Fin 3)), Fin 2) := fun b _ ↦ b
    let cMap : Fin 2 → (∀ j : ↥({2} : Finset (Fin 3))ᶜ, Fin 2) :=
      ![fun j ↦ if (j : Fin 3) = 1 then 1 else 0, fun _ ↦ 0]
    let N := (matricize ({2} : Finset (Fin 3)) ψ).submatrix rMap cMap
    have hc_ne : (c : ℂ) ≠ 0 := by
      dsimp [c]; exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hsplit2 : ∀ (b : Fin 2) (z : ∀ j : ↥({2} : Finset (Fin 3))ᶜ, Fin 2),
        (subsetSplit ({2} : Finset (Fin 3)) (fun _ ↦ Fin 2)).symm (rMap b, z) =
          ![z ⟨0, by decide⟩, z ⟨1, by decide⟩, b] := by
      intro b z; funext ⟨i, hi⟩; rcases i with _ | _ | _ | i
      · exact subsetSplit_symm_apply_notMem ({2} : Finset (Fin 3)) (α := fun _ ↦ Fin 2)
          (rMap b, z) (i := 0) (by decide)
      · exact subsetSplit_symm_apply_notMem ({2} : Finset (Fin 3)) (α := fun _ ↦ Fin 2)
          (rMap b, z) (i := 1) (by decide)
      · exact subsetSplit_symm_apply_mem ({2} : Finset (Fin 3)) (α := fun _ ↦ Fin 2)
          (rMap b, z) (i := 2) (by simp)
      · omega
    have hN : N = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩; rcases a with _ | _ | a <;> try omega
      all_goals rcases b with _ | _ | b <;> try omega
      all_goals
        simp only [N, Matrix.submatrix_apply, matricize_apply, hsplit2]
        simp [cMap, ψ, ψ₁, ψ₂, stdKet_apply]
    have hNrank : N.rank = 2 := by rw [hN, rank_smul_eq_ite]; simp [hc_ne]
    calc 2 = N.rank := hNrank.symm
      _ ≤ (matricize ({2} : Finset (Fin 3)) ψ).rank :=
        Matrix.rank_submatrix_le (matricize ({2} : Finset (Fin 3)) ψ) rMap cMap
  omega

end LinearCombinations

/-! ### 5. Regrouped Tensor Products and Schmidt Dimension -/

section RegroupedTensor

/-- The $r$-th grouped subsystem carrier formed from an ordered composition `c : Composition m` of
length `n`, pairing block `r` of `α` with `β r`. -/
abbrev GroupedPart {m n : ℕ} (c : Composition m) (hc : c.length = n)
    (α : Fin m → Type*) (β : Fin n → Type*) (r : Fin n) : Type _ :=
  (∀ s : Fin (c.blocksFun (Fin.cast hc.symm r)),
    α (c.embedding (Fin.cast hc.symm r) s)) × β r

theorem groupedPart_def {m n : ℕ} (c : Composition m) (hc : c.length = n)
    (α : Fin m → Type*) (β : Fin n → Type*) (r : Fin n) :
    GroupedPart c hc α β r = ((∀ s : Fin (c.blocksFun (Fin.cast hc.symm r)),
      α (c.embedding (Fin.cast hc.symm r) s)) × β r) := by rfl

private lemma cast_block_apply_eq {m : ℕ} (c : Composition m) {α : Fin m → Type*}
    (h : ∀ i : Fin c.length, ∀ s : Fin (c.blocksFun i), α (c.embedding i s))
    {i i' : Fin c.length} {s : Fin (c.blocksFun i)} {s' : Fin (c.blocksFun i')}
    (hi : i' = i) (hs : (s' : ℕ) = (s : ℕ)) (he : c.embedding i' s' = c.embedding i s) :
    he ▸ h i' s' = h i s := by
  subst hi; have hs' : s' = s := Fin.ext hs; subst hs'; rfl

private lemma eq_rec_const_apply {m : ℕ} {α : Fin m → Type*} (x : ∀ a : Fin m, α a)
    {a b : Fin m} (h : b = a) : h ▸ x b = x a := by subst h; rfl

/-- Canonical coordinate equivalence between block-grouped `α`-tuples indexed by `c : Composition m`
(`c.length = n`) and ungrouped `m`-tuples `∀ a : Fin m, α a`. -/
def groupedCoordEquiv {m n : ℕ} (c : Composition m) (hc : c.length = n) (α : Fin m → Type*) :
    (∀ r : Fin n, ∀ s : Fin (c.blocksFun (Fin.cast hc.symm r)),
      α (c.embedding (Fin.cast hc.symm r) s)) ≃ (∀ a : Fin m, α a) where
  toFun h a := c.embedding_comp_inv a ▸ (fun i ↦ h (Fin.cast hc i)) (c.index a) (c.invEmbedding a)
  invFun x r s := x (c.embedding (Fin.cast hc.symm r) s)
  left_inv h := funext fun r ↦ funext fun s ↦
    cast_block_apply_eq c (fun i ↦ h (Fin.cast hc i))
      (c.index_embedding (Fin.cast hc.symm r) s) (c.invEmbedding_comp (Fin.cast hc.symm r) s) _
  right_inv x := funext fun a ↦ eq_rec_const_apply x (c.embedding_comp_inv a)

@[simp]
theorem groupedCoordEquiv_symm_apply {m n : ℕ} (c : Composition m) (hc : c.length = n)
    {α : Fin m → Type*} (x : ∀ a : Fin m, α a) (r : Fin n)
    (s : Fin (c.blocksFun (Fin.cast hc.symm r))) :
    (groupedCoordEquiv c hc α).symm x r s = x (c.embedding (Fin.cast hc.symm r) s) := by rfl

@[simp]
theorem groupedCoordEquiv_apply_embedding {m n : ℕ} (c : Composition m) (hc : c.length = n)
    {α : Fin m → Type*} (h : ∀ r : Fin n, ∀ s : Fin (c.blocksFun (Fin.cast hc.symm r)),
      α (c.embedding (Fin.cast hc.symm r) s))
    (r : Fin n) (s : Fin (c.blocksFun (Fin.cast hc.symm r))) :
    groupedCoordEquiv c hc α h (c.embedding (Fin.cast hc.symm r) s) = h r s := by
  simpa using congrFun (congrFun ((groupedCoordEquiv c hc α).left_inv h) r) s

/-- Regrouped $n$-partite tensor product state $\lvert\psi\rangle\lvert\phi\rangle$ induced by an
ordered composition `c : Composition m` of length `n`. -/
def regroupedTensorState {m n : ℕ} (c : Composition m) (hc : c.length = n)
    {α : Fin m → Type*} {β : Fin n → Type*}
    (ψ : EuclideanSpace ℂ (∀ a, α a)) (φ : EuclideanSpace ℂ (∀ b, β b)) :
    EuclideanSpace ℂ (∀ r, GroupedPart c hc α β r) :=
  WithLp.toLp 2 fun g ↦ ψ (groupedCoordEquiv c hc α (fun r ↦ (g r).1)) * φ (fun r ↦ (g r).2)

theorem regroupedTensorState_def {m n : ℕ} (c : Composition m) (hc : c.length = n)
    {α : Fin m → Type*} {β : Fin n → Type*}
    (ψ : EuclideanSpace ℂ (∀ a, α a)) (φ : EuclideanSpace ℂ (∀ b, β b)) :
    regroupedTensorState c hc ψ φ =
      WithLp.toLp 2 fun g ↦ ψ (groupedCoordEquiv c hc α (fun r ↦ (g r).1)) * φ (fun r ↦ (g r).2) :=
  by rfl

@[simp]
theorem regroupedTensorState_apply {m n : ℕ} (c : Composition m) (hc : c.length = n)
    {α : Fin m → Type*} {β : Fin n → Type*}
    (ψ : EuclideanSpace ℂ (∀ a, α a)) (φ : EuclideanSpace ℂ (∀ b, β b))
    (g : ∀ r, GroupedPart c hc α β r) :
    regroupedTensorState c hc ψ φ g =
      ψ (groupedCoordEquiv c hc α (fun r ↦ (g r).1)) * φ (fun r ↦ (g r).2) := by rfl

/-- Given $\lvert\psi\rangle$ of Schmidt dimension $(m, k_\psi)$ and $\lvert\phi\rangle$ of Schmidt
dimension $(n, k_\phi)$, for every `c : Composition m` with `c.length = n`, the regrouped state
`regroupedTensorState c hc ψ φ` has Schmidt dimension $(n, k_\psi k_\phi)$. -/
theorem hasSchmidtDimension_regroupedTensorState {m n kψ kφ : ℕ}
    {α : Fin m → Type*} [∀ a, Fintype (α a)] {β : Fin n → Type*} [∀ b, Fintype (β b)]
    (c : Composition m) (hc : c.length = n)
    {ψ : EuclideanSpace ℂ (∀ a, α a)} {φ : EuclideanSpace ℂ (∀ b, β b)}
    (hψ : HasSchmidtDimension ψ (m, kψ)) (hφ : HasSchmidtDimension φ (n, kφ)) :
    HasSchmidtDimension (regroupedTensorState c hc ψ φ) (n, kψ * kφ) := by
  classical
  obtain ⟨lamψ, eψ, hdecompψ⟩ := hasSchmidtRank_iff.mp (hasSchmidtDimension_iff.mp hψ).2
  obtain ⟨hposψ, horthψ, hsumψ⟩ := isSchmidtDecomposition_iff.mp hdecompψ
  obtain ⟨lamφ, eφ, hdecompφ⟩ := hasSchmidtRank_iff.mp (hasSchmidtDimension_iff.mp hφ).2
  obtain ⟨hposφ, horthφ, hsumφ⟩ := isSchmidtDecomposition_iff.mp hdecompφ
  refine hasSchmidtDimension_iff.mpr ⟨rfl, hasSchmidtRank_iff.mpr ?_⟩
  let eqv : Fin (kψ * kφ) ≃ Fin kψ × Fin kφ := finProdFinEquiv.symm
  let uBlock : ∀ r : Fin n, Fin kψ →
      EuclideanSpace ℂ (∀ s : Fin (c.blocksFun (Fin.cast hc.symm r)),
        α (c.embedding (Fin.cast hc.symm r) s)) :=
    fun r i ↦ piKet (fun s ↦ eψ (c.embedding (Fin.cast hc.symm r) s) i)
  let E : ∀ r : Fin n, Fin (kψ * kφ) → EuclideanSpace ℂ (GroupedPart c hc α β r) :=
    fun r p ↦ ketProd (uBlock r (eqv p).1) (eφ r (eqv p).2)
  refine ⟨fun p ↦ lamψ (eqv p).1 * lamφ (eqv p).2, E, isSchmidtDecomposition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact fun p ↦ mul_pos (hposψ (eqv p).1) (hposφ (eqv p).2)
  · intro r
    have _ : Nonempty (Fin (c.blocksFun (Fin.cast hc.symm r))) :=
      ⟨⟨0, c.one_le_blocksFun (Fin.cast hc.symm r)⟩⟩
    have hu_orth : Orthonormal ℂ (uBlock r) :=
      orthonormal_piKet_of_nonempty fun s ↦ horthψ (c.embedding (Fin.cast hc.symm r) s)
    rw [orthonormal_iff_ite]; intro p q
    change ⟪ketProd (uBlock r (eqv p).1) (eφ r (eqv p).2),
        ketProd (uBlock r (eqv q).1) (eφ r (eqv q).2)⟫ = if p = q then 1 else 0
    rw [inner_ketProd, orthonormal_iff_ite.mp hu_orth (eqv p).1 (eqv q).1,
      orthonormal_iff_ite.mp (horthφ r) (eqv p).2 (eqv q).2]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      have hne : eqv p ≠ eqv q := fun h ↦ hpq (eqv.injective h)
      by_cases h1 : (eqv p).1 = (eqv q).1
      · have h2 : (eqv p).2 ≠ (eqv q).2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
  · ext g; rw [regroupedTensorState_apply, piLp_finset_sum_apply]
    let x : ∀ a : Fin m, α a := groupedCoordEquiv c hc α (fun r ↦ (g r).1)
    let y : ∀ r : Fin n, β r := fun r ↦ (g r).2
    have hψ_eval : ψ x = ∑ i : Fin kψ, (lamψ i : ℂ) * ∏ a : Fin m, eψ a i (x a) := by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (∀ a, α a) ↦ v x) hsumψ
      dsimp only at h1; rw [h1, piLp_finset_sum_apply]; simp
    have hφ_eval : φ y = ∑ j : Fin kφ, (lamφ j : ℂ) * ∏ r : Fin n, eφ r j (y r) := by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (∀ b, β b) ↦ v y) hsumφ
      dsimp only at h1; rw [h1, piLp_finset_sum_apply]; simp
    have hprod_x : ∀ i : Fin kψ,
        (∏ a : Fin m, eψ a i (x a)) = ∏ r : Fin n, uBlock r i (g r).1 := by
      intro i; rw [← c.prod_prod_apply_embedding (fun a ↦ eψ a i (x a))]
      let castEqv : Fin n ≃ Fin c.length :=
        { toFun := Fin.cast hc.symm, invFun := Fin.cast hc,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      refine (Equiv.prod_comp castEqv (fun idx : Fin c.length ↦ ∏ s : Fin (c.blocksFun idx),
          eψ (c.embedding idx s) i (x (c.embedding idx s)))).symm.trans ?_
      dsimp only [castEqv, Equiv.coe_fn_mk]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp [uBlock, x]; rw [piKet_apply]
      exact Finset.prod_congr rfl fun s _ ↦ by
        rw [groupedCoordEquiv_apply_embedding c hc (fun r' ↦ (g r').1) r s]
    change ψ x * φ y = _; rw [hψ_eval, hφ_eval, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine (Fintype.sum_prod_type fun ij : Fin kψ × Fin kφ ↦
      ((lamψ ij.1 : ℂ) * ∏ a : Fin m, eψ a ij.1 (x a)) *
        ((lamφ ij.2 : ℂ) * ∏ r : Fin n, eφ r ij.2 (y r))).symm.trans ?_
    refine (Equiv.sum_comp eqv fun ij : Fin kψ × Fin kφ ↦
      ((lamψ ij.1 : ℂ) * ∏ a : Fin m, eψ a ij.1 (x a)) *
        ((lamφ ij.2 : ℂ) * ∏ r : Fin n, eφ r ij.2 (y r))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hprod_x (eqv p).1]
    have hcomb : (∏ r : Fin n, uBlock r (eqv p).1 (g r).1) *
        (∏ r : Fin n, eφ r (eqv p).2 (y r)) = ∏ r : Fin n, E r p (g r) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦
        (ketProd_apply (uBlock r (eqv p).1) (eφ r (eqv p).2) (g r)).symm
    simp only [PiLp.smul_apply, piKet_apply, smul_eq_mul, Complex.ofReal_mul, ← hcomb]; ring

/-- For $1 \le n \le m$, the number of partitions of $m$ ordered subsystems into $n$ nonempty
contiguous groups — both as `Composition m` of length `n` and as positive $n$-tuples summing to
$m$ — equals $\binom{m - 1}{n - 1}$. -/
theorem card_regroupings_eq_choose {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((Finset.univ : Finset (Composition m)).filter (fun c ↦ c.length = n)).card =
        (m - 1).choose (n - 1) ∧
      ((Finset.univ : Finset (Fin n → Fin (m + 1))).filter
        (fun x ↦ (∀ r, 1 ≤ (x r : ℕ)) ∧ (∑ r, (x r : ℕ)) = m)).card =
        (m - 1).choose (n - 1) := by
  have hcomp : ((Finset.univ : Finset (Composition m)).filter (fun c ↦ c.length = n)).card =
      (m - 1).choose (n - 1) := Composition.card_filter_length_eq_choose (hn.trans hnm) hn
  refine ⟨hcomp, hcomp ▸ Eq.symm ?_⟩
  refine Finset.card_bij
    (fun (c : Composition m) hc ↦ fun r : Fin n ↦
      (⟨c.blocksFun (Fin.cast (Finset.mem_filter.mp hc).2.symm r),
        Nat.lt_succ_of_le (c.blocksFun_le _)⟩ : Fin (m + 1))) ?_ ?_ ?_
  · intro c hc
    have hlen : c.length = n := (Finset.mem_filter.mp hc).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun r ↦ c.one_le_blocksFun _,
      (Equiv.sum_comp (finCongr hlen.symm) c.blocksFun).trans c.sum_blocksFun⟩
  · intro c₁ hc₁ c₂ hc₂ hEq
    have hlen₁ : c₁.length = n := (Finset.mem_filter.mp hc₁).2
    have hlen₂ : c₂.length = n := (Finset.mem_filter.mp hc₂).2
    ext1
    refine List.ext_getElem (by rw [c₁.blocks_length, c₂.blocks_length, hlen₁, hlen₂])
      fun k hk₁ _ ↦ ?_
    simpa [Composition.blocksFun] using
      congrArg (fun f : Fin n → Fin (m + 1) ↦ (f ⟨k, hlen₁ ▸ hk₁⟩ : ℕ)) hEq
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_pos, hx_sum⟩
    let c : Composition m :=
      { blocks := List.ofFn fun r : Fin n ↦ (x r : ℕ)
        blocks_pos := fun {v} hv ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact hx_pos r
        blocks_sum := by rw [List.sum_ofFn, hx_sum] }
    have hclen : c.length = n := by simp [c, Composition.length]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hclen⟩, ?_⟩
    funext r; ext; simp [c, Composition.blocksFun]

/-- Combined regrouped tensor product theorem: given $1 \le n \le m$, $\lvert\psi\rangle$ of
Schmidt dimension $(m, k_\psi)$, and $\lvert\phi\rangle$ of Schmidt dimension $(n, k_\phi)$, every
length-$n$ composition of $m$ yields an $n$-partite regrouped state of Schmidt dimension
$(n, k_\psi k_\phi)$, at least one such regrouping exists, and there are $\binom{m - 1}{n - 1}$
such regroupings. -/
theorem regrouped_tensor_hasSchmidtDimension_and_card {m n kψ kφ : ℕ}
    {α : Fin m → Type*} [∀ a, Fintype (α a)] {β : Fin n → Type*} [∀ b, Fintype (β b)]
    (hn : 1 ≤ n) (hnm : n ≤ m)
    {ψ : EuclideanSpace ℂ (∀ a, α a)} {φ : EuclideanSpace ℂ (∀ b, β b)}
    (hψ : HasSchmidtDimension ψ (m, kψ)) (hφ : HasSchmidtDimension φ (n, kφ)) :
    (∀ (c : Composition m) (hc : c.length = n),
      HasSchmidtDimension (regroupedTensorState c hc ψ φ) (n, kψ * kφ)) ∧
    (∃ (c : Composition m) (hc : c.length = n),
      HasSchmidtDimension (regroupedTensorState c hc ψ φ) (n, kψ * kφ)) ∧
    ((Finset.univ : Finset (Composition m)).filter (fun c ↦ c.length = n)).card =
      (m - 1).choose (n - 1) := by
  have hcard := (card_regroupings_eq_choose hn hnm).1
  have hpos : 0 < ((Finset.univ : Finset (Composition m)).filter (fun c ↦ c.length = n)).card := by
    rw [hcard]; exact Nat.choose_pos (by omega)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hlen : c.length = n := (Finset.mem_filter.mp hc).2
  exact ⟨fun c' hc' ↦ hasSchmidtDimension_regroupedTensorState c' hc' hψ hφ,
    ⟨c, hlen, hasSchmidtDimension_regroupedTensorState c hlen hψ hφ⟩, hcard⟩

end RegroupedTensor

end Papers.arxiv_2411_05703
