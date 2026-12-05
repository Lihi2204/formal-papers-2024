module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Graph Laplacian Perturbations, Stochastic Matrices, and Optimality Criteria

This module establishes thin spectral helpers on upstream
`Matrix.IsHermitian.{eigenvaluesInc, minEigenvalue, maxEigenvalue}`
(`PaperLib.Analysis.Matrix.{Interlacing, HermitianInverse}`), the graph-matrix carriers and
three `k`-center optimality criteria (MPLSE, MSub-LE, MSup-LE) of `arXiv:2406.05512v1`, and
the concrete 11-vertex Figure 1 benchmark graph, all under standard Lean axioms.

## Main declarations

- **Hermitian extremal eigenvalue helpers**: `complNonempty_of_card_lt`,
  `isHermitian_maxEigenvalue_congr`, `exists_unit_eigenvector_minEigenvalue`,
  `exists_unit_eigenvector_maxEigenvalue`, `minEigenvalue_le_of_eigenvector`,
  `le_maxEigenvalue_of_eigenvector`, `le_minEigenvalue_of_forall_dotProduct`,
  `minEigenvalue_lt_of_dotProduct`, `maxEigenvalue_const_add_pos_smul`,
  `minEigenvalue_const_add_pos_smul`, `maxEigenvalue_one_sub_pos_smul`,
  `eigenvaluesInc_eq_of_eigenbasis`, `minEigenvalue_eq_of_eigenbasis`,
  `maxEigenvalue_eq_of_eigenbasis`.
- **Port projections and graph-matrix carriers**: `portProj`, `portProj_def`,
  `portProj_apply`, `isHermitian_portProj`, `portProj_mulVec_apply`,
  `dotProduct_portProj_mulVec`, `posSemidef_portProj`, `portProj_singleton`, `portProj_pair`,
  `stochasticLaplacian`, `stochasticLaplacian_def`, `isHermitian_stochasticLaplacian`,
  `stochasticLaplacian_mem_doublyStochastic`, `perturbedLaplacian`, `perturbedLaplacian_def`,
  `perturbedLaplacianNeg`, `perturbedLaplacianNeg_def`,
  `perturbedLaplacianNeg_eq_perturbedLaplacian`, `superStochasticMatrix`,
  `superStochasticMatrix_def`, `groundedSubmatrix`, `groundedSubmatrix_def`,
  `groundedSubmatrix_substochastic`, `isHermitian_perturbedLaplacian`,
  `isHermitian_perturbedLaplacianNeg`, `isHermitian_superStochasticMatrix`,
  `isHermitian_groundedSubmatrix`.
- **Optimality predicates**: `IsMPLSEOptimal`, `IsMPLSENegOptimal`, `IsMSubLEOptimal`,
  `IsMSupLEOptimal`, with `_def` lemmas.
- **Figure 1 11-vertex graph benchmark**: `figOneDirAdj`, `figOneGraph`, `figOneGraph_adj`,
  `instDecidableRelFigOneGraph`, `figOneGraph_connected`, `figOneGraph_card`,
  `figOneGraph_degree_le_three`.

## Source correspondence

Corresponds to `premain.tex`:
- `\label{eq:tau:inequality}` -> `stochasticLaplacian`,
  `stochasticLaplacian_mem_doublyStochastic`.
- `\label{def:optim:all3}` -> `portProj`, `perturbedLaplacian`, `perturbedLaplacianNeg`,
  `superStochasticMatrix`, `groundedSubmatrix`, `IsMPLSEOptimal`, `IsMPLSENegOptimal`,
  `IsMSubLEOptimal`, `IsMSupLEOptimal`.
- `\label{fig:ChoosingInGraph}` -> `figOneGraph`, `figOneGraph_connected`, `figOneGraph_card`,
  `figOneGraph_degree_le_three`.

## Formalization notes

- In `\label{def:optim:all3}` (`premain.tex`, line 279), Eq. (2) writes
  `^S\tilde{L}_n := L_n - \epsilon \sum_{j \in S} e_j e_j^T`, whereas Sections 3--4 define the
  grounded/RC-port perturbed Laplacian with `+ \epsilon`. Both `perturbedLaplacian`
  (`+ \epsilon`) and `perturbedLaplacianNeg` (`- \epsilon`) are provided here; the equivalence
  with `IsMSupLEOptimal` and its sign/scaling counterexamples are proved in
  `SuperStochastic.lean`.
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2406_05512

open Matrix SimpleGraph

/-! ### 1. Hermitian Extremal Eigenvalue Helpers and Port Projections -/

section HermiticityHelpers

variable {V : Type*} [DecidableEq V]

/-- `c • 1 + a • A` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_const_add_smul {A : Matrix V V ℝ} (hA : A.IsHermitian) (a c : ℝ) :
    (c • (1 : Matrix V V ℝ) + a • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, star_trivial, star_trivial]
  congr 1
  exact congrArg (a • ·) hA

/-- `1 - τ • A` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_one_sub_smul {A : Matrix V V ℝ} (hA : A.IsHermitian) (τ : ℝ) :
    ((1 : Matrix V V ℝ) - τ • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial]
  congr 1
  exact congrArg (τ • ·) hA

end HermiticityHelpers

section ExtremalEigenvalues

variable {V : Type*} [Fintype V]

/-- When `S.card < Fintype.card V`, the complement `{v : V // v ∉ S}` is nonempty. -/
theorem complNonempty_of_card_lt {S : Finset V} (hS : S.card < Fintype.card V) :
    Nonempty {v : V // v ∉ S} := by
  classical
  by_contra hall
  have hmem : ∀ v : V, v ∈ S := fun v ↦ by
    by_contra hv
    exact hall ⟨⟨v, hv⟩⟩
  rw [Finset.eq_univ_of_forall hmem, Finset.card_univ] at hS
  exact lt_irrefl _ hS

variable [DecidableEq V]

/-- Maximum Hermitian eigenvalue depends only on the matrix, not the Hermiticity proof. -/
theorem isHermitian_maxEigenvalue_congr [Nonempty V] {A B : Matrix V V ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h
  rfl

/-- Witnessing unit eigenvector for `hA.minEigenvalue`. -/
theorem exists_unit_eigenvector_minEigenvalue [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.minEigenvalue • v := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩
  let iLast : V := e idx
  refine ⟨(hA.eigenvectorBasis iLast).ofLp, ?_, ?_⟩
  · have h1 : ‖hA.eigenvectorBasis iLast‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 iLast, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, sq, Real.norm_eq_abs] using h1
  · rw [hA.mulVec_eigenvectorBasis iLast, Matrix.IsHermitian.eigenvalues,
      hA.minEigenvalue_eq_eigenvalues₀_last]
    have he : e.symm iLast = idx := e.symm_apply_apply idx
    rw [he]

/-- Witnessing unit eigenvector for `hA.maxEigenvalue`. -/
theorem exists_unit_eigenvector_maxEigenvalue [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.maxEigenvalue • v := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let iZero : V := e idx
  refine ⟨(hA.eigenvectorBasis iZero).ofLp, ?_, ?_⟩
  · have h1 : ‖hA.eigenvectorBasis iZero‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 iZero, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, sq, Real.norm_eq_abs] using h1
  · rw [hA.mulVec_eigenvectorBasis iZero, Matrix.IsHermitian.eigenvalues,
      hA.maxEigenvalue_def]
    have he : e.symm iZero = idx := e.symm_apply_apply idx
    rw [he]

/-- Variational bound: `hA.minEigenvalue ≤ μ` whenever `A *ᵥ v = μ • v` with `v ≠ 0`. -/
theorem minEigenvalue_le_of_eigenvector [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    hA.minEigenvalue ≤ μ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v ⬝ᵥ v := by
    have : 0 < ∑ i : V, v i ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simpa [dotProduct, sq] using this
  have hle := hA.minEigenvalue_mul_dotProduct_le v
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Variational bound: `μ ≤ hA.maxEigenvalue` whenever `A *ᵥ v = μ • v` with `v ≠ 0`. -/
theorem le_maxEigenvalue_of_eigenvector [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ≤ hA.maxEigenvalue := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v ⬝ᵥ v := by
    have : 0 < ∑ i : V, v i ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simpa [dotProduct, sq] using this
  have hle := hA.dotProduct_le_maxEigenvalue_mul v
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Lower bound `c ≤ hA.minEigenvalue` from `∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y)`. -/
theorem le_minEigenvalue_of_forall_dotProduct [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) {c : ℝ} (h : ∀ y : V → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y)) :
    c ≤ hA.minEigenvalue := by
  obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_minEigenvalue hA
  have hv := h v
  rw [hvEig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hv
  exact hv

/-- Strict upper bound `hA.minEigenvalue < c` from a single Rayleigh test vector `y` with
`0 < y ⬝ᵥ y` and `y ⬝ᵥ (A *ᵥ y) < c * (y ⬝ᵥ y)`. -/
theorem minEigenvalue_lt_of_dotProduct [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {c : ℝ} {y : V → ℝ} (hy : 0 < y ⬝ᵥ y) (hlt : y ⬝ᵥ (A *ᵥ y) < c * (y ⬝ᵥ y)) :
    hA.minEigenvalue < c := by
  have hle := hA.minEigenvalue_mul_dotProduct_le y
  exact lt_of_mul_lt_mul_right (hle.trans_lt hlt) hy.le

/-- Scaling and identity shift for `maxEigenvalue`: for `a > 0`,
`(c • 1 + a • A).maxEigenvalue = c + a * A.maxEigenvalue`. -/
theorem maxEigenvalue_const_add_pos_smul [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hH : (c • (1 : Matrix V V ℝ) + a • A).IsHermitian :=
      isHermitian_const_add_smul hA a c) :
    hH.maxEigenvalue = c + a * hA.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_maxEigenvalue hH
    have hvne : v ≠ 0 := fun h ↦ by simp [h] at hv1
    have hAv : A *ᵥ v = ((hH.maxEigenvalue - c) / a) • v := by
      have hsum : c • v + a • (A *ᵥ v) = hH.maxEigenvalue • v := by
        simpa [add_mulVec, smul_mulVec, one_mulVec] using hvEig
      ext i
      have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have ha0 : a ≠ 0 := ha.ne'
      field_simp [ha0]
      linarith
    have hle := le_maxEigenvalue_of_eigenvector hA hvne hAv
    rw [div_le_iff₀ ha] at hle
    linarith
  · obtain ⟨v, hv1, hvEig⟩ := exists_unit_eigenvector_maxEigenvalue hA
    have hvne : v ≠ 0 := fun h ↦ by simp [h] at hv1
    refine le_maxEigenvalue_of_eigenvector hH hvne ?_
    ext i
    have hi := congrFun hvEig i
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    rw [hi]
    ring

/-- Scaling and identity shift for `minEigenvalue`: for `a > 0`,
`(c • 1 + a • A).minEigenvalue = c + a * A.minEigenvalue`. -/
theorem minEigenvalue_const_add_pos_smul [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hH : (c • (1 : Matrix V V ℝ) + a • A).IsHermitian :=
      isHermitian_const_add_smul hA a c) :
    hH.minEigenvalue = c + a * hA.minEigenvalue := by
  have hHN := isHermitian_const_add_smul hA.neg a (-c)
  have hmax := maxEigenvalue_const_add_pos_smul hA.neg ha (-c) hHN
  have hneg : -c • (1 : Matrix V V ℝ) + a • (-A) = -(c • (1 : Matrix V V ℝ) + a • A) := by
    ext i j; simp; ring
  have hcongr := isHermitian_maxEigenvalue_congr hneg hHN hH.neg
  rw [hcongr, hH.maxEigenvalue_neg, hA.maxEigenvalue_neg] at hmax
  linarith

/-- Affine identity `(1 - τ • A).maxEigenvalue = 1 - τ * A.minEigenvalue` for `τ > 0`. -/
theorem maxEigenvalue_one_sub_pos_smul [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ)
    (hH : ((1 : Matrix V V ℝ) - τ • A).IsHermitian := isHermitian_one_sub_smul hA τ) :
    hH.maxEigenvalue = 1 - τ * hA.minEigenvalue := by
  have hHN := isHermitian_const_add_smul hA.neg τ 1
  have heq : (1 : Matrix V V ℝ) - τ • A = (1 : ℝ) • (1 : Matrix V V ℝ) + τ • (-A) := by
    ext i j; simp [sub_eq_add_neg]
  rw [isHermitian_maxEigenvalue_congr heq hH hHN,
    maxEigenvalue_const_add_pos_smul hA.neg hτ 1 hHN, hA.maxEigenvalue_neg]
  ring

/-- `hA.eigenvaluesInc` equals the sorted eigenvalues from any orthonormal eigenbasis. -/
theorem eigenvaluesInc_eq_of_eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {μ : Fin (Fintype.card V) → ℝ} (hμ : Antitone μ)
    (hw : ∀ i, A *ᵥ (w i).ofLp = μ i • (w i).ofLp) (k : Fin (Fintype.card V)) :
    hA.eigenvaluesInc k = μ ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
  have hS : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hSw : ∀ i, Matrix.toEuclideanLin A (w i) = (μ i : ℝ) • w i := by
    intro i
    ext j
    have hmul : (Matrix.toEuclideanLin A (w i)).ofLp = A *ᵥ (w i).ofLp := rfl
    exact (congrFun hmul j).trans (congrFun (hw i) j)
  have heig : hS.eigenvalues finrank_euclideanSpace = μ :=
    LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hS finrank_euclideanSpace w hμ hSw
  rw [hA.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
  have hklt : k.1 < Fintype.card V := k.isLt
  have hrev : k.rev = ⟨Fintype.card V - 1 - k.1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [hrev]
  exact congrFun heig ⟨Fintype.card V - 1 - k.1, by omega⟩

/-- Characterization of `hA.minEigenvalue` when `A` has an orthonormal eigenbasis. -/
theorem minEigenvalue_eq_of_eigenbasis [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {μ : Fin (Fintype.card V) → ℝ} (hμ : Antitone μ)
    (hw : ∀ i, A *ᵥ (w i).ofLp = μ i • (w i).ofLp) :
    hA.minEigenvalue = μ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  rw [hA.minEigenvalue_def, eigenvaluesInc_eq_of_eigenbasis hA w hμ hw]
  simp

/-- Characterization of `hA.maxEigenvalue` when `A` has an orthonormal eigenbasis. -/
theorem maxEigenvalue_eq_of_eigenbasis [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (w : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {μ : Fin (Fintype.card V) → ℝ} (hμ : Antitone μ)
    (hw : ∀ i, A *ᵥ (w i).ofLp = μ i • (w i).ofLp) :
    hA.maxEigenvalue = μ ⟨0, Fintype.card_pos⟩ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [hA.maxEigenvalue_eq_eigenvaluesInc_last, eigenvaluesInc_eq_of_eigenbasis hA w hμ hw]
  congr 1; ext; dsimp; omega

end ExtremalEigenvalues

section PortProjection

variable {V : Type*} [DecidableEq V]

/-- Diagonal port indicator matrix `∑_{j ∈ S} e_j e_j^T`. -/
def portProj (S : Finset V) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0

/-- Definitional unfolding of `portProj`. -/
theorem portProj_def (S : Finset V) :
    portProj S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp, grind =]
theorem portProj_apply (S : Finset V) (i j : V) :
    portProj S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  simp [portProj_def, Matrix.diagonal_apply]

/-- `portProj S` is symmetric (`IsHermitian`). -/
theorem isHermitian_portProj (S : Finset V) : (portProj S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, portProj_apply, star_trivial]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Action of `portProj S` on a vector `x : V → ℝ`. -/
theorem portProj_mulVec_apply [Fintype V] (S : Finset V) (x : V → ℝ) (i : V) :
    (portProj S *ᵥ x) i = if i ∈ S then x i else 0 := by
  simp [portProj_def, Matrix.mulVec_diagonal]

/-- Quadratic form `x ⬝ᵥ (portProj S *ᵥ x) = ∑ i ∈ S, x i ^ 2`. -/
theorem dotProduct_portProj_mulVec [Fintype V] (S : Finset V) (x : V → ℝ) :
    x ⬝ᵥ (portProj S *ᵥ x) = ∑ i ∈ S, x i ^ 2 := by
  simp [dotProduct, portProj_mulVec_apply, sq, Finset.sum_ite_mem]

/-- `portProj S` is positive semidefinite. -/
theorem posSemidef_portProj [Finite V] (S : Finset V) : (portProj S).PosSemidef := by
  cases nonempty_fintype V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_portProj S) fun x ↦ ?_
  rw [star_trivial, dotProduct_portProj_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Singleton `portProj {p}` equals `Matrix.single p p 1`. -/
theorem portProj_singleton (p : V) : portProj ({p} : Finset V) = Matrix.single p p 1 := by
  ext i j
  simp only [portProj_apply, Finset.mem_singleton, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip, Ne.symm hip]
  · simp [hij, show ¬ (p = i ∧ p = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]

/-- Pair `portProj {p₁, p₂}` (`p₁ ≠ p₂`) equals
`Matrix.single p₁ p₁ 1 + Matrix.single p₂ p₂ 1`. -/
theorem portProj_pair {p₁ p₂ : V} (hne : p₁ ≠ p₂) :
    portProj ({p₁, p₂} : Finset V) = Matrix.single p₁ p₁ 1 + Matrix.single p₂ p₂ 1 := by
  ext i j
  simp only [portProj_apply, Finset.mem_insert, Finset.mem_singleton, Matrix.add_apply,
    Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i = p₁
    · subst h1; simp [hne, hne.symm]
    · by_cases h2 : i = p₂
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp [hij, show ¬ (p₁ = i ∧ p₁ = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2),
      show ¬ (p₂ = i ∧ p₂ = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]

end PortProjection

/-! ### 2. Discretized Doubly Stochastic, Grounded, and Perturbed Matrices & Optimality -/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discretized stochastic Laplacian matrix `Z_n := I - τ L_n`. -/
noncomputable def stochasticLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    Matrix V V ℝ :=
  1 - τ • G.lapMatrix ℝ

/-- Definitional unfolding of `stochasticLaplacian`. -/
theorem stochasticLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    stochasticLaplacian G τ = 1 - τ • G.lapMatrix ℝ := by rfl

/-- `stochasticLaplacian G τ` is symmetric (`IsHermitian`). -/
theorem isHermitian_stochasticLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) :
    (stochasticLaplacian G τ).IsHermitian := by
  rw [stochasticLaplacian_def, Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, star_trivial]
  congr 1
  exact congrArg (τ • ·) (G.isHermitian_lapMatrix ℝ)

/-- Under `0 ≤ τ` and `∀ v, τ * G.degree v ≤ 1`, `stochasticLaplacian G τ` belongs to
`doublyStochastic ℝ V`. -/
theorem stochasticLaplacian_mem_doublyStochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτd : ∀ v : V, τ * (G.degree v : ℝ) ≤ 1) :
    stochasticLaplacian G τ ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic]
  have hmul1 : G.lapMatrix ℝ *ᵥ 1 = 0 := G.lapMatrix_mulVec_one_eq_zero (R := ℝ)
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [stochasticLaplacian_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]
      linarith [hτd i]
    · simp only [hij, ↓reduceIte, zero_sub]
      split_ifs <;> linarith
  · rw [stochasticLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hmul1, smul_zero, sub_zero]
  · have hsym : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
    rw [stochasticLaplacian_def, Matrix.vecMul_sub, Matrix.vecMul_one,
      show (1 : V → ℝ) ᵥ* (τ • G.lapMatrix ℝ) = (τ • G.lapMatrix ℝ)ᵀ *ᵥ 1 from
        (Matrix.mulVec_transpose _ _).symm,
      Matrix.transpose_smul, hsym, Matrix.smul_mulVec, hmul1, smul_zero, sub_zero]

/-- Perturbed Laplacian `L + ε ∑_{j ∈ S} e_j e_j^T`. -/
noncomputable def perturbedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) : Matrix V V ℝ :=
  G.lapMatrix ℝ + ε • portProj S

/-- Definitional unfolding of `perturbedLaplacian`. -/
theorem perturbedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) :
    perturbedLaplacian G ε S = G.lapMatrix ℝ + ε • portProj S := by rfl

/-- Minus-sign perturbed Laplacian `L - ε ∑_{j ∈ S} e_j e_j^T`. -/
noncomputable def perturbedLaplacianNeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) : Matrix V V ℝ :=
  G.lapMatrix ℝ - ε • portProj S

/-- Definitional unfolding of `perturbedLaplacianNeg`. -/
theorem perturbedLaplacianNeg_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) :
    perturbedLaplacianNeg G ε S = G.lapMatrix ℝ - ε • portProj S := by rfl

/-- Sign-flip relation `perturbedLaplacianNeg G ε S = perturbedLaplacian G (-ε) S`. -/
theorem perturbedLaplacianNeg_eq_perturbedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) :
    perturbedLaplacianNeg G ε S = perturbedLaplacian G (-ε) S := by
  rw [perturbedLaplacianNeg_def, perturbedLaplacian_def, neg_smul, sub_eq_add_neg]

/-- Super-stochastic matrix `^S\tilde{Z} := Z + ε ∑_{j ∈ S} e_j e_j^T`. -/
noncomputable def superStochasticMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (S : Finset V) : Matrix V V ℝ :=
  stochasticLaplacian G τ + ε • portProj S

/-- Definitional unfolding of `superStochasticMatrix`. -/
theorem superStochasticMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (S : Finset V) :
    superStochasticMatrix G τ ε S = stochasticLaplacian G τ + ε • portProj S := by rfl

/-- Principal submatrix `^S\hat{Z}` obtained by deleting rows and columns indexed by `S`. -/
noncomputable def groundedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) (S : Finset V) : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ :=
  (stochasticLaplacian G τ).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `groundedSubmatrix`. -/
theorem groundedSubmatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) (S : Finset V) :
    groundedSubmatrix G τ S =
      (stochasticLaplacian G τ).submatrix Subtype.val Subtype.val := by rfl

/-- `perturbedLaplacian G ε S` is symmetric (`IsHermitian`). -/
theorem isHermitian_perturbedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) : (perturbedLaplacian G ε S).IsHermitian := by
  rw [perturbedLaplacian_def, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
    star_trivial]
  congr 1
  · exact G.isHermitian_lapMatrix ℝ
  · exact congrArg (ε • ·) (isHermitian_portProj S)

/-- `perturbedLaplacianNeg G ε S` is symmetric (`IsHermitian`). -/
theorem isHermitian_perturbedLaplacianNeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (S : Finset V) : (perturbedLaplacianNeg G ε S).IsHermitian := by
  rw [perturbedLaplacianNeg_eq_perturbedLaplacian]
  exact isHermitian_perturbedLaplacian G (-ε) S

/-- `superStochasticMatrix G τ ε S` is symmetric (`IsHermitian`). -/
theorem isHermitian_superStochasticMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (S : Finset V) : (superStochasticMatrix G τ ε S).IsHermitian := by
  rw [superStochasticMatrix_def, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
    star_trivial]
  congr 1
  · exact isHermitian_stochasticLaplacian G τ
  · exact congrArg (ε • ·) (isHermitian_portProj S)

/-- `groundedSubmatrix G τ S` is symmetric (`IsHermitian`). -/
theorem isHermitian_groundedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℝ) (S : Finset V) : (groundedSubmatrix G τ S).IsHermitian := by
  rw [groundedSubmatrix_def]
  exact (isHermitian_stochasticLaplacian G τ).submatrix Subtype.val

/-- Every entry of `groundedSubmatrix G τ S` is nonnegative and every row sum is in `[0, 1]`
whenever `0 ≤ τ` and `∀ v, τ * G.degree v ≤ 1`. -/
theorem groundedSubmatrix_substochastic (G : SimpleGraph V) [DecidableRel G.Adj]
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτd : ∀ v : V, τ * (G.degree v : ℝ) ≤ 1) (S : Finset V) :
    (∀ u v : {v : V // v ∉ S}, 0 ≤ groundedSubmatrix G τ S u v) ∧
      (∀ u : {v : V // v ∉ S}, ∑ v : {v : V // v ∉ S}, groundedSubmatrix G τ S u v ≤ 1) := by
  have hds := stochasticLaplacian_mem_doublyStochastic G hτ0 hτd
  have hnonneg : ∀ i j, 0 ≤ stochasticLaplacian G τ i j :=
    fun _ _ ↦ nonneg_of_mem_doublyStochastic hds
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [groundedSubmatrix_def]; exact hnonneg u.1 v.1
  · rw [groundedSubmatrix_def]
    have hsum_le :
        (∑ v : {v : V // v ∉ S}, stochasticLaplacian G τ u.1 v.1) ≤
          ∑ j : V, stochasticLaplacian G τ u.1 j := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ S)) (fun _ ↦ by simp)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ hnonneg u.1 j
    exact hsum_le.trans_eq (sum_row_of_mem_doublyStochastic hds u.1)

/-- MPLSE optimality (`+ ε`): `S` has cardinality `k` and maximizes `λ_min (L + ε E_S)` over
all `k`-element subsets `S'` on nonempty `V`. -/
def IsMPLSEOptimal [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ S' : Finset V, S'.card = k →
    (isHermitian_perturbedLaplacian G ε S').minEigenvalue ≤
      (isHermitian_perturbedLaplacian G ε S).minEigenvalue

/-- Definitional characterization of `IsMPLSEOptimal`. -/
theorem isMPLSEOptimal_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMPLSEOptimal G ε k S ↔ S.card = k ∧ ∀ S' : Finset V, S'.card = k →
      (isHermitian_perturbedLaplacian G ε S').minEigenvalue ≤
        (isHermitian_perturbedLaplacian G ε S).minEigenvalue := by rfl

/-- Minus-sign MPLSE optimality (`- ε`): `S` has cardinality `k` and maximizes
`λ_min (L - ε E_S)` over all `k`-element subsets `S'` on nonempty `V`. -/
def IsMPLSENegOptimal [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ S' : Finset V, S'.card = k →
    (isHermitian_perturbedLaplacianNeg G ε S').minEigenvalue ≤
      (isHermitian_perturbedLaplacianNeg G ε S).minEigenvalue

/-- Definitional characterization of `IsMPLSENegOptimal`. -/
theorem isMPLSENegOptimal_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMPLSENegOptimal G ε k S ↔ S.card = k ∧ ∀ S' : Finset V, S'.card = k →
      (isHermitian_perturbedLaplacianNeg G ε S').minEigenvalue ≤
        (isHermitian_perturbedLaplacianNeg G ε S).minEigenvalue := by rfl

/-- MSub-LE optimality: `S` has proper cardinality `k < Fintype.card V` and minimizes
`λ_max (^S\hat{Z})` over all `k`-element `S'` (guarding nonemptiness of complements). -/
def IsMSubLEOptimal (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (k : ℕ) (S : Finset V) :
    Prop :=
  ∃ (hS : S.card = k) (hk : k < Fintype.card V), ∀ (S' : Finset V) (hS' : S'.card = k),
    let _ : Nonempty {v : V // v ∉ S} := complNonempty_of_card_lt (hS.symm ▸ hk)
    let _ : Nonempty {v : V // v ∉ S'} := complNonempty_of_card_lt (hS'.symm ▸ hk)
    (isHermitian_groundedSubmatrix G τ S).maxEigenvalue ≤
      (isHermitian_groundedSubmatrix G τ S').maxEigenvalue

/-- Definitional characterization of `IsMSubLEOptimal`. -/
theorem isMSubLEOptimal_def (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℝ) (k : ℕ)
    (S : Finset V) :
    IsMSubLEOptimal G τ k S ↔
      ∃ (hS : S.card = k) (hk : k < Fintype.card V), ∀ (S' : Finset V) (hS' : S'.card = k),
        let _ : Nonempty {v : V // v ∉ S} := complNonempty_of_card_lt (hS.symm ▸ hk)
        let _ : Nonempty {v : V // v ∉ S'} := complNonempty_of_card_lt (hS'.symm ▸ hk)
        (isHermitian_groundedSubmatrix G τ S).maxEigenvalue ≤
          (isHermitian_groundedSubmatrix G τ S').maxEigenvalue := by rfl

/-- MSup-LE optimality: `S` has cardinality `k` and minimizes `λ_max (^S\tilde{Z})` over all
`k`-element subsets `S'` on nonempty `V`. -/
def IsMSupLEOptimal [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (τ ε : ℝ) (k : ℕ)
    (S : Finset V) : Prop :=
  S.card = k ∧ ∀ S' : Finset V, S'.card = k →
    (isHermitian_superStochasticMatrix G τ ε S).maxEigenvalue ≤
      (isHermitian_superStochasticMatrix G τ ε S').maxEigenvalue

/-- Definitional characterization of `IsMSupLEOptimal`. -/
theorem isMSupLEOptimal_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ ε : ℝ) (k : ℕ) (S : Finset V) :
    IsMSupLEOptimal G τ ε k S ↔ S.card = k ∧ ∀ S' : Finset V, S'.card = k →
      (isHermitian_superStochasticMatrix G τ ε S).maxEigenvalue ≤
        (isHermitian_superStochasticMatrix G τ ε S').maxEigenvalue := by rfl

end Definitions

/-! ### 3. Eleven-Vertex Benchmark Graph -/

section FigureOne

/-- Directed edge predicate for the 11-vertex benchmark graph (`0`-indexed `0, ..., 10`). -/
@[expose] def figOneDirAdj (i j : Fin 11) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) || (i == 2 && j == 4) ||
  (i == 4 && j == 5) || (i == 4 && j == 6) || (i == 6 && j == 7) || (i == 7 && j == 8) ||
  (i == 7 && j == 9) || (i == 8 && j == 9) || (i == 9 && j == 10)

/-- Connected 11-vertex benchmark graph (`0`-indexed `0, ..., 10` for `1`-indexed labels
`1, ..., 11`, with undirected edges `{1,2}, {2,3}, {3,4}, {3,5}, {5,6}, {5,7}, {7,8}, {8,9},
{8,10}, {9,10}, {10,11}`). -/
@[expose] def figOneGraph : SimpleGraph (Fin 11) where
  Adj i j := figOneDirAdj i j = true ∨ figOneDirAdj j i = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

@[simp]
theorem figOneGraph_adj (i j : Fin 11) :
    figOneGraph.Adj i j ↔ figOneDirAdj i j = true ∨ figOneDirAdj j i = true := by rfl

/-- Decidable adjacency instance for `figOneGraph`. -/
instance instDecidableRelFigOneGraph : DecidableRel figOneGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (figOneDirAdj i j = true ∨ figOneDirAdj j i = true))

/-- `figOneGraph` has `11` vertices. -/
theorem figOneGraph_card : Fintype.card (Fin 11) = 11 :=
  Fintype.card_fin 11

/-- Maximum degree of `figOneGraph` is `3` (`∀ v, figOneGraph.degree v ≤ 3`). -/
theorem figOneGraph_degree_le_three (v : Fin 11) : figOneGraph.degree v ≤ 3 := by
  fin_cases v <;> decide

/-- `figOneGraph` is connected. -/
theorem figOneGraph_connected : figOneGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h01 : figOneGraph.Adj 0 1 := by decide
  have h12 : figOneGraph.Adj 1 2 := by decide
  have h23 : figOneGraph.Adj 2 3 := by decide
  have h24 : figOneGraph.Adj 2 4 := by decide
  have h45 : figOneGraph.Adj 4 5 := by decide
  have h46 : figOneGraph.Adj 4 6 := by decide
  have h67 : figOneGraph.Adj 6 7 := by decide
  have h78 : figOneGraph.Adj 7 8 := by decide
  have h79 : figOneGraph.Adj 7 9 := by decide
  have h910 : figOneGraph.Adj 9 10 := by decide
  have hr : ∀ x : Fin 11, figOneGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h01.reachable.trans (h12.reachable.trans h24.reachable)
    · exact h01.reachable.trans (h12.reachable.trans (h24.reachable.trans h45.reachable))
    · exact h01.reachable.trans (h12.reachable.trans (h24.reachable.trans h46.reachable))
    · exact h01.reachable.trans
        (h12.reachable.trans (h24.reachable.trans (h46.reachable.trans h67.reachable)))
    · exact h01.reachable.trans (h12.reachable.trans
        (h24.reachable.trans (h46.reachable.trans (h67.reachable.trans h78.reachable))))
    · exact h01.reachable.trans (h12.reachable.trans
        (h24.reachable.trans (h46.reachable.trans (h67.reachable.trans h79.reachable))))
    · exact h01.reachable.trans (h12.reachable.trans (h24.reachable.trans
        (h46.reachable.trans (h67.reachable.trans (h79.reachable.trans h910.reachable)))))
  exact (hr u).symm.trans (hr v)

end FigureOne

end Papers.arxiv_2406_05512
