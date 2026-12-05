module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Bagheri Bardi, Taher Yazdanpanah, Milos
   Dakovic, Ljubisa Stankovic, "Graph Fourier Transform Enhancement through Envelope
   Extensions", arXiv:2407.19934 (v1), https://arxiv.org/abs/2407.19934. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Graph Fourier Transform Enhancement through Envelope Extensions

Core structures, predicates, canonical matrix operators, and API lemmas formalizing the
definitions of "Graph Fourier Transform Enhancement through Envelope Extensions"
(`arXiv:2407.19934v1`) inside `namespace Papers.arxiv_2407_19934` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Section I.A / Definition 1**:
  `gftMatrix`, `IsShiftInvariantFilter`, `systemMatrix`, `IsNonsingularDigraph`,
  `IsAdmissibleDigraph`, and eigenvalue-based / determinant-based characterizations.
- **Section I.B (Classical DSP)**:
  `lineDigraph`, `lineShiftMatrix`, `cyclicBackwardShiftMatrix`, `cyclicEigMatrix`, `normDFT`,
  `invNormDFT`.
- **Section II.A (Cayley digraphs, dependency lists, pseudo-permutations, extensions)**:
  `cayleyDigraphZMod`, `cayleyAdjMatrix`, `cayleyEigMatrix`, `IsRowDepList`, `IsColDepList`,
  `IsPseudoPermutation`, `pseudoPermMatrix`, `TotalInvCount`, `IsNonsingularExtension`,
  `IsAdmissibleExtension`.
- **Section II.B (Spectral perturbation indices and weighted cyclic extensions)**:
  `spectralErrorDelta`, `spectralErrorSmallDelta`, `weightedCyclicMatrix`,
  `weightedCyclicEigVal`, `weightedCyclicWeightDiag`, `weightedCyclicEigVecMatrix`,
  `weightedCyclicEigMatrix`.
- **Section II.C (DSP cyclic convolution and digraph convolution products)**:
  `dspCyclicConv`, `IsConvolutionProduct`, `impulseSignal`.

## Source correspondence

- `Invertibility.tex`:
  - Section I.A (L131–L175): `gftMatrix`, `IsShiftInvariantFilter`, `systemMatrix`.
  - Section I.B (L182–L234): `lineDigraph`, `lineShiftMatrix`, `cyclicBackwardShiftMatrix`,
    `cyclicEigMatrix`, `normDFT`, `invNormDFT`.
  - Definition (`\label{defn2}`, L235–L242): `IsNonsingularDigraph`, `IsAdmissibleDigraph`.
  - Theorem (`\label{admissible_cayley}`, L296–L303) & Appendix (L922–L950):
    `cayleyDigraphZMod`, `cayleyAdjMatrix`, `cayleyEigMatrix`.
  - Section II.A (L310–L311, L368–L384): `IsRowDepList`, `IsColDepList`,
    `IsPseudoPermutation`, `pseudoPermMatrix`, `IsNonsingularExtension`,
    `IsAdmissibleExtension`, `TotalInvCount`.
  - Section II.B (L420–L539): `spectralErrorDelta`, `spectralErrorSmallDelta`,
    `weightedCyclicMatrix`, `weightedCyclicEigVal`, `weightedCyclicWeightDiag`,
    `weightedCyclicEigVecMatrix`, `weightedCyclicEigMatrix`.
  - Section II.C (L542–L635): `dspCyclicConv`, `IsConvolutionProduct`, `impulseSignal`.
-/

open scoped BigOperators Matrix
attribute [local instance] Matrix.instL2OpNormedAddCommGroup
attribute [local instance] Matrix.instL2OpNormedRing

public section

namespace Papers.arxiv_2407_19934

/-! ### Section I.A & Definition 1 -/

section Framework

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph Fourier transform matrix `F = V⁻¹` associated with an invertible basis matrix `V`. -/
noncomputable def gftMatrix (Vmat : Matrix V V ℂ) : Matrix V V ℂ :=
  Vmat⁻¹

lemma gftMatrix_def (Vmat : Matrix V V ℂ) :
    gftMatrix Vmat = Vmat⁻¹ := by
  rfl

@[simp]
lemma gftMatrix_mul_of_isUnit {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) :
    gftMatrix Vmat * Vmat = 1 :=
  Matrix.nonsing_inv_mul Vmat ((Matrix.isUnit_iff_isUnit_det Vmat).mp hV)

@[simp]
lemma mul_gftMatrix_of_isUnit {Vmat : Matrix V V ℂ} (hV : IsUnit Vmat) :
    Vmat * gftMatrix Vmat = 1 :=
  Matrix.mul_nonsing_inv Vmat ((Matrix.isUnit_iff_isUnit_det Vmat).mp hV)

/-- A graph filter `H` on a digraph with adjacency matrix `A` is shift-invariant if
`H * A = A * H`. -/
def IsShiftInvariantFilter (A H : Matrix V V ℂ) : Prop :=
  H * A = A * H

omit [DecidableEq V] in
lemma isShiftInvariantFilter_def (A H : Matrix V V ℂ) :
    IsShiftInvariantFilter A H = (H * A = A * H) := by
  rfl

omit [DecidableEq V] in
@[simp]
theorem isShiftInvariantFilter_iff {A H : Matrix V V ℂ} :
    IsShiftInvariantFilter A H ↔ H * A = A * H :=
  Iff.rfl

/-- System matrix `h(A)` obtained by evaluating a complex polynomial `h` at matrix `A`. -/
noncomputable def systemMatrix (A : Matrix V V ℂ) (h : Polynomial ℂ) : Matrix V V ℂ :=
  Polynomial.aeval A h

lemma systemMatrix_def (A : Matrix V V ℂ) (h : Polynomial ℂ) :
    systemMatrix A h = Polynomial.aeval A h := by
  rfl

/-- A digraph `G` is non-singular if its complex adjacency matrix `A` is
diagonalizable via `A = V * diagonal d * V⁻¹` with every diagonal entry `d i` nonzero. -/
def IsNonsingularDigraph (G : Digraph V) : Prop :=
  ∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
    G.adjMatrix ℂ = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
      ∀ i : V, d i ≠ 0

lemma isNonsingularDigraph_def (G : Digraph V) :
    IsNonsingularDigraph G =
      (∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
        G.adjMatrix ℂ =
          (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
          ∀ i : V, d i ≠ 0) := by
  rfl

@[simp]
theorem isNonsingularDigraph_iff {G : Digraph V} :
    IsNonsingularDigraph G ↔
      ∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
        G.adjMatrix ℂ =
          (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
          ∀ i : V, d i ≠ 0 :=
  Iff.rfl

/-- An admissible digraph is a non-singular digraph whose adjacency matrix
diagonalization `A = V * diagonal d * V⁻¹` has pairwise distinct eigenvalues `d i`. -/
def IsAdmissibleDigraph (G : Digraph V) : Prop :=
  ∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
    G.adjMatrix ℂ = (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
      (∀ i : V, d i ≠ 0) ∧ Function.Injective d

lemma isAdmissibleDigraph_def (G : Digraph V) :
    IsAdmissibleDigraph G =
      (∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
        G.adjMatrix ℂ =
          (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
          (∀ i : V, d i ≠ 0) ∧ Function.Injective d) := by
  rfl

@[simp]
theorem isAdmissibleDigraph_iff {G : Digraph V} :
    IsAdmissibleDigraph G ↔
      ∃ (Vmat : (Matrix V V ℂ)ˣ) (d : V → ℂ),
        G.adjMatrix ℂ =
          (Vmat : Matrix V V ℂ) * Matrix.diagonal d * (↑Vmat⁻¹ : Matrix V V ℂ) ∧
          (∀ i : V, d i ≠ 0) ∧ Function.Injective d :=
  Iff.rfl

/-- Every admissible digraph is non-singular. -/
theorem IsAdmissibleDigraph.isNonsingularDigraph {G : Digraph V} (hG : IsAdmissibleDigraph G) :
    IsNonsingularDigraph G := by
  obtain ⟨Vmat, d, hA, hd, _⟩ := hG
  exact ⟨Vmat, d, hA, hd⟩

/-- A non-singular digraph has a similarity-diagonalizable and invertible adjacency matrix. -/
theorem IsNonsingularDigraph.isDiagonalizable_and_isUnit {G : Digraph V}
    (hG : IsNonsingularDigraph G) :
    PaperLib.Matrix.IsDiagonalizable (G.adjMatrix ℂ) ∧ IsUnit (G.adjMatrix ℂ) := by
  obtain ⟨Vmat, d, hA, hd⟩ := hG
  refine ⟨?_, ?_⟩
  · refine (PaperLib.Matrix.isDiagonalizable_iff (G.adjMatrix ℂ)).mpr ⟨Vmat, d, ?_⟩
    rw [hA]
    simp [Matrix.mul_assoc]
  · have hdunit : IsUnit (Matrix.diagonal d) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
    rw [hA]
    exact (Vmat.isUnit.mul hdunit).mul Vmat⁻¹.isUnit

end Framework

/-! ### Section I.B: Line Digraph, Backward Shift, Circulant Shift, and Normalized DFT -/

section ClassicalDSP

/-- The directed line digraph on `Fin N` with edges `i → i + 1` for `i + 1 < N`. -/
def lineDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := (j : ℕ) = (i : ℕ) + 1

lemma lineDigraph_def (N : ℕ) :
    lineDigraph N = ⟨fun i j : Fin N ↦ (j : ℕ) = (i : ℕ) + 1⟩ := by
  rfl

@[simp]
theorem lineDigraph_adj (N : ℕ) (i j : Fin N) :
    (lineDigraph N).Adj i j ↔ (j : ℕ) = (i : ℕ) + 1 :=
  Iff.rfl

/-- The `N × N` backward shift matrix `S` (the adjacency matrix of `lineDigraph N`, using
`TauCeti.superdiagonalShift N`). -/
noncomputable def lineShiftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  TauCeti.superdiagonalShift N

lemma lineShiftMatrix_def (N : ℕ) :
    lineShiftMatrix N = (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) ℂ) := by
  rfl

@[simp]
theorem lineShiftMatrix_apply (N : ℕ) (i j : Fin N) :
    lineShiftMatrix N i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rw [lineShiftMatrix_def, TauCeti.superdiagonalShift_apply]

/-- The `N × N` cyclic backward shift matrix `C` with entries `C i j = 1` iff `j - i = 1`
in `Fin N`. Note that for `N = 1`, `1 = 0` in `Fin 1`, so `C = !![1]` (a single self-loop),
matching `Cay(ℤ_1, {1})`. -/
noncomputable def cyclicBackwardShiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : ℂ))

lemma cyclicBackwardShiftMatrix_def (N : ℕ) [NeZero N] :
    cyclicBackwardShiftMatrix N = Matrix.rowCirculant (Pi.single (1 : Fin N) (1 : ℂ)) := by
  rfl

@[simp]
theorem cyclicBackwardShiftMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    cyclicBackwardShiftMatrix N i j = if j - i = 1 then 1 else 0 := by
  rw [cyclicBackwardShiftMatrix_def, Matrix.rowCirculant_apply, Pi.single_apply, eq_comm]

/-- The normalized `N × N` DFT matrix `𝔉` (`Matrix.dftMatrix N`). -/
noncomputable def normDFT (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.dftMatrix N

lemma normDFT_def (N : ℕ) : normDFT N = Matrix.dftMatrix N := by rfl

@[simp]
theorem normDFT_apply (N : ℕ) (i j : Fin N) :
    normDFT N i j =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I * i * j / N) := by
  simp [normDFT_def, Matrix.dftMatrix_apply]

/-- The inverse normalized DFT matrix `V = 𝔉⁻¹ = 𝔉ᴴ` (`N > 0`). -/
noncomputable def invNormDFT (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.dftMatrix N)ᴴ

lemma invNormDFT_def (N : ℕ) : invNormDFT N = (Matrix.dftMatrix N)ᴴ := by rfl

@[simp]
theorem invNormDFT_apply (N : ℕ) (i j : Fin N) :
    invNormDFT N i j =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I * i * j / N) := by
  rw [invNormDFT_def, Matrix.conjTranspose_apply, Matrix.dftMatrix_apply,
    star_mul, mul_comm, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- The diagonal eigenvalue matrix `D = diag(1, exp(2πi/N), ..., exp(2πi(N-1)/N))` of the cyclic
backward shift `C`. -/
noncomputable def cyclicEigMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * k / N)

lemma cyclicEigMatrix_def (N : ℕ) :
    cyclicEigMatrix N =
      Matrix.diagonal fun k : Fin N ↦ Complex.exp (2 * Real.pi * Complex.I * k / N) := by
  rfl

@[simp]
theorem cyclicEigMatrix_apply (N : ℕ) (i j : Fin N) :
    cyclicEigMatrix N i j =
      if i = j then Complex.exp (2 * Real.pi * Complex.I * i / N) else 0 := by
  simp [cyclicEigMatrix_def, Matrix.diagonal_apply]

end ClassicalDSP

/-! ### Section II.A & Appendix: Cayley Digraphs, Dependency Lists, Pseudo-Permutations -/

section Extensions

/-- The Cayley digraph `Cay(ℤ_N, Γ)` on `Fin N` with connection set `Γ : Set (ZMod N)`,
implemented via the canonical `Digraph.cayley (Multiplicative (ZMod N))` shifted along
the canonical map `Fin N → ZMod N`. -/
def cayleyDigraphZMod (N : ℕ) (Γ : Set (ZMod N)) : Digraph (Fin N) where
  Adj u v :=
    (Digraph.cayley (Multiplicative (ZMod N)) (Multiplicative.ofAdd '' Γ)).Adj
      (Multiplicative.ofAdd (u : ZMod N)) (Multiplicative.ofAdd (v : ZMod N))

lemma cayleyDigraphZMod_def (N : ℕ) (Γ : Set (ZMod N)) :
    cayleyDigraphZMod N Γ =
      ⟨fun u v : Fin N ↦
        (Digraph.cayley (Multiplicative (ZMod N)) (Multiplicative.ofAdd '' Γ)).Adj
          (Multiplicative.ofAdd (u : ZMod N)) (Multiplicative.ofAdd (v : ZMod N))⟩ := by
  rfl

@[simp]
theorem cayleyDigraphZMod_adj (N : ℕ) (Γ : Set (ZMod N)) (u v : Fin N) :
    (cayleyDigraphZMod N Γ).Adj u v ↔ ((v : ZMod N) - (u : ZMod N)) ∈ Γ := by
  change (Digraph.cayley (Multiplicative (ZMod N)) (Multiplicative.ofAdd '' Γ)).Adj
      (Multiplicative.ofAdd (u : ZMod N)) (Multiplicative.ofAdd (v : ZMod N)) ↔
    ((v : ZMod N) - (u : ZMod N)) ∈ Γ
  rw [Digraph.cayley_adj, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  simp only [Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-- Complex adjacency matrix `A_Γ` of `Cay(ℤ_N, Γ)`. -/
noncomputable def cayleyAdjMatrix (N : ℕ) (Γ : Finset (ZMod N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (cayleyDigraphZMod N (Γ : Set (ZMod N))).adjMatrix ℂ

lemma cayleyAdjMatrix_def (N : ℕ) (Γ : Finset (ZMod N)) :
    cayleyAdjMatrix N Γ = (cayleyDigraphZMod N (Γ : Set (ZMod N))).adjMatrix ℂ := by
  rfl

@[simp]
theorem cayleyAdjMatrix_apply (N : ℕ) (Γ : Finset (ZMod N)) (u v : Fin N) :
    cayleyAdjMatrix N Γ u v = if ((v : ZMod N) - (u : ZMod N)) ∈ Γ then 1 else 0 := by
  classical
  rw [cayleyAdjMatrix_def, Digraph.adjMatrix_apply]
  simp

/-- Eigenvalue diagonal matrix `D_Γ = ∑ g ∈ Γ, D^{g.val}` for `Cay(ℤ_N, Γ)`. -/
noncomputable def cayleyEigMatrix (N : ℕ) (Γ : Finset (ZMod N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ g ∈ Γ, (cyclicEigMatrix N) ^ g.val

lemma cayleyEigMatrix_def (N : ℕ) (Γ : Finset (ZMod N)) :
    cayleyEigMatrix N Γ = ∑ g ∈ Γ, (cyclicEigMatrix N) ^ g.val := by
  rfl

@[simp]
theorem cayleyEigMatrix_apply (N : ℕ) (Γ : Finset (ZMod N)) (k l : Fin N) :
    cayleyEigMatrix N Γ k l =
      if k = l then ∑ g ∈ Γ, (Complex.exp (2 * Real.pi * Complex.I * k / N)) ^ g.val else 0 := by
  classical
  rw [cayleyEigMatrix_def, Matrix.sum_apply]
  split_ifs with hkl
  · subst hkl
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [cyclicEigMatrix_def, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
    rfl
  · refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [cyclicEigMatrix_def, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hkl]

section DepLists

variable {N : ℕ} {K : Type*} [Field K]

/-- A row dependency list `R` (`\label{Edge}`, L310) of an `N × N` matrix `A` is a subset of rows
of cardinality `g = N - A.rank` whose removal preserves the rank of `A`. -/
def IsRowDepList (A : Matrix (Fin N) (Fin N) K) (R : Finset (Fin N)) : Prop :=
  R.card = N - A.rank ∧ (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) id).rank = A.rank

lemma isRowDepList_def (A : Matrix (Fin N) (Fin N) K) (R : Finset (Fin N)) :
    IsRowDepList A R =
      (R.card = N - A.rank ∧
        (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) id).rank = A.rank) := by
  rfl

@[simp]
theorem isRowDepList_iff {A : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N)} :
    IsRowDepList A R ↔
      R.card = N - A.rank ∧
        (A.submatrix (fun i : ↥(Rᶜ : Finset (Fin N)) ↦ i.1) id).rank = A.rank :=
  Iff.rfl

/-- A column dependency list `C` (`\label{Edge}`, L310) of an `N × N` matrix `A` is a subset of
columns of cardinality `g = N - A.rank` whose removal preserves the rank of `A`. -/
def IsColDepList (A : Matrix (Fin N) (Fin N) K) (C : Finset (Fin N)) : Prop :=
  C.card = N - A.rank ∧ (A.submatrix id (fun j : ↥(Cᶜ : Finset (Fin N)) ↦ j.1)).rank = A.rank

lemma isColDepList_def (A : Matrix (Fin N) (Fin N) K) (C : Finset (Fin N)) :
    IsColDepList A C =
      (C.card = N - A.rank ∧
        (A.submatrix id (fun j : ↥(Cᶜ : Finset (Fin N)) ↦ j.1)).rank = A.rank) := by
  rfl

@[simp]
theorem isColDepList_iff {A : Matrix (Fin N) (Fin N) K} {C : Finset (Fin N)} :
    IsColDepList A C ↔
      C.card = N - A.rank ∧
        (A.submatrix id (fun j : ↥(Cᶜ : Finset (Fin N)) ↦ j.1)).rank = A.rank :=
  Iff.rfl

/-- A pseudo-permutation matrix `Q` corresponding to `(R, C)` (`\label{Edge}`, L311) satisfies
`R.card = C.card`, has `{0, 1}` entries supported on `R × C`, and has a unique `1` in each row
`i ∈ R` and each column `j ∈ C` (so `Q` encodes a unique bijection `R ≃ C` and has rank
`R.card`). -/
def IsPseudoPermutation (R C : Finset (Fin N)) (Q : Matrix (Fin N) (Fin N) K) : Prop :=
  R.card = C.card ∧
    (∀ i j : Fin N, Q i j = 0 ∨ Q i j = 1) ∧
    (∀ i j : Fin N, Q i j ≠ 0 → i ∈ R ∧ j ∈ C) ∧
    (∀ i ∈ R, ∃! j : Fin N, Q i j = 1) ∧
    (∀ j ∈ C, ∃! i : Fin N, Q i j = 1)

lemma isPseudoPermutation_def (R C : Finset (Fin N)) (Q : Matrix (Fin N) (Fin N) K) :
    IsPseudoPermutation R C Q =
      (R.card = C.card ∧
        (∀ i j : Fin N, Q i j = 0 ∨ Q i j = 1) ∧
        (∀ i j : Fin N, Q i j ≠ 0 → i ∈ R ∧ j ∈ C) ∧
        (∀ i ∈ R, ∃! j : Fin N, Q i j = 1) ∧
        (∀ j ∈ C, ∃! i : Fin N, Q i j = 1)) := by
  rfl

@[simp]
theorem isPseudoPermutation_iff {R C : Finset (Fin N)} {Q : Matrix (Fin N) (Fin N) K} :
    IsPseudoPermutation R C Q ↔
      R.card = C.card ∧
        (∀ i j : Fin N, Q i j = 0 ∨ Q i j = 1) ∧
        (∀ i j : Fin N, Q i j ≠ 0 → i ∈ R ∧ j ∈ C) ∧
        (∀ i ∈ R, ∃! j : Fin N, Q i j = 1) ∧
        (∀ j ∈ C, ∃! i : Fin N, Q i j = 1) :=
  Iff.rfl

/-- Canonical pseudo-permutation matrix induced by a bijection `e : R ≃ C` between a row subset
`R` and column subset `C` of `Fin N`. -/
def pseudoPermMatrix (K : Type*) [Zero K] [One K] {N : ℕ} {R C : Finset (Fin N)} (e : R ≃ C) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦
    if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then 1 else 0 else 0

lemma pseudoPermMatrix_def (K : Type*) [Zero K] [One K] {N : ℕ} {R C : Finset (Fin N)}
    (e : R ≃ C) :
    pseudoPermMatrix K e =
      Matrix.of fun i j ↦
        if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then 1 else 0 else 0 := by
  rfl

@[simp]
theorem pseudoPermMatrix_apply (K : Type*) [Zero K] [One K] {N : ℕ} {R C : Finset (Fin N)}
    (e : R ≃ C) (i j : Fin N) :
    pseudoPermMatrix K e i j =
      if hi : i ∈ R then if (e ⟨i, hi⟩).1 = j then 1 else 0 else 0 := by
  rfl

/-- Total count of non-singular extension constructions (`\label{total}`, Eq. (382)):
`Total_Inv(G) = β_Dep_Col * β_Dep_Row * g!`. -/
noncomputable def TotalInvCount (G : Digraph (Fin N)) : ℕ := by
  classical
  exact
    (Finset.univ.filter (IsColDepList (G.adjMatrix ℂ))).card *
      (Finset.univ.filter (IsRowDepList (G.adjMatrix ℂ))).card *
      Nat.factorial (N - (G.adjMatrix ℂ).rank)

lemma TotalInvCount_def (G : Digraph (Fin N)) :
    TotalInvCount G =
      by classical
        exact (Finset.univ.filter (IsColDepList (G.adjMatrix ℂ))).card *
          (Finset.univ.filter (IsRowDepList (G.adjMatrix ℂ))).card *
          Nat.factorial (N - (G.adjMatrix ℂ).rank) := by
  rfl

end DepLists

section DigraphExtensions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A non-singular extension `G_e` of `G` (Definition at L368–370) is a non-singular digraph
containing `G` as a directed subgraph (`G ≤ G_e`). -/
def IsNonsingularExtension (G G_e : Digraph V) : Prop :=
  G ≤ G_e ∧ IsNonsingularDigraph G_e

lemma isNonsingularExtension_def (G G_e : Digraph V) :
    IsNonsingularExtension G G_e = (G ≤ G_e ∧ IsNonsingularDigraph G_e) := by
  rfl

@[simp]
theorem isNonsingularExtension_iff {G G_e : Digraph V} :
    IsNonsingularExtension G G_e ↔ G ≤ G_e ∧ IsNonsingularDigraph G_e :=
  Iff.rfl

/-- An admissible extension `G_e` of `G` (Definition at L368–370) is an admissible digraph
containing `G` as a directed subgraph (`G ≤ G_e`). -/
def IsAdmissibleExtension (G G_e : Digraph V) : Prop :=
  G ≤ G_e ∧ IsAdmissibleDigraph G_e

lemma isAdmissibleExtension_def (G G_e : Digraph V) :
    IsAdmissibleExtension G G_e = (G ≤ G_e ∧ IsAdmissibleDigraph G_e) := by
  rfl

@[simp]
theorem isAdmissibleExtension_iff {G G_e : Digraph V} :
    IsAdmissibleExtension G G_e ↔ G ≤ G_e ∧ IsAdmissibleDigraph G_e :=
  Iff.rfl

end DigraphExtensions

end Extensions

/-! ### Section II.B: Spectral Error Indices `(δ_V, Δ_V)` and Weighted Cyclic Shifts -/

section SpectralPerturbation

/-- Matrix eigenvector-approximation discrepancy `Δ_V = ‖Q * V‖`. -/
noncomputable def spectralErrorDelta {V : Type*} [Fintype V] [DecidableEq V]
    (Q Vmat : Matrix V V ℂ) : ℝ :=
  ‖Q * Vmat‖

lemma spectralErrorDelta_def {V : Type*} [Fintype V] [DecidableEq V]
    (Q Vmat : Matrix V V ℂ) :
    spectralErrorDelta Q Vmat = ‖Q * Vmat‖ := by
  rfl

/-- Column-wise maximum eigenvector-approximation discrepancy
`δ_V = max_k ‖Q *ᵥ (V.col k)‖₂`. -/
noncomputable def spectralErrorSmallDelta {V : Type*} [Fintype V]
    (Q Vmat : Matrix V V ℂ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h fun k : V ↦ ‖WithLp.toLp 2 (Q *ᵥ Vmat.col k)‖
  else 0

lemma spectralErrorSmallDelta_def {V : Type*} [Fintype V]
    (Q Vmat : Matrix V V ℂ) :
    spectralErrorSmallDelta Q Vmat =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.sup' h fun k : V ↦ ‖WithLp.toLp 2 (Q *ᵥ Vmat.col k)‖
      else 0 := by
  rfl

@[simp]
theorem spectralErrorSmallDelta_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (Q Vmat : Matrix V V ℂ) :
    spectralErrorSmallDelta Q Vmat =
      Finset.univ.sup' Finset.univ_nonempty fun k : V ↦ ‖WithLp.toLp 2 (Q *ᵥ Vmat.col k)‖ := by
  simp [spectralErrorSmallDelta_def]

/-- Weighted cyclic backward shift matrix `C_w` (`\label{ex10}`, Eq. (490)): `S` plus weight `w`
in entry `(N - 1, 0)`. -/
noncomputable def weightedCyclicMatrix (N : ℕ) (w : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  lineShiftMatrix N + Matrix.of fun i j : Fin N ↦
    if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then w else 0

lemma weightedCyclicMatrix_def (N : ℕ) (w : ℂ) :
    weightedCyclicMatrix N w =
      lineShiftMatrix N + Matrix.of fun i j : Fin N ↦
        if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then w else 0 := by
  rfl

@[simp]
theorem weightedCyclicMatrix_apply (N : ℕ) (w : ℂ) (i j : Fin N) :
    weightedCyclicMatrix N w i j =
      (if (j : ℕ) = (i : ℕ) + 1 then (1 : ℂ) else 0) +
        (if (i : ℕ) = N - 1 ∧ (j : ℕ) = 0 then w else 0) := by
  simp [weightedCyclicMatrix_def]

/-- Eigenvalue `λ_k(w) = w^(1/N) * exp(2πi * k / N)` of `C_w` for `w > 0`. -/
noncomputable def weightedCyclicEigVal (N : ℕ) (w : ℝ) (k : Fin N) : ℂ :=
  ((w ^ ((1 : ℝ) / N) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k / N)

lemma weightedCyclicEigVal_def (N : ℕ) (w : ℝ) (k : Fin N) :
    weightedCyclicEigVal N w k =
      ((w ^ ((1 : ℝ) / N) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k / N) := by
  rfl

/-- Diagonal weight matrix `E_w = diag(1, w^(1/N), ..., w^((N-1)/N))`. -/
noncomputable def weightedCyclicWeightDiag (N : ℕ) (w : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun r : Fin N ↦ ((w ^ ((r : ℝ) / N) : ℝ) : ℂ)

lemma weightedCyclicWeightDiag_def (N : ℕ) (w : ℝ) :
    weightedCyclicWeightDiag N w =
      Matrix.diagonal fun r : Fin N ↦ ((w ^ ((r : ℝ) / N) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem weightedCyclicWeightDiag_apply (N : ℕ) (w : ℝ) (r s : Fin N) :
    weightedCyclicWeightDiag N w r s =
      if r = s then ((w ^ ((r : ℝ) / N) : ℝ) : ℂ) else 0 := by
  simp [weightedCyclicWeightDiag_def, Matrix.diagonal_apply]

/-- Right-eigenvector basis matrix `V_w = (1/√N) * [λ_k(w)^r]_{r,k}`. -/
noncomputable def weightedCyclicEigVecMatrix (N : ℕ) (w : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r k : Fin N ↦ ((Real.sqrt N : ℂ)⁻¹) * (weightedCyclicEigVal N w k) ^ (r : ℕ)

lemma weightedCyclicEigVecMatrix_def (N : ℕ) (w : ℝ) :
    weightedCyclicEigVecMatrix N w =
      Matrix.of fun r k : Fin N ↦
        ((Real.sqrt N : ℂ)⁻¹) * (weightedCyclicEigVal N w k) ^ (r : ℕ) := by
  rfl

@[simp]
theorem weightedCyclicEigVecMatrix_apply (N : ℕ) (w : ℝ) (r k : Fin N) :
    weightedCyclicEigVecMatrix N w r k =
      ((Real.sqrt N : ℂ)⁻¹) * (weightedCyclicEigVal N w k) ^ (r : ℕ) := by
  rfl

/-- Eigenvalue diagonal matrix `D_w = diag(λ_0(w), ..., λ_{N-1}(w))`. -/
noncomputable def weightedCyclicEigMatrix (N : ℕ) (w : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (weightedCyclicEigVal N w)

lemma weightedCyclicEigMatrix_def (N : ℕ) (w : ℝ) :
    weightedCyclicEigMatrix N w = Matrix.diagonal (weightedCyclicEigVal N w) := by
  rfl

end SpectralPerturbation

/-! ### Section II.C: DSP Cyclic Convolution and Digraph Convolution Products -/

section ConvolutionProduct

/-- Normalized classical DSP cyclic convolution `(x * y)[n] = (1/√N) ∑_m x[m] y[n - m]`
(Eq. (547)). -/
noncomputable def dspCyclicConv {N : ℕ} (x y : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ ((Real.sqrt N : ℂ)⁻¹) * ∑ m : Fin N, x m * y (n - m)

lemma dspCyclicConv_def {N : ℕ} (x y : Fin N → ℂ) :
    dspCyclicConv x y = fun n ↦ ((Real.sqrt N : ℂ)⁻¹) * ∑ m : Fin N, x m * y (n - m) := by
  rfl

@[simp]
theorem dspCyclicConv_apply {N : ℕ} (x y : Fin N → ℂ) (n : Fin N) :
    dspCyclicConv x y n = ((Real.sqrt N : ℂ)⁻¹) * ∑ m : Fin N, x m * y (n - m) := by
  rfl

/-- A binary operation `ostar` on complex signals on `V` is a convolution product for adjacency
matrix `A` and GFT matrix `F` (Definition at L556–570) if:
1. `F *ᵥ (ostar x y) = (F *ᵥ x) * (F *ᵥ y)` (convolution theorem), and
2. for every polynomial `h`, there exists `s` such that `(aeval A h) *ᵥ x = ostar s x`
   for all `x`. -/
def IsConvolutionProduct {V : Type*} [Fintype V] [DecidableEq V]
    (A F : Matrix V V ℂ) (ostar : (V → ℂ) → (V → ℂ) → (V → ℂ)) : Prop :=
  (∀ x y : V → ℂ, F *ᵥ ostar x y = (F *ᵥ x) * (F *ᵥ y)) ∧
    (∀ h : Polynomial ℂ, ∃ s : V → ℂ, ∀ x : V → ℂ, systemMatrix A h *ᵥ x = ostar s x)

lemma isConvolutionProduct_def {V : Type*} [Fintype V] [DecidableEq V]
    (A F : Matrix V V ℂ) (ostar : (V → ℂ) → (V → ℂ) → (V → ℂ)) :
    IsConvolutionProduct A F ostar =
      ((∀ x y : V → ℂ, F *ᵥ ostar x y = (F *ᵥ x) * (F *ᵥ y)) ∧
        (∀ h : Polynomial ℂ, ∃ s : V → ℂ, ∀ x : V → ℂ, systemMatrix A h *ᵥ x = ostar s x)) := by
  rfl

@[simp]
theorem isConvolutionProduct_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A F : Matrix V V ℂ} {ostar : (V → ℂ) → (V → ℂ) → (V → ℂ)} :
    IsConvolutionProduct A F ostar ↔
      (∀ x y : V → ℂ, F *ᵥ ostar x y = (F *ᵥ x) * (F *ᵥ y)) ∧
        (∀ h : Polynomial ℂ, ∃ s : V → ℂ, ∀ x : V → ℂ, systemMatrix A h *ᵥ x = ostar s x) :=
  Iff.rfl

/-- Standard unit impulse signal `δ[m]` on `Fin N` (`1` at `m` and `0` elsewhere). -/
def impulseSignal (N : ℕ) (m : Fin N) : Fin N → ℂ :=
  Pi.single m (1 : ℂ)

lemma impulseSignal_def (N : ℕ) (m : Fin N) :
    impulseSignal N m = Pi.single m (1 : ℂ) := by
  rfl

@[simp]
theorem impulseSignal_apply (N : ℕ) (m k : Fin N) :
    impulseSignal N m k = if k = m then 1 else 0 := by
  simp [impulseSignal_def, Pi.single_apply]

end ConvolutionProduct

end Papers.arxiv_2407_19934

end
