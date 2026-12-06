module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2404_03761.WeightedCSCore

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Basis and Gram-Matrix Equivalence for Hilbert-Valued Weighted Square-Root LASSO

This module formalizes Remark `\label{basis-practical-soln}` (`\label{min-equiv}`) from
Adcock, Brugiapaglia, Dexter, and Moraga (`arXiv:2404.03761v1`, Section 6.5):

1. **Gram-matrix basis reformulation**:
   - `gramWeightedL21Norm` and `basisLassoObj` express the Hilbert-valued weighted $\ell^1$ penalty
     and weighted square-root LASSO objective in coordinates with respect to any finite basis `φ`
     of `V_h` and its Gram matrix `G = Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))`.
   - `isGammaMinimizer_expandInBasis_iff` proves the exact equivalence of `γ`-minimizers for any
     `φ : Module.Basis (Fin K) ℝ V_h`.
2. **Orthonormal specialization**:
   - `isGammaMinimizer_expandInBasis_iff_of_orthonormal` recovers the literal Euclidean mixed
     $\ell^{2,1}_w$ formulation when `Orthonormal ℝ (fun k ↦ (φ k : V))`.
3. **Counterexample to literal `\label{min-equiv}` for non-orthonormal bases**:
   - `literal_min_equiv_nonorthonormal_counterexample` refutes the literal un-Gram-weighted penalty
     $\sum_j w_j \sqrt{\sum_k Z_{jk}^2}$ in `\label{min-equiv}` on `EuclideanSpace ℝ (Fin 2)`
     with basis `φ 0 = !₂[2, 0]`, `φ 1 = !₂[0, 1]` (`G = diag(4, 1)`), proving under standard
     Lean axioms that `Z_* = !![1 / 2, 0]` is an exact `0`-minimizer of the literal problem while
     its basis expansion is not a `0`-minimizer of `weightedSqrtLassoObj`.
-/

public section

namespace Papers.arxiv_2404_03761

private lemma matActHilbert_eq_sum {ι J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Matrix ι J ℝ) (z : J → V) (i : ι) :
    matActHilbert A z i = ∑ j, A i j • z j := by rfl

private lemma hilbertL2Norm_eq_sqrt {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (z : J → V) : hilbertL2Norm z = Real.sqrt (∑ j, ‖z j‖ ^ 2) := by rfl

private lemma hilbertWeightedL1Norm_eq_sum {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (w : J → ℝ) (z : J → V) : hilbertWeightedL1Norm w z = ∑ j, w j * ‖z j‖ := by rfl

private lemma weightedSqrtLassoObj_eq {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) :
    weightedSqrtLassoObj w lam A f z =
      lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f) := by rfl

private lemma expandInBasis_eq_sum {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (j : J) :
    expandInBasis φ Z j = ∑ k, Z j k • φ k := by rfl

/-! ### 1. Gram-weighted objective and general basis equivalence -/

section BasisEquivalence

/-- Gram-weighted mixed $\ell^{2,1}_w$ norm
$\|Z\|_{2,1,w;G} = \sum_{j \in J} w_j \sqrt{\sum_{a,b} Z_{ja} G_{ab} Z_{jb}}$ of a coefficient
matrix `Z : Matrix J (Fin K) ℝ` with respect to a Gram matrix `G : Matrix (Fin K) (Fin K) ℝ`. -/
noncomputable def gramWeightedL21Norm {J : Type*} [Fintype J] {K : ℕ}
    (w : J → ℝ) (G : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) : ℝ :=
  ∑ j, w j * Real.sqrt (∑ a, ∑ b, Z j a * G a b * Z j b)

theorem gramWeightedL21Norm_def {J : Type*} [Fintype J] {K : ℕ}
    (w : J → ℝ) (G : Matrix (Fin K) (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) :
    gramWeightedL21Norm w G Z = ∑ j, w j * Real.sqrt (∑ a, ∑ b, Z j a * G a b * Z j b) := by
  rfl

/-- Gram-repaired basis-coordinate weighted square-root LASSO objective
$\lambda \|Z\|_{2,1,w;G} + \|(A Z - F) G^{1/2}\|_F$. -/
noncomputable def basisLassoObj {ι J : Type*} [Fintype ι] [Fintype J] {K : ℕ}
    (lam : ℝ) (w : J → ℝ) (A : Matrix ι J ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (F : Matrix ι (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) : ℝ :=
  lam * gramWeightedL21Norm w G Z +
    Real.sqrt (∑ i, ∑ a, ∑ b, (A * Z - F) i a * G a b * (A * Z - F) i b)

theorem basisLassoObj_def {ι J : Type*} [Fintype ι] [Fintype J] {K : ℕ}
    (lam : ℝ) (w : J → ℝ) (A : Matrix ι J ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (F : Matrix ι (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) :
    basisLassoObj lam w A G F Z =
      lam * gramWeightedL21Norm w G Z +
        Real.sqrt (∑ i, ∑ a, ∑ b, (A * Z - F) i a * G a b * (A * Z - F) i b) := by
  rfl

/-- Literal coordinate objective printed in `\label{min-equiv}`:
$\lambda \sum_j w_j \sqrt{\sum_k Z_{jk}^2} +$
$\sqrt{\sum_{i,a,b} (AZ - F)_{ia} G_{ab} (AZ - F)_{ib}}$,
which omits the Gram matrix `G` inside the $\ell^{2,1}_w$ penalty. -/
noncomputable def literalBasisLassoObj {ι J : Type*} [Fintype ι] [Fintype J] {K : ℕ}
    (lam : ℝ) (w : J → ℝ) (A : Matrix ι J ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (F : Matrix ι (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) : ℝ :=
  lam * (∑ j, w j * Real.sqrt (∑ k, (Z j k) ^ 2)) +
    Real.sqrt (∑ i, ∑ a, ∑ b, (A * Z - F) i a * G a b * (A * Z - F) i b)

theorem literalBasisLassoObj_def {ι J : Type*} [Fintype ι] [Fintype J] {K : ℕ}
    (lam : ℝ) (w : J → ℝ) (A : Matrix ι J ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (F : Matrix ι (Fin K) ℝ) (Z : Matrix J (Fin K) ℝ) :
    literalBasisLassoObj lam w A G F Z =
      lam * (∑ j, w j * Real.sqrt (∑ k, (Z j k) ^ 2)) +
        Real.sqrt (∑ i, ∑ a, ∑ b, (A * Z - F) i a * G a b * (A * Z - F) i b) := by
  rfl

/-- Every expansion `expandInBasis (fun k ↦ (φ k : V)) Z j` of a coefficient matrix in a basis
`φ` of a subspace `V_h` lies in `V_h`. -/
theorem expandInBasis_mem {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} {V_h : Submodule ℝ V} (φ : Module.Basis (Fin K) ℝ V_h)
    (Z : Matrix J (Fin K) ℝ) (j : J) :
    expandInBasis (fun k ↦ (φ k : V)) Z j ∈ V_h := by
  rw [expandInBasis_eq_sum]
  exact V_h.sum_mem fun k _ ↦ V_h.smul_mem (Z j k) (φ k).2

/-- Surjectivity of `expandInBasis` onto `V_h`-valued vectors for any basis `φ` of `V_h`. -/
theorem exists_expandInBasis_of_mem {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} {V_h : Submodule ℝ V} (φ : Module.Basis (Fin K) ℝ V_h)
    {z : J → V} (hz : ∀ j, z j ∈ V_h) :
    ∃ Z : Matrix J (Fin K) ℝ, expandInBasis (fun k ↦ (φ k : V)) Z = z := by
  refine ⟨Matrix.of (fun j k ↦ φ.repr ⟨z j, hz j⟩ k), funext fun j ↦ ?_⟩
  rw [expandInBasis_eq_sum]
  calc
    ∑ k, (Matrix.of (fun j k ↦ φ.repr ⟨z j, hz j⟩ k)) j k • (φ k : V)
        = ((∑ k, φ.repr ⟨z j, hz j⟩ k • φ k : V_h) : V) := by
          simp only [Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul]
    _ = z j := congrArg Subtype.val (φ.sum_repr ⟨z j, hz j⟩)

/-- Exact expression of the Hilbert weighted $\ell^1$ norm of a basis expansion via
`gramWeightedL21Norm` and `Matrix.gramMatrix`. -/
theorem hilbertWeightedL1Norm_expandInBasis {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : ℕ} (w : J → ℝ) (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) :
    hilbertWeightedL1Norm w (expandInBasis φ Z) =
      gramWeightedL21Norm w (Matrix.gramMatrix (𝕜 := ℝ) φ) Z := by
  rw [hilbertWeightedL1Norm_eq_sum, gramWeightedL21Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_expandInBasis]

/-- Exact equality between the Hilbert-space weighted square-root LASSO objective evaluated at
`expandInBasis φ Z` and the Gram-weighted coordinate objective `basisLassoObj`. -/
theorem weightedSqrtLassoObj_expandInBasis {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ} (w : J → ℝ) (lam : ℝ)
    (A : Matrix ι J ℝ) (φ : Fin K → V) {f : ι → V} {F : Matrix ι (Fin K) ℝ}
    (hf : ∀ i, f i = expandInBasis φ F i) (Z : Matrix J (Fin K) ℝ) :
    weightedSqrtLassoObj w lam A f (expandInBasis φ Z) =
      basisLassoObj lam w A (Matrix.gramMatrix (𝕜 := ℝ) φ) F Z := by
  have hf_eq : f = expandInBasis φ F := funext hf
  rw [weightedSqrtLassoObj_eq, basisLassoObj_def, hilbertWeightedL1Norm_expandInBasis, hf_eq,
    ← Real.sqrt_sq (hilbertL2Norm_nonneg _), hilbertL2Norm_sq_matActHilbert_sub_expandInBasis]

/-- **Repaired `\label{min-equiv}` (`isGammaMinimizer_expandInBasis_iff`)**:
For any basis `φ : Module.Basis (Fin K) ℝ V_h`, data `f i = expandInBasis (fun k ↦ (φ k : V)) F i`,
and Gram matrix `G = Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))`, `expandInBasis` of `Z` is
a `γ`-minimizer of `weightedSqrtLassoObj w lam A f` over `V_h` if and only if `Z` is a
`γ`-minimizer of `basisLassoObj lam w A G F` over `Matrix J (Fin K) ℝ`. -/
theorem isGammaMinimizer_expandInBasis_iff {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ} {V_h : Submodule ℝ V}
    (φ : Module.Basis (Fin K) ℝ V_h) (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    {f : ι → V} {F : Matrix ι (Fin K) ℝ}
    (hf : ∀ i, f i = expandInBasis (fun k ↦ (φ k : V)) F i)
    (γ : ℝ) (Z : Matrix J (Fin K) ℝ) :
    IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) γ
        (expandInBasis (fun k ↦ (φ k : V)) Z) ↔
      ∀ Z' : Matrix J (Fin K) ℝ,
        basisLassoObj lam w A (Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))) F Z ≤
          basisLassoObj lam w A (Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))) F Z' + γ := by
  constructor
  · intro hmin Z'
    have hle := hmin.2 (expandInBasis (fun k ↦ (φ k : V)) Z') (expandInBasis_mem φ Z')
    simpa only [weightedSqrtLassoObj_expandInBasis w lam A _ hf] using hle
  · intro hmat
    refine ⟨expandInBasis_mem φ Z, fun z hz ↦ ?_⟩
    obtain ⟨Z', rfl⟩ := exists_expandInBasis_of_mem φ hz
    simpa only [weightedSqrtLassoObj_expandInBasis w lam A _ hf] using hmat Z'

/-- **Orthonormal specialization of `\label{min-equiv}`**:
When `φ` is an orthonormal basis of `V_h`, `expandInBasis` of `Z` is a `γ`-minimizer of
`weightedSqrtLassoObj w lam A f` over `V_h` if and only if `Z` is a `γ`-minimizer of the literal
Euclidean $\ell^{2,1}_w$ + Frobenius square-root LASSO objective. -/
theorem isGammaMinimizer_expandInBasis_iff_of_orthonormal {ι J V : Type*} [Fintype ι]
    [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : ℕ} {V_h : Submodule ℝ V}
    (φ : Module.Basis (Fin K) ℝ V_h) (hφ : Orthonormal ℝ (fun k ↦ (φ k : V)))
    (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ) {f : ι → V} {F : Matrix ι (Fin K) ℝ}
    (hf : ∀ i, f i = expandInBasis (fun k ↦ (φ k : V)) F i)
    (γ : ℝ) (Z : Matrix J (Fin K) ℝ) :
    IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) γ
        (expandInBasis (fun k ↦ (φ k : V)) Z) ↔
      ∀ Z' : Matrix J (Fin K) ℝ,
        lam * (∑ j, w j * Real.sqrt (∑ k, (Z j k) ^ 2)) +
            Real.sqrt (∑ i, ∑ k, ((A * Z - F) i k) ^ 2) ≤
          lam * (∑ j, w j * Real.sqrt (∑ k, (Z' j k) ^ 2)) +
            Real.sqrt (∑ i, ∑ k, ((A * Z' - F) i k) ^ 2) + γ := by
  have heq : ∀ M : Matrix J (Fin K) ℝ,
      basisLassoObj lam w A (Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))) F M =
        lam * (∑ j, w j * Real.sqrt (∑ k, (M j k) ^ 2)) +
          Real.sqrt (∑ i, ∑ k, ((A * M - F) i k) ^ 2) := fun M ↦ by
    calc
      basisLassoObj lam w A (Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (φ k : V))) F M
          = weightedSqrtLassoObj w lam A f (expandInBasis (fun k ↦ (φ k : V)) M) :=
            (weightedSqrtLassoObj_expandInBasis w lam A (fun k ↦ (φ k : V)) hf M).symm
      _ = lam * hilbertWeightedL1Norm w (expandInBasis (fun k ↦ (φ k : V)) M) +
            Real.sqrt ((hilbertL2Norm (matActHilbert A (expandInBasis (fun k ↦ (φ k : V)) M) -
              expandInBasis (fun k ↦ (φ k : V)) F)) ^ 2) := by
            rw [weightedSqrtLassoObj_eq, funext hf, Real.sqrt_sq (hilbertL2Norm_nonneg _)]
      _ = lam * (∑ j, w j * Real.sqrt (∑ k, (M j k) ^ 2)) +
            Real.sqrt (∑ i, ∑ k, ((A * M - F) i k) ^ 2) := by
            rw [hilbertWeightedL1Norm_expandInBasis_of_orthonormal w hφ M,
              hilbertL2Norm_sq_matActHilbert_sub_of_orthonormal A hφ M F]
  simpa only [heq] using isGammaMinimizer_expandInBasis_iff φ w lam A hf γ Z

end BasisEquivalence

/-! ### 2. Counterexample refuting literal `\label{min-equiv}` for non-orthonormal bases -/

section Counterexample

private noncomputable def ceUnits : Fin 2 → ℝˣ := ![Units.mk0 2 (by norm_num), 1]

private noncomputable def ceBasis :
    Module.Basis (Fin 2) ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul ceUnits).map
    (Submodule.topEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).symm

private lemma ceFin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private lemma ceBasis_coe_apply (k i : Fin 2) :
    (ceBasis k : EuclideanSpace ℝ (Fin 2)) i =
      (ceUnits k : ℝ) * (if i = k then 1 else 0) := by
  have hk : (ceBasis k : EuclideanSpace ℝ (Fin 2)) =
      (ceUnits k : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ k := by
    change ((Submodule.topEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).symm
      (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul ceUnits) k) :
        EuclideanSpace ℝ (Fin 2)) = _
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]
    rfl
  rw [hk]
  change (ceUnits k : ℝ) * ((EuclideanSpace.basisFun (Fin 2) ℝ k : EuclideanSpace ℝ (Fin 2)) i) = _
  rw [EuclideanSpace.basisFun_apply]
  simp only [PiLp.single_apply]

private lemma ceBasis_zero : (ceBasis 0 : EuclideanSpace ℝ (Fin 2)) = !₂[2, 0] := by
  ext i; change (ceBasis 0 : EuclideanSpace ℝ (Fin 2)) i = (![2, 0] : Fin 2 → ℝ) i
  rw [ceBasis_coe_apply]
  rcases ceFin2_cases i with rfl | rfl <;> [change (2 : ℝ) * 1 = 2; change (2 : ℝ) * 0 = 0] <;>
    norm_num

private lemma ceBasis_one : (ceBasis 1 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
  ext i; change (ceBasis 1 : EuclideanSpace ℝ (Fin 2)) i = (![0, 1] : Fin 2 → ℝ) i
  rw [ceBasis_coe_apply]
  rcases ceFin2_cases i with rfl | rfl <;> [change (1 : ℝ) * 0 = 0; change (1 : ℝ) * 1 = 1] <;>
    norm_num

private lemma ceGram_eq :
    Matrix.gramMatrix (𝕜 := ℝ) (fun k ↦ (ceBasis k : EuclideanSpace ℝ (Fin 2))) =
      !![(4 : ℝ), 0; 0, 1] := by
  have h20_0 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 2 := rfl
  have h20_1 : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
  have h01_0 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := rfl
  have h01_1 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 1 := rfl
  ext a b
  rw [Matrix.gramMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  rcases ceFin2_cases a with rfl | rfl <;> rcases ceFin2_cases b with rfl | rfl <;>
    simp only [ceBasis_zero, ceBasis_one, h20_0, h20_1, h01_0, h01_1] <;> norm_num

private lemma ce_f_eq :
    expandInBasis (fun k ↦ (ceBasis k : EuclideanSpace ℝ (Fin 2))) !![(1 / 2 : ℝ), 0] =
      ![!₂[1, 0]] := by
  ext i k
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [expandInBasis_eq_sum, Fin.sum_univ_two, ceBasis_zero, ceBasis_one]
  have hF0 : !![(1 / 2 : ℝ), 0] 0 0 = 1 / 2 := rfl
  have hF1 : !![(1 / 2 : ℝ), 0] 0 1 = 0 := rfl
  rw [hF0, hF1, zero_smul, add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rcases ceFin2_cases k with rfl | rfl <;>
    [change (1 / 2 : ℝ) * 2 = 1; change (1 / 2 : ℝ) * 0 = 0] <;> norm_num

private lemma ce_litObj_eval (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G = !![(4 : ℝ), 0; 0, 1]) (Z' : Matrix (Fin 1) (Fin 2) ℝ) :
    literalBasisLassoObj (3 / 2) ![1] !![(1 : ℝ)] G !![(1 / 2 : ℝ), 0] Z' =
      (3 / 2) * Real.sqrt ((Z' 0 0) ^ 2 + (Z' 0 1) ^ 2) +
        Real.sqrt (4 * (Z' 0 0 - 1 / 2) ^ 2 + (Z' 0 1) ^ 2) := by
  rw [literalBasisLassoObj_def, hG]
  have hmul : ∀ k : Fin 2, (!![(1 : ℝ)] * Z' - !![(1 / 2 : ℝ), 0]) 0 k =
      Z' 0 k - !![(1 / 2 : ℝ), 0] 0 k := fun k ↦ by simp [Matrix.vecMul, dotProduct]
  have hsub0 : (!![(1 : ℝ)] * Z' - !![(1 / 2 : ℝ), 0]) 0 0 = Z' 0 0 - 1 / 2 := by
    simpa using hmul 0
  have hsub1 : (!![(1 : ℝ)] * Z' - !![(1 / 2 : ℝ), 0]) 0 1 = Z' 0 1 := by simpa using hmul 1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul, hsub0, hsub1]
  have hinner : (Z' 0 0 - 1 / 2) * !![(4 : ℝ), 0; 0, 1] 0 0 * (Z' 0 0 - 1 / 2) +
      (Z' 0 0 - 1 / 2) * !![(4 : ℝ), 0; 0, 1] 0 1 * Z' 0 1 +
      (Z' 0 1 * !![(4 : ℝ), 0; 0, 1] 1 0 * (Z' 0 0 - 1 / 2) +
        Z' 0 1 * !![(4 : ℝ), 0; 0, 1] 1 1 * Z' 0 1) =
      4 * (Z' 0 0 - 1 / 2) ^ 2 + (Z' 0 1) ^ 2 := by
    simp only [Matrix.of_apply, Matrix.cons_val_zero]; norm_num; ring
  rw [hinner]

private lemma ce_litObj_min (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G = !![(4 : ℝ), 0; 0, 1]) (Z' : Matrix (Fin 1) (Fin 2) ℝ) :
    (3 / 4 : ℝ) ≤ literalBasisLassoObj (3 / 2) ![1] !![(1 : ℝ)] G !![(1 / 2 : ℝ), 0] Z' := by
  rw [ce_litObj_eval G hG Z']
  set x : ℝ := Z' 0 0; set y : ℝ := Z' 0 1
  have hx_le : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs x]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hx1_le : 2 * |x - 1 / 2| ≤ Real.sqrt (4 * (x - 1 / 2) ^ 2 + y ^ 2) := by
    have hsq : (2 * (x - 1 / 2)) ^ 2 = 4 * (x - 1 / 2) ^ 2 := by ring
    rw [show (2 : ℝ) * |x - 1 / 2| = |2 * (x - 1 / 2)| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)], ← Real.sqrt_sq_eq_abs, hsq]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have htri : (1 / 2 : ℝ) ≤ |x| + |x - 1 / 2| := by
    have h1 : |(1 / 2 : ℝ)| ≤ |x| + |1 / 2 - x| := by
      simpa [add_sub_cancel] using abs_add_le x (1 / 2 - x)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm] at h1; exact h1
  linarith [abs_nonneg (x - 1 / 2)]

private lemma ce_norm_vec_one_zero (v : EuclideanSpace ℝ (Fin 2)) (hv0 : v 0 = 1)
    (hv1 : v 1 = 0) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; change (v 0) ^ 2 + (v 1) ^ 2 = 1
    rw [hv0, hv1]; norm_num
  nlinarith [norm_nonneg v]

private lemma matAct_one_fin_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : Fin 1 → V) : matActHilbert !![(1 : ℝ)] z = z := by
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [matActHilbert_eq_sum, Fin.sum_univ_one]; exact one_smul ℝ (z 0)

private lemma ce_zero_isMin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Fin 1 → V) (hf0 : ‖f 0‖ = 1) :
    IsGammaMinimizer (⊤ : Submodule ℝ V)
      (weightedSqrtLassoObj ![1] (3 / 2) !![(1 : ℝ)] f) 0 0 := by
  refine ⟨fun _ ↦ Submodule.mem_top, fun z _ ↦ ?_⟩
  rw [weightedSqrtLassoObj_eq, hilbertWeightedL1Norm_zero, mul_zero, zero_add, matActHilbert_zero,
    zero_sub, hilbertL2Norm_neg, hilbertL2Norm_eq_sqrt, weightedSqrtLassoObj_eq,
    hilbertWeightedL1Norm_eq_sum, hilbertL2Norm_eq_sqrt, add_zero, matAct_one_fin_one]
  have hsub : 1 ≤ ‖z 0‖ + ‖z 0 - f 0‖ := by
    rw [← hf0]; simpa [norm_sub_rev] using norm_add_le (z 0) (f 0 - z 0)
  have hl2_lhs : Real.sqrt (∑ i : Fin 1, ‖f i‖ ^ 2) = 1 := by
    rw [Fin.sum_univ_one, hf0, one_pow, Real.sqrt_one]
  have hl2_rhs : ‖z 0 - f 0‖ ≤ Real.sqrt (∑ i : Fin 1, ‖(z - f) i‖ ^ 2) := by
    rw [Fin.sum_univ_one, Pi.sub_apply, Real.sqrt_sq (norm_nonneg _)]
  have hl1 : ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j * ‖z j‖ = ‖z 0‖ := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
  rw [hl2_lhs, hl1]; linarith [norm_nonneg (z 0)]

/-- **Counterexample refuting literal `\label{min-equiv}` for non-orthonormal bases**:
On `V = EuclideanSpace ℝ (Fin 2)` with `V_h = ⊤`, basis `φ 0 = !₂[2, 0]`, `φ 1 = !₂[0, 1]`
(so `G = diag(4, 1) ≠ 1`), `lam = 3 / 2`, `w = ![1]`, `A = !![1]`, `F = !![1 / 2, 0]`, and
`f = expandInBasis φ F = ![!₂[1, 0]]`, the matrix `Z_* = !![1 / 2, 0]` is an exact `0`-minimizer
of the literal objective `\label{min-equiv}` (attaining value `3 / 4 < 1`), whereas
`expandInBasis φ Z_*` fails to be a `0`-minimizer of `weightedSqrtLassoObj w lam A f`
(attaining `3 / 2 > 1 = weightedSqrtLassoObj w lam A f 0`, where `expandInBasis φ 0 = 0` is an
exact `0`-minimizer). -/
theorem literal_min_equiv_nonorthonormal_counterexample :
    let V := EuclideanSpace ℝ (Fin 2)
    let V_h : Submodule ℝ V := ⊤
    let w : Fin 1 → ℝ := ![1]
    let lam : ℝ := 3 / 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let F : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 0]
    let Z_star : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 0]
    ∃ φ : Module.Basis (Fin 2) ℝ V_h,
      let φV : Fin 2 → V := fun k ↦ (φ k : V)
      let G := Matrix.gramMatrix (𝕜 := ℝ) φV
      let f := expandInBasis φV F
      φV 0 = !₂[2, 0] ∧ φV 1 = !₂[0, 1] ∧
      G = !![(4 : ℝ), 0; 0, 1] ∧ G ≠ 1 ∧
      f = ![!₂[1, 0]] ∧
      (∀ Z' : Matrix (Fin 1) (Fin 2) ℝ,
        literalBasisLassoObj lam w A G F Z_star ≤
          literalBasisLassoObj lam w A G F Z' + 0) ∧
      literalBasisLassoObj lam w A G F Z_star = 3 / 4 ∧
      literalBasisLassoObj lam w A G F 0 = 1 ∧
      weightedSqrtLassoObj w lam A f (expandInBasis φV Z_star) = 3 / 2 ∧
      weightedSqrtLassoObj w lam A f 0 = 1 ∧
      ¬ IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) 0 (expandInBasis φV Z_star) ∧
      IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) 0 (expandInBasis φV 0) := by
  intro V V_h w lam A F Z_star
  refine ⟨ceBasis, ?_⟩
  intro φV G f
  have hG : G = !![(4 : ℝ), 0; 0, 1] := ceGram_eq
  have hG_ne : G ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hG] at h00; norm_num at h00
  have hf_eq : f = ![!₂[1, 0]] := by dsimp only [f, φV, F]; exact ce_f_eq
  have hnormf0 : ‖f 0‖ = 1 := by rw [hf_eq]; exact ce_norm_vec_one_zero _ rfl rfl
  have hZstar_lit : literalBasisLassoObj lam w A G F Z_star = 3 / 4 := by
    rw [ce_litObj_eval G hG Z_star]
    have h00 : Z_star 0 0 = 1 / 2 := by simp [Z_star]
    have h01 : Z_star 0 1 = 0 := by simp [Z_star]
    rw [h00, h01, show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num),
      show 4 * (1 / 2 - 1 / 2 : ℝ) ^ 2 + 0 ^ 2 = 0 by ring, Real.sqrt_zero]
    norm_num
  have hZero_lit : literalBasisLassoObj lam w A G F 0 = 1 := by
    rw [ce_litObj_eval G hG 0]
    simp only [Matrix.zero_apply]
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by ring, Real.sqrt_zero,
      show 4 * (0 - 1 / 2 : ℝ) ^ 2 + 0 ^ 2 = 1 by ring, Real.sqrt_one]
    norm_num
  have hmin_lit : ∀ Z' : Matrix (Fin 1) (Fin 2) ℝ,
      literalBasisLassoObj lam w A G F Z_star ≤
        literalBasisLassoObj lam w A G F Z' + 0 := fun Z' ↦ by
    rw [hZstar_lit, add_zero]; exact ce_litObj_min G hG Z'
  have hobj_Zstar :
      weightedSqrtLassoObj w lam A f (expandInBasis φV Z_star) = 3 / 2 := by
    have hZeq : expandInBasis φV Z_star = f := rfl
    rw [weightedSqrtLassoObj_eq, hZeq, matAct_one_fin_one, sub_self, hilbertL2Norm_zero, add_zero,
      hilbertWeightedL1Norm_eq_sum, Fin.sum_univ_one]
    change lam * (w 0 * ‖f 0‖) = 3 / 2
    rw [hnormf0]; norm_num [lam, w]
  have hobj_zero : weightedSqrtLassoObj w lam A f (0 : Fin 1 → V) = 1 := by
    rw [weightedSqrtLassoObj_eq, hilbertWeightedL1Norm_zero, mul_zero, zero_add,
      matActHilbert_zero, zero_sub, hilbertL2Norm_neg, hilbertL2Norm_eq_sqrt, Fin.sum_univ_one,
      hnormf0, one_pow, Real.sqrt_one]
  have hnot_min :
      ¬ IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) 0 (expandInBasis φV Z_star) := by
    intro h
    have hle := h.2 0 (fun _ ↦ Submodule.mem_top)
    rw [hobj_Zstar, hobj_zero] at hle; norm_num at hle
  have hexp0 : expandInBasis φV (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by
    ext i k; rw [expandInBasis_eq_sum]; simp
  have hmin_zero :
      IsGammaMinimizer V_h (weightedSqrtLassoObj w lam A f) 0 (expandInBasis φV 0) := by
    rw [hexp0]; exact ce_zero_isMin f hnormf0
  exact ⟨ceBasis_zero, ceBasis_one, hG, hG_ne, hf_eq, hmin_lit, hZstar_lit, hZero_lit,
    hobj_Zstar, hobj_zero, hnot_min, hmin_zero⟩

end Counterexample

end Papers.arxiv_2404_03761
