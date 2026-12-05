module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Topology.UniformSpace.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fuzzy Geometries and Real Spectral Triples

This module formalizes the KO-dimension sign conventions, Hilbert–Schmidt tensor-product carrier
`M_N(ℂ) ⊗_ℂ V ≃ Matrix (Fin N) (Fin N) V`, irreducible signature `(p, q)` Clifford modules,
general and even fuzzy geometries, their canonical bridges to `TauCeti.SpectralTriple` and
`TauCeti.EvenSpectralTriple`, and the `(0, 1)` fuzzy geometry construction from Section 2.1 of
Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.05056».koEps`, `koEpsPrime`, `koEpsDoublePrime`, `koSigns`,
  `koProductMod8`, `EvenRealStructure` — KO-dimension sign table (`Table 1`) and real structures
  on even spectral triples.
* `Papers.«arxiv-2405.05056».instFrobeniusNormedAddCommGroup`,
  `instFrobeniusInnerProductSpace`, `matTensor`, `matTensorEquiv`, `matLeftMulCLM`,
  `matRightMulCLM`, `matLeftMulStarAlgHom`, `matLeftMulRep`, `entrywiseCLM`, `conjℂ`,
  `matTensorConj`, `antiunitaryConjCLM_matLeftMulRep_star` — Frobenius Hilbert space structure on
  `Matrix (Fin N) (Fin N) V`, left/right matrix actions, entrywise Clifford operators, and
  antiunitary conjugation.
* `Papers.«arxiv-2405.05056».cliffordSign`, `cliffordQuadForm`, `CliffordModule`,
  `EvenCliffordModule`, `FuzzyGeometry`, `EvenFuzzyGeometry`,
  `FuzzyGeometry.toSpectralTriple`, `FuzzyGeometry.toRealStructure`,
  `EvenFuzzyGeometry.toEvenSpectralTriple`, `EvenFuzzyGeometry.toEvenRealStructure` —
  irreducible Clifford modules and fuzzy geometries as finite-dimensional real spectral triples.
* `Papers.«arxiv-2405.05056».fuzzyDiracOp`, `cliffordModule01`, `fuzzyGeometry01` — the
  signature `(0, 1)` fuzzy geometry `(M_N(ℂ), M_N(ℂ), [H, ·]; ·ᴴ)`.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2405_05056

/-! ### 1. KO-dimension sign table and even real structures (`Table 1`, lines 146–176) -/

/-- Sign `ε ∈ {1, -1}` (`J² = ε`) associated with KO-dimension `s : ZMod 8`. -/
@[expose] def koEps (s : ZMod 8) : ℤ := match s.val with | 0 | 1 | 6 | 7 => 1 | _ => -1
/-- Sign `ε' ∈ {1, -1}` (`JD = ε' DJ`) associated with KO-dimension `s : ZMod 8`. -/
@[expose] def koEpsPrime (s : ZMod 8) : ℤ := match s.val with | 1 | 5 => -1 | _ => 1
/-- Sign `ε'' ∈ {1, -1}` (`JΓ = ε'' ΓJ`) associated with KO-dimension `s : ZMod 8`. -/
@[expose] def koEpsDoublePrime (s : ZMod 8) : ℤ := match s.val with | 2 | 6 => -1 | _ => 1
/-- The triple `(ε, ε', ε'')` of KO-dimension signs for `s : ZMod 8`. -/
@[expose] def koSigns (s : ZMod 8) : ℤ × ℤ × ℤ := (koEps s, koEpsPrime s, koEpsDoublePrime s)
/-- Definitional expansion of `koSigns s`. -/
theorem koSigns_def (s : ZMod 8) : koSigns s = (koEps s, koEpsPrime s, koEpsDoublePrime s) := rfl

/-- KO-dimension `0` has signs `(1, 1, 1)`. -/
@[simp] theorem koSigns_zero : koSigns 0 = (1, 1, 1) := by decide
/-- KO-dimension `1` has signs `(1, -1, 1)`. -/
@[simp] theorem koSigns_one : koSigns 1 = (1, -1, 1) := by decide
/-- KO-dimension `2` has signs `(-1, 1, -1)`. -/
@[simp] theorem koSigns_two : koSigns 2 = (-1, 1, -1) := by decide
/-- KO-dimension `3` has signs `(-1, 1, 1)`. -/
@[simp] theorem koSigns_three : koSigns 3 = (-1, 1, 1) := by decide
/-- KO-dimension `4` has signs `(-1, 1, 1)`. -/
@[simp] theorem koSigns_four : koSigns 4 = (-1, 1, 1) := by decide
/-- KO-dimension `5` has signs `(-1, -1, 1)`. -/
@[simp] theorem koSigns_five : koSigns 5 = (-1, -1, 1) := by decide
/-- KO-dimension `6` has signs `(1, 1, -1)`. -/
@[simp] theorem koSigns_six : koSigns 6 = (1, 1, -1) := by decide
/-- KO-dimension `7` has signs `(1, 1, 1)`. -/
@[simp] theorem koSigns_seven : koSigns 7 = (1, 1, 1) := by decide

/-- Every entry `koEps s` squares to `1`. -/
@[simp] theorem koEps_sq (s : ZMod 8) : koEps s ^ 2 = 1 := by fin_cases s <;> decide
/-- Every entry `koEpsPrime s` squares to `1`. -/
@[simp] theorem koEpsPrime_sq (s : ZMod 8) : koEpsPrime s ^ 2 = 1 := by fin_cases s <;> decide
/-- Every entry `koEpsDoublePrime s` squares to `1`. -/
@[simp] theorem koEpsDoublePrime_sq (s : ZMod 8) : koEpsDoublePrime s ^ 2 = 1 := by
  fin_cases s <;> decide
/-- Evaluation `koEps 1 = 1` in KO-dimension `1`. -/
@[simp] theorem koEps_one : koEps 1 = 1 := by decide
/-- Evaluation `koEpsPrime 1 = -1` in KO-dimension `1`. -/
@[simp] theorem koEpsPrime_one : koEpsPrime 1 = -1 := by decide

/-- KO-dimension of a product of spectral triples adds modulo `8`. -/
def koProductMod8 (s₁ s₂ : ZMod 8) : ZMod 8 := s₁ + s₂
/-- Definitional formula for `koProductMod8`. -/
theorem koProductMod8_def (s₁ s₂ : ZMod 8) : koProductMod8 s₁ s₂ = s₁ + s₂ := by
  dsimp [koProductMod8]
/-- Addition formula for `koProductMod8`. -/
@[simp] theorem koProductMod8_apply (s₁ s₂ : ZMod 8) : koProductMod8 s₁ s₂ = s₁ + s₂ := by
  dsimp [koProductMod8]
/-- Product of KO-dimension `1` (the `(0, 1)` fuzzy geometry) with KO-dimension `7` yields
KO-dimension `0`. -/
theorem koProductMod8_one_seven : koProductMod8 1 7 = 0 := by decide
/-- KO-dimension signs of the product of KO-dimension `1` and KO-dimension `7` are `(1, 1, 1)`. -/
theorem koSigns_koProductMod8_one_seven : koSigns (koProductMod8 1 7) = (1, 1, 1) := by decide

/-- A real structure on an `EvenSpectralTriple` additionally records the grading sign `ε''`
satisfying `J (Γ x) = ε'' • Γ (J x)`. -/
structure EvenRealStructure {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : TauCeti.EvenSpectralTriple A H) (ε ε' ε'' : ℤ) extends
    TauCeti.SpectralTriple.RealStructure E.toSpectralTriple ε ε' where
  /-- Sign normalization `ε''² = 1`. -/
  epsDoublePrime_sq : ε'' ^ 2 = 1
  /-- Grading sign relation `J (Γ x) = ε'' • Γ (J x)`. -/
  conj_grading (x : H) :
    toRealStructure.conj (E.grading x) = ε'' • E.grading (toRealStructure.conj x)

/-- Equivalent symmetric form `Γ (J x) = ε'' • J (Γ x)` for an even real structure. -/
theorem EvenRealStructure.grading_conj {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A]
    [Star A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : TauCeti.EvenSpectralTriple A H} {ε ε' ε'' : ℤ}
    (R : EvenRealStructure E ε ε' ε'') (x : H) :
    E.grading (R.conj x) = ε'' • R.conj (E.grading x) := by
  rw [R.conj_grading x, smul_smul, ← sq, R.epsDoublePrime_sq, one_smul]

/-! ### 2. Hilbert–Schmidt space `M_N(ℂ) ⊗_ℂ V` and matrix actions -/

/-- Scoped Frobenius `NormedAddCommGroup` on `Matrix m n E` whose underlying `AddCommGroup`,
`UniformSpace`, and `TopologicalSpace` agree definitionally at `instances` transparency with
`Matrix.addCommGroup`, `Matrix.instUniformSpace`, and `instTopologicalSpaceMatrix`. -/
@[expose, instance_reducible]
def instFrobeniusNormedAddCommGroup {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] : NormedAddCommGroup (Matrix m n E) :=
  { Matrix.frobeniusNormedAddCommGroup with
    toAddCommGroup := Matrix.addCommGroup
    toUniformSpace := Matrix.instUniformSpace m n E
    uniformity_dist := by
      have h : @uniformity (Matrix m n E) (Matrix.instUniformSpace m n E) =
          @uniformity (Matrix m n E)
            Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace := by
        erw [Matrix.uniformity]
      rw [h]
      exact Matrix.frobeniusNormedAddCommGroup.uniformity_dist }

attribute [scoped instance] instFrobeniusNormedAddCommGroup

/-- Scoped Frobenius `InnerProductSpace` on `Matrix m n E` aligned definitionally at `instances`
transparency with `instFrobeniusNormedAddCommGroup` and `Matrix.module`. -/
@[expose, instance_reducible]
def instFrobeniusInnerProductSpace {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (Matrix m n E) :=
  { toModule := Matrix.module
    norm_smul_le a b :=
      @NormedSpace.norm_smul_le 𝕜 (Matrix m n E) _
        Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace a b
    inner A B := ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜
    norm_sq_eq_re_inner A := by
      have h := @InnerProductSpace.norm_sq_eq_re_inner 𝕜 (Matrix m n E) _
        Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace A
      simpa only [Matrix.frobenius_inner_def] using h
    conj_inner_symm A B := by simp
    add_left A B C := by simp [inner_add_left, Finset.sum_add_distrib]
    smul_left A B r := by simp [inner_smul_left, Finset.mul_sum] }

attribute [scoped instance] instFrobeniusInnerProductSpace

/-- Scoped `CompleteSpace` instance for finite-dimensional complex inner product spaces. -/
scoped instance instFiniteDimensionalComplete {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

section MatrixTensor

/-- Entrywise expansion of the Frobenius inner product on `Matrix m n E`. -/
@[simp] theorem frobenius_inner_apply {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ⟪A i j, B i j⟫_𝕜 := rfl

/-- Agreement of `instFrobeniusInnerProductSpace` with `Matrix.frobeniusInnerProductSpace`. -/
theorem inner_eq_frobeniusInnerProductSpace {𝕜 E m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (A B : Matrix m n E) :
    ⟪A, B⟫_𝕜 =
      @inner 𝕜 (Matrix m n E)
        (@InnerProductSpace.toInner 𝕜 _ _ Matrix.frobeniusSeminormedAddCommGroup
          Matrix.frobeniusInnerProductSpace) A B := by
  rw [Matrix.frobenius_inner_def, frobenius_inner_apply]

/-- Trace pairing formula `⟪A, B⟫_𝕜 = (Aᴴ * B).trace` for scalar matrices. -/
theorem frobenius_inner_eq_trace_conjTranspose_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    ⟪A, B⟫_𝕜 = (Aᴴ * B).trace := by
  rw [inner_eq_frobeniusInnerProductSpace]
  exact Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- Squared Frobenius norm of `X : Matrix m n E` as the sum of squared entry norms. -/
theorem frobenius_norm_sq_eq_sum {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] (X : Matrix m n E) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  have hdef : ‖X‖ = (∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    @Matrix.frobenius_norm_def m n E _ _ NormedAddCommGroup.toSeminormedAddCommGroup X
  rw [hdef, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]

/-- Elementary tensor `A ⊗ v` realized in `Matrix (Fin N) (Fin N) V` with entries `A i j • v`. -/
def matTensor {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (v : V) : Matrix (Fin N) (Fin N) V :=
  Matrix.of fun i j ↦ A i j • v

/-- Definitional formula for `matTensor`. -/
theorem matTensor_def {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensor A v = Matrix.of fun i j ↦ A i j • v := by dsimp [matTensor]
/-- Entrywise evaluation of `matTensor`. -/
@[simp] theorem matTensor_apply {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (v : V) (i j : Fin N) :
    matTensor A v i j = A i j • v := by dsimp [matTensor]
/-- Left scalar linearity of `matTensor`. -/
@[simp] theorem matTensor_smul_left {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensor (c • A) v = c • matTensor A v := by ext i j; simp [smul_smul]
/-- Right scalar linearity of `matTensor`. -/
@[simp] theorem matTensor_smul_right {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensor A (c • v) = c • matTensor A v := by ext i j; simp [smul_smul, mul_comm]
/-- Left additivity of `matTensor`. -/
@[simp] theorem matTensor_add_left {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensor (A + B) v = matTensor A v + matTensor B v := by ext i j; simp [add_smul]
/-- Left subtraction of `matTensor`. -/
@[simp] theorem matTensor_sub_left {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensor (A - B) v = matTensor A v - matTensor B v := by ext i j; simp [sub_smul]
/-- Right additivity of `matTensor`. -/
@[simp] theorem matTensor_add_right {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (v w : V) :
    matTensor A (v + w) = matTensor A v + matTensor A w := by ext i j; simp [smul_add]
/-- Zero on the left of `matTensor`. -/
@[simp] theorem matTensor_zero_left {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) : matTensor (0 : Matrix (Fin N) (Fin N) ℂ) v = 0 := by ext i j; simp
/-- Zero on the right of `matTensor`. -/
@[simp] theorem matTensor_zero_right {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) : matTensor A (0 : V) = 0 := by ext i j; simp

/-- Every `X : Matrix (Fin N) (Fin N) V` expands in standard matrix units as
`∑ i, ∑ j, matTensor (Matrix.single i j 1) (X i j)`. -/
theorem matrix_eq_sum_matTensor_single {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X : Matrix (Fin N) (Fin N) V) :
    X = ∑ i : Fin N, ∑ j : Fin N, matTensor (Matrix.single i j (1 : ℂ)) (X i j) := by
  ext r c
  simp only [Matrix.sum_apply, matTensor_apply, Matrix.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single r _ (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  · rw [Finset.sum_eq_single c _ (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    · simp
    · intro j _ hj; simp [hj]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Canonical `ℂ`-linear isomorphism `M_N(ℂ) ⊗_ℂ V ≃ₗ[ℂ] Matrix (Fin N) (Fin N) V`. -/
def matTensorEquiv (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    (Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ] V ≃ₗ[ℂ] Matrix (Fin N) (Fin N) V :=
  let fwd : (Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ] V →ₗ[ℂ] Matrix (Fin N) (Fin N) V :=
    TensorProduct.lift
      { toFun := fun A ↦
          { toFun := fun v ↦ matTensor A v
            map_add' := matTensor_add_right A
            map_smul' := fun c v ↦ matTensor_smul_right c A v }
        map_add' := fun A B ↦ LinearMap.ext (matTensor_add_left A B)
        map_smul' := fun c A ↦ LinearMap.ext (matTensor_smul_left c A) }
  let inv : Matrix (Fin N) (Fin N) V →ₗ[ℂ] (Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ] V :=
    { toFun := fun X ↦ ∑ i : Fin N, ∑ j : Fin N, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] X i j
      map_add' := fun X Y ↦ by
        simp only [Matrix.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_apply, RingHom.id_apply, TensorProduct.tmul_smul, Finset.smul_sum] }
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun X ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, TensorProduct.lift.tmul]
      exact (matrix_eq_sum_matTensor_single X).symm)
    (TensorProduct.ext' fun A v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul, matTensor_apply, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul, Matrix.smul_single, smul_eq_mul, mul_one,
        ← Matrix.matrix_eq_sum_single A])

/-- Action of `matTensorEquiv` on elementary tensors. -/
@[simp] theorem matTensorEquiv_tmul (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensorEquiv N V (A ⊗ₜ[ℂ] v) = matTensor A v := by dsimp [matTensorEquiv]

/-- Action of `(matTensorEquiv N V).symm`. -/
theorem matTensorEquiv_symm_apply (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X : Matrix (Fin N) (Fin N) V) :
    (matTensorEquiv N V).symm X =
      ∑ i : Fin N, ∑ j : Fin N, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] X i j := by
  dsimp [matTensorEquiv]

/-- Factorization of the Frobenius inner product on elementary tensors:
`⟪matTensor A v, matTensor B w⟫_ℂ = ⟪A, B⟫_ℂ * ⟪v, w⟫_ℂ`. -/
theorem inner_matTensor {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) (v w : V) :
    ⟪matTensor A v, matTensor B w⟫_ℂ = ⟪A, B⟫_ℂ * ⟪v, w⟫_ℂ := by
  simp only [frobenius_inner_apply, matTensor_apply, inner_smul_left, inner_smul_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply']; ring

/-- Left multiplication of `A : Matrix (Fin N) (Fin N) ℂ` on `Matrix (Fin N) (Fin N) V`. -/
def matLeftMul {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    Matrix (Fin N) (Fin N) V :=
  Matrix.of fun i j ↦ ∑ k : Fin N, A i k • X k j
/-- Definitional formula for `matLeftMul`. -/
theorem matLeftMul_def {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    matLeftMul A X = Matrix.of fun i j ↦ ∑ k : Fin N, A i k • X k j := by dsimp [matLeftMul]
/-- Entrywise evaluation of `matLeftMul`. -/
@[simp] theorem matLeftMul_apply {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) (i j : Fin N) :
    matLeftMul A X i j = ∑ k : Fin N, A i k • X k j := by dsimp [matLeftMul]

/-- Right multiplication of `B : Matrix (Fin N) (Fin N) ℂ` on `Matrix (Fin N) (Fin N) V`. -/
def matRightMul {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    Matrix (Fin N) (Fin N) V :=
  Matrix.of fun i j ↦ ∑ k : Fin N, B k j • X i k
/-- Definitional formula for `matRightMul`. -/
theorem matRightMul_def {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    matRightMul B X = Matrix.of fun i j ↦ ∑ k : Fin N, B k j • X i k := by dsimp [matRightMul]
/-- Entrywise evaluation of `matRightMul`. -/
@[simp] theorem matRightMul_apply {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) (i j : Fin N) :
    matRightMul B X i j = ∑ k : Fin N, B k j • X i k := by dsimp [matRightMul]

/-- Action of `matLeftMul` on an elementary tensor. -/
@[simp] theorem matLeftMul_matTensor {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A M : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matLeftMul A (matTensor M v) = matTensor (A * M) v := by
  ext i j
  simp only [matLeftMul_apply, matTensor_apply, Matrix.mul_apply, smul_smul, Finset.sum_smul]

/-- Action of `matRightMul` on an elementary tensor. -/
@[simp] theorem matRightMul_matTensor {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B M : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matRightMul B (matTensor M v) = matTensor (M * B) v := by
  ext i j
  simp only [matRightMul_apply, matTensor_apply, Matrix.mul_apply, smul_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (B k j)]

private theorem norm_matLeftMul_le {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    ‖matLeftMul A X‖ ≤ ‖A‖ * ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  have hrow : ∀ i j : Fin N, ‖matLeftMul A X i j‖ ^ 2 ≤
      (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖X k j‖ ^ 2) := fun i j ↦
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [norm_smul] using
        norm_sum_le (Finset.univ : Finset (Fin N)) (fun k ↦ A i k • X k j))
      2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖X k j‖))
  calc
    ∑ i : Fin N, ∑ j : Fin N, ‖matLeftMul A X i j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖X k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖X k j‖ ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ ‖X k j‖ ^ 2)]

private theorem norm_matRightMul_le {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (B : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    ‖matRightMul B X‖ ≤ ‖B‖ * ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  have hrow : ∀ i j : Fin N, ‖matRightMul B X i j‖ ^ 2 ≤
      (∑ k : Fin N, ‖B k j‖ ^ 2) * (∑ k : Fin N, ‖X i k‖ ^ 2) := fun i j ↦
    (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [norm_smul] using
        norm_sum_le (Finset.univ : Finset (Fin N)) (fun k ↦ B k j • X i k))
      2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖B k j‖) (fun k ↦ ‖X i k‖))
  calc
    ∑ i : Fin N, ∑ j : Fin N, ‖matRightMul B X i j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖B k j‖ ^ 2) * (∑ k : Fin N, ‖X i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) * (∑ i : Fin N, ∑ k : Fin N, ‖X i k‖ ^ 2) := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦ ‖B k j‖ ^ 2)]

private def matLeftMulLM (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) V →ₗ[ℂ] Matrix (Fin N) (Fin N) V where
  toFun := matLeftMul A
  map_add' X Y := by ext i j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [smul_comm _ c, Finset.smul_sum]

private def matRightMulLM (N : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) V →ₗ[ℂ] Matrix (Fin N) (Fin N) V where
  toFun := matRightMul B
  map_add' X Y := by ext i j; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [smul_comm _ c, Finset.smul_sum]

/-- Continuous linear map of left multiplication by `A : Matrix (Fin N) (Fin N) ℂ` on
`Matrix (Fin N) (Fin N) V`. -/
def matLeftMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V :=
  (matLeftMulLM N V A).mkContinuous ‖A‖ (norm_matLeftMul_le A)

/-- Evaluation formula for `matLeftMulCLM`. -/
@[simp] theorem matLeftMulCLM_apply {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    matLeftMulCLM N V A X = matLeftMul A X :=
  LinearMap.mkContinuous_apply (matLeftMulLM N V A) ‖A‖ (norm_matLeftMul_le A) X

/-- Continuous linear map of right multiplication by `B : Matrix (Fin N) (Fin N) ℂ` on
`Matrix (Fin N) (Fin N) V`. -/
def matRightMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V :=
  (matRightMulLM N V B).mkContinuous ‖B‖ (norm_matRightMul_le B)

/-- Evaluation formula for `matRightMulCLM`. -/
@[simp] theorem matRightMulCLM_apply {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (B : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin N) V) :
    matRightMulCLM N V B X = matRightMul B X :=
  LinearMap.mkContinuous_apply (matRightMulLM N V B) ‖B‖ (norm_matRightMul_le B) X

/-- `matLeftMulCLM` sends `0` to `0`. -/
@[simp] theorem matLeftMulCLM_zero (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : matLeftMulCLM N V 0 = 0 := by ext X i j; simp

/-- `matLeftMulCLM` sends `1` to `1`. -/
@[simp] theorem matLeftMulCLM_one (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : matLeftMulCLM N V 1 = 1 := by ext X i j; simp [Matrix.one_apply]

/-- `matLeftMulCLM` is additive. -/
@[simp] theorem matLeftMulCLM_add (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) :
    matLeftMulCLM N V (A + B) = matLeftMulCLM N V A + matLeftMulCLM N V B := by
  ext X i j; simp [add_smul, Finset.sum_add_distrib]

/-- `matLeftMulCLM` preserves subtraction. -/
@[simp] theorem matLeftMulCLM_sub (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) :
    matLeftMulCLM N V (A - B) = matLeftMulCLM N V A - matLeftMulCLM N V B := by
  ext X i j; simp [sub_smul, Finset.sum_sub_distrib]

/-- `matLeftMulCLM` is multiplicative. -/
@[simp] theorem matLeftMulCLM_mul (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) :
    matLeftMulCLM N V (A * B) = matLeftMulCLM N V A * matLeftMulCLM N V B := by
  ext X i j
  simp only [mul_apply_eq_comp, matLeftMulCLM_apply, matLeftMul_apply,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- `matRightMulCLM` sends `1` to `1`. -/
@[simp] theorem matRightMulCLM_one (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : matRightMulCLM N V 1 = 1 := by ext X i j; simp [Matrix.one_apply]

/-- `matRightMulCLM` is anti-multiplicative: `R(A * B) = R(B) * R(A)`. -/
@[simp] theorem matRightMulCLM_mul (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) :
    matRightMulCLM N V (A * B) = matRightMulCLM N V B * matRightMulCLM N V A := by
  ext X i j
  simp only [mul_apply_eq_comp, matRightMulCLM_apply, matRightMul_apply,
    Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (A l k)]

/-- `matLeftMulCLM` and `matRightMulCLM` commute for all `A, B`. -/
theorem commute_matLeftMulCLM_matRightMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (A B : Matrix (Fin N) (Fin N) ℂ) :
    Commute (matLeftMulCLM N V A) (matRightMulCLM N V B) := by
  ext X i j
  simp only [mul_apply_eq_comp, matLeftMulCLM_apply, matRightMulCLM_apply,
    matLeftMul_apply, matRightMul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm (A i l)]

/-- Adjoint of `matLeftMulCLM N V A` is `matLeftMulCLM N V Aᴴ`. -/
@[simp] theorem adjoint_matLeftMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (A : Matrix (Fin N) (Fin N) ℂ) :
    ContinuousLinearMap.adjoint (matLeftMulCLM N V A) = matLeftMulCLM N V Aᴴ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (matLeftMulCLM N V Aᴴ)
    (matLeftMulCLM N V A)).mpr fun X Y ↦ ?_
  simp only [frobenius_inner_apply, matLeftMulCLM_apply, matLeftMul_apply,
    Matrix.conjTranspose_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Adjoint of `matRightMulCLM N V B` is `matRightMulCLM N V Bᴴ`. -/
@[simp] theorem adjoint_matRightMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (B : Matrix (Fin N) (Fin N) ℂ) :
    ContinuousLinearMap.adjoint (matRightMulCLM N V B) = matRightMulCLM N V Bᴴ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (matRightMulCLM N V Bᴴ)
    (matRightMulCLM N V B)).mpr fun X Y ↦ ?_
  simp only [frobenius_inner_apply, matRightMulCLM_apply, matRightMul_apply,
    Matrix.conjTranspose_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Unital `⋆`-representation of `M_N(ℂ)` by left multiplication on `Matrix (Fin N) (Fin N) V`. -/
def matLeftMulStarAlgHom (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] (Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V) where
  toFun := matLeftMulCLM N V
  map_one' := matLeftMulCLM_one N V
  map_mul' := matLeftMulCLM_mul N V
  map_zero' := matLeftMulCLM_zero N V
  map_add' := matLeftMulCLM_add N V
  commutes' c := by
    ext X i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
      matLeftMulCLM_apply, matLeftMul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint, Matrix.star_eq_conjTranspose, adjoint_matLeftMulCLM]
/-- Evaluation of `matLeftMulStarAlgHom`. -/
@[simp] theorem matLeftMulStarAlgHom_apply (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (A : Matrix (Fin N) (Fin N) ℂ) :
    matLeftMulStarAlgHom N V A = matLeftMulCLM N V A := by dsimp [matLeftMulStarAlgHom]
/-- Non-unital `⋆`-representation of `M_N(ℂ)` by left multiplication for `SpectralTriple`. -/
def matLeftMulRep (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Matrix (Fin N) (Fin N) ℂ →⋆ₙₐ[ℂ] (Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V) :=
  (matLeftMulStarAlgHom N V).toNonUnitalStarAlgHom
/-- Definitional formula for `matLeftMulRep`. -/
theorem matLeftMulRep_def (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    matLeftMulRep N V = (matLeftMulStarAlgHom N V).toNonUnitalStarAlgHom := by
  dsimp [matLeftMulRep]
/-- Evaluation of `matLeftMulRep` yields `matLeftMulCLM`. -/
@[simp] theorem matLeftMulRep_apply (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (A : Matrix (Fin N) (Fin N) ℂ) :
    matLeftMulRep N V A = matLeftMulCLM N V A := by dsimp [matLeftMulRep, matLeftMulStarAlgHom]

private def entrywiseLM (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (Q : V →L[ℂ] V) : Matrix (Fin N) (Fin N) V →ₗ[ℂ] Matrix (Fin N) (Fin N) V where
  toFun X := Matrix.of fun i j ↦ Q (X i j)
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp

private theorem norm_entrywiseLM_le (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) (X : Matrix (Fin N) (Fin N) V) :
    ‖entrywiseLM N Q X‖ ≤ ‖Q‖ * ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [entrywiseLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (Q.le_opNorm (X i j)) 2

/-- Entrywise application of a continuous linear operator `Q : V →L[ℂ] V` on
`Matrix (Fin N) (Fin N) V` (corresponding to `1 ⊗ Q`). -/
def entrywiseCLM (N : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Q : V →L[ℂ] V) : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V :=
  (entrywiseLM N Q).mkContinuous ‖Q‖ (norm_entrywiseLM_le N Q)
/-- Entrywise evaluation of `entrywiseCLM`. -/
@[simp] theorem entrywiseCLM_apply (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) (X : Matrix (Fin N) (Fin N) V) (i j : Fin N) :
    entrywiseCLM N Q X i j = Q (X i j) :=
  congrArg (fun M : Matrix (Fin N) (Fin N) V ↦ M i j)
    (LinearMap.mkContinuous_apply (entrywiseLM N Q) ‖Q‖ (norm_entrywiseLM_le N Q) X)
/-- Action of `entrywiseCLM` on an elementary tensor. -/
@[simp] theorem entrywiseCLM_matTensor (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    entrywiseCLM N Q (matTensor A v) = matTensor A (Q v) := by ext i j; simp
/-- `entrywiseCLM` sends `1` to `1`. -/
@[simp] theorem entrywiseCLM_one (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] :
    entrywiseCLM N (1 : V →L[ℂ] V) = 1 := by ext X i j; simp
/-- `entrywiseCLM` is multiplicative. -/
@[simp] theorem entrywiseCLM_mul (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q₁ Q₂ : V →L[ℂ] V) :
    entrywiseCLM N (Q₁ * Q₂) = entrywiseCLM N Q₁ * entrywiseCLM N Q₂ := by ext X i j; simp
/-- Adjoint of `entrywiseCLM N Q` is `entrywiseCLM N (Q†)`. -/
@[simp] theorem adjoint_entrywiseCLM (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (Q : V →L[ℂ] V) :
    ContinuousLinearMap.adjoint (entrywiseCLM N Q) =
      entrywiseCLM N (ContinuousLinearMap.adjoint Q) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (entrywiseCLM N (ContinuousLinearMap.adjoint Q))
    (entrywiseCLM N Q)).mpr fun X Y ↦ ?_
  simp only [frobenius_inner_apply, entrywiseCLM_apply, ContinuousLinearMap.adjoint_inner_left]
/-- `entrywiseCLM` commutes with `matLeftMulCLM`. -/
theorem commute_entrywiseCLM_matLeftMulCLM (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) (A : Matrix (Fin N) (Fin N) ℂ) :
    Commute (entrywiseCLM N Q) (matLeftMulCLM N V A) := by ext X i j; simp [map_sum, map_smul]
/-- `entrywiseCLM` commutes with `matRightMulCLM`. -/
theorem commute_entrywiseCLM_matRightMulCLM (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) (B : Matrix (Fin N) (Fin N) ℂ) :
    Commute (entrywiseCLM N Q) (matRightMulCLM N V B) := by ext X i j; simp [map_sum, map_smul]

/-- Complex conjugation as a conjugate-linear isometric equivalence `ℂ ≃ₗᵢ⋆[ℂ] ℂ`. -/
def conjℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_add' := map_add _
  map_smul' c x := by simp
  norm_map' := Complex.norm_conj
/-- Evaluation of `conjℂ`. -/
@[simp] theorem conjℂ_apply (z : ℂ) : conjℂ z = starRingEnd ℂ z := by dsimp [conjℂ]
/-- Symmetry of `conjℂ`. -/
@[simp] theorem conjℂ_symm : conjℂ.symm = conjℂ := by
  ext z; rw [LinearIsometryEquiv.symm_apply_eq, conjℂ_apply, conjℂ_apply, Complex.conj_conj]

/-- Antiunitary conjugation `J = ·ᴴ ⊗ J_V` on `Matrix (Fin N) (Fin N) V`, sending
`X ↦ Matrix.of fun i j ↦ J_V (X j i)`. -/
def matTensorConj (N : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J_V : V ≃ₗᵢ⋆[ℂ] V) :
    Matrix (Fin N) (Fin N) V ≃ₗᵢ⋆[ℂ] Matrix (Fin N) (Fin N) V where
  toFun X := Matrix.of fun i j ↦ J_V (X j i)
  invFun X := Matrix.of fun i j ↦ J_V.symm (X j i)
  left_inv X := by ext i j; simp
  right_inv X := by ext i j; simp
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, map_smulₛₗ]
  norm_map' X := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      LinearIsometryEquiv.norm_map]
    exact Finset.sum_comm
/-- Entrywise evaluation of `matTensorConj`. -/
@[simp] theorem matTensorConj_apply (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (J_V : V ≃ₗᵢ⋆[ℂ] V) (X : Matrix (Fin N) (Fin N) V) (i j : Fin N) :
    matTensorConj N J_V X i j = J_V (X j i) := by dsimp [matTensorConj]
/-- Entrywise evaluation of `(matTensorConj N J_V).symm`. -/
@[simp] theorem matTensorConj_symm_apply (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (J_V : V ≃ₗᵢ⋆[ℂ] V) (X : Matrix (Fin N) (Fin N) V) (i j : Fin N) :
    (matTensorConj N J_V).symm X i j = J_V.symm (X j i) := by
  rw [eq_comm, LinearIsometryEquiv.symm_apply_eq, ← matTensorConj_apply N J_V _ j i,
    LinearIsometryEquiv.apply_symm_apply]
/-- Action of `matTensorConj` on an elementary tensor: `J (A ⊗ v) = Aᴴ ⊗ J_V v`. -/
@[simp] theorem matTensorConj_matTensor (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (J_V : V ≃ₗᵢ⋆[ℂ] V) (A : Matrix (Fin N) (Fin N) ℂ) (v : V) :
    matTensorConj N J_V (matTensor A v) = matTensor Aᴴ (J_V v) := by
  ext i j
  simp only [matTensorConj_apply, matTensor_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    map_smulₛₗ]
/-- On `M_N(ℂ)` (`V = ℂ` with `J_V = conjℂ`), `matTensorConj` is conjugate transpose. -/
@[simp] theorem matTensorConj_conjℂ_apply (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    matTensorConj N conjℂ X = Xᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, RCLike.star_def]

/-- Opposite representation `J π(B^*) J⁻¹` equals right multiplication by `B`. -/
theorem antiunitaryConjCLM_matLeftMulRep_star (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (J_V : V ≃ₗᵢ⋆[ℂ] V)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    TauCeti.SpectralTriple.antiunitaryConjCLM (matTensorConj N J_V)
      (matLeftMulRep N V (star B)) = matRightMulCLM N V B := by
  ext X i j
  simp only [TauCeti.SpectralTriple.antiunitaryConjCLM_apply, matTensorConj_apply,
    matLeftMulRep_apply, matLeftMulCLM_apply, matLeftMul_apply, matTensorConj_symm_apply,
    matRightMulCLM_apply, matRightMul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_smulₛₗ,
    RingHomCompTriple.comp_apply, RingHom.id_apply, LinearIsometryEquiv.apply_symm_apply]

end MatrixTensor

/-! ### 3. Irreducible Clifford modules and fuzzy geometries (`lines 189–197`) -/

section FuzzyGeometryDefs

/-- Signature sign `cliffordSign p i ∈ {1, -1}` (`+1` for `i < p`, `-1` for `p ≤ i`). -/
@[expose] def cliffordSign (p : ℕ) {q : ℕ} (i : Fin (p + q)) : ℤ := if i.1 < p then 1 else -1
/-- Definitional formula for `cliffordSign`. -/
theorem cliffordSign_def (p : ℕ) {q : ℕ} (i : Fin (p + q)) :
    cliffordSign p i = if i.1 < p then 1 else -1 := rfl
/-- Evaluation of `cliffordSign` when `i.1 < p`. -/
@[simp] theorem cliffordSign_of_lt {p q : ℕ} {i : Fin (p + q)} (hi : i.1 < p) :
    cliffordSign p i = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
/-- Evaluation of `cliffordSign` when `p ≤ i.1`. -/
@[simp] theorem cliffordSign_of_ge {p q : ℕ} {i : Fin (p + q)} (hi : p ≤ i.1) :
    cliffordSign p i = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi)
/-- Every `cliffordSign p i` squares to `1`. -/
@[simp] theorem cliffordSign_sq (p : ℕ) {q : ℕ} (i : Fin (p + q)) :
    cliffordSign p i ^ 2 = 1 := by dsimp [cliffordSign]; split_ifs <;> norm_num

/-- Quadratic form of signature `(p, q)` on `Fin (p + q) → ℂ`. -/
def cliffordQuadForm (p q : ℕ) : QuadraticForm ℂ (Fin (p + q) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ fun i : Fin (p + q) ↦ (cliffordSign p i : ℂ)
/-- Definitional formula for `cliffordQuadForm`. -/
theorem cliffordQuadForm_def (p q : ℕ) :
    cliffordQuadForm p q =
      QuadraticMap.weightedSumSquares ℂ fun i : Fin (p + q) ↦ (cliffordSign p i : ℂ) := by
  dsimp [cliffordQuadForm]

/-- An irreducible finite-dimensional Clifford module `V` for signature `(p, q)` equipped with
an antiunitary real structure `J_V`. -/
structure CliffordModule (p q : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] where
  /-- The `p + q` Clifford generators `γ_i : V →L[ℂ] V`. -/
  gamma : Fin (p + q) → (V →L[ℂ] V)
  /-- Clifford generator relation `γ_i² = ±1` according to signature `(p, q)`. -/
  gamma_sq (i : Fin (p + q)) : gamma i * gamma i = (cliffordSign p i : ℂ) • 1
  /-- Anticommutation `γ_i γ_j = -γ_j γ_i` for `i ≠ j`. -/
  gamma_anticomm {i j : Fin (p + q)} (hij : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i)
  /-- Adjointness `γ_i^* = ±γ_i` according to signature `(p, q)`. -/
  star_gamma (i : Fin (p + q)) : star (gamma i) = (cliffordSign p i : ℂ) • gamma i
  /-- Irreducibility of `V` as a module over the generated Clifford subalgebra. -/
  isSimpleModule :
    IsSimpleModule (Algebra.adjoin ℂ (Set.range fun i ↦ (gamma i : V →ₗ[ℂ] V))) V
  /-- Antiunitary real structure `J_V : V ≃ₗᵢ⋆[ℂ] V`. -/
  conjV : V ≃ₗᵢ⋆[ℂ] V
  /-- Sign `ε_V ∈ {1, -1}` (`J_V² = ε_V`). -/
  epsV : ℤ
  /-- Sign normalization `ε_V² = 1`. -/
  epsV_sq : epsV ^ 2 = 1
  /-- Involution-up-to-sign `J_V (J_V v) = ε_V • v`. -/
  conjV_conjV (v : V) : conjV (conjV v) = epsV • v
  /-- Sign `η_V ∈ {1, -1}` (`J_V γ_i = η_V γ_i J_V`). -/
  etaV : ℤ
  /-- Sign normalization `η_V² = 1`. -/
  etaV_sq : etaV ^ 2 = 1
  /-- Charge-conjugation compatibility `J_V (γ_i v) = η_V • γ_i (J_V v)`. -/
  conjV_gamma (i : Fin (p + q)) (v : V) : conjV (gamma i v) = etaV • gamma i (conjV v)

/-- Canonical `ℂ`-algebra representation `Cl_{p,q} →ₐ[ℂ] (V →ₗ[ℂ] V)` induced by the Clifford
generators `M.gamma`. -/
def CliffordModule.toCliffordAlgHom {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V) :
    CliffordAlgebra (cliffordQuadForm p q) →ₐ[ℂ] (V →ₗ[ℂ] V) :=
  CliffordAlgebra.lift (cliffordQuadForm p q)
    ⟨{ toFun := fun x ↦ ∑ i : Fin (p + q), x i • (M.gamma i : V →ₗ[ℂ] V)
       map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] },
     fun x ↦ by
       ext v
       have hsq : ∀ i, M.gamma i (M.gamma i v) = (cliffordSign p i : ℂ) • v := fun i ↦ by
         simpa [mul_apply_eq_comp] using congrArg (fun L : V →L[ℂ] V ↦ L v) (M.gamma_sq i)
       have hanti : ∀ {i j}, i ≠ j → M.gamma i (M.gamma j v) = -(M.gamma j (M.gamma i v)) :=
         fun hij ↦ by
           simpa [mul_apply_eq_comp] using congrArg (fun L : V →L[ℂ] V ↦ L v) (M.gamma_anticomm hij)
       simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, LinearMap.sum_apply,
         LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_sum, map_smul, Finset.smul_sum,
         smul_smul, Algebra.algebraMap_eq_smul_one, one_apply_eq_self, cliffordQuadForm,
         QuadraticMap.weightedSumSquares_apply]
       rw [Finset.sum_comm]
       have hsplit : ∀ j, (∑ i, (x i * x j) • M.gamma j (M.gamma i v)) =
           ((cliffordSign p j : ℂ) • (x j * x j)) • v +
             ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v) := fun j ↦ by
         rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsq j, smul_smul,
           smul_eq_mul, mul_comm]
       simp_rw [hsplit]
       rw [Finset.sum_add_distrib]
       have hpair : (∑ j, ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v)) =
           -(∑ j, ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v)) := by
         calc
           _ = ∑ j, ∑ i ∈ Finset.univ.erase j, (x j * x i) • M.gamma i (M.gamma j v) := by
               conv_lhs => rw [Finset.sum_sigma']
               conv_rhs => rw [Finset.sum_sigma']
               refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
                 (by aesop) (by aesop) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
           _ = -(∑ j, ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v)) := by
               simp only [← Finset.sum_neg_distrib]
               refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
               rw [hanti (Finset.mem_erase.mp hi).1, smul_neg, mul_comm (x j) (x i)]
       have hzero :
           (∑ j, ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v)) = 0 := by
         have h2 :
             (2 : ℂ) • ∑ j, ∑ i ∈ Finset.univ.erase j, (x i * x j) • M.gamma j (M.gamma i v) =
               0 := by
           rw [two_smul ℂ]; exact add_eq_zero_iff_eq_neg.mpr hpair
         simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) h2
       rw [hzero, add_zero]⟩

/-- An irreducible Clifford module equipped with a `ℤ/2`-grading `Γ_V` (for `Even (p + q)`). -/
structure EvenCliffordModule (p q : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] extends CliffordModule p q V where
  /-- The `ℤ/2`-grading operator `Γ_V : V →L[ℂ] V`. -/
  gradingV : V →L[ℂ] V
  /-- Self-adjointness of `Γ_V`. -/
  isSelfAdjoint_gradingV : IsSelfAdjoint gradingV
  /-- Involution `Γ_V² = 1`. -/
  gradingV_mul_gradingV : gradingV * gradingV = 1
  /-- Oddness of Clifford generators: `Γ_V γ_i = -γ_i Γ_V`. -/
  gamma_gradingV (i : Fin (p + q)) : gradingV * gamma i = -(gamma i * gradingV)
  /-- Grading sign `ε''_V ∈ {1, -1}` (`J_V Γ_V = ε''_V Γ_V J_V`). -/
  epsDoublePrimeV : ℤ
  /-- Sign normalization `(ε''_V)² = 1`. -/
  epsDoublePrimeV_sq : epsDoublePrimeV ^ 2 = 1
  /-- Grading compatibility `J_V (Γ_V v) = ε''_V • Γ_V (J_V v)`. -/
  conjV_gradingV (v : V) : conjV (gradingV v) = epsDoublePrimeV • gradingV (conjV v)

/-- A **fuzzy geometry** of signature `(p, q)`: a real spectral triple
`(M_N(ℂ), M_N(ℂ) ⊗ V, D; J = ·ᴴ ⊗ J_V)` of KO-dimension `q - p`. -/
structure FuzzyGeometry (N p q : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] where
  /-- Irreducible signature `(p, q)` Clifford module on `V`. -/
  clifford : CliffordModule p q V
  /-- The Dirac operator `D₀ : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V`. -/
  diracOp : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V
  /-- Self-adjointness of `diracOp`. -/
  isSelfAdjoint_diracOp : IsSelfAdjoint diracOp
  /-- Real structure relation `J D₀ = ε' D₀ J` with `ε' = koEpsPrime (q - p)`. -/
  conj_diracOp (X : Matrix (Fin N) (Fin N) V) :
    matTensorConj N clifford.conjV (diracOp X) =
      koEpsPrime ((q : ℤ) - (p : ℤ)) • diracOp (matTensorConj N clifford.conjV X)
  /-- First-order condition `[[D₀, π(A)], π°(B)] = 0` for all `A, B : M_N(ℂ)`. -/
  orderOne (A B : Matrix (Fin N) (Fin N) ℂ) :
    Commute (diracOp * matLeftMulCLM N V A - matLeftMulCLM N V A * diracOp)
      (matRightMulCLM N V B)
  /-- Consistency `ε_V = koEps (q - p)` for `J² = ε I`. -/
  epsV_eq : clifford.epsV = koEps ((q : ℤ) - (p : ℤ))

/-- Underlying finite-dimensional `TauCeti.SpectralTriple` of a `FuzzyGeometry`. -/
def FuzzyGeometry.toSpectralTriple {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    TauCeti.SpectralTriple (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) V) :=
  TauCeti.SpectralTriple.ofFiniteDimensional (matLeftMulRep N V) G.diracOp G.isSelfAdjoint_diracOp
/-- Every `FuzzyGeometry` defines a compact spectral triple. -/
theorem FuzzyGeometry.isCompact_toSpectralTriple {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    G.toSpectralTriple.IsCompact :=
  TauCeti.SpectralTriple.isCompact_ofFiniteDimensional
    (matLeftMulRep N V) G.diracOp G.isSelfAdjoint_diracOp
/-- Representation of `G.toSpectralTriple` is `matLeftMulRep N V`. -/
@[simp] theorem FuzzyGeometry.toSpectralTriple_rep {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    G.toSpectralTriple.rep = matLeftMulRep N V := by dsimp [FuzzyGeometry.toSpectralTriple]
/-- Unbounded Dirac `LinearPMap` of `G.toSpectralTriple` is `(G.diracOp : _ →ₗ[ℂ] _).toPMap ⊤`. -/
@[simp] theorem FuzzyGeometry.toSpectralTriple_dirac {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    G.toSpectralTriple.dirac = (G.diracOp : _ →ₗ[ℂ] _).toPMap ⊤ := by
  dsimp [FuzzyGeometry.toSpectralTriple]

/-- Extended commutator of `G.toSpectralTriple` equals `G.diracOp * π(A) - π(A) * G.diracOp`. -/
theorem FuzzyGeometry.toSpectralTriple_commutator {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    G.toSpectralTriple.commutator A =
      G.diracOp * matLeftMulCLM N V A - matLeftMulCLM N V A * G.diracOp := by
  ext X i j
  have h1 := G.toSpectralTriple.apply_commutator_domain A ⟨X, Submodule.mem_top⟩
  simp only [FuzzyGeometry.toSpectralTriple, TauCeti.SpectralTriple.ofFiniteDimensional_rep,
    TauCeti.SpectralTriple.ofFiniteDimensional_dirac, matLeftMulRep_apply] at h1
  exact congrArg (fun M : Matrix (Fin N) (Fin N) V ↦ M i j) h1

/-- Canonical `TauCeti.SpectralTriple.RealStructure` of KO-dimension `q - p` on
`G.toSpectralTriple`. -/
def FuzzyGeometry.toRealStructure {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    TauCeti.SpectralTriple.RealStructure G.toSpectralTriple
      (koEps ((q : ℤ) - (p : ℤ))) (koEpsPrime ((q : ℤ) - (p : ℤ))) :=
  TauCeti.SpectralTriple.RealStructure.mk (matTensorConj N G.clifford.conjV)
    (koEps_sq _) (koEpsPrime_sq _)
    (fun X ↦ by
      ext i j
      simp only [matTensorConj_apply, G.clifford.conjV_conjV, G.epsV_eq, Matrix.smul_apply])
    (fun _ ↦ Submodule.mem_top)
    (fun ⟨X, _⟩ ↦ by
      change G.diracOp (matTensorConj N G.clifford.conjV X) =
        koEpsPrime ((q : ℤ) - (p : ℤ)) • matTensorConj N G.clifford.conjV (G.diracOp X)
      rw [G.conj_diracOp X, smul_smul, ← sq, koEpsPrime_sq, one_smul])
    (fun A B ↦ by
      rw [FuzzyGeometry.toSpectralTriple_rep, antiunitaryConjCLM_matLeftMulRep_star,
        matLeftMulRep_apply]
      exact commute_matLeftMulCLM_matRightMulCLM N V A B)
    (fun A B ↦ by
      rw [FuzzyGeometry.toSpectralTriple_rep, G.toSpectralTriple_commutator A,
        antiunitaryConjCLM_matLeftMulRep_star]
      exact G.orderOne A B)
/-- Antiunitary conjugation of `G.toRealStructure` is `matTensorConj N G.clifford.conjV`. -/
@[simp] theorem FuzzyGeometry.toRealStructure_conj {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    G.toRealStructure.conj = matTensorConj N G.clifford.conjV := by
  dsimp [FuzzyGeometry.toRealStructure]
/-- Opposite representation `G.toRealStructure.oppRep B` is right multiplication by `B`. -/
@[simp] theorem FuzzyGeometry.toRealStructure_oppRep {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    G.toRealStructure.oppRep B = matRightMulCLM N V B := by
  rw [TauCeti.SpectralTriple.RealStructure.oppRep_def, FuzzyGeometry.toRealStructure_conj,
    FuzzyGeometry.toSpectralTriple_rep, antiunitaryConjCLM_matLeftMulRep_star]

/-- An **even fuzzy geometry** (`Even (p + q)`) equipped with grading `Γ = 1 ⊗ Γ_V`. -/
structure EvenFuzzyGeometry (N p q : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] extends FuzzyGeometry N p q V where
  /-- Even Clifford module structure on `V` providing the grading `Γ_V`. -/
  evenClifford : EvenCliffordModule p q V
  /-- Compatibility of the underlying Clifford module. -/
  toClifford_eq : evenClifford.toCliffordModule = clifford
  /-- Oddness `Γ D₀ = -D₀ Γ` of the Dirac operator. -/
  diracOp_grading :
    entrywiseCLM N evenClifford.gradingV * diracOp =
      -(diracOp * entrywiseCLM N evenClifford.gradingV)
  /-- Consistency `ε''_V = koEpsDoublePrime (q - p)` for `J Γ = ε'' Γ J`. -/
  epsDoublePrimeV_eq : evenClifford.epsDoublePrimeV = koEpsDoublePrime ((q : ℤ) - (p : ℤ))

/-- Underlying `TauCeti.EvenSpectralTriple` of an `EvenFuzzyGeometry`. -/
def EvenFuzzyGeometry.toEvenSpectralTriple {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : EvenFuzzyGeometry N p q V) :
    TauCeti.EvenSpectralTriple (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) V) :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional (matLeftMulRep N V) G.diracOp
    G.isSelfAdjoint_diracOp (entrywiseCLM N G.evenClifford.gradingV)
    (by rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_entrywiseCLM,
      G.evenClifford.isSelfAdjoint_gradingV.adjoint_eq])
    (by rw [← entrywiseCLM_mul, G.evenClifford.gradingV_mul_gradingV, entrywiseCLM_one])
    (fun A ↦ by
      rw [matLeftMulRep_apply]
      exact commute_entrywiseCLM_matLeftMulCLM N G.evenClifford.gradingV A)
    G.diracOp_grading
/-- Grading operator of `G.toEvenSpectralTriple` is `entrywiseCLM N G.evenClifford.gradingV`. -/
@[simp] theorem EvenFuzzyGeometry.toEvenSpectralTriple_grading {N p q : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (G : EvenFuzzyGeometry N p q V) :
    G.toEvenSpectralTriple.grading = entrywiseCLM N G.evenClifford.gradingV := by
  dsimp [EvenFuzzyGeometry.toEvenSpectralTriple]

/-- Canonical `EvenRealStructure` of KO-dimension `q - p` on `G.toEvenSpectralTriple`. -/
def EvenFuzzyGeometry.toEvenRealStructure {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : EvenFuzzyGeometry N p q V) :
    EvenRealStructure G.toEvenSpectralTriple
      (koEps ((q : ℤ) - (p : ℤ))) (koEpsPrime ((q : ℤ) - (p : ℤ)))
      (koEpsDoublePrime ((q : ℤ) - (p : ℤ))) where
  toRealStructure := G.toFuzzyGeometry.toRealStructure
  epsDoublePrime_sq := koEpsDoublePrime_sq _
  conj_grading X := by
    ext i j
    have hconj : G.clifford.conjV = G.evenClifford.conjV := by rw [← G.toClifford_eq]
    rw [EvenFuzzyGeometry.toEvenSpectralTriple_grading]
    simp only [FuzzyGeometry.toRealStructure_conj, matTensorConj_apply, entrywiseCLM_apply,
      Matrix.smul_apply, hconj, G.evenClifford.conjV_gradingV, G.epsDoublePrimeV_eq]

end FuzzyGeometryDefs

/-! ### 4. The `(0, 1)` fuzzy geometry (`lines 214–220`) -/

section FuzzyGeometry01

/-- The `(0, 1)` fuzzy Dirac operator `D_H(X) = [H, X] = H * X - X * H` on `M_N(ℂ)`. -/
def fuzzyDiracOp {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  matLeftMulCLM N ℂ H - matRightMulCLM N ℂ H

/-- Definitional expansion of `fuzzyDiracOp`. -/
theorem fuzzyDiracOp_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H = matLeftMulCLM N ℂ H - matRightMulCLM N ℂ H := by dsimp [fuzzyDiracOp]
/-- Evaluation formula `fuzzyDiracOp H X = H * X - X * H`. -/
@[simp] theorem fuzzyDiracOp_apply {N : ℕ} (H X : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H X = H * X - X * H := by
  ext i j
  simp only [fuzzyDiracOp, sub_apply, matLeftMulCLM_apply, matRightMulCLM_apply,
    matLeftMul_apply, matRightMul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm (H k j) (X i k)
/-- `fuzzyDiracOp H` is self-adjoint whenever `H` is Hermitian. -/
theorem isSelfAdjoint_fuzzyDiracOp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : IsSelfAdjoint (fuzzyDiracOp H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fuzzyDiracOp, map_sub, adjoint_matLeftMulCLM,
    adjoint_matRightMulCLM, hH.eq]
/-- Real structure relation `(D_H X)ᴴ = -D_H (Xᴴ)` (`ε' = -1`, KO-dimension `1`) for
Hermitian `H`. -/
theorem conj_fuzzyDiracOp {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    matTensorConj N conjℂ (fuzzyDiracOp H X) =
      (-1 : ℤ) • fuzzyDiracOp H (matTensorConj N conjℂ X) := by
  simp only [matTensorConj_conjℂ_apply, fuzzyDiracOp_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hH.eq, neg_one_zsmul, neg_sub]
/-- Order-one condition `[[D_H, L_A], R_B] = 0` for `fuzzyDiracOp H`. -/
theorem orderOne_fuzzyDiracOp {N : ℕ} (H A B : Matrix (Fin N) (Fin N) ℂ) :
    Commute (fuzzyDiracOp H * matLeftMulCLM N ℂ A - matLeftMulCLM N ℂ A * fuzzyDiracOp H)
      (matRightMulCLM N ℂ B) := by
  have h1 : fuzzyDiracOp H * matLeftMulCLM N ℂ A - matLeftMulCLM N ℂ A * fuzzyDiracOp H =
      matLeftMulCLM N ℂ (H * A - A * H) := by
    rw [fuzzyDiracOp_def, sub_mul, mul_sub, ← matLeftMulCLM_mul, ← matLeftMulCLM_mul,
      (commute_matLeftMulCLM_matRightMulCLM N ℂ A H).eq, matLeftMulCLM_sub]
    abel
  rw [h1]
  exact commute_matLeftMulCLM_matRightMulCLM N ℂ (H * A - A * H) B

/-- Canonical irreducible Clifford module `V = ℂ` for signature `(0, 1)` with generator
`γ₀ = i • 1` and charge conjugation `J_V = conjℂ`. -/
def cliffordModule01 : CliffordModule 0 1 ℂ where
  gamma _ := Complex.I • (1 : ℂ →L[ℂ] ℂ)
  gamma_sq i := by fin_cases i; ext; simp [smul_smul, Complex.I_mul_I]
  gamma_anticomm {i j} hij := by fin_cases i; fin_cases j; exact absurd rfl hij
  star_gamma i := by
    fin_cases i
    rw [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, ContinuousLinearMap.adjoint_one]; simp
  isSimpleModule := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun v hv w ↦ ?_⟩
    refine ⟨⟨algebraMap ℂ (ℂ →ₗ[ℂ] ℂ) (w * v⁻¹), Subalgebra.algebraMap_mem _ _⟩, ?_⟩
    change ((w * v⁻¹) • (1 : ℂ →ₗ[ℂ] ℂ)) v = w
    simp [inv_mul_cancel_right₀ hv]
  conjV := conjℂ
  epsV := 1
  epsV_sq := by norm_num
  conjV_conjV v := by simp
  etaV := -1
  etaV_sq := by norm_num
  conjV_gamma i v := by fin_cases i; simp
/-- Charge conjugation of `cliffordModule01` is `conjℂ`. -/
@[simp] theorem cliffordModule01_conjV : cliffordModule01.conjV = conjℂ := by
  dsimp [cliffordModule01]

/-- The `(0, 1)` fuzzy geometry `(M_N(ℂ), M_N(ℂ), D_H = [H, ·]; J = ·ᴴ)` for any Hermitian `H`. -/
def fuzzyGeometry01 (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    FuzzyGeometry N 0 1 ℂ where
  clifford := cliffordModule01
  diracOp := fuzzyDiracOp H
  isSelfAdjoint_diracOp := isSelfAdjoint_fuzzyDiracOp hH
  conj_diracOp := conj_fuzzyDiracOp hH
  orderOne := orderOne_fuzzyDiracOp H
  epsV_eq := by decide
/-- Underlying Clifford module of `fuzzyGeometry01` is `cliffordModule01`. -/
@[simp] theorem fuzzyGeometry01_clifford (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : (fuzzyGeometry01 N hH).clifford = cliffordModule01 := by
  dsimp [fuzzyGeometry01]
/-- Dirac operator of `fuzzyGeometry01 N hH` is `fuzzyDiracOp H`. -/
@[simp] theorem fuzzyGeometry01_diracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : (fuzzyGeometry01 N hH).diracOp = fuzzyDiracOp H := by
  dsimp [fuzzyGeometry01]

end FuzzyGeometry01

end Papers.arxiv_2405_05056
end
