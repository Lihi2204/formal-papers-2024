module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import Papers.arxiv_2408_15570.ClassicalDefs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Quantum Density States, CPTP Channels, Instruments, and Oracle Families

Section 2.2 (`Preliminaries.tex:56–126`, Figures 1 and 2) of Daiki Suruga, *Direct sum theorems
beyond query complexity* (`arXiv:2408.15570v1`), including positive-semidefinite trace identities
(`posSemidef_trace_eq_ofReal_re`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker MatrixOrder NNReal

/-! ### Positive semidefinite helpers and `DensityState` -/

/-- The imaginary part of the trace of a positive semidefinite complex matrix vanishes. -/
theorem posSemidef_trace_im_eq_zero {H : Type*} [Fintype H] {ρ : Matrix H H ℂ}
    (hρ : ρ.PosSemidef) : ρ.trace.im = 0 :=
  (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm

/-- The real part of the trace of a positive semidefinite complex matrix is nonnegative. -/
theorem posSemidef_trace_re_nonneg {H : Type*} [Fintype H] {ρ : Matrix H H ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp hρ.trace_nonneg).1

/-- A positive semidefinite complex matrix has trace equal to `(ρ.trace.re : ℂ)`. -/
theorem posSemidef_trace_eq_ofReal_re {H : Type*} [Fintype H] {ρ : Matrix H H ℂ}
    (hρ : ρ.PosSemidef) : (ρ.trace.re : ℂ) = ρ.trace :=
  Complex.ext rfl (posSemidef_trace_im_eq_zero hρ).symm

/-- A positive semidefinite complex matrix has zero real trace iff it is the zero matrix. -/
theorem posSemidef_trace_re_eq_zero_iff {H : Type*} [Fintype H] {ρ : Matrix H H ℂ}
    (hρ : ρ.PosSemidef) : ρ.trace.re = 0 ↔ ρ = 0 := by
  refine ⟨fun h ↦ hρ.trace_eq_zero_iff.mp (by rw [← posSemidef_trace_eq_ofReal_re hρ, h]; simp),
    fun h ↦ by simp [h]⟩

/-- Scaling a matrix by a positive real leaves `Cslib.Quantum.normalizeDensity` invariant. -/
theorem normalizeDensity_smul_pos {H : Type*} [Fintype H] {c : ℝ} (hc : 0 < c)
    (ρ : Matrix H H ℂ) :
    Cslib.Quantum.normalizeDensity (c • ρ) = Cslib.Quantum.normalizeDensity ρ := by
  rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.normalizeDensity_apply,
    Matrix.trace_smul]
  have hre : (c • ρ.trace).re = c * ρ.trace.re := by simp [Complex.real_smul]
  rw [hre, mul_inv, smul_smul]
  congr 1
  field_simp [hc.ne']

/-- Positive semidefiniteness is preserved under `Matrix.reindex`. -/
theorem posSemidef_reindex {H₁ H₂ : Type*}
    (e : H₁ ≃ H₂) {ρ : Matrix H₁ H₁ ℂ} (hρ : ρ.PosSemidef) :
    (Matrix.reindex e e ρ).PosSemidef :=
  hρ.submatrix e.symm

/-- Trace is preserved under `Matrix.reindex`. -/
theorem trace_reindex_eq {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (e : H₁ ≃ H₂) (ρ : Matrix H₁ H₁ ℂ) :
    (Matrix.reindex e e ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun i ↦ ρ i i

/-- Positive semidefinite square-root decomposition `Sᴴ = S` and `S * S = A` via the Hermitian
spectral theorem. -/
theorem exists_conjTranspose_mul_self_of_posSemidef {H : Type*} [Fintype H]
    {A : Matrix H H ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix H H ℂ, Sᴴ = S ∧ S * S = A := by
  classical
  have hspec := hA.isHermitian.spectral_theorem
  let U : Matrix H H ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix H H ℂ)
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  let D : Matrix H H ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)
  have hDh : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hD2 : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    ext i j
    simp only [D, diagonal_mul_diagonal, Matrix.diagonal_apply, Function.comp_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
      rfl
    · simp [h]
  refine ⟨U * D * Uᴴ, ?_, ?_⟩
  · simp [conjTranspose_mul, hDh, Matrix.mul_assoc]
  · calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = A := by
          rw [hD2]
          conv_rhs => rw [hspec]
          simp [Unitary.conjStarAlgAut_apply, U, star_eq_conjTranspose, Matrix.mul_assoc]

/-- Kronecker product of two positive semidefinite complex matrices is positive semidefinite. -/
theorem posSemidef_kronecker {H₁ H₂ : Type*} [Finite H₁] [Finite H₂]
    {A : Matrix H₁ H₁ ℂ} {B : Matrix H₂ H₂ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  let _ := Fintype.ofFinite H₁
  let _ := Fintype.ofFinite H₂
  classical
  obtain ⟨SA, hSAh, hSA2⟩ := exists_conjTranspose_mul_self_of_posSemidef hA
  obtain ⟨SB, hSBh, hSB2⟩ := exists_conjTranspose_mul_self_of_posSemidef hB
  have heq : (SA ⊗ₖ SB)ᴴ * (SA ⊗ₖ SB) = A ⊗ₖ B := by
    rw [conjTranspose_kronecker, hSAh, hSBh, ← mul_kronecker_mul, hSA2, hSB2]
  rw [← heq]
  exact posSemidef_conjTranspose_mul_self _

/-- Trace of a Kronecker product is the product of traces. -/
theorem trace_kronecker_eq {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (A : Matrix H₁ H₁ ℂ) (B : Matrix H₂ H₂ ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul]

/-- `normalizeDensity` distributes over a Kronecker product of positive semidefinite matrices. -/
theorem normalizeDensity_kronecker {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    {A : Matrix H₁ H₁ ℂ} {B : Matrix H₂ H₂ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Cslib.Quantum.normalizeDensity (A ⊗ₖ B) =
      Cslib.Quantum.normalizeDensity A ⊗ₖ Cslib.Quantum.normalizeDensity B := by
  rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.normalizeDensity_apply,
    Cslib.Quantum.normalizeDensity_apply, trace_kronecker_eq]
  have hre : (A.trace * B.trace).re = A.trace.re * B.trace.re := by
    conv_lhs => rw [← posSemidef_trace_eq_ofReal_re hA, ← posSemidef_trace_eq_ofReal_re hB,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre, mul_inv]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change (((A.trace.re⁻¹ * B.trace.re⁻¹ : ℝ) : ℂ) * (A i₁ j₁ * B i₂ j₂)) =
    ((A.trace.re⁻¹ : ℝ) : ℂ) * A i₁ j₁ * (((B.trace.re⁻¹ : ℝ) : ℂ) * B i₂ j₂)
  push_cast
  ring

/-- A finite-dimensional quantum density state `ρ ∈ S(H)`, wrapping `Matrix H H ℂ` with
`Cslib.Quantum.IsDensityMatrix ρ` and equipped with its canonical subspace topology and Borel
measurable space. -/
@[ext]
structure DensityState (H : Type*) [Fintype H] where
  /-- Underlying density matrix on `ℂ^H`. -/
  mat : Matrix H H ℂ
  /-- Proof that `mat` is positive semidefinite of trace `1`. -/
  isDensity : Cslib.Quantum.IsDensityMatrix mat

noncomputable instance instTopologicalSpaceDensityState (H : Type*) [Fintype H] :
    TopologicalSpace (DensityState H) :=
  TopologicalSpace.induced DensityState.mat inferInstance

noncomputable instance instMeasurableSpaceDensityState (H : Type*) [Fintype H] :
    MeasurableSpace (DensityState H) :=
  borel (DensityState H)

instance instBorelSpaceDensityState (H : Type*) [Fintype H] :
    BorelSpace (DensityState H) := ⟨rfl⟩

/-- `DensityState.mat` is continuous. -/
theorem continuous_densityState_mat {H : Type*} [Fintype H] :
    Continuous (DensityState.mat : DensityState H → Matrix H H ℂ) :=
  continuous_induced_dom

/-- A map into `DensityState H` is continuous iff its underlying matrix map is continuous. -/
theorem continuous_densityState_iff {α H : Type*} [TopologicalSpace α] [Fintype H]
    {f : α → DensityState H} :
    Continuous f ↔ Continuous (fun x ↦ (f x).mat) :=
  continuous_induced_rng

/-- Entrywise measurability implies measurability into `DensityState H`. -/
theorem measurable_densityState_mk {α H : Type*} [MeasurableSpace α] [Fintype H]
    {g : α → Matrix H H ℂ} (hg : ∀ i j : H, Measurable fun x ↦ g x i j)
    (hd : ∀ x, Cslib.Quantum.IsDensityMatrix (g x)) :
    Measurable (fun x ↦ (⟨g x, hd x⟩ : DensityState H)) := by
  have hg_pi : Measurable (fun x : α ↦ (fun i j : H ↦ g x i j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hg i j
  change @Measurable α (DensityState H) _
    (MeasurableSpace.generateFrom {U : Set (DensityState H) | IsOpen U}) _
  refine measurable_generateFrom fun U hU ↦ ?_
  rw [Set.mem_ofPred_eq, isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  exact hg_pi (IsOpen.measurableSet (α := H → H → ℂ) hV)

/-- Entrywise projections `ρ ↦ ρ.mat i j` on `DensityState H` are measurable. -/
theorem measurable_densityState_entry {H : Type*} [Fintype H] (i j : H) :
    Measurable fun ρ : DensityState H ↦ ρ.mat i j :=
  ((_root_.continuous_apply j).comp
    ((_root_.continuous_apply i).comp continuous_densityState_mat)).measurable

/-- Computational basis pure state `|i⟩⟨i| ∈ S(H)`. -/
noncomputable def DensityState.basis {H : Type*} [Fintype H] (i : H) : DensityState H := by
  classical
  refine ⟨Matrix.single i i 1, ?_⟩
  have heq : (Matrix.single i i (1 : ℂ) : Matrix H H ℂ) =
      vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
    ext a b
    by_cases ha : i = a
    · subst ha
      by_cases hb : i = b
      · subst hb; simp [vecMulVec_apply]
      · simp [hb, Ne.symm hb, vecMulVec_apply, Pi.single_eq_of_ne]
    · simp [ha, Ne.symm ha, vecMulVec_apply]
  refine ⟨heq ▸ posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace, sum_eq_single i (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
  simp

/-- Matrix entries of `DensityState.basis i`. -/
theorem DensityState.basis_mat_apply {H : Type*} [Fintype H] (i a b : H) :
    (DensityState.basis i).mat a b =
      by classical exact if a = i ∧ b = i then 1 else 0 := by
  classical
  simp [DensityState.basis, Matrix.single_apply, eq_comm]

/-- `DensityState.basis` is injective. -/
theorem DensityState.basis_injective (H : Type*) [Fintype H] :
    Function.Injective (DensityState.basis : H → DensityState H) := by
  classical
  intro i j h
  have hij := congrArg (fun s : DensityState H ↦ s.mat i i) h
  simp only [basis_mat_apply, and_self, ↓reduceIte] at hij
  by_contra hne
  simp [hne] at hij

/-- Default initial pure state `|0⟩⟨0| : Matrix (Fin 1) (Fin 1) ℂ` (equal to `1`). -/
@[expose] def initAncilla : Matrix (Fin 1) (Fin 1) ℂ := 1

theorem initAncilla_eq_one : initAncilla = (1 : Matrix (Fin 1) (Fin 1) ℂ) := rfl

/-- `initAncilla` is positive semidefinite. -/
theorem posSemidef_initAncilla : initAncilla.PosSemidef := Matrix.PosSemidef.one

/-- `initAncilla` has trace `1`. -/
@[simp] theorem trace_initAncilla : initAncilla.trace = 1 := by simp [initAncilla]

/-- `initAncilla` has real trace `1`. -/
theorem trace_re_initAncilla : initAncilla.trace.re = 1 := by simp [initAncilla]

/-- `initAncilla` is a density matrix. -/
theorem isDensityMatrix_initAncilla : Cslib.Quantum.IsDensityMatrix initAncilla :=
  ⟨posSemidef_initAncilla, trace_initAncilla⟩

/-- Normalize a positive semidefinite matrix of positive real trace into `DensityState H`. -/
@[expose] noncomputable def DensityState.ofPosSemidef {H : Type*} [Fintype H]
    {ρ : Matrix H H ℂ} (hρ : ρ.PosSemidef) (hpos : 0 < ρ.trace.re) : DensityState H :=
  ⟨Cslib.Quantum.normalizeDensity ρ, Cslib.Quantum.isDensityMatrix_normalizeDensity hρ hpos⟩

@[simp] theorem DensityState.ofPosSemidef_mat {H : Type*} [Fintype H]
    {ρ : Matrix H H ℂ} (hρ : ρ.PosSemidef) (hpos : 0 < ρ.trace.re) :
    (DensityState.ofPosSemidef hρ hpos).mat = Cslib.Quantum.normalizeDensity ρ := rfl

/-- Tensor product `ρ ⊗ σ ∈ S(H₁ × H₂)` of two density states. -/
@[expose] noncomputable def DensityState.kronecker {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (ρ : DensityState H₁) (σ : DensityState H₂) : DensityState (H₁ × H₂) where
  mat := ρ.mat ⊗ₖ σ.mat
  isDensity :=
    ⟨posSemidef_kronecker ρ.isDensity.posSemidef σ.isDensity.posSemidef,
      by rw [trace_kronecker_eq, ρ.isDensity.trace_eq_one, σ.isDensity.trace_eq_one, one_mul]⟩

@[simp] theorem DensityState.kronecker_mat {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    (ρ : DensityState H₁) (σ : DensityState H₂) :
    (ρ.kronecker σ).mat = ρ.mat ⊗ₖ σ.mat := rfl

/-- Extend a partial assignment `g : {j : Fin n // j ≠ i} → H` with value `a` at coordinate `i`. -/
@[expose] def extendCoord {n : ℕ} {H : Type*} (i : Fin n) (a : H) (g : {j : Fin n // j ≠ i} → H)
    (j : Fin n) : H :=
  if hj : j = i then a else g ⟨j, hj⟩

@[simp] theorem extendCoord_self {n : ℕ} {H : Type*} (i : Fin n) (a : H)
    (g : {j : Fin n // j ≠ i} → H) : extendCoord i a g i = a := by
  simp [extendCoord]

@[simp] theorem extendCoord_ne {n : ℕ} {H : Type*} (i : Fin n) (a : H)
    (g : {j : Fin n // j ≠ i} → H) {j : Fin n} (hj : j ≠ i) :
    extendCoord i a g j = g ⟨j, hj⟩ := by
  simp [extendCoord, hj]

/-- Canonical equivalence `(Fin n → H) ≃ H × ({j : Fin n // j ≠ i} → H)` splitting coordinate
`i`. -/
def splitCoordEquiv {n : ℕ} (H : Type*) (i : Fin n) :
    (Fin n → H) ≃ H × ({j : Fin n // j ≠ i} → H) where
  toFun f := (f i, fun j ↦ f j.1)
  invFun p := extendCoord i p.1 p.2
  left_inv f := by ext j; by_cases hj : j = i <;> simp [extendCoord, hj]
  right_inv p := by
    rcases p with ⟨a, g⟩
    refine Prod.ext (by simp [extendCoord]) (funext fun ⟨j, hj⟩ ↦ by simp [extendCoord, hj])

/-- Coordinate-`i` partial-trace reduced matrix on an `n`-partite system `Fin n → H`. -/
@[expose] def marginalMatrix {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) : Matrix H H ℂ :=
  fun a b ↦ ∑ g : {j : Fin n // j ≠ i} → H, ρ (extendCoord i a g) (extendCoord i b g)

theorem marginalMatrix_apply {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) (a b : H) :
    marginalMatrix i ρ a b =
      ∑ g : {j : Fin n // j ≠ i} → H, ρ (extendCoord i a g) (extendCoord i b g) := rfl

/-- `marginalMatrix i` equals `Cslib.Quantum.partialTraceRight` after splitting coordinate `i`. -/
theorem marginalMatrix_eq_partialTraceRight {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    marginalMatrix i ρ =
      Cslib.Quantum.partialTraceRight
        (Matrix.reindex (splitCoordEquiv H i) (splitCoordEquiv H i) ρ) := by
  ext a b
  simp [marginalMatrix, Cslib.Quantum.partialTraceRight_apply, splitCoordEquiv]

/-- `marginalMatrix i` preserves trace. -/
theorem trace_marginalMatrix {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    (marginalMatrix i ρ).trace = ρ.trace := by
  rw [marginalMatrix_eq_partialTraceRight, Cslib.Quantum.trace_partialTraceRight,
    trace_reindex_eq]

/-- `marginalMatrix i` preserves positive semidefiniteness. -/
theorem posSemidef_marginalMatrix {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    {ρ : Matrix (Fin n → H) (Fin n → H) ℂ} (hρ : ρ.PosSemidef) :
    (marginalMatrix i ρ).PosSemidef := by
  rw [marginalMatrix_eq_partialTraceRight]
  exact Cslib.Quantum.posSemidef_partialTraceRight (posSemidef_reindex _ hρ)

/-- `marginalMatrix i` commutes with real scalar multiplication. -/
theorem marginalMatrix_real_smul {n : ℕ} {H : Type*} [Fintype H] (i : Fin n) (c : ℝ)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    marginalMatrix i (c • ρ) = c • marginalMatrix i ρ := by
  ext a b; simp [marginalMatrix, Complex.real_smul, mul_sum]

/-- `marginalMatrix i` commutes with `Cslib.Quantum.normalizeDensity`. -/
theorem marginalMatrix_normalizeDensity {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    marginalMatrix i (Cslib.Quantum.normalizeDensity ρ) =
      Cslib.Quantum.normalizeDensity (marginalMatrix i ρ) := by
  rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.normalizeDensity_apply,
    trace_marginalMatrix, marginalMatrix_real_smul]

/-- Coordinate-`i` reduced density state `Tr_{-i}(ρ) ∈ S(H)` of an `n`-partite state
`ρ ∈ S(H^{⊗ n})`. -/
@[expose] noncomputable def DensityState.marginal {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : DensityState (Fin n → H)) : DensityState H where
  mat := marginalMatrix i ρ.mat
  isDensity := ⟨posSemidef_marginalMatrix i ρ.isDensity.posSemidef,
    by rw [trace_marginalMatrix, ρ.isDensity.trace_eq_one]⟩

@[simp] theorem DensityState.marginal_mat {n : ℕ} {H : Type*} [Fintype H] (i : Fin n)
    (ρ : DensityState (Fin n → H)) : (ρ.marginal i).mat = marginalMatrix i ρ.mat := rfl

/-- `DensityState.marginal i` is continuous. -/
theorem DensityState.continuous_marginal {n : ℕ} {H : Type*} [Fintype H] (i : Fin n) :
    Continuous (DensityState.marginal i : DensityState (Fin n → H) → DensityState H) := by
  rw [continuous_densityState_iff]
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_finsetSum _ fun g _ ↦ ?_
  exact (_root_.continuous_apply (extendCoord i b g)).comp
    ((_root_.continuous_apply (extendCoord i a g)).comp continuous_densityState_mat)

/-- `n`-fold tensor product matrix `⨂_{i : Fin n} σ_i` on `Fin n → H`. -/
def piMatrix {n : ℕ} {H : Type*} (σ : Fin n → Matrix H H ℂ) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  fun f g ↦ ∏ i : Fin n, σ i (f i) (g i)

/-- Trace of `piMatrix σ` is the product of traces `∏ i, (σ i).trace`. -/
theorem trace_piMatrix {n : ℕ} {H : Type*} [Fintype H] (σ : Fin n → Matrix H H ℂ) :
    (piMatrix σ).trace = ∏ i : Fin n, (σ i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, piMatrix]
  exact (Fintype.prod_sum fun i a ↦ σ i a a).symm

/-- `piMatrix σ` is positive semidefinite when every factor `σ i` is positive semidefinite. -/
theorem posSemidef_piMatrix {n : ℕ} {H : Type*} [Finite H]
    {σ : Fin n → Matrix H H ℂ} (hσ : ∀ i, (σ i).PosSemidef) :
    (piMatrix σ).PosSemidef := by
  classical
  induction n with
  | zero =>
    have heq : piMatrix σ = (1 : Matrix (Fin 0 → H) (Fin 0 → H) ℂ) := by
      ext f g
      have hfg : f = g := Subsingleton.elim f g
      subst hfg
      simp [piMatrix]
    rw [heq]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : H × (Fin n → H) ≃ (Fin (n + 1) → H) := Fin.consEquiv (fun _ : Fin (n + 1) ↦ H)
    have hkr := posSemidef_kronecker (hσ 0) (ih fun i ↦ hσ i.succ)
    have heq : Matrix.reindex e e (σ 0 ⊗ₖ piMatrix (fun i : Fin n ↦ σ i.succ)) = piMatrix σ := by
      ext f g
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply, piMatrix,
        Fin.prod_univ_succ]
      rfl
    rw [← heq]
    exact posSemidef_reindex e hkr

/-- The `i`-th marginal of an `n`-fold product state `piMatrix σ` of trace-1 matrices is `σ i`. -/
theorem marginalMatrix_piMatrix {n : ℕ} {H : Type*} [Fintype H]
    (σ : Fin n → Matrix H H ℂ) (htr : ∀ j, (σ j).trace = 1) (i : Fin n) :
    marginalMatrix i (piMatrix σ) = σ i := by
  ext a b
  simp only [marginalMatrix, piMatrix]
  have hsplit : ∀ g : {j : Fin n // j ≠ i} → H,
      (∏ j : Fin n, σ j (extendCoord i a g j) (extendCoord i b g j)) =
        σ i a b * ∏ j : {j : Fin n // j ≠ i}, σ j.1 (g j) (g j) := fun g ↦ by
    rw [← mul_prod_erase univ _ (mem_univ i), extendCoord_self, extendCoord_self]
    congr 1
    refine Finset.prod_bij (fun j hj ↦ (⟨j, ne_of_mem_erase hj⟩ : {j : Fin n // j ≠ i}))
      (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, rfl⟩) fun j hj ↦ ?_
    simp [extendCoord_ne i _ g (ne_of_mem_erase hj)]
  simp_rw [hsplit, ← mul_sum]
  have hprod : (∑ g : {j : Fin n // j ≠ i} → H,
      ∏ j : {j : Fin n // j ≠ i}, σ j.1 (g j) (g j)) =
      ∏ j : {j : Fin n // j ≠ i}, (σ j.1).trace :=
    (Fintype.prod_sum fun (j : {j : Fin n // j ≠ i}) c ↦ σ j.1 c c).symm
  rw [hprod, prod_eq_one fun j _ ↦ htr j.1, mul_one]

/-- `n`-fold product density state `σ_0 ⊗ ⋯ ⊗ σ_{n-1} ∈ S(H^{⊗ n})`. -/
noncomputable def DensityState.pi {n : ℕ} {H : Type*} [Fintype H]
    (σ : Fin n → DensityState H) : DensityState (Fin n → H) where
  mat := piMatrix fun i ↦ (σ i).mat
  isDensity := ⟨posSemidef_piMatrix fun i ↦ (σ i).isDensity.posSemidef,
    by rw [trace_piMatrix, prod_eq_one fun i _ ↦ (σ i).isDensity.trace_eq_one]⟩

/-- The coordinate-`i` marginal of `DensityState.pi σ` is `σ i`. -/
@[simp] theorem DensityState.marginal_pi {n : ℕ} {H : Type*} [Fintype H]
    (σ : Fin n → DensityState H) (i : Fin n) :
    (DensityState.pi σ).marginal i = σ i :=
  DensityState.ext (marginalMatrix_piMatrix _ (fun j ↦ (σ j).isDensity.trace_eq_one) i)

/-! ### Completely positive maps, quantum instruments, and CPTP quantum channels -/

/-- A finite-dimensional completely positive linear map `Φ : L(ℂ^{HIn}) → L(ℂ^{HOut})` in Kraus
form `Φ(ρ) = ∑_{r : Fin rank} K_r ρ K_rᴴ`. -/
structure QuantumCPMap (HIn HOut : Type*) where
  /-- Number of Kraus operators. -/
  rank : ℕ
  /-- Kraus operator family `K_r : Matrix HOut HIn ℂ`. -/
  kraus : Fin rank → Matrix HOut HIn ℂ

namespace QuantumCPMap

variable {HIn HOut HMid W : Type*}

/-- Apply a completely positive map `Φ(ρ) = ∑_r K_r ρ K_rᴴ`. -/
@[expose] def apply [Fintype HIn] (Φ : QuantumCPMap HIn HOut) (ρ : Matrix HIn HIn ℂ) :
    Matrix HOut HOut ℂ :=
  ∑ r : Fin Φ.rank, Φ.kraus r * ρ * (Φ.kraus r)ᴴ

theorem apply_eq_sum [Fintype HIn] (Φ : QuantumCPMap HIn HOut) (ρ : Matrix HIn HIn ℂ) :
    Φ.apply ρ = ∑ r : Fin Φ.rank, Φ.kraus r * ρ * (Φ.kraus r)ᴴ := rfl

/-- Heisenberg adjoint evaluated at identity `Φ†(I) = ∑_r K_rᴴ K_r`. -/
@[expose] def dualOne [Fintype HOut] (Φ : QuantumCPMap HIn HOut) : Matrix HIn HIn ℂ :=
  ∑ r : Fin Φ.rank, (Φ.kraus r)ᴴ * Φ.kraus r

theorem dualOne_eq_sum [Fintype HOut] (Φ : QuantumCPMap HIn HOut) :
    Φ.dualOne = ∑ r : Fin Φ.rank, (Φ.kraus r)ᴴ * Φ.kraus r := rfl

@[simp] theorem apply_zero [Fintype HIn] (Φ : QuantumCPMap HIn HOut) : Φ.apply 0 = 0 := by
  simp [apply]

theorem apply_add [Fintype HIn] (Φ : QuantumCPMap HIn HOut) (ρ σ : Matrix HIn HIn ℂ) :
    Φ.apply (ρ + σ) = Φ.apply ρ + Φ.apply σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]

theorem apply_smul [Fintype HIn] (Φ : QuantumCPMap HIn HOut) (c : ℂ) (ρ : Matrix HIn HIn ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ := by
  ext o₁ o₂
  simp only [apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i₂ _ ↦ ?_
  have h1 : (∑ x : HIn, Φ.kraus r o₁ x * (c * ρ x i₂)) =
      c * ∑ x : HIn, Φ.kraus r o₁ x * ρ x i₂ := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  ring

theorem apply_real_smul [Fintype HIn] (Φ : QuantumCPMap HIn HOut) (c : ℝ)
    (ρ : Matrix HIn HIn ℂ) : Φ.apply (c • ρ) = c • Φ.apply ρ := by
  simpa [Complex.real_smul] using Φ.apply_smul (c : ℂ) ρ

theorem apply_sum [Fintype HIn] {ι : Type*} (Φ : QuantumCPMap HIn HOut) (s : Finset ι)
    (f : ι → Matrix HIn HIn ℂ) :
    Φ.apply (∑ i ∈ s, f i) = ∑ i ∈ s, Φ.apply (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, apply_add, ih]

/-- `Φ.apply` preserves positive semidefiniteness. -/
theorem posSemidef_apply [Fintype HIn] (Φ : QuantumCPMap HIn HOut)
    {ρ : Matrix HIn HIn ℂ} (hρ : ρ.PosSemidef) : (Φ.apply ρ).PosSemidef :=
  posSemidef_sum _ fun r _ ↦ hρ.mul_mul_conjTranspose_same (Φ.kraus r)

/-- `Φ.dualOne` is positive semidefinite. -/
theorem posSemidef_dualOne [Fintype HOut] (Φ : QuantumCPMap HIn HOut) :
    Φ.dualOne.PosSemidef :=
  posSemidef_sum _ fun r _ ↦ posSemidef_conjTranspose_mul_self (Φ.kraus r)

/-- Trace duality identity `Tr(Φ(ρ)) = Tr(Φ†(I) · ρ)`. -/
theorem trace_apply [Fintype HIn] [Fintype HOut] (Φ : QuantumCPMap HIn HOut)
    (ρ : Matrix HIn HIn ℂ) :
    (Φ.apply ρ).trace = (Φ.dualOne * ρ).trace := by
  simp only [apply, dualOne, trace_sum, sum_mul]
  exact sum_congr rfl fun r _ ↦ trace_mul_cycle (Φ.kraus r) ρ (Φ.kraus r)ᴴ

/-- `Φ.apply` is continuous in `ρ`. -/
theorem continuous_apply [Fintype HIn] (Φ : QuantumCPMap HIn HOut) :
    Continuous Φ.apply := by
  refine continuous_pi fun o₁ ↦ continuous_pi fun o₂ ↦ ?_
  simp only [apply, Matrix.sum_apply, Matrix.mul_apply]
  refine continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun i₂ _ ↦ ?_
  refine (continuous_finsetSum _ fun i₁ _ ↦ ?_).mul continuous_const
  exact continuous_const.mul ((_root_.continuous_apply i₂).comp (_root_.continuous_apply i₁))

/-- Identity CP map `ρ ↦ ρ`. -/
def id (H : Type*) [DecidableEq H] : QuantumCPMap H H where
  rank := 1
  kraus _ := 1

@[simp] theorem apply_id {H : Type*} [Fintype H] [DecidableEq H] (ρ : Matrix H H ℂ) :
    (QuantumCPMap.id H).apply ρ = ρ := by
  rw [QuantumCPMap.id, apply, Finset.univ_unique, sum_singleton]
  simp

@[simp] theorem dualOne_id {H : Type*} [Fintype H] [DecidableEq H] :
    (QuantumCPMap.id H).dualOne = 1 := by
  rw [QuantumCPMap.id, dualOne, Finset.univ_unique, sum_singleton]
  simp

/-- Composition `Ψ ∘ Φ` of two CP maps. -/
def comp [Fintype HMid] (Ψ : QuantumCPMap HMid HOut) (Φ : QuantumCPMap HIn HMid) :
    QuantumCPMap HIn HOut where
  rank := Ψ.rank * Φ.rank
  kraus p :=
    let q := finProdFinEquiv.symm p
    Ψ.kraus q.1 * Φ.kraus q.2

@[simp] theorem apply_comp [Fintype HIn] [Fintype HMid]
    (Ψ : QuantumCPMap HMid HOut) (Φ : QuantumCPMap HIn HMid) (ρ : Matrix HIn HIn ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  have heq := Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin Ψ.rank × Fin Φ.rank ↦
      (Ψ.kraus q.1 * Φ.kraus q.2) * ρ * (Ψ.kraus q.1 * Φ.kraus q.2)ᴴ)
  dsimp only [comp, apply]
  rw [heq, Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem dualOne_comp [Fintype HMid] [Fintype HOut]
    (Ψ : QuantumCPMap HMid HOut) (Φ : QuantumCPMap HIn HMid) :
    (Ψ.comp Φ).dualOne = ∑ r : Fin Φ.rank, (Φ.kraus r)ᴴ * Ψ.dualOne * Φ.kraus r := by
  have heq := Equiv.sum_comp finProdFinEquiv.symm
    (fun q : Fin Ψ.rank × Fin Φ.rank ↦
      (Ψ.kraus q.1 * Φ.kraus q.2)ᴴ * (Ψ.kraus q.1 * Φ.kraus q.2))
  dsimp only [comp, dualOne]
  rw [heq, Fintype.sum_prod_type, sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- Reindex input and output Hilbert spaces of a CP map via equivalences. -/
@[expose] def reindex (eIn : HIn ≃ HMid) (eOut : HOut ≃ W) (Φ : QuantumCPMap HIn HOut) :
    QuantumCPMap HMid W where
  rank := Φ.rank
  kraus r := Matrix.reindex eOut eIn (Φ.kraus r)

@[simp] theorem rank_reindex (eIn : HIn ≃ HMid) (eOut : HOut ≃ W) (Φ : QuantumCPMap HIn HOut) :
    (Φ.reindex eIn eOut).rank = Φ.rank := rfl

@[simp] theorem kraus_reindex (eIn : HIn ≃ HMid) (eOut : HOut ≃ W) (Φ : QuantumCPMap HIn HOut)
    (r : Fin Φ.rank) :
    (Φ.reindex eIn eOut).kraus r = Matrix.reindex eOut eIn (Φ.kraus r) := rfl

theorem apply_reindex [Fintype HIn] [Fintype HMid]
    (eIn : HIn ≃ HMid) (eOut : HOut ≃ W) (Φ : QuantumCPMap HIn HOut)
    (ρ : Matrix HMid HMid ℂ) :
    (Φ.reindex eIn eOut).apply ρ =
      Matrix.reindex eOut eOut (Φ.apply (Matrix.reindex eIn.symm eIn.symm ρ)) := by
  ext w₁ w₂
  simp only [reindex, apply, Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, conjTranspose_apply, Equiv.symm_symm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp eIn]
  refine sum_congr rfl fun i₂ _ ↦ ?_
  rw [← Equiv.sum_comp eIn]
  simp

theorem dualOne_reindex [Fintype HOut] [Fintype W]
    (eIn : HIn ≃ HMid) (eOut : HOut ≃ W) (Φ : QuantumCPMap HIn HOut) :
    (Φ.reindex eIn eOut).dualOne = Matrix.reindex eIn eIn Φ.dualOne := by
  ext m₁ m₂
  simp only [reindex, dualOne, Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, conjTranspose_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp eOut]
  simp

/-- Left amplification `I_W ⊗ Φ : L(ℂ^{W × HIn}) → L(ℂ^{W × HOut})`. -/
@[expose] def amplifyLeft (W : Type*) [DecidableEq W] (Φ : QuantumCPMap HIn HOut) :
    QuantumCPMap (W × HIn) (W × HOut) where
  rank := Φ.rank
  kraus r := (1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r

@[simp] theorem rank_amplifyLeft (W : Type*) [DecidableEq W] (Φ : QuantumCPMap HIn HOut) :
    (Φ.amplifyLeft W).rank = Φ.rank := rfl

@[simp] theorem kraus_amplifyLeft (W : Type*) [DecidableEq W] (Φ : QuantumCPMap HIn HOut)
    (r : Fin Φ.rank) :
    (Φ.amplifyLeft W).kraus r = (1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r := rfl

theorem apply_amplifyLeft_kronecker [Fintype W] [DecidableEq W] [Fintype HIn]
    (Φ : QuantumCPMap HIn HOut) (σ : Matrix W W ℂ) (ρ : Matrix HIn HIn ℂ) :
    (Φ.amplifyLeft W).apply (σ ⊗ₖ ρ) = σ ⊗ₖ Φ.apply ρ := by
  have hterm : ∀ r : Fin Φ.rank,
      (((1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r) * (σ ⊗ₖ ρ) * ((1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r)ᴴ) =
        σ ⊗ₖ (Φ.kraus r * ρ * (Φ.kraus r)ᴴ) := fun r ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  dsimp only [amplifyLeft, apply]
  simp_rw [hterm]
  ext ⟨w₁, o₁⟩ ⟨w₂, o₂⟩
  simp [Matrix.sum_apply, mul_sum]

theorem dualOne_amplifyLeft [Fintype W] [DecidableEq W] [Fintype HOut]
    (Φ : QuantumCPMap HIn HOut) :
    (Φ.amplifyLeft W).dualOne = (1 : Matrix W W ℂ) ⊗ₖ Φ.dualOne := by
  have hterm : ∀ r : Fin Φ.rank,
      ((1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ Φ.kraus r) =
        (1 : Matrix W W ℂ) ⊗ₖ ((Φ.kraus r)ᴴ * Φ.kraus r) := fun r ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  dsimp only [amplifyLeft, dualOne]
  simp_rw [hterm]
  ext ⟨w₁, i₁⟩ ⟨w₂, i₂⟩
  simp [Matrix.sum_apply, mul_sum]

end QuantumCPMap

/-- A family of CP maps `{Φ_a}_{a : Fin m}` forms a quantum instrument (trace-preserving sum) iff
`∑_a Φ_a†(I) = I`. -/
@[expose] def IsTracePreservingFamily {HIn HOut : Type*} [Fintype HOut] [DecidableEq HIn] {m : ℕ}
    (op : Fin m → QuantumCPMap HIn HOut) : Prop :=
  ∑ a : Fin m, (op a).dualOne = 1

theorem isTracePreservingFamily_iff {HIn HOut : Type*} [Fintype HOut] [DecidableEq HIn] {m : ℕ}
    {op : Fin m → QuantumCPMap HIn HOut} :
    IsTracePreservingFamily op ↔ ∑ a : Fin m, (op a).dualOne = 1 := Iff.rfl

/-- Sum of traces over a trace-preserving CP-map family equals the input trace. -/
theorem sum_trace_of_isTracePreservingFamily {HIn HOut : Type*}
    [Fintype HIn] [Fintype HOut] [DecidableEq HIn] {m : ℕ}
    {op : Fin m → QuantumCPMap HIn HOut} (hTP : IsTracePreservingFamily op)
    (ρ : Matrix HIn HIn ℂ) :
    ∑ a : Fin m, ((op a).apply ρ).trace = ρ.trace := by
  simp_rw [QuantumCPMap.trace_apply]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hTP, Matrix.one_mul]

/-- Real-trace conservation for a quantum instrument. -/
theorem sum_trace_re_of_isTracePreservingFamily {HIn HOut : Type*}
    [Fintype HIn] [Fintype HOut] [DecidableEq HIn] {m : ℕ}
    {op : Fin m → QuantumCPMap HIn HOut} (hTP : IsTracePreservingFamily op)
    (ρ : Matrix HIn HIn ℂ) :
    ∑ a : Fin m, ((op a).apply ρ).trace.re = ρ.trace.re := by
  rw [← Complex.re_sum, sum_trace_of_isTracePreservingFamily hTP ρ]

/-- Post-composing a quantum instrument with a trace-preserving CP map preserves
`IsTracePreservingFamily`. -/
theorem IsTracePreservingFamily.comp_left {HIn HMid HOut : Type*}
    [Fintype HMid] [Fintype HOut] [DecidableEq HIn] [DecidableEq HMid] {m : ℕ}
    {Ψ : QuantumCPMap HMid HOut} (hΨ : Ψ.dualOne = 1)
    {op : Fin m → QuantumCPMap HIn HMid} (hTP : IsTracePreservingFamily op) :
    IsTracePreservingFamily (fun a ↦ Ψ.comp (op a)) := by
  unfold IsTracePreservingFamily
  simp_rw [QuantumCPMap.dualOne_comp, hΨ, Matrix.mul_one]
  exact hTP

/-- Reindexing a quantum instrument preserves `IsTracePreservingFamily`. -/
theorem IsTracePreservingFamily.reindex {HIn HOut HIn' HOut' : Type*}
    [Fintype HOut] [Fintype HOut'] [DecidableEq HIn] [DecidableEq HIn'] {m : ℕ}
    (eIn : HIn ≃ HIn') (eOut : HOut ≃ HOut')
    {op : Fin m → QuantumCPMap HIn HOut} (hTP : IsTracePreservingFamily op) :
    IsTracePreservingFamily (fun a ↦ (op a).reindex eIn eOut) := by
  unfold IsTracePreservingFamily
  simp_rw [QuantumCPMap.dualOne_reindex]
  ext i j
  have h : (∑ a : Fin m, (op a).dualOne) (eIn.symm i) (eIn.symm j) =
      (1 : Matrix HIn HIn ℂ) (eIn.symm i) (eIn.symm j) := by rw [hTP]
  simpa [Matrix.sum_apply, Matrix.one_apply] using h

/-- Left-amplifying a quantum instrument by `I_W` preserves `IsTracePreservingFamily`. -/
theorem IsTracePreservingFamily.amplifyLeft {W HIn HOut : Type*}
    [Fintype W] [DecidableEq W] [Fintype HOut] [DecidableEq HIn] {m : ℕ}
    {op : Fin m → QuantumCPMap HIn HOut} (hTP : IsTracePreservingFamily op) :
    IsTracePreservingFamily (fun a ↦ (op a).amplifyLeft W) := by
  unfold IsTracePreservingFamily
  simp_rw [QuantumCPMap.dualOne_amplifyLeft]
  have heq : (∑ a : Fin m, (1 : Matrix W W ℂ) ⊗ₖ (op a).dualOne) =
      (1 : Matrix W W ℂ) ⊗ₖ (∑ a : Fin m, (op a).dualOne) := by
    ext ⟨w₁, i₁⟩ ⟨w₂, i₂⟩; simp [Matrix.sum_apply, mul_sum]
  rw [heq, hTP, one_kronecker_one]

/-- A finite-dimensional completely positive trace-preserving (CPTP) quantum channel
`Φ : L(ℂ^{HIn}) → L(ℂ^{HOut})`. -/
structure QuantumChannel (HIn HOut : Type*) [Fintype HOut] [DecidableEq HIn]
    extends QuantumCPMap HIn HOut where
  /-- Trace-preservation condition `∑_r K_rᴴ K_r = I`. -/
  trace_preserving : toQuantumCPMap.dualOne = 1

namespace QuantumChannel

section Basic

variable {HIn HOut : Type*} [Fintype HOut] [DecidableEq HIn]

/-- Apply a CPTP channel to a matrix. -/
@[expose] def apply [Fintype HIn] (Φ : QuantumChannel HIn HOut) (ρ : Matrix HIn HIn ℂ) :
    Matrix HOut HOut ℂ :=
  Φ.toQuantumCPMap.apply ρ

theorem apply_eq_cpApply [Fintype HIn] (Φ : QuantumChannel HIn HOut) (ρ : Matrix HIn HIn ℂ) :
    Φ.apply ρ = Φ.toQuantumCPMap.apply ρ := rfl

theorem apply_add [Fintype HIn] (Φ : QuantumChannel HIn HOut) (ρ σ : Matrix HIn HIn ℂ) :
    Φ.apply (ρ + σ) = Φ.apply ρ + Φ.apply σ :=
  Φ.toQuantumCPMap.apply_add ρ σ

theorem apply_smul [Fintype HIn] (Φ : QuantumChannel HIn HOut) (c : ℂ) (ρ : Matrix HIn HIn ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ :=
  Φ.toQuantumCPMap.apply_smul c ρ

theorem apply_real_smul [Fintype HIn] (Φ : QuantumChannel HIn HOut) (c : ℝ)
    (ρ : Matrix HIn HIn ℂ) :
    Φ.apply (c • ρ) = c • Φ.apply ρ :=
  Φ.toQuantumCPMap.apply_real_smul c ρ

theorem apply_sum [Fintype HIn] {ι : Type*} (Φ : QuantumChannel HIn HOut) (s : Finset ι)
    (f : ι → Matrix HIn HIn ℂ) :
    Φ.apply (∑ i ∈ s, f i) = ∑ i ∈ s, Φ.apply (f i) :=
  Φ.toQuantumCPMap.apply_sum s f

theorem posSemidef_apply [Fintype HIn] (Φ : QuantumChannel HIn HOut)
    {ρ : Matrix HIn HIn ℂ} (hρ : ρ.PosSemidef) : (Φ.apply ρ).PosSemidef :=
  Φ.toQuantumCPMap.posSemidef_apply hρ

@[simp] theorem trace_apply [Fintype HIn] (Φ : QuantumChannel HIn HOut)
    (ρ : Matrix HIn HIn ℂ) : (Φ.apply ρ).trace = ρ.trace := by
  rw [apply, QuantumCPMap.trace_apply, Φ.trace_preserving, Matrix.one_mul]

/-- A CPTP quantum channel maps density matrices to density matrices. -/
theorem isDensityMatrix_apply [Fintype HIn] (Φ : QuantumChannel HIn HOut)
    {ρ : Matrix HIn HIn ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef_apply hρ.posSemidef, by rw [Φ.trace_apply, hρ.trace_eq_one]⟩

/-- Singleton quantum instrument from a CPTP channel. -/
theorem isTracePreservingFamily_singleton (Φ : QuantumChannel HIn HOut) :
    IsTracePreservingFamily (fun _ : Fin 1 ↦ Φ.toQuantumCPMap) := by
  simpa [IsTracePreservingFamily, Finset.card_fin] using Φ.trace_preserving

/-- Canonical equivalence `Fin (anc * Fintype.card Q) ≃ Fin anc × Q`. -/
@[expose] noncomputable def ancProdEquiv (anc : ℕ) (Q : Type*) [Fintype Q] :
    Fin (anc * Fintype.card Q) ≃ Fin anc × Q :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin anc)) (Fintype.equivFin Q).symm)

theorem ancProdEquiv_eq (anc : ℕ) (Q : Type*) [Fintype Q] :
    ancProdEquiv anc Q =
      finProdFinEquiv.symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin anc)) (Fintype.equivFin Q).symm) := rfl

/-- Amplified CP map `I_{Fin anc} ⊗ Φ` acting on `Fin (anc * |HIn|) → Fin (anc * |HOut|)`. -/
@[expose] noncomputable def amplifiedCP [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    QuantumCPMap (Fin (anc * Fintype.card HIn)) (Fin (anc * Fintype.card HOut)) :=
  (Φ.toQuantumCPMap.amplifyLeft (Fin anc)).reindex
    (ancProdEquiv anc HIn).symm (ancProdEquiv anc HOut).symm

@[simp] theorem rank_amplifiedCP [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    (Φ.amplifiedCP anc).rank = Φ.rank := rfl

@[simp] theorem kraus_amplifiedCP [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut)
    (r : Fin Φ.rank) :
    (Φ.amplifiedCP anc).kraus r =
      Matrix.reindex (ancProdEquiv anc HOut).symm (ancProdEquiv anc HIn).symm
        ((1 : Matrix (Fin anc) (Fin anc) ℂ) ⊗ₖ Φ.kraus r) := rfl

/-- `amplifiedCP anc Φ` is trace-preserving. -/
theorem dualOne_amplifiedCP [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    (Φ.amplifiedCP anc).dualOne = 1 := by
  have h := (Φ.isTracePreservingFamily_singleton.amplifyLeft (W := Fin anc)).reindex
    (ancProdEquiv anc HIn).symm (ancProdEquiv anc HOut).symm
  simpa [IsTracePreservingFamily, Finset.card_fin, amplifiedCP] using h

/-- Amplified CPTP channel `I_{Fin anc} ⊗ Φ`. -/
@[expose] noncomputable def amplified [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    QuantumChannel (Fin (anc * Fintype.card HIn)) (Fin (anc * Fintype.card HOut)) :=
  ⟨Φ.amplifiedCP anc, Φ.dualOne_amplifiedCP anc⟩

@[simp] theorem toQuantumCPMap_amplified [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    (Φ.amplified anc).toQuantumCPMap = Φ.amplifiedCP anc := rfl

@[simp] theorem rank_amplified [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut) :
    (Φ.amplified anc).rank = Φ.rank := rfl

@[simp] theorem kraus_amplified [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut)
    (r : Fin Φ.rank) :
    (Φ.amplified anc).kraus r =
      Matrix.reindex (ancProdEquiv anc HOut).symm (ancProdEquiv anc HIn).symm
        ((1 : Matrix (Fin anc) (Fin anc) ℂ) ⊗ₖ Φ.kraus r) := rfl

/-- `amplified anc Φ` depends only on the superoperator `Φ.apply`, not on the Kraus basis. -/
theorem apply_amplified_eq [Fintype HIn] (anc : ℕ) (Φ : QuantumChannel HIn HOut)
    (ρ : Matrix (Fin (anc * Fintype.card HIn)) (Fin (anc * Fintype.card HIn)) ℂ) :
    (Φ.amplified anc).apply ρ =
      Matrix.reindex (ancProdEquiv anc HOut).symm (ancProdEquiv anc HOut).symm
        (Matrix.of fun p₁ p₂ ↦ Φ.apply (Matrix.of fun x₁ x₂ ↦
          ρ ((ancProdEquiv anc HIn).symm (p₁.1, x₁))
            ((ancProdEquiv anc HIn).symm (p₂.1, x₂))) p₁.2 p₂.2) := by
  change (Φ.amplifiedCP anc).apply ρ = _
  unfold amplifiedCP
  rw [QuantumCPMap.apply_reindex]
  congr 1
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [apply, QuantumCPMap.amplifyLeft, QuantumCPMap.apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.of_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single a₂]
  · simp only [↓reduceIte, one_mul]
    refine sum_congr rfl fun x₂ _ ↦ ?_
    congr 1
    rw [sum_eq_single a₁ (fun a' _ ha' ↦ by simp [Ne.symm ha']) (by simp)]
    simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

/-- Isometric / unitary quantum channel `ρ ↦ V ρ Vᴴ` for `Vᴴ * V = 1`. -/
@[expose] def ofIsometry (V : Matrix HOut HIn ℂ) (hV : Vᴴ * V = 1) : QuantumChannel HIn HOut where
  rank := 1
  kraus _ := V
  trace_preserving := by
    rw [QuantumCPMap.dualOne, Finset.univ_unique, sum_singleton]
    exact hV

@[simp] theorem rank_ofIsometry (V : Matrix HOut HIn ℂ) (hV : Vᴴ * V = 1) :
    (ofIsometry V hV).rank = 1 := rfl

@[simp] theorem kraus_ofIsometry (V : Matrix HOut HIn ℂ) (hV : Vᴴ * V = 1) (r : Fin 1) :
    (ofIsometry V hV).kraus r = V := rfl

@[simp] theorem apply_ofIsometry [Fintype HIn] (V : Matrix HOut HIn ℂ) (hV : Vᴴ * V = 1)
    (ρ : Matrix HIn HIn ℂ) :
    (ofIsometry V hV).apply ρ = V * ρ * Vᴴ := by
  rw [ofIsometry, apply, QuantumCPMap.apply, Finset.univ_unique, sum_singleton]

end Basic

/-- Trace-out-and-prepare channel `ρ ↦ (Tr ρ) • σ.mat` preparing a fixed density state `σ`. -/
noncomputable def constState (HIn : Type*) [Fintype HIn] [DecidableEq HIn]
    {HOut : Type*} [Fintype HOut] (σ : DensityState HOut) :
    QuantumChannel HIn HOut :=
  let hS := exists_conjTranspose_mul_self_of_posSemidef σ.isDensity.posSemidef
  let S : Matrix HOut HOut ℂ := hS.choose
  let e := finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Fintype.equivFin HOut).symm (Fintype.equivFin HIn).symm)
  let K : Fin (Fintype.card HOut * Fintype.card HIn) → Matrix HOut HIn ℂ :=
    fun p ↦ Matrix.of fun y x ↦ if x = (e p).2 then S y (e p).1 else 0
  { rank := Fintype.card HOut * Fintype.card HIn
    kraus := K
    trace_preserving := by
      obtain ⟨hSh, hS2⟩ := hS.choose_spec
      ext x₁ x₂
      have heq := Equiv.sum_comp e (fun q : HOut × HIn ↦
        ((Matrix.of fun (y : HOut) (x : HIn) ↦ if x = q.2 then S y q.1 else 0)ᴴ *
          Matrix.of fun (y : HOut) (x : HIn) ↦ if x = q.2 then S y q.1 else 0) x₁ x₂)
      change (∑ p, ((K p)ᴴ * K p)) x₁ x₂ = (1 : Matrix HIn HIn ℂ) x₁ x₂
      rw [Matrix.sum_apply]
      dsimp only [K]
      rw [heq, Fintype.sum_prod_type, sum_comm]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [Matrix.one_apply_eq, sum_eq_single x₁]
        · have ha : ∀ a : HOut,
              ((Matrix.of fun (y : HOut) (x : HIn) ↦ if x = x₁ then S y a else 0)ᴴ *
                Matrix.of fun (y : HOut) (x : HIn) ↦ if x = x₁ then S y a else 0) x₁ x₁ =
              σ.mat a a := fun a ↦ by
            have hmul : (Sᴴ * S) a a = σ.mat a a := by rw [hSh, hS2]
            rw [← hmul]
            simp [Matrix.mul_apply, conjTranspose_apply]
          simp_rw [ha]
          exact σ.isDensity.trace_eq_one
        · intro b _ hb
          exact sum_eq_zero fun a _ ↦ by simp [Matrix.mul_apply, Ne.symm hb]
        · simp
      · rw [Matrix.one_apply_ne hx]
        refine sum_eq_zero fun b _ ↦ sum_eq_zero fun a _ ↦ ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
        refine sum_eq_zero fun y _ ↦ ?_
        by_cases h1 : x₁ = b
        · subst h1; simp [Ne.symm hx]
        · simp [h1] }

/-- Applying `constState HIn σ` yields `ρ.trace • σ.mat`. -/
@[simp] theorem apply_constState {HIn HOut : Type*} [Fintype HIn] [DecidableEq HIn]
    [Fintype HOut] (σ : DensityState HOut) (ρ : Matrix HIn HIn ℂ) :
    (constState HIn σ).apply ρ = ρ.trace • σ.mat := by
  let hS := exists_conjTranspose_mul_self_of_posSemidef σ.isDensity.posSemidef
  let S : Matrix HOut HOut ℂ := hS.choose
  obtain ⟨hSh, hS2⟩ := hS.choose_spec
  let e := finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Fintype.equivFin HOut).symm (Fintype.equivFin HIn).symm)
  ext y₁ y₂
  have heq := Equiv.sum_comp e (fun q : HOut × HIn ↦
    ((Matrix.of fun (y : HOut) (x : HIn) ↦ if x = q.2 then S y q.1 else 0) * ρ *
      (Matrix.of fun (y : HOut) (x : HIn) ↦ if x = q.2 then S y q.1 else 0)ᴴ) y₁ y₂)
  unfold apply constState QuantumCPMap.apply
  dsimp only
  rw [Matrix.sum_apply, heq, Fintype.sum_prod_type]
  have hterm : ∀ (a : HOut) (b : HIn),
      ((Matrix.of fun (y : HOut) (x : HIn) ↦ if x = b then S y a else 0) * ρ *
        (Matrix.of fun (y : HOut) (x : HIn) ↦ if x = b then S y a else 0)ᴴ) y₁ y₂ =
      ρ b b * (S y₁ a * Sᴴ a y₂) := fun a b ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    rw [sum_eq_single b (fun x₂ _ hx₂ ↦ by simp [hx₂]) (by simp),
      sum_eq_single b (fun x₁ _ hx₁ ↦ by simp [hx₁]) (by simp)]
    simp; ring
  simp_rw [hterm, ← sum_mul]
  change (∑ a : HOut, ρ.trace * (S y₁ a * Sᴴ a y₂)) = ρ.trace * σ.mat y₁ y₂
  rw [← mul_sum]
  congr 1
  have hmul : (S * Sᴴ) y₁ y₂ = σ.mat y₁ y₂ := by rw [hSh, hS2]
  simpa [Matrix.mul_apply] using hmul

/-- Coordinate-`i` partial-trace CPTP channel `Tr_{-i} : L(ℂ^{Fin n → H}) → L(ℂ^H)`. -/
noncomputable def partialTraceCoord {n : ℕ} (H : Type*) [Fintype H] [DecidableEq H] (i : Fin n) :
    QuantumChannel (Fin n → H) H :=
  let eg := (Fintype.equivFin ({j : Fin n // j ≠ i} → H)).symm
  let K : Fin (Fintype.card ({j : Fin n // j ≠ i} → H)) → Matrix H (Fin n → H) ℂ :=
    fun r ↦ Matrix.of fun a f ↦ if f = extendCoord i a (eg r) then 1 else 0
  { rank := Fintype.card ({j : Fin n // j ≠ i} → H)
    kraus := K
    trace_preserving := by
      ext f₁ f₂
      have heq := Equiv.sum_comp eg (fun g : {j : Fin n // j ≠ i} → H ↦
        ((Matrix.of fun (a : H) (f : Fin n → H) ↦ if f = extendCoord i a g then (1 : ℂ) else 0)ᴴ *
          Matrix.of fun (a : H) (f : Fin n → H) ↦ if f = extendCoord i a g then (1 : ℂ) else 0)
          f₁ f₂)
      change (∑ r, ((K r)ᴴ * K r)) f₁ f₂ = (1 : Matrix (Fin n → H) (Fin n → H) ℂ) f₁ f₂
      rw [Matrix.sum_apply]
      dsimp only [K]
      rw [heq]
      by_cases hf : f₁ = f₂
      · subst hf
        rw [Matrix.one_apply_eq]
        rw [sum_eq_single (fun j : {j : Fin n // j ≠ i} ↦ f₁ j.1)]
        · simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
          rw [sum_eq_single (f₁ i)]
          · have hself : f₁ = extendCoord i (f₁ i) (fun j ↦ f₁ j.1) := by
              ext j; by_cases hj : j = i <;> simp [extendCoord, hj]
            simp [← hself]
          · intro a _ ha
            have hne : f₁ ≠ extendCoord i a (fun j ↦ f₁ j.1) := fun h ↦
              ha (by simpa [extendCoord] using (congrFun h i).symm)
            simp [hne]
          · simp
        · intro g _ hg
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
          refine sum_eq_zero fun a _ ↦ ?_
          have hne : f₁ ≠ extendCoord i a g := fun h ↦
            hg (funext fun ⟨j, hj⟩ ↦ by simpa [extendCoord, hj] using (congrFun h j).symm)
          simp [hne]
        · simp
      · rw [Matrix.one_apply_ne hf]
        refine sum_eq_zero fun g _ ↦ ?_
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
        refine sum_eq_zero fun a _ ↦ ?_
        by_cases h1 : f₁ = extendCoord i a g
        · have h2 : f₂ ≠ extendCoord i a g := fun h ↦ hf (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1] }

/-- Applying `partialTraceCoord H i` computes `marginalMatrix i`. -/
@[simp] theorem apply_partialTraceCoord {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (i : Fin n) (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) :
    (partialTraceCoord H i).apply ρ = marginalMatrix i ρ := by
  let eg := (Fintype.equivFin ({j : Fin n // j ≠ i} → H)).symm
  ext a b
  have heq := Equiv.sum_comp eg (fun g : {j : Fin n // j ≠ i} → H ↦
    ((Matrix.of fun (a' : H) (f : Fin n → H) ↦ if f = extendCoord i a' g then (1 : ℂ) else 0) *
      ρ *
      (Matrix.of fun (a' : H) (f : Fin n → H) ↦ if f = extendCoord i a' g then (1 : ℂ) else 0)ᴴ)
      a b)
  unfold apply partialTraceCoord QuantumCPMap.apply marginalMatrix
  dsimp only
  rw [Matrix.sum_apply, heq]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [sum_eq_single (extendCoord i b g) (fun f₂ _ hf₂ ↦ by simp [hf₂]) (by simp),
    sum_eq_single (extendCoord i a g) (fun f₁ _ hf₁ ↦ by simp [hf₁]) (by simp)]
  simp

/-- Dephased CPTP quantum channel implementing a classical stochastic channel `p : X → Y → ℝ`. -/
noncomputable def ofClassical {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (p : X → Y → ℝ) (hnn : ∀ x y, 0 ≤ p x y) (hsum : ∀ x, ∑ y, p x y = 1) :
    QuantumChannel X Y := by
  let e := (Fintype.equivFin (X × Y)).symm
  let K : Fin (Fintype.card (X × Y)) → Matrix Y X ℂ :=
    fun r ↦ (Real.sqrt (p (e r).1 (e r).2) : ℂ) • Matrix.single (e r).2 (e r).1 1
  refine { rank := Fintype.card (X × Y), kraus := K, trace_preserving := ?_ }
  ext x₁ x₂
  have heq := Equiv.sum_comp e (fun q : X × Y ↦
    (((Real.sqrt (p q.1 q.2) : ℂ) • (Matrix.single q.2 q.1 1 : Matrix Y X ℂ))ᴴ *
      ((Real.sqrt (p q.1 q.2) : ℂ) • (Matrix.single q.2 q.1 1 : Matrix Y X ℂ))) x₁ x₂)
  change (∑ r, ((K r)ᴴ * K r)) x₁ x₂ = (1 : Matrix X X ℂ) x₁ x₂
  rw [Matrix.sum_apply]
  dsimp only [K]
  rw [heq, Fintype.sum_prod_type]
  have hsq : ∀ x y, star (Real.sqrt (p x y) : ℂ) * (Real.sqrt (p x y) : ℂ) = (p x y : ℂ) :=
    fun x y ↦ by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnn x y)]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [Matrix.one_apply_eq, sum_eq_single x₁]
    · have hy : ∀ y : Y,
          (((Real.sqrt (p x₁ y) : ℂ) • (Matrix.single y x₁ 1 : Matrix Y X ℂ))ᴴ *
            ((Real.sqrt (p x₁ y) : ℂ) • (Matrix.single y x₁ 1 : Matrix Y X ℂ))) x₁ x₁ =
          (p x₁ y : ℂ) := fun y ↦ by
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
        rw [sum_eq_single y (fun y' _ hy' ↦ by simp [Ne.symm hy']) (by simp)]
        simpa [Matrix.single_apply] using hsq x₁ y
      simp_rw [hy, ← Complex.ofReal_sum, hsum x₁, Complex.ofReal_one]
    · intro x _ hxx
      refine sum_eq_zero fun y _ ↦ ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
      exact sum_eq_zero fun y' _ ↦ by simp [hxx]
    · simp
  · rw [Matrix.one_apply_ne hx]
    refine sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_eq_zero fun y' _ ↦ ?_
    by_cases h1 : x = x₁
    · subst h1; simp [Matrix.single_apply, hx]
    · simp [Matrix.single_apply, h1]

/-- Action of `QuantumChannel.ofClassical`: `Φ(ρ) = diag(y ↦ ∑_x p(x, y) ρ_{x,x})`. -/
theorem apply_ofClassical {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : X → Y → ℝ) (hnn : ∀ x y, 0 ≤ p x y) (hsum : ∀ x, ∑ y, p x y = 1)
    (ρ : Matrix X X ℂ) :
    (ofClassical p hnn hsum).apply ρ =
      Matrix.diagonal (fun y ↦ ∑ x : X, (p x y : ℂ) * ρ x x) := by
  let e := (Fintype.equivFin (X × Y)).symm
  have hsq : ∀ x y, (Real.sqrt (p x y) : ℂ) * star (Real.sqrt (p x y) : ℂ) = (p x y : ℂ) :=
    fun x y ↦ by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnn x y)]
  ext y₁ y₂
  have heq := Equiv.sum_comp e (fun q : X × Y ↦
    (((Real.sqrt (p q.1 q.2) : ℂ) • (Matrix.single q.2 q.1 1 : Matrix Y X ℂ)) * ρ *
      ((Real.sqrt (p q.1 q.2) : ℂ) • (Matrix.single q.2 q.1 1 : Matrix Y X ℂ))ᴴ) y₁ y₂)
  unfold apply ofClassical QuantumCPMap.apply
  dsimp only
  rw [Matrix.sum_apply, heq, Fintype.sum_prod_type, sum_comm]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [Matrix.diagonal_apply_eq, sum_eq_single y₁]
    · refine sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sum_eq_single x (fun x₂ _ hx₂ ↦ by simp [Ne.symm hx₂]) (by simp),
        sum_eq_single x (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁]) (by simp)]
      simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
      calc (Real.sqrt (p x y₁) : ℂ) * ρ x x * star (Real.sqrt (p x y₁) : ℂ)
          = ((Real.sqrt (p x y₁) : ℂ) * star (Real.sqrt (p x y₁) : ℂ)) * ρ x x := by ring
        _ = (p x y₁ : ℂ) * ρ x x := by rw [hsq]
    · intro y _ hy'
      refine sum_eq_zero fun x _ ↦ ?_
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
      exact sum_eq_zero fun x₂ _ ↦ by simp [hy']
    · simp
  · rw [Matrix.diagonal_apply_ne _ hy]
    refine sum_eq_zero fun y _ ↦ sum_eq_zero fun x _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_eq_zero fun x₂ _ ↦ ?_
    by_cases h2 : y = y₂
    · subst h2; simp [Ne.symm hy]
    · simp [h2]

/-- Computational-basis measurement instrument `{P_y : ρ ↦ ρ_{y,y} |0⟩⟨0|}_{y : Fin |Y|}`. -/
noncomputable def basisMeasOp (Y : Type*) [Fintype Y]
    (b : Fin (Fintype.card Y)) : QuantumCPMap (Fin (1 * Fintype.card Y)) (Fin 1) where
  rank := 1
  kraus _ :=
    Matrix.single 0 ((ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b)) 1

/-- Action of `basisMeasOp Y b` on an ancilla-output matrix `ρ`. -/
theorem apply_basisMeasOp (Y : Type*) [Fintype Y] (b : Fin (Fintype.card Y))
    (ρ : Matrix (Fin (1 * Fintype.card Y)) (Fin (1 * Fintype.card Y)) ℂ) :
    (basisMeasOp Y b).apply ρ =
      ρ ((ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b))
        ((ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  let jy := (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b)
  ext i₁ i₂
  have h1 : i₁ = 0 := Subsingleton.elim i₁ 0
  have h2 : i₂ = 0 := Subsingleton.elim i₂ 0
  subst h1 h2
  dsimp only [basisMeasOp, QuantumCPMap.apply]
  rw [Finset.univ_unique, sum_singleton]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one]
  rw [sum_eq_single jy
      (fun k₂ _ hk₂ ↦ by simp [Matrix.single_apply, jy, Ne.symm hk₂]) (by simp),
    sum_eq_single jy
      (fun k₁ _ hk₁ ↦ by simp [jy, Ne.symm hk₁]) (by simp)]
  simp [jy]

/-- `basisMeasOp Y` is a trace-preserving quantum instrument. -/
theorem isTracePreservingFamily_basisMeasOp (Y : Type*) [Fintype Y] :
    IsTracePreservingFamily (basisMeasOp Y) := by
  unfold IsTracePreservingFamily
  ext i₁ i₂
  rw [Matrix.sum_apply]
  have hterm : ∀ b : Fin (Fintype.card Y),
      (basisMeasOp Y b).dualOne i₁ i₂ =
        if (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) = i₁ ∧
            (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) = i₂
          then 1 else 0 := fun b ↦ by
    dsimp only [basisMeasOp, QuantumCPMap.dualOne]
    rw [Finset.univ_unique, sum_singleton]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, sum_singleton,
      conjTranspose_apply, Matrix.single_apply, true_and]
    by_cases h1 : (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) = i₁ <;>
      by_cases h2 : (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) = i₂ <;>
      simp [h1, h2]
  simp_rw [hterm]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Matrix.one_apply_eq]
    rcases hp : ancProdEquiv 1 Y i₁ with ⟨a, y⟩
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    rw [sum_eq_single (Fintype.equivFin Y y)]
    · have hj : (ancProdEquiv 1 Y).symm (0, y) = i₁ := by rw [← hp, Equiv.symm_apply_apply]
      simp [hj]
    · intro b _ hb
      have hne : (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) ≠ i₁ := by
        intro h
        apply hb
        have h2 := congrArg (fun z ↦ (ancProdEquiv 1 Y z).2) h.symm
        simp only [hp, Equiv.apply_symm_apply] at h2
        rw [h2, Equiv.apply_symm_apply]
      simp [hne]
    · simp
  · rw [Matrix.one_apply_ne hi]
    refine sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : (ancProdEquiv 1 Y).symm (0, (Fintype.equivFin Y).symm b) = i₁
    · simp [h1, hi]
    · simp [h1]

end QuantumChannel

/-! ### Quantum oracle families (Section 2.2, Figures 1–2) -/

/-- A quantum oracle family `{E_θ}_{θ ∈ Θ}` mapping quantum input register `QIn` to quantum output
register `QOut` via CPTP channels whose superoperator `θ ↦ (E_θ)(ρ)` varies continuously in `θ`. -/
structure QuantumOracle (Θ QIn QOut : Type*) [TopologicalSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut] where
  /-- CPTP channel `E_θ` for parameter `θ ∈ Θ`. -/
  chan : Θ → QuantumChannel QIn QOut
  /-- Superoperator continuity `θ ↦ (chan θ).apply ρ` for every `ρ`. -/
  continuous_apply : ∀ ρ : Matrix QIn QIn ℂ, Continuous fun θ ↦ (chan θ).apply ρ

namespace QuantumOracle

variable {Θ QIn QOut : Type*} [TopologicalSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut]

/-- Joint continuity of `a ↦ (E.chan (f a)).apply (g a)` by finite-dimensional linearity. -/
theorem continuous_apply_joint (E : QuantumOracle Θ QIn QOut)
    {α : Type*} [TopologicalSpace α] {f : α → Θ} {g : α → Matrix QIn QIn ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ (E.chan (f a)).apply (g a) := by
  have hdecomp : ∀ a, g a =
      ∑ x₁ : QIn, ∑ x₂ : QIn, g a x₁ x₂ • Matrix.single x₁ x₂ (1 : ℂ) := fun a ↦ by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [sum_eq_single i (fun x _ hx ↦ sum_eq_zero fun _ _ ↦ by simp [hx]) (by simp),
      sum_eq_single j (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  have hlin : ∀ a, (E.chan (f a)).apply (g a) =
      ∑ x₁ : QIn, ∑ x₂ : QIn,
        g a x₁ x₂ • (E.chan (f a)).apply (Matrix.single x₁ x₂ 1) := fun a ↦ by
    conv_lhs => rw [hdecomp a]
    simp only [QuantumChannel.apply, QuantumCPMap.apply_sum, QuantumCPMap.apply_smul]
  simp_rw [hlin]
  refine continuous_finsetSum _ fun x₁ _ ↦ continuous_finsetSum _ fun x₂ _ ↦ ?_
  have hcoord : Continuous fun a ↦ g a x₁ x₂ :=
    (_root_.continuous_apply x₂).comp ((_root_.continuous_apply x₁).comp hg)
  exact hcoord.smul ((E.continuous_apply (Matrix.single x₁ x₂ 1)).comp hf)

/-- Joint continuity of the amplified oracle `a ↦ ((E.chan (f a)).amplified anc).apply (g a)`. -/
theorem continuous_amplified_joint (E : QuantumOracle Θ QIn QOut) (anc : ℕ)
    {α : Type*} [TopologicalSpace α] {f : α → Θ}
    {g : α → Matrix (Fin (anc * Fintype.card QIn)) (Fin (anc * Fintype.card QIn)) ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ ((E.chan (f a)).amplified anc).apply (g a) := by
  have hrw : ∀ a, ((E.chan (f a)).amplified anc).apply (g a) =
      Matrix.reindex (QuantumChannel.ancProdEquiv anc QOut).symm
        (QuantumChannel.ancProdEquiv anc QOut).symm
        (Matrix.of fun p₁ p₂ ↦ (E.chan (f a)).apply (Matrix.of fun x₁ x₂ ↦
          g a ((QuantumChannel.ancProdEquiv anc QIn).symm (p₁.1, x₁))
            ((QuantumChannel.ancProdEquiv anc QIn).symm (p₂.1, x₂))) p₁.2 p₂.2) :=
    fun a ↦ (E.chan (f a)).apply_amplified_eq anc (g a)
  simp_rw [hrw]
  refine continuous_pi fun i₁ ↦ continuous_pi fun i₂ ↦ ?_
  let p₁ := QuantumChannel.ancProdEquiv anc QOut i₁
  let p₂ := QuantumChannel.ancProdEquiv anc QOut i₂
  have hsub : Continuous fun a ↦ (Matrix.of fun x₁ x₂ : QIn ↦
      g a ((QuantumChannel.ancProdEquiv anc QIn).symm (p₁.1, x₁))
        ((QuantumChannel.ancProdEquiv anc QIn).symm (p₂.1, x₂))) :=
    continuous_pi fun x₁ ↦ continuous_pi fun x₂ ↦
      (_root_.continuous_apply ((QuantumChannel.ancProdEquiv anc QIn).symm (p₂.1, x₂))).comp
        ((_root_.continuous_apply ((QuantumChannel.ancProdEquiv anc QIn).symm (p₁.1, x₁))).comp hg)
  exact (_root_.continuous_apply p₂.2).comp
    ((_root_.continuous_apply p₁.2).comp (E.continuous_apply_joint hf hsub))

/-- Coordinate-`i` lift of a `QuantumOracle` to the `n`-fold parameter space `Fin n → Θ`. -/
@[expose] def onCoord (E : QuantumOracle Θ QIn QOut) {n : ℕ} (i : Fin n) :
    QuantumOracle (Fin n → Θ) QIn QOut where
  chan d := E.chan (d i)
  continuous_apply ρ := (E.continuous_apply ρ).comp (_root_.continuous_apply i)

/-- Dephased quantum oracle embedding a classical stochastic oracle `N : ClassicalOracle Θ X Y`. -/
noncomputable def ofClassical {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (N : ClassicalOracle Θ X Y) : QuantumOracle Θ X Y where
  chan θ := QuantumChannel.ofClassical (N.prob θ) (N.prob_nonneg θ) (N.sum_prob θ)
  continuous_apply ρ := by
    simp_rw [QuantumChannel.apply_ofClassical]
    refine continuous_pi fun y₁ ↦ continuous_pi fun y₂ ↦ ?_
    simp only [Matrix.diagonal_apply]
    by_cases h : y₁ = y₂
    · simp only [h, ↓reduceIte]
      exact continuous_finsetSum _ fun x _ ↦
        (Complex.continuous_ofReal.comp (N.continuous_prob x y₂)).mul continuous_const
    · simp only [h, ↓reduceIte]; exact continuous_const

/-- Channel of `QuantumOracle.ofClassical N` at parameter `θ`. -/
@[simp] theorem chan_ofClassical {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (ofClassical N).chan θ =
      QuantumChannel.ofClassical (N.prob θ) (N.prob_nonneg θ) (N.sum_prob θ) := by rfl

end QuantumOracle

end Papers.arxiv_2408_15570
