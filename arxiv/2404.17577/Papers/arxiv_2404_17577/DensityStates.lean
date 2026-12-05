module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2404_17577.SemigroupAppendix
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Density Matrices, Trace-Norm Duality, and Schrödinger Semigroups (`arxiv-2404.17577`)

Foundational finite-dimensional matrix-algebra infrastructure for Appendix A of `arxiv-2404.17577`,
proved under standard Lean axioms:
- Bijection between density matrices `Matrix.IsDensityMatrix` and states in
  `TauCeti.stateSpace (CStarMatrix ι ι ℂ)` (`stateOfDensity`, `densityOfState`,
  `densityStateEquiv`).
- Trace-norm / operator-norm duality on finite-dimensional matrix algebras
  (`norm_trace_mul_le_traceNorm_mul_norm`, `traceNorm_eq_sSup_norm_trace_mul`,
  `traceNorm_eq_iSup_norm_trace_mul`).
- Schrödinger-picture adjoint `schrodingerAdj`, semigroup `schrodingerSemigroup`, trace duality
  (`schrodingerSemigroup_duality`), density-matrix preservation
  (`isDensityMatrix_schrodingerSemigroup`), and star-preservation of generators of positive
  semigroups (`map_star_of_exp_pos`).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology ComplexOrder Matrix

namespace Papers.arxiv_2404_17577

/-! ### 1. Density matrices and states on `CStarMatrix ι ι ℂ` -/

section DensityStates

variable {ι : Type*} [Fintype ι]

lemma trace_mul_single_eq (M : Matrix ι ι ℂ) [DecidableEq ι] (i j : ι) :
    (Matrix.single i j (1 : ℂ) * M).trace = M j i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro l _ hl
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hl]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Continuous linear functional `A ↦ Tr(A ρ)` on `CStarMatrix ι ι ℂ` associated to `ρ`. -/
def functionalOfMatrix (ρ : Matrix ι ι ℂ) :
    StrongDual ℂ (CStarMatrix ι ι ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (CStarMatrix.ofMatrix.symm A * ρ).trace
      map_add' := fun A B ↦ by
        change ((CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B) * ρ).trace = _
        rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        change ((c • CStarMatrix.ofMatrix.symm A) * ρ).trace = _
        rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
    (∑ i : ι, ∑ j : ι, ‖ρ j i‖) fun A ↦ by
      change ‖(CStarMatrix.ofMatrix.symm A * ρ).trace‖ ≤
        (∑ i : ι, ∑ j : ι, ‖ρ j i‖) * ‖A‖
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc ‖∑ i : ι, ∑ j : ι, CStarMatrix.ofMatrix.symm A i j * ρ j i‖
          ≤ ∑ i : ι, ‖∑ j : ι, CStarMatrix.ofMatrix.symm A i j * ρ j i‖ := norm_sum_le _ _
        _ ≤ ∑ i : ι, ∑ j : ι, ‖CStarMatrix.ofMatrix.symm A i j * ρ j i‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ ≤ ∑ i : ι, ∑ j : ι, ‖ρ j i‖ * ‖A‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, mul_comm]
            have hent : ‖CStarMatrix.ofMatrix.symm A i j‖ ≤ ‖A‖ :=
              CStarMatrix.norm_entry_le_norm (M := A) (i := i) (j := j)
            exact mul_le_mul_of_nonneg_left hent (norm_nonneg _)
        _ = (∑ i : ι, ∑ j : ι, ‖ρ j i‖) * ‖A‖ := by
            simp_rw [← Finset.sum_mul]

@[simp]
lemma functionalOfMatrix_apply (ρ : Matrix ι ι ℂ) (A : CStarMatrix ι ι ℂ) :
    functionalOfMatrix ρ A = (CStarMatrix.ofMatrix.symm A * ρ).trace := (rfl)

/-- Weak-dual functional `A ↦ Tr(A ρ)` on `CStarMatrix ι ι ℂ` induced by a matrix `ρ`. -/
def stateOfDensity (ρ : Matrix ι ι ℂ) : WeakDual ℂ (CStarMatrix ι ι ℂ) :=
  StrongDual.toWeakDual (functionalOfMatrix ρ)

lemma stateOfDensity_def (ρ : Matrix ι ι ℂ) :
    stateOfDensity ρ = StrongDual.toWeakDual (functionalOfMatrix ρ) := (rfl)

@[simp]
lemma stateOfDensity_apply (ρ : Matrix ι ι ℂ) (A : CStarMatrix ι ι ℂ) :
    stateOfDensity ρ A = (CStarMatrix.ofMatrix.symm A * ρ).trace := (rfl)

/-- Matrix representing a continuous linear functional `ξ` via `ρ_{ji} = ξ(E_{ij})`. -/
def densityOfFunctional [DecidableEq ι] (ξ : StrongDual ℂ (CStarMatrix ι ι ℂ)) :
    Matrix ι ι ℂ :=
  Matrix.of fun j i ↦ ξ (CStarMatrix.stdBasis i j)

omit [Fintype ι] in
lemma densityOfFunctional_def [DecidableEq ι] (ξ : StrongDual ℂ (CStarMatrix ι ι ℂ)) :
    densityOfFunctional ξ = Matrix.of fun j i ↦ ξ (CStarMatrix.stdBasis i j) := (rfl)

omit [Fintype ι] in
@[simp]
lemma densityOfFunctional_apply [DecidableEq ι] (ξ : StrongDual ℂ (CStarMatrix ι ι ℂ))
    (j i : ι) : densityOfFunctional ξ j i = ξ (CStarMatrix.stdBasis i j) := (rfl)

/-- Density matrix representing a weak-dual functional `ψ` via `ρ_{ji} = ψ(E_{ij})`. -/
def densityOfState [DecidableEq ι] (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ)) : Matrix ι ι ℂ :=
  densityOfFunctional (WeakDual.toStrongDual ψ)

omit [Fintype ι] in
lemma densityOfState_def [DecidableEq ι] (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ)) :
    densityOfState ψ = densityOfFunctional (WeakDual.toStrongDual ψ) := (rfl)

omit [Fintype ι] in
@[simp]
lemma densityOfState_apply [DecidableEq ι] (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ)) (j i : ι) :
    densityOfState ψ j i = ψ (CStarMatrix.stdBasis i j) := (rfl)

@[simp]
lemma functionalOfMatrix_densityOfFunctional [DecidableEq ι]
    (ξ : StrongDual ℂ (CStarMatrix ι ι ℂ)) :
    functionalOfMatrix (densityOfFunctional ξ) = ξ := by
  ext A
  rw [functionalOfMatrix_apply]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    densityOfFunctional_apply]
  rfl

@[simp]
lemma densityOfFunctional_functionalOfMatrix [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    densityOfFunctional (functionalOfMatrix ρ) = ρ := by
  ext j i
  rw [densityOfFunctional_apply, functionalOfMatrix_apply, CStarMatrix.stdBasis_def,
    Equiv.symm_apply_apply]
  exact trace_mul_single_eq ρ i j

@[simp]
lemma stateOfDensity_densityOfState [DecidableEq ι] (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ)) :
    stateOfDensity (densityOfState ψ) = ψ := by
  apply DFunLike.ext
  intro A
  exact DFunLike.congr_fun
    (functionalOfMatrix_densityOfFunctional (WeakDual.toStrongDual ψ)) A

@[simp]
lemma densityOfState_stateOfDensity [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    densityOfState (stateOfDensity ρ) = ρ :=
  densityOfFunctional_functionalOfMatrix ρ

lemma trace_mul_densityOfState [DecidableEq ι] (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ))
    (A : CStarMatrix ι ι ℂ) :
    (CStarMatrix.ofMatrix.symm A * densityOfState ψ).trace = ψ A := by
  simpa only [stateOfDensity_apply] using
    DFunLike.congr_fun (stateOfDensity_densityOfState ψ) A

private lemma posSemidef_trace_mul_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let U : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (hB.isHermitian.eigenvalues i : ℂ))
  have hBspec : B = U * D * Uᴴ := by
    have h := hB.isHermitian.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have htr : (A * B).trace = ∑ i : ι, (Uᴴ * A * U) i i * (hB.isHermitian.eigenvalues i : ℂ) := by
    calc (A * B).trace
        = ((A * U * D) * Uᴴ).trace := by rw [hBspec]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (A * U * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * A * U) * D).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (Uᴴ * A * U) i i * (hB.isHermitian.eigenvalues i : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal]
  rw [htr]
  have hpsd : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg hpsd.diag_nonneg ?_
  exact Complex.le_def.mpr ⟨hB.eigenvalues_nonneg i, rfl⟩

private lemma isHermitian_of_forall_quadForm_nonneg {ρ : Matrix ι ι ℂ}
    (hρ : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (ρ *ᵥ v)) : ρ.IsHermitian := by
  classical
  have him_zero : ∀ v : ι → ℂ, (star v ⬝ᵥ (ρ *ᵥ v)).im = 0 := fun v ↦
    (Complex.le_def.mp (hρ v)).2.symm
  have hdiag (a : ι) : (ρ a a).im = 0 := by
    have h := him_zero (Pi.single a 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  ext a b
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  have h1 := him_zero (Pi.single a (1 : ℂ) + Pi.single b 1)
  have hI := him_zero (Pi.single a (1 : ℂ) + Pi.single b Complex.I)
  have heval (c : ℂ) :
      star (Pi.single a (1 : ℂ) + Pi.single b c) ⬝ᵥ
        (ρ *ᵥ (Pi.single a 1 + Pi.single b c)) =
      ρ a a + c * ρ a b + star c * ρ b a + (star c * c) * ρ b b := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.star_apply, star_add,
      Finset.mul_sum, add_mul, mul_add]
    simp only [Finset.sum_add_distrib, Pi.single_apply, apply_ite star, star_zero, star_one,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      one_mul, mul_one]
    ring
  have h1' : (ρ a a + ρ a b + ρ b a + ρ b b).im = 0 := by
    rw [heval 1] at h1
    simpa using h1
  have hI' : (ρ a a + Complex.I * ρ a b - Complex.I * ρ b a + ρ b b).im = 0 := by
    have hmul : star Complex.I * Complex.I = (1 : ℂ) := by
      simp [Complex.conj_I]
    have hstarI : star Complex.I = -Complex.I := by simp [Complex.conj_I]
    have htmp := heval Complex.I
    rw [hmul, hstarI] at htmp
    rw [htmp] at hI
    simpa [sub_eq_add_neg, add_assoc] using hI
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    hdiag a, hdiag b, zero_add, add_zero, zero_mul, one_mul] at h1' hI'
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

private lemma rankOne_cstarMatrix_nonneg (v : ι → ℂ) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v i * star (v j)) := by
  rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  · have hfac : star w ⬝ᵥ ((Matrix.of fun i j ↦ v i * star (v j)) *ᵥ w) =
        star (∑ j : ι, v j * star (w j)) * (∑ i : ι, v i * star (w i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac]
    exact star_mul_self_nonneg _

/-- A matrix `ρ` defines a state `stateOfDensity ρ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ)` if
and only if `ρ` is a density matrix (`ρ.IsDensityMatrix`). -/
theorem stateOfDensity_mem_stateSpace_iff (ρ : Matrix ι ι ℂ) :
    stateOfDensity ρ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ) ↔ ρ.IsDensityMatrix := by
  classical
  rw [TauCeti.mem_stateSpace_iff_map_one, Matrix.isDensityMatrix_iff]
  have hone_symm : CStarMatrix.ofMatrix.symm (1 : CStarMatrix ι ι ℂ) = 1 := rfl
  constructor
  · rintro ⟨hpos, hone⟩
    have htr : ρ.trace = 1 := by
      simpa only [stateOfDensity_apply, hone_symm, Matrix.one_mul] using hone
    have hquad : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (ρ *ᵥ v) := fun v ↦ by
      let M : CStarMatrix ι ι ℂ := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v i * star (v j))
      have hM : 0 ≤ M := rankOne_cstarMatrix_nonneg v
      have heq : stateOfDensity ρ M = star v ⬝ᵥ (ρ *ᵥ v) := by
        rw [stateOfDensity_apply]
        simp only [M, Equiv.symm_apply_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [← heq]
      exact hpos M hM
    exact ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_forall_quadForm_nonneg hquad) hquad, htr⟩
  · rintro ⟨hpsd, htr⟩
    refine ⟨fun A hA ↦ ?_, ?_⟩
    · rw [stateOfDensity_apply]
      exact posSemidef_trace_mul_nonneg (CStarMatrix.nonneg_iff_posSemidef.mp hA) hpsd
    · simpa only [stateOfDensity_apply, hone_symm, Matrix.one_mul] using htr

theorem isDensityMatrix_densityOfState_iff [DecidableEq ι]
    (ψ : WeakDual ℂ (CStarMatrix ι ι ℂ)) :
    (densityOfState ψ).IsDensityMatrix ↔ ψ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ) := by
  rw [← stateOfDensity_mem_stateSpace_iff, stateOfDensity_densityOfState]

/-- Canonical bijection between density matrices and states on `CStarMatrix ι ι ℂ`. -/
def densityStateEquiv [DecidableEq ι] :
    {ρ : Matrix ι ι ℂ // ρ.IsDensityMatrix} ≃
      {ψ : WeakDual ℂ (CStarMatrix ι ι ℂ) // ψ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ)} where
  toFun ρ := ⟨stateOfDensity ρ.1, (stateOfDensity_mem_stateSpace_iff ρ.1).mpr ρ.2⟩
  invFun ψ := ⟨densityOfState ψ.1, (isDensityMatrix_densityOfState_iff ψ.1).mpr ψ.2⟩
  left_inv ρ := Subtype.ext (densityOfState_stateOfDensity ρ.1)
  right_inv ψ := Subtype.ext (stateOfDensity_densityOfState ψ.1)

@[simp]
lemma densityStateEquiv_apply [DecidableEq ι] (ρ : {ρ : Matrix ι ι ℂ // ρ.IsDensityMatrix}) :
    (densityStateEquiv ρ : WeakDual ℂ (CStarMatrix ι ι ℂ)) = stateOfDensity ρ.1 := (rfl)

@[simp]
lemma densityStateEquiv_symm_apply [DecidableEq ι]
    (ψ : {ψ : WeakDual ℂ (CStarMatrix ι ι ℂ) // ψ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ)}) :
    (densityStateEquiv.symm ψ : Matrix ι ι ℂ) = densityOfState ψ.1 := (rfl)

end DensityStates

/-! ### 2. Trace-norm / operator-norm duality on `CStarMatrix ι ι ℂ` -/

section TraceNormDuality

variable {ι : Type*} [Fintype ι]

private lemma norm_cstarMatrix_ofMatrix_unitary_le_one [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖CStarMatrix.ofMatrix U‖ ≤ 1 := by
  have hone_symm : CStarMatrix.ofMatrix.symm (1 : CStarMatrix ι ι ℂ) = 1 := rfl
  have hstar : star (CStarMatrix.ofMatrix U) * CStarMatrix.ofMatrix U = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      Equiv.symm_apply_apply, hone_symm, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU
  have hone_le : ‖(1 : CStarMatrix ι ι ℂ)‖ ≤ 1 := by
    have h1 : ‖(1 : CStarMatrix ι ι ℂ)‖ * ‖(1 : CStarMatrix ι ι ℂ)‖ =
        ‖(1 : CStarMatrix ι ι ℂ)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
    nlinarith [norm_nonneg (1 : CStarMatrix ι ι ℂ)]
  have hsq : ‖CStarMatrix.ofMatrix U‖ * ‖CStarMatrix.ofMatrix U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hstar]
    exact hone_le
  nlinarith [norm_nonneg (CStarMatrix.ofMatrix U)]

private lemma norm_trace_posSemidef_mul_le {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (N : CStarMatrix ι ι ℂ) :
    ‖(P * CStarMatrix.ofMatrix.symm N).trace‖ ≤ P.traceNorm * ‖N‖ := by
  classical
  let U : Matrix ι ι ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let hU : U ∈ Matrix.unitaryGroup ι ℂ := hP.isHermitian.eigenvectorUnitary.2
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (hP.isHermitian.eigenvalues i : ℂ))
  have hPspec : P = U * D * Uᴴ := by
    have h := hP.isHermitian.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Function.comp_def] using h
  let W : CStarMatrix ι ι ℂ := CStarMatrix.ofMatrix Uᴴ * N * CStarMatrix.ofMatrix U
  have hW_symm : CStarMatrix.ofMatrix.symm W = Uᴴ * CStarMatrix.ofMatrix.symm N * U := by
    simp only [W, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply]
  have htr : (P * CStarMatrix.ofMatrix.symm N).trace =
      ∑ i : ι, (hP.isHermitian.eigenvalues i : ℂ) * W i i := by
    calc (P * CStarMatrix.ofMatrix.symm N).trace
        = (U * (D * Uᴴ * CStarMatrix.ofMatrix.symm N)).trace := by
          rw [hPspec]; simp only [Matrix.mul_assoc]
      _ = ((D * Uᴴ * CStarMatrix.ofMatrix.symm N) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * CStarMatrix.ofMatrix.symm W).trace := by
          rw [hW_symm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (hP.isHermitian.eigenvalues i : ℂ) * W i i := by
          simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]; rfl
  have hU_le : ‖CStarMatrix.ofMatrix U‖ ≤ 1 := norm_cstarMatrix_ofMatrix_unitary_le_one hU
  have hUstar_le : ‖CStarMatrix.ofMatrix Uᴴ‖ ≤ 1 := by
    have hmem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    exact norm_cstarMatrix_ofMatrix_unitary_le_one hmem
  have hW_le : ‖W‖ ≤ ‖N‖ := by
    calc ‖W‖ ≤ ‖CStarMatrix.ofMatrix Uᴴ * N‖ * ‖CStarMatrix.ofMatrix U‖ := norm_mul_le _ _
      _ ≤ (‖CStarMatrix.ofMatrix Uᴴ‖ * ‖N‖) * ‖CStarMatrix.ofMatrix U‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖N‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUstar_le (norm_nonneg N)) hU_le
            (norm_nonneg _) (by positivity)
      _ = ‖N‖ := by ring
  rw [htr, hP.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  calc ‖∑ i : ι, (hP.isHermitian.eigenvalues i : ℂ) * W i i‖
      ≤ ∑ i : ι, ‖(hP.isHermitian.eigenvalues i : ℂ) * W i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, |hP.isHermitian.eigenvalues i| * ‖N‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((CStarMatrix.norm_entry_le_norm (M := W) (i := i) (j := i)).trans hW_le)
          (abs_nonneg _)
    _ = (∑ i : ι, |hP.isHermitian.eigenvalues i|) * ‖N‖ := by rw [← Finset.sum_mul]

/-- **Trace-norm / operator-norm duality (upper bound)**:
`‖Tr(B M)‖ ≤ ‖B‖₁ ‖M‖` for every `B : Matrix ι ι ℂ` and `M : CStarMatrix ι ι ℂ`. -/
theorem norm_trace_mul_le_traceNorm_mul_norm (B : Matrix ι ι ℂ) (M : CStarMatrix ι ι ℂ) :
    ‖(B * CStarMatrix.ofMatrix.symm M).trace‖ ≤ B.traceNorm * ‖M‖ := by
  classical
  obtain ⟨U, hU, hUB⟩ := Matrix.exists_unitary_mul_posSemidef B
  let P : Matrix ι ι ℂ := U * B
  let N : CStarMatrix ι ι ℂ := M * CStarMatrix.ofMatrix Uᴴ
  have hB : B = Uᴴ * P := by
    simp only [P, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
  have htr : (B * CStarMatrix.ofMatrix.symm M).trace =
      (P * CStarMatrix.ofMatrix.symm N).trace := by
    calc (B * CStarMatrix.ofMatrix.symm M).trace
        = (Uᴴ * (P * CStarMatrix.ofMatrix.symm M)).trace := by rw [hB, Matrix.mul_assoc]
      _ = ((P * CStarMatrix.ofMatrix.symm M) * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (P * CStarMatrix.ofMatrix.symm N).trace := by
          simp only [N, CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply, Matrix.mul_assoc]
  have hUstar_le : ‖CStarMatrix.ofMatrix Uᴴ‖ ≤ 1 := by
    have hmem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    exact norm_cstarMatrix_ofMatrix_unitary_le_one hmem
  have hN_le : ‖N‖ ≤ ‖M‖ := by
    calc ‖N‖ ≤ ‖M‖ * ‖CStarMatrix.ofMatrix Uᴴ‖ := norm_mul_le _ _
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hUstar_le (norm_nonneg M)
      _ = ‖M‖ := mul_one _
  have hP_tn : P.traceNorm = B.traceNorm := Matrix.traceNorm_unitary_mul ⟨U, hU⟩ B
  rw [htr]
  refine (norm_trace_posSemidef_mul_le hUB N).trans ?_
  rw [hP_tn]
  exact mul_le_mul_of_nonneg_left hN_le B.traceNorm_nonneg

/-- Attainment of the trace-norm duality supremum at a unitary operator `M` with `‖M‖ ≤ 1`. -/
theorem exists_cstarMatrix_norm_le_one_norm_trace_mul_eq_traceNorm (B : Matrix ι ι ℂ) :
    ∃ M : CStarMatrix ι ι ℂ, ‖M‖ ≤ 1 ∧ ‖(B * CStarMatrix.ofMatrix.symm M).trace‖ = B.traceNorm := by
  classical
  obtain ⟨U, hU, hUB⟩ := Matrix.exists_unitary_mul_posSemidef B
  refine ⟨CStarMatrix.ofMatrix U, norm_cstarMatrix_ofMatrix_unitary_le_one hU, le_antisymm ?_ ?_⟩
  · exact (norm_trace_mul_le_traceNorm_mul_norm B (CStarMatrix.ofMatrix U)).trans <|
      (mul_le_mul_of_nonneg_left (norm_cstarMatrix_ofMatrix_unitary_le_one hU)
        B.traceNorm_nonneg).trans_eq (mul_one _)
  · have hre : B.traceNorm = ((U * B).trace).re := by
      rw [← Matrix.traceNorm_unitary_mul ⟨U, hU⟩ B]
      exact hUB.traceNorm_eq_re_trace
    rw [Equiv.symm_apply_apply, Matrix.trace_mul_comm B U, hre]
    exact Complex.re_le_norm _

/-- **Trace-norm / operator-norm duality (`sSup` form)**:
`‖B‖₁ = sup { ‖Tr(B M)‖ | ‖M‖ ≤ 1 }`. -/
theorem traceNorm_eq_sSup_norm_trace_mul (B : Matrix ι ι ℂ) :
    B.traceNorm =
      sSup {r : ℝ | ∃ M : CStarMatrix ι ι ℂ, ‖M‖ ≤ 1 ∧
        r = ‖(B * CStarMatrix.ofMatrix.symm M).trace‖} := by
  obtain ⟨M₀, hM₀_le, hM₀_eq⟩ := exists_cstarMatrix_norm_le_one_norm_trace_mul_eq_traceNorm B
  refine le_antisymm ?_ ?_
  · rw [← hM₀_eq]
    refine le_csSup ⟨B.traceNorm, ?_⟩ ⟨M₀, hM₀_le, rfl⟩
    rintro _ ⟨M, hM, rfl⟩
    exact (norm_trace_mul_le_traceNorm_mul_norm B M).trans <|
      (mul_le_mul_of_nonneg_left hM B.traceNorm_nonneg).trans_eq (mul_one _)
  · refine csSup_le ⟨_, M₀, hM₀_le, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact (norm_trace_mul_le_traceNorm_mul_norm B M).trans <|
      (mul_le_mul_of_nonneg_left hM B.traceNorm_nonneg).trans_eq (mul_one _)

/-- **Trace-norm / operator-norm duality (`iSup` form)**:
`‖B‖₁ = ⨆ (M : {M // ‖M‖ ≤ 1}), ‖Tr(B M)‖`. -/
theorem traceNorm_eq_iSup_norm_trace_mul (B : Matrix ι ι ℂ) :
    B.traceNorm =
      ⨆ M : {M : CStarMatrix ι ι ℂ // ‖M‖ ≤ 1},
        ‖(B * CStarMatrix.ofMatrix.symm M.1).trace‖ := by
  rw [traceNorm_eq_sSup_norm_trace_mul B, iSup]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨M, hM, hr⟩ ↦ ⟨M, hM, hr.symm⟩, fun ⟨M, hM, hr⟩ ↦ ⟨M, hM, hr.symm⟩⟩

end TraceNormDuality

/-! ### 3. Schrödinger adjoint semigroup and star-preservation -/

section SchrodingerAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Schrödinger adjoint** `L^\dagger : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ` of a superoperator
`L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ`, uniquely characterized by
`Tr(L(A) ρ) = Tr(A L^\dagger(ρ))`. -/
def schrodingerAdj (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦ Matrix.of fun k l ↦
        (CStarMatrix.ofMatrix.symm (L (CStarMatrix.stdBasis l k)) * ρ).trace
      map_add' := fun ρ₁ ρ₂ ↦ by
        ext k l
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c ρ ↦ by
        ext k l
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply] }

@[simp]
lemma schrodingerAdj_apply (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (k l : ι) :
    schrodingerAdj L ρ k l =
      (CStarMatrix.ofMatrix.symm (L (CStarMatrix.stdBasis l k)) * ρ).trace := (rfl)

/-- Trace duality `Tr(L(A) ρ) = Tr(A L^\dagger(ρ))` for `schrodingerAdj L`. -/
theorem schrodingerAdj_duality (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (A : CStarMatrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (CStarMatrix.ofMatrix.symm (L A) * ρ).trace =
      (CStarMatrix.ofMatrix.symm A * schrodingerAdj L ρ).trace := by
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis A]
  simp only [map_sum, map_smul]
  have heq : ∀ (B : CStarMatrix ι ι ℂ) (i j : ι),
      CStarMatrix.ofMatrix.symm B i j = B i j := fun _ _ _ ↦ rfl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, schrodingerAdj_apply, heq,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc ∑ i : ι, ∑ j : ι, ∑ x : ι, ∑ x₁ : ι,
          A x x₁ * L (CStarMatrix.stdBasis x x₁) i j * ρ j i
      = ∑ i : ι, ∑ x : ι, ∑ j : ι, ∑ x₁ : ι,
          A x x₁ * L (CStarMatrix.stdBasis x x₁) i j * ρ j i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : ι, ∑ i : ι, ∑ j : ι, ∑ x₁ : ι,
          A x x₁ * L (CStarMatrix.stdBasis x x₁) i j * ρ j i :=
          Finset.sum_comm
    _ = ∑ x : ι, ∑ i : ι, ∑ x₁ : ι, ∑ j : ι,
          A x x₁ * L (CStarMatrix.stdBasis x x₁) i j * ρ j i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : ι, ∑ x₁ : ι, ∑ i : ι, ∑ j : ι,
          A x x₁ * L (CStarMatrix.stdBasis x x₁) i j * ρ j i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : ι, ∑ x₁ : ι, ∑ i : ι, ∑ j : ι,
          A x x₁ * (L (CStarMatrix.stdBasis x x₁) i j * ρ j i) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Uniqueness of the trace-pairing adjoint `schrodingerAdj L`. -/
theorem schrodingerAdj_unique (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (S : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
    (hS : ∀ (A : CStarMatrix ι ι ℂ) (ρ : Matrix ι ι ℂ),
      (CStarMatrix.ofMatrix.symm (L A) * ρ).trace = (CStarMatrix.ofMatrix.symm A * S ρ).trace) :
    S = schrodingerAdj L := by
  ext ρ k l
  have h1 := hS (CStarMatrix.stdBasis l k) ρ
  rw [schrodingerAdj_duality L (CStarMatrix.stdBasis l k) ρ, CStarMatrix.stdBasis_def,
    Equiv.symm_apply_apply, trace_mul_single_eq, trace_mul_single_eq] at h1
  exact h1.symm

@[simp]
lemma schrodingerAdj_one :
    schrodingerAdj (1 : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) =
      ContinuousLinearMap.id ℂ (Matrix ι ι ℂ) :=
  (schrodingerAdj_unique 1 (ContinuousLinearMap.id ℂ _) fun _ _ ↦ rfl).symm

lemma schrodingerAdj_conjTranspose_of_map_star
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hstar : ∀ A : CStarMatrix ι ι ℂ, L (star A) = star (L A)) (X : Matrix ι ι ℂ) :
    schrodingerAdj L Xᴴ = (schrodingerAdj L X)ᴴ := by
  ext k l
  rw [schrodingerAdj_apply, Matrix.conjTranspose_apply, schrodingerAdj_apply,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm,
    ← CStarMatrix.ofMatrix_symm_star, ← hstar, CStarMatrix.star_stdBasis]

/-- Hilbert-Schmidt adjoint identity `Tr((L^\dagger X)ᴴ A) = Tr(Xᴴ L(A))` for star-preserving
`L`. -/
theorem schrodingerAdj_hs_duality_of_map_star
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hstar : ∀ A : CStarMatrix ι ι ℂ, L (star A) = star (L A))
    (A : CStarMatrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ((schrodingerAdj L X)ᴴ * CStarMatrix.ofMatrix.symm A).trace =
      (Xᴴ * CStarMatrix.ofMatrix.symm (L A)).trace := by
  rw [← schrodingerAdj_conjTranspose_of_map_star hstar, Matrix.trace_mul_comm,
    ← schrodingerAdj_duality, Matrix.trace_mul_comm]

/-- The **Schrödinger-picture semigroup** `T_t^\dagger = (exp(t L))^\dagger` on `Matrix ι ι ℂ`. -/
def schrodingerSemigroup (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  schrodingerAdj (NormedSpace.exp ((t : ℂ) • L))

lemma schrodingerSemigroup_def (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ) (t : ℝ) :
    schrodingerSemigroup L t = schrodingerAdj (NormedSpace.exp ((t : ℂ) • L)) := (rfl)

/-- Trace duality `Tr(exp(t L)(A) ρ) = Tr(A T_t^\dagger(ρ))` for the Schrödinger semigroup. -/
theorem schrodingerSemigroup_duality (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (t : ℝ) (A : CStarMatrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (CStarMatrix.ofMatrix.symm (NormedSpace.exp ((t : ℂ) • L) A) * ρ).trace =
      (CStarMatrix.ofMatrix.symm A * schrodingerSemigroup L t ρ).trace :=
  schrodingerAdj_duality (NormedSpace.exp ((t : ℂ) • L)) A ρ

lemma schrodingerSemigroup_eq_schrodingerAdj (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (t : ℝ) :
    schrodingerSemigroup L t = schrodingerAdj (NormedSpace.exp ((t : ℂ) • L)) :=
  schrodingerSemigroup_def L t

lemma densityOfFunctional_precompSemigroup (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (t : ℝ) (ξ : StrongDual ℂ (CStarMatrix ι ι ℂ)) :
    densityOfFunctional (precompSemigroup L t ξ) =
      schrodingerSemigroup L t (densityOfFunctional ξ) := by
  suffices h : functionalOfMatrix (densityOfFunctional (precompSemigroup L t ξ)) =
      functionalOfMatrix (schrodingerSemigroup L t (densityOfFunctional ξ)) by
    simpa only [densityOfFunctional_functionalOfMatrix] using congrArg densityOfFunctional h
  ext A
  rw [functionalOfMatrix_apply, functionalOfMatrix_apply, ← schrodingerSemigroup_duality,
    ← functionalOfMatrix_apply, functionalOfMatrix_densityOfFunctional,
    precompSemigroup_apply, ← functionalOfMatrix_apply, functionalOfMatrix_densityOfFunctional]

lemma stateOfDensity_schrodingerSemigroup (L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ)
    (t : ℝ) (ρ : Matrix ι ι ℂ) :
    stateOfDensity (schrodingerSemigroup L t ρ) =
      StrongDual.toWeakDual (precompSemigroup L t (WeakDual.toStrongDual (stateOfDensity ρ))) := by
  apply DFunLike.ext
  intro A
  simp only [stateOfDensity_apply, StrongDual.toWeakDual_apply, precompSemigroup_apply,
    WeakDual.toStrongDual_apply, schrodingerSemigroup_duality]

/-- If `T_t = exp(t L)` is unital and positive for `t ≥ 0`, then `schrodingerSemigroup L t` maps
density matrices to density matrices. -/
theorem isDensityMatrix_schrodingerSemigroup
    {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (h1 : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp ((t : ℂ) • L) 1 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a)
    {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (schrodingerSemigroup L t ρ).IsDensityMatrix := by
  rw [← stateOfDensity_mem_stateSpace_iff, stateOfDensity_schrodingerSemigroup,
    TauCeti.mem_stateSpace_iff_map_one]
  have hψ : stateOfDensity ρ ∈ TauCeti.stateSpace (CStarMatrix ι ι ℂ) :=
    (stateOfDensity_mem_stateSpace_iff ρ).mpr hρ
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · simpa using TauCeti.map_nonneg_of_mem_stateSpace hψ (hpos t ht a ha)
  · rw [StrongDual.toWeakDual_apply, precompSemigroup_apply, WeakDual.toStrongDual_apply, h1 t ht]
    exact TauCeti.map_one_of_mem_stateSpace hψ

end SchrodingerAdjoint

section StarPreservation

variable {ι : Type*} [Fintype ι]

private lemma map_star_of_positive {T : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hpos : ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a → 0 ≤ T a) (a : CStarMatrix ι ι ℂ) :
    T (star a) = star (T a) := by
  have hsa (h : CStarMatrix ι ι ℂ) (hh : IsSelfAdjoint h) : IsSelfAdjoint (T h) := by
    have hdecomp : h⁺ - h⁻ = h := CFC.posPart_sub_negPart h hh
    have hTp : IsSelfAdjoint (T h⁺) := (hpos h⁺ (CFC.posPart_nonneg h)).isSelfAdjoint
    have hTn : IsSelfAdjoint (T h⁻) := (hpos h⁻ (CFC.negPart_nonneg h)).isSelfAdjoint
    rw [← hdecomp, map_sub]
    exact hTp.sub hTn
  let h₁ : CStarMatrix ι ι ℂ := (2⁻¹ : ℂ) • (a + star a)
  let h₂ : CStarMatrix ι ι ℂ := ((-Complex.I) * 2⁻¹ : ℂ) • (a - star a)
  have hh₁ : IsSelfAdjoint h₁ := by
    change star ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (a + star a)
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have hh₂ : IsSelfAdjoint h₂ := by
    change star (((-Complex.I) * 2⁻¹ : ℂ) • (a - star a)) = ((-Complex.I) * 2⁻¹ : ℂ) • (a - star a)
    rw [star_smul, star_sub, star_star]
    have hc : star ((-Complex.I) * 2⁻¹ : ℂ) = -((-Complex.I) * 2⁻¹ : ℂ) := by
      simp [Complex.conj_I]
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  have ha : a = h₁ + Complex.I • h₂ := by
    simp only [h₁, h₂, smul_add, smul_sub, smul_smul]
    have hc1 : Complex.I * (-Complex.I * 2⁻¹) = (2⁻¹ : ℂ) := by
      calc Complex.I * (-Complex.I * 2⁻¹) = -(Complex.I ^ 2) * 2⁻¹ := by ring
        _ = 2⁻¹ := by rw [Complex.I_sq]; ring
    rw [hc1]
    module
  have hstara : star a = h₁ - Complex.I • h₂ := by
    have h1 : star h₁ = h₁ := hh₁.star_eq
    have h2 : star h₂ = h₂ := hh₂.star_eq
    have hI : star Complex.I = -Complex.I := by simp [Complex.conj_I]
    calc star a = star (h₁ + Complex.I • h₂) := by rw [ha]
      _ = star h₁ + star (Complex.I • h₂) := star_add _ _
      _ = h₁ + star Complex.I • star h₂ := by rw [h1, star_smul]
      _ = h₁ - Complex.I • h₂ := by rw [hI, h2, neg_smul, sub_eq_add_neg]
  have hT1 : star (T h₁) = T h₁ := (hsa h₁ hh₁).star_eq
  have hT2 : star (T h₂) = T h₂ := (hsa h₂ hh₂).star_eq
  have hI : star Complex.I = -Complex.I := by simp [Complex.conj_I]
  calc T (star a) = T (h₁ - Complex.I • h₂) := congrArg T hstara
    _ = T h₁ - T (Complex.I • h₂) := T.map_sub h₁ (Complex.I • h₂)
    _ = T h₁ - Complex.I • T h₂ := congrArg (T h₁ - ·) (T.map_smul Complex.I h₂)
    _ = star (T h₁) + star Complex.I • star (T h₂) := by rw [hT1, hT2, hI, neg_smul, sub_eq_add_neg]
    _ = star (T h₁ + Complex.I • T h₂) := by rw [← star_smul, ← star_add]
    _ = star (T a) := congrArg star (by
      rw [ha, T.map_add h₁ (Complex.I • h₂), T.map_smul Complex.I h₂])

/-- If `exp(t L)` is positive for all `t ≥ 0`, then its generator `L` is star-preserving. -/
theorem map_star_of_exp_pos {L : CStarMatrix ι ι ℂ →L[ℂ] CStarMatrix ι ι ℂ}
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ a : CStarMatrix ι ι ℂ, 0 ≤ a →
      0 ≤ NormedSpace.exp ((t : ℂ) • L) a) (a : CStarMatrix ι ι ℂ) :
    L (star a) = star (L a) := by
  have hTstar : ∀ t : ℝ, 0 ≤ t →
      NormedSpace.exp ((t : ℂ) • L) (star a) = star (NormedSpace.exp ((t : ℂ) • L) a) :=
    fun t ht ↦ map_star_of_positive (hpos t ht) a
  have hderiv : ∀ x : CStarMatrix ι ι ℂ,
      Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ : ℂ) • (NormedSpace.exp ((t : ℂ) • L) x - x))
        (𝓝[>] 0) (𝓝 (L x)) := fun x ↦ by
    have hdC : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L)) L (0 : ℂ) := by
      have hd := hasDerivAt_exp_smul_const (𝕂 := ℂ) L (0 : ℂ)
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hd
    have hofReal : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
    have hslope := hdC.tendsto_slope_zero.comp hofReal
    have heval :=
      ((ContinuousLinearMap.apply ℂ (CStarMatrix ι ι ℂ) x).continuous.tendsto L).comp hslope
    refine heval.congr fun t ↦ ?_
    simp only [Function.comp_apply, zero_add, zero_smul, NormedSpace.exp_zero,
      ContinuousLinearMap.apply_apply, smul_apply, sub_apply, one_apply_eq_self]
  have h1 := hderiv (star a)
  have h2 : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹ : ℂ) • (NormedSpace.exp ((t : ℂ) • L) (star a) -
      star a)) (𝓝[>] 0) (𝓝 (star (L a))) := by
    have hst := (continuous_star.continuousAt.tendsto).comp (hderiv a)
    refine hst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change star ((t⁻¹ : ℂ) • (NormedSpace.exp ((t : ℂ) • L) a - a)) = _
    rw [star_smul, star_sub, ← hTstar t ht.le]
    have htr : star (t⁻¹ : ℂ) = (t⁻¹ : ℂ) := by simp
    rw [htr]
  exact tendsto_nhds_unique h1 h2

end StarPreservation

end Papers.arxiv_2404_17577
