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

public import PaperLib.LinearAlgebra.Determinant.BerezinGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_05056.BosonicQuarticEnsemble
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Massless Berezin Vanishing and the Massive KO-Dimension `0` Product Spectral Triple

This module formalizes the complex Berezin Gaussian integral and massless ill-posedness of the
`(0, 1)`-fuzzy Dirac operator `[H, ·]`, the finite KO-dimension `7` spectral triple `(ℂ, ℂ, m)`,
the massive KO-dimension `0` product spectral triple
`(M_N(ℂ), M_N(ℂ) ⊗ ℂ², D_fuzzy ⊗ σ₁ + m ⊗ σ₂; Γ)` with real structure `J(A ⊗ v) = Aᴴ ⊗ σ₃ v̄`,
and the first-order condition from Section 2.3 of Khalkhali, Pagliaroli, and Verhoeven, *Large N
limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`). All results are proved under
standard Lean axioms.

## Source correspondence

* Section 2.3 (`subsec:fermionic_model`, lines 277–330): massless Grassmann vanishing, finite
  spectral triple `eq:finite_spectral_triple`, and massive KO-dimension `0` product spectral triple.
-/

public section
noncomputable section

open Complex
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

section MasslessBerezin

/-- Complex Grassmann/Berezin Gaussian integral `∫ exp(-⟨ψ̄, D ψ⟩) dψ dψ̄`. -/
def complexBerezinIntegral {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) : ℂ :=
  (ExteriorAlgebra.interleavedProdBasis b).topIntegral
    (ExteriorAlgebra.truncExp n
      (-ExteriorAlgebra.bivariateBilinElement b (LinearMap.toMatrix b b D)))
/-- Definitional expansion of `complexBerezinIntegral`. -/
theorem complexBerezinIntegral_def {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) :
    complexBerezinIntegral b D =
      (ExteriorAlgebra.interleavedProdBasis b).topIntegral
        (ExteriorAlgebra.truncExp n
          (-ExteriorAlgebra.bivariateBilinElement b (LinearMap.toMatrix b b D))) := by rfl

/-- Complex Grassmann/Berezin Gaussian integral `∫ exp(+⟨ψ̄, D ψ⟩) dψ dψ̄`. -/
def complexBerezinIntegralPos {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) : ℂ :=
  (ExteriorAlgebra.interleavedProdBasis b).topIntegral
    (ExteriorAlgebra.truncExp n
      (ExteriorAlgebra.bivariateBilinElement b (LinearMap.toMatrix b b D)))
/-- Definitional expansion of `complexBerezinIntegralPos`. -/
theorem complexBerezinIntegralPos_def {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) :
    complexBerezinIntegralPos b D =
      (ExteriorAlgebra.interleavedProdBasis b).topIntegral
        (ExteriorAlgebra.truncExp n
          (ExteriorAlgebra.bivariateBilinElement b (LinearMap.toMatrix b b D))) := by rfl

/-- Evaluation `complexBerezinIntegralPos b D = LinearMap.det D` (independent of `b`). -/
theorem complexBerezinIntegralPos_eq_det {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) :
    complexBerezinIntegralPos b D = LinearMap.det D := by
  rw [complexBerezinIntegralPos_def,
    ExteriorAlgebra.topIntegral_truncExp_bivariate_eq_det b (LinearMap.toMatrix b b D) le_rfl,
    LinearMap.det_toMatrix]

/-- Evaluation `complexBerezinIntegral b D = (-1)^n * LinearMap.det D` (independent of `b`). -/
theorem complexBerezinIntegral_eq_sign_det {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin n) ℂ M) (D : M →ₗ[ℂ] M) :
    complexBerezinIntegral b D = (-1 : ℂ) ^ n * LinearMap.det D := by
  rw [complexBerezinIntegral_def,
    ExteriorAlgebra.topIntegral_truncExp_neg_bivariate_eq_det b (LinearMap.toMatrix b b D) le_rfl,
    LinearMap.det_toMatrix]

/-- The identity matrix `1` lies in the kernel of `fuzzyDiracOp H = [H, ·]`. -/
theorem fuzzyDiracOp_one_eq_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [fuzzyDiracOp_apply]

/-- For `1 ≤ N`, `fuzzyDiracOp H` has zero determinant on `M_N(ℂ)` since `1 ≠ 0` is in `ker`. -/
theorem det_fuzzyDiracOp_eq_zero {N : ℕ} (hN : 1 ≤ N) (H : Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.det (fuzzyDiracOp H).toLinearMap = 0 := by
  let b := Matrix.stdBasis ℂ (Fin N) (Fin N)
  rw [← LinearMap.det_toMatrix b (fuzzyDiracOp H).toLinearMap, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨b.repr (1 : Matrix (Fin N) (Fin N) ℂ), fun h0 ↦ ?_, ?_⟩
  · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) = 0 :=
      b.repr.injective (by ext p; simpa using congrFun h0 p)
    simpa using congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ⟨0, hN⟩ ⟨0, hN⟩) h1
  · rw [LinearMap.toMatrix_mulVec_repr b b]; simp

/-- Standard ordered `Fin (N ^ 2)`-indexed `ℂ`-basis of `M_N(ℂ)`. -/
def stdMatrixBasisFin (N : ℕ) : Module.Basis (Fin (N ^ 2)) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.stdBasis ℂ (Fin N) (Fin N)).reindex (finProdFinEquiv.trans (finCongr (sq N).symm))

/-- Massless ill-posedness: for `1 ≤ N` and any ordered basis `b` of `M_N(ℂ)` (in particular
`stdMatrixBasisFin N`), the massless Berezin Gaussian integral vanishes under both signs. -/
theorem massless_berezin_fuzzyDiracOp_eq_zero {N n : ℕ} (hN : 1 ≤ N)
    (b : Module.Basis (Fin n) ℂ (Matrix (Fin N) (Fin N) ℂ)) (H : Matrix (Fin N) (Fin N) ℂ) :
    complexBerezinIntegral b (fuzzyDiracOp H).toLinearMap = 0 ∧
      complexBerezinIntegralPos b (fuzzyDiracOp H).toLinearMap = 0 := by
  rw [complexBerezinIntegral_eq_sign_det, complexBerezinIntegralPos_eq_det,
    det_fuzzyDiracOp_eq_zero hN H, mul_zero]; exact ⟨rfl, rfl⟩

end MasslessBerezin

section MassiveProductSpectralTriple

/-- Star-algebra equivalence from `M_2(ℂ)` to continuous linear operators on
`EuclideanSpace ℂ (Fin 2)`. -/
abbrev toE2CLM :
    Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  @Matrix.toEuclideanCLM ℂ (Fin 2) _ _ _

/-- First Pauli matrix `σ₁ = !![0, 1; 1, 0]` via `TauCeti.pauli ![1, 0, 0]`. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- Second Pauli matrix `σ₂ = !![0, -I; I, 0]` via `TauCeti.pauli ![0, 1, 0]`. -/
def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- Third Pauli matrix `σ₃ = !![1, 0; 0, -1]` via `TauCeti.pauli ![0, 0, 1]`. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
/-- Definitional formula for `pauliSigma1`. -/
theorem pauliSigma1_def : pauliSigma1 = TauCeti.pauli ![1, 0, 0] := by rfl
/-- Definitional formula for `pauliSigma2`. -/
theorem pauliSigma2_def : pauliSigma2 = TauCeti.pauli ![0, 1, 0] := by rfl
/-- Definitional formula for `pauliSigma3`. -/
theorem pauliSigma3_def : pauliSigma3 = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Explicit `2 × 2` entry formula for `pauliSigma1`. -/
theorem pauliSigma1_eq : pauliSigma1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliSigma1_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit `2 × 2` entry formula for `pauliSigma2`. -/
theorem pauliSigma2_eq : pauliSigma2 = !![(0 : ℂ), -I; I, 0] := by
  rw [pauliSigma2_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Explicit `2 × 2` entry formula for `pauliSigma3`. -/
theorem pauliSigma3_eq : pauliSigma3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [pauliSigma3_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `pauliSigma1`. -/
def pauliSigma1CLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  toE2CLM pauliSigma1
/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `pauliSigma2`. -/
def pauliSigma2CLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  toE2CLM pauliSigma2
/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by `pauliSigma3`. -/
def pauliSigma3CLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  toE2CLM pauliSigma3
/-- Definitional formula for `pauliSigma1CLM`. -/
theorem pauliSigma1CLM_def :
    pauliSigma1CLM = (@Matrix.toEuclideanCLM ℂ (Fin 2) _ _ _) pauliSigma1 := by rfl
/-- Definitional formula for `pauliSigma2CLM`. -/
theorem pauliSigma2CLM_def :
    pauliSigma2CLM = (@Matrix.toEuclideanCLM ℂ (Fin 2) _ _ _) pauliSigma2 := by rfl
/-- Definitional formula for `pauliSigma3CLM`. -/
theorem pauliSigma3CLM_def :
    pauliSigma3CLM = (@Matrix.toEuclideanCLM ℂ (Fin 2) _ _ _) pauliSigma3 := by rfl

/-- Coordinate action of `toE2CLM A` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem toE2CLM_apply_coord (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (toE2CLM A v).ofLp i = A i 0 * v.ofLp 0 + A i 1 * v.ofLp 1 := by
  fin_cases i <;> simp [toE2CLM, Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private theorem isSelfAdjoint_toE2CLM_pauli (x : Fin 3 → ℝ) :
    IsSelfAdjoint (toE2CLM (TauCeti.pauli x)) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, (TauCeti.isHermitian_pauli x).eq]

/-- Self-adjointness of `pauliSigma1CLM`. -/
theorem isSelfAdjoint_pauliSigma1CLM : IsSelfAdjoint pauliSigma1CLM :=
  isSelfAdjoint_toE2CLM_pauli ![1, 0, 0]
/-- Self-adjointness of `pauliSigma2CLM`. -/
theorem isSelfAdjoint_pauliSigma2CLM : IsSelfAdjoint pauliSigma2CLM :=
  isSelfAdjoint_toE2CLM_pauli ![0, 1, 0]
/-- Self-adjointness of `pauliSigma3CLM`. -/
theorem isSelfAdjoint_pauliSigma3CLM : IsSelfAdjoint pauliSigma3CLM :=
  isSelfAdjoint_toE2CLM_pauli ![0, 0, 1]

/-- Involution `pauliSigma1CLM^2 = 1`. -/
@[simp] theorem pauliSigma1CLM_mul_self : pauliSigma1CLM * pauliSigma1CLM = 1 := by
  change toE2CLM pauliSigma1 * toE2CLM pauliSigma1 = 1
  rw [← map_mul, pauliSigma1_def, TauCeti.pauli_mul_self]
  have hd : (![(1 : ℝ), 0, 0] ⬝ᵥ ![(1 : ℝ), 0, 0]) = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd, Complex.ofReal_one, one_smul, map_one]
/-- Involution `pauliSigma2CLM^2 = 1`. -/
@[simp] theorem pauliSigma2CLM_mul_self : pauliSigma2CLM * pauliSigma2CLM = 1 := by
  change toE2CLM pauliSigma2 * toE2CLM pauliSigma2 = 1
  rw [← map_mul, pauliSigma2_def, TauCeti.pauli_mul_self]
  have hd : (![(0 : ℝ), 1, 0] ⬝ᵥ ![(0 : ℝ), 1, 0]) = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd, Complex.ofReal_one, one_smul, map_one]
/-- Involution `pauliSigma3CLM^2 = 1`. -/
@[simp] theorem pauliSigma3CLM_mul_self : pauliSigma3CLM * pauliSigma3CLM = 1 := by
  change toE2CLM pauliSigma3 * toE2CLM pauliSigma3 = 1
  rw [← map_mul, pauliSigma3_def, TauCeti.pauli_mul_self]
  have hd : (![(0 : ℝ), 0, 1] ⬝ᵥ ![(0 : ℝ), 0, 1]) = 1 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd, Complex.ofReal_one, one_smul, map_one]

/-- Anticommutation `σ₃ σ₁ = -(σ₁ σ₃)` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem pauliSigma3CLM_anticomm_sigma1 :
    pauliSigma3CLM * pauliSigma1CLM = -(pauliSigma1CLM * pauliSigma3CLM) := by
  change toE2CLM pauliSigma3 * toE2CLM pauliSigma1 = -(toE2CLM pauliSigma1 * toE2CLM pauliSigma3)
  rw [← map_mul, ← map_mul, ← map_neg]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliSigma1_eq, pauliSigma3_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation `σ₃ σ₂ = -(σ₂ σ₃)` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem pauliSigma3CLM_anticomm_sigma2 :
    pauliSigma3CLM * pauliSigma2CLM = -(pauliSigma2CLM * pauliSigma3CLM) := by
  change toE2CLM pauliSigma3 * toE2CLM pauliSigma2 = -(toE2CLM pauliSigma2 * toE2CLM pauliSigma3)
  rw [← map_mul, ← map_mul, ← map_neg]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliSigma2_eq, pauliSigma3_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation `σ₁ σ₂ = -(σ₂ σ₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem pauliSigma1CLM_anticomm_sigma2 :
    pauliSigma1CLM * pauliSigma2CLM = -(pauliSigma2CLM * pauliSigma1CLM) := by
  change toE2CLM pauliSigma1 * toE2CLM pauliSigma2 = -(toE2CLM pauliSigma2 * toE2CLM pauliSigma1)
  rw [← map_mul, ← map_mul, ← map_neg]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliSigma1_eq, pauliSigma2_eq, Matrix.mul_apply, Fin.sum_univ_two]

private def complexScalarRep : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
  { (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).toNonUnitalAlgHom with
    map_star' z := by
      change algebraMap ℂ (ℂ →L[ℂ] ℂ) (star z) =
        ContinuousLinearMap.adjoint (algebraMap ℂ (ℂ →L[ℂ] ℂ) z)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
        ContinuousLinearMap.adjoint_one, RCLike.star_def] }

@[simp] private theorem complexScalarRep_apply (a z : ℂ) : complexScalarRep a z = a * z := by
  change (algebraMap ℂ (ℂ →L[ℂ] ℂ) a) z = a * z
  rw [Algebra.algebraMap_eq_smul_one]; simp

private theorem isSelfAdjoint_realSmul_one (m : ℝ) :
    IsSelfAdjoint ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, ContinuousLinearMap.adjoint_one,
    Complex.conj_ofReal]

/-- Finite spectral triple `(ℂ, ℂ, m)` with scalar multiplication representation and mass `m`. -/
def finiteMassSpectralTriple (m : ℝ) : TauCeti.SpectralTriple ℂ ℂ :=
  TauCeti.SpectralTriple.ofFiniteDimensional complexScalarRep ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    (isSelfAdjoint_realSmul_one m)
/-- Compactness of `finiteMassSpectralTriple m`. -/
theorem isCompact_finiteMassSpectralTriple (m : ℝ) : (finiteMassSpectralTriple m).IsCompact :=
  TauCeti.SpectralTriple.isCompact_ofFiniteDimensional complexScalarRep
    ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (isSelfAdjoint_realSmul_one m)

/-- Real structure `J = conjℂ` of KO-dimension `7` (`koSigns 7 = (1, 1, 1)`) on
`finiteMassSpectralTriple m`. -/
def finiteMassRealStructure (m : ℝ) :
    TauCeti.SpectralTriple.RealStructure (finiteMassSpectralTriple m)
      (koEps 7) (koEpsPrime 7) :=
  TauCeti.SpectralTriple.RealStructure.mk conjℂ (koEps_sq 7) (koEpsPrime_sq 7)
    (fun z ↦ by change conjℂ (conjℂ z) = (1 : ℤ) • z; simp)
    (fun _ ↦ Submodule.mem_top)
    (fun ⟨z, _⟩ ↦ by
      change ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (conjℂ z) =
        (1 : ℤ) • conjℂ (((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) z); simp)
    (fun a b ↦ by
      refine ContinuousLinearMap.ext fun z ↦ ?_
      change complexScalarRep a (conjℂ (complexScalarRep (star b) (conjℂ.symm z))) =
        conjℂ (complexScalarRep (star b) (conjℂ.symm (complexScalarRep a z)))
      simp [mul_left_comm])
    (fun a b ↦ by
      have hcomm : (finiteMassSpectralTriple m).commutator a = 0 := by
        refine ContinuousLinearMap.ext fun z ↦ ?_
        have h1 := (finiteMassSpectralTriple m).apply_commutator_domain a ⟨z, Submodule.mem_top⟩
        change ((finiteMassSpectralTriple m).commutator a) z = 0
        rw [h1]
        change (m : ℂ) * (complexScalarRep a z) - complexScalarRep a ((m : ℂ) * z) = 0
        rw [complexScalarRep_apply, complexScalarRep_apply]; ring
      rw [hcomm]; exact Commute.zero_left _)

/-- Antiunitary conjugation `v ↦ σ₃ (conj v)` on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliRealConj : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 ![starRingEnd ℂ (v.ofLp 0), -starRingEnd ℂ (v.ofLp 1)]
  invFun v := WithLp.toLp 2 ![starRingEnd ℂ (v.ofLp 0), -starRingEnd ℂ (v.ofLp 1)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- Coordinate formula for `pauliRealConj`. -/
theorem pauliRealConj_apply (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj v = WithLp.toLp 2 ![starRingEnd ℂ (v.ofLp 0), -starRingEnd ℂ (v.ofLp 1)] := by
  rfl

/-- Agreement `pauliRealConj v = pauliSigma3CLM (conj v)` matching `v ↦ σ₃ v̄`. -/
theorem pauliRealConj_eq_pauliSigma3CLM_conj (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj v = pauliSigma3CLM (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v.ofLp i)) := by
  ext i
  change (pauliRealConj v).ofLp i = (toE2CLM pauliSigma3 _).ofLp i
  rw [toE2CLM_apply_coord]; fin_cases i <;> simp [pauliRealConj, pauliSigma3_eq]

/-- Involution `pauliRealConj (pauliRealConj v) = v`. -/
@[simp] theorem pauliRealConj_apply_apply (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj (pauliRealConj v) = v := pauliRealConj.left_inv v

private theorem inner_pauliRealConj (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪pauliRealConj v, pauliRealConj w⟫_ℂ = ⟪w, v⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, pauliRealConj]
  simp [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]

/-- Antiunitarity of `matTensorConj N pauliRealConj` with respect to the Frobenius inner product. -/
theorem inner_matTensorConj_pauliRealConj {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    ⟪matTensorConj N pauliRealConj X, matTensorConj N pauliRealConj Y⟫_ℂ = ⟪Y, X⟫_ℂ := by
  simp only [frobenius_inner_apply, matTensorConj_apply, inner_pauliRealConj]
  exact Finset.sum_comm

private theorem pauliRealConj_pauliSigma1CLM (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj (pauliSigma1CLM v) = -pauliSigma1CLM (pauliRealConj v) := by
  ext i
  change (pauliRealConj (toE2CLM pauliSigma1 v)).ofLp i =
    -(toE2CLM pauliSigma1 (pauliRealConj v)).ofLp i
  rw [toE2CLM_apply_coord]
  fin_cases i <;> simp [pauliRealConj, pauliSigma1_eq, toE2CLM_apply_coord]

private theorem pauliRealConj_pauliSigma2CLM (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj (pauliSigma2CLM v) = pauliSigma2CLM (pauliRealConj v) := by
  ext i
  change (pauliRealConj (toE2CLM pauliSigma2 v)).ofLp i =
    (toE2CLM pauliSigma2 (pauliRealConj v)).ofLp i
  rw [toE2CLM_apply_coord]
  fin_cases i <;> simp [pauliRealConj, pauliSigma2_eq, toE2CLM_apply_coord]

/-- Commutation `pauliRealConj (σ₃ v) = σ₃ (pauliRealConj v)`. -/
theorem pauliRealConj_pauliSigma3CLM (v : EuclideanSpace ℂ (Fin 2)) :
    pauliRealConj (pauliSigma3CLM v) = pauliSigma3CLM (pauliRealConj v) := by
  ext i
  change (pauliRealConj (toE2CLM pauliSigma3 v)).ofLp i =
    (toE2CLM pauliSigma3 (pauliRealConj v)).ofLp i
  rw [toE2CLM_apply_coord]
  fin_cases i <;> simp [pauliRealConj, pauliSigma3_eq, toE2CLM_apply_coord]

private theorem entrywiseCLM_neg {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (Q : V →L[ℂ] V) :
    entrywiseCLM N (-Q) = -entrywiseCLM N Q :=
  ContinuousLinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by simp

/-- Massive product Dirac operator `D = D_fuzzy ⊗ σ₁ + m ⊗ σ₂` acting on
`Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))`. -/
def massiveDiracOp (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) →L[ℂ]
      Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) :=
  (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
      matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) *
    entrywiseCLM N pauliSigma1CLM + (m : ℂ) • entrywiseCLM N pauliSigma2CLM
/-- Definitional expansion of `massiveDiracOp`. -/
theorem massiveDiracOp_def (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    massiveDiracOp N H m =
      (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
          matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) *
        entrywiseCLM N pauliSigma1CLM + (m : ℂ) • entrywiseCLM N pauliSigma2CLM := by rfl
/-- Action of `massiveDiracOp` on an elementary tensor `A ⊗ v`. -/
@[simp] theorem massiveDiracOp_matTensor (N : ℕ) (H A : Matrix (Fin N) (Fin N) ℂ) (m : ℝ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    massiveDiracOp N H m (matTensor A v) =
      matTensor (fuzzyDiracOp H A) (pauliSigma1CLM v) +
        (m : ℂ) • matTensor A (pauliSigma2CLM v) := by
  rw [massiveDiracOp_def]
  simp only [add_apply, smul_apply, mul_apply_eq_comp, entrywiseCLM_matTensor, sub_apply,
    matLeftMulCLM_apply, matRightMulCLM_apply, matLeftMul_matTensor, matRightMul_matTensor,
    ← matTensor_sub_left, fuzzyDiracOp_apply]

/-- Grading operator `Γ = 1 ⊗ σ₃` on `Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))`. -/
def massiveGrading (N : ℕ) :
    Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) →L[ℂ]
      Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) :=
  entrywiseCLM N pauliSigma3CLM
/-- Definitional expansion of `massiveGrading`. -/
theorem massiveGrading_def (N : ℕ) : massiveGrading N = entrywiseCLM N pauliSigma3CLM := by rfl
/-- Action of `massiveGrading` on an elementary tensor `A ⊗ v`. -/
@[simp] theorem massiveGrading_matTensor (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    massiveGrading N (matTensor A v) = matTensor A (pauliSigma3CLM v) := by
  rw [massiveGrading_def, entrywiseCLM_matTensor]

/-- Self-adjointness of `massiveDiracOp N H m` for Hermitian `H`. -/
theorem isSelfAdjoint_massiveDiracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) : IsSelfAdjoint (massiveDiracOp N H m) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', massiveDiracOp_def, map_add]
  have h1 : ContinuousLinearMap.adjoint ((matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
      matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) * entrywiseCLM N pauliSigma1CLM) =
      (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
        matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H) * entrywiseCLM N pauliSigma1CLM := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, map_sub,
      adjoint_matLeftMulCLM, adjoint_matRightMulCLM, hH.eq, adjoint_entrywiseCLM,
      isSelfAdjoint_pauliSigma1CLM.adjoint_eq, mul_sub, sub_mul,
      (commute_entrywiseCLM_matLeftMulCLM N pauliSigma1CLM H).eq,
      (commute_entrywiseCLM_matRightMulCLM N pauliSigma1CLM H).eq]
  rw [h1, map_smulₛₗ, Complex.conj_ofReal, adjoint_entrywiseCLM,
    isSelfAdjoint_pauliSigma2CLM.adjoint_eq]

/-- Self-adjointness of `massiveGrading N`. -/
theorem isSelfAdjoint_massiveGrading (N : ℕ) : IsSelfAdjoint (massiveGrading N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', massiveGrading_def, adjoint_entrywiseCLM,
    isSelfAdjoint_pauliSigma3CLM.adjoint_eq]

/-- Involution `massiveGrading N * massiveGrading N = 1`. -/
@[simp] theorem massiveGrading_mul_self (N : ℕ) :
    massiveGrading N * massiveGrading N = 1 := by
  rw [massiveGrading_def, ← entrywiseCLM_mul, pauliSigma3CLM_mul_self, entrywiseCLM_one]

/-- Chirality anticommutation `massiveGrading N * massiveDiracOp N H m = -(massiveDiracOp * Γ)`.
-/
theorem massiveGrading_mul_massiveDiracOp (N : ℕ) (H : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    massiveGrading N * massiveDiracOp N H m = -(massiveDiracOp N H m * massiveGrading N) := by
  let L := matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
    matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H
  have hcomm : Commute (entrywiseCLM N pauliSigma3CLM) L :=
    (commute_entrywiseCLM_matLeftMulCLM N pauliSigma3CLM H).sub_right
      (commute_entrywiseCLM_matRightMulCLM N pauliSigma3CLM H)
  have h31 : entrywiseCLM N pauliSigma3CLM * entrywiseCLM N pauliSigma1CLM =
      -(entrywiseCLM N pauliSigma1CLM * entrywiseCLM N pauliSigma3CLM) := by
    rw [← entrywiseCLM_mul, pauliSigma3CLM_anticomm_sigma1, entrywiseCLM_neg, entrywiseCLM_mul]
  have h32 : entrywiseCLM N pauliSigma3CLM * entrywiseCLM N pauliSigma2CLM =
      -(entrywiseCLM N pauliSigma2CLM * entrywiseCLM N pauliSigma3CLM) := by
    rw [← entrywiseCLM_mul, pauliSigma3CLM_anticomm_sigma2, entrywiseCLM_neg, entrywiseCLM_mul]
  change entrywiseCLM N pauliSigma3CLM * (L * entrywiseCLM N pauliSigma1CLM +
    (m : ℂ) • entrywiseCLM N pauliSigma2CLM) =
    -((L * entrywiseCLM N pauliSigma1CLM + (m : ℂ) • entrywiseCLM N pauliSigma2CLM) *
      entrywiseCLM N pauliSigma3CLM)
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hcomm.eq, mul_assoc,
    h31, mul_neg, h32, smul_neg, mul_assoc, neg_add_rev, add_comm]

/-- Massive product even spectral triple `(M_N(ℂ), M_N(ℂ) ⊗ ℂ², D_fuzzy ⊗ σ₁ + m ⊗ σ₂; Γ)`. -/
def massiveProductSpectralTriple (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    TauCeti.EvenSpectralTriple (Matrix (Fin N) (Fin N) ℂ)
      (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :=
  TauCeti.EvenSpectralTriple.ofFiniteDimensional
    (matLeftMulRep N (EuclideanSpace ℂ (Fin 2)))
    (massiveDiracOp N H m) (isSelfAdjoint_massiveDiracOp N hH m)
    (massiveGrading N) (isSelfAdjoint_massiveGrading N) (massiveGrading_mul_self N)
    (fun A ↦ by
      rw [matLeftMulRep_apply, massiveGrading_def]
      exact commute_entrywiseCLM_matLeftMulCLM N pauliSigma3CLM A)
    (massiveGrading_mul_massiveDiracOp N H m)

/-- Compactness of the underlying spectral triple of `massiveProductSpectralTriple`. -/
theorem isCompact_massiveProductSpectralTriple (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    (massiveProductSpectralTriple N hH m).toSpectralTriple.IsCompact :=
  TauCeti.SpectralTriple.isCompact_ofFiniteDimensional
    (matLeftMulRep N (EuclideanSpace ℂ (Fin 2)))
    (massiveDiracOp N H m) (isSelfAdjoint_massiveDiracOp N hH m)

/-- KO-dimension `0` commutation `J (D X) = D (J X)` (`ε' = 1`) for `massiveDiracOp`. -/
theorem conj_massiveDiracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    matTensorConj N pauliRealConj (massiveDiracOp N H m X) =
      massiveDiracOp N H m (matTensorConj N pauliRealConj X) := by
  conv_lhs => rw [matrix_eq_sum_matTensor_single X]
  conv_rhs => rw [matrix_eq_sum_matTensor_single X]
  simp only [map_sum, massiveDiracOp_matTensor, matTensorConj_matTensor, map_add, map_smulₛₗ,
    Complex.conj_ofReal, pauliRealConj_pauliSigma1CLM, pauliRealConj_pauliSigma2CLM]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hA : (fuzzyDiracOp H (Matrix.single i j (1 : ℂ)))ᴴ =
      -fuzzyDiracOp H (Matrix.single i j (1 : ℂ))ᴴ := by
    simpa [matTensorConj_conjℂ_apply] using conj_fuzzyDiracOp hH (Matrix.single i j (1 : ℂ))
  have hneg1 : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      matTensor (-A) (-v) = matTensor A v := fun A v ↦ by ext r c; simp
  rw [hA, hneg1]

/-- KO-dimension `0` commutation `J (Γ X) = Γ (J X)` (`ε'' = 1`) for `massiveGrading`. -/
theorem conj_massiveGrading (N : ℕ)
    (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    matTensorConj N pauliRealConj (massiveGrading N X) =
      massiveGrading N (matTensorConj N pauliRealConj X) := by
  ext i j; simp [massiveGrading_def, pauliRealConj_pauliSigma3CLM]

/-- First-order condition `[[D, L_A], R_B] = 0` for `massiveDiracOp N H m`. -/
theorem orderOne_massiveDiracOp (N : ℕ) (H A B : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    Commute
      (massiveDiracOp N H m * matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A -
        matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A * massiveDiracOp N H m)
      (matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) B) := by
  let L := matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) H -
    matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) H
  let LA := matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A
  have hcomm : massiveDiracOp N H m * LA - LA * massiveDiracOp N H m =
      matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) (H * A - A * H) *
        entrywiseCLM N pauliSigma1CLM := by
    have hL : L * LA - LA * L = matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) (H * A - A * H) := by
      dsimp [L, LA]
      rw [sub_mul, mul_sub, ← matLeftMulCLM_mul, ← matLeftMulCLM_mul,
        (commute_matLeftMulCLM_matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) A H).symm.eq,
        matLeftMulCLM_sub]
      abel
    have hsm : (m : ℂ) • entrywiseCLM N pauliSigma2CLM * LA -
        LA * ((m : ℂ) • entrywiseCLM N pauliSigma2CLM) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm,
        (commute_entrywiseCLM_matLeftMulCLM N pauliSigma2CLM A).eq, sub_self]
    have h1 : (L * entrywiseCLM N pauliSigma1CLM) * LA =
        (L * LA) * entrywiseCLM N pauliSigma1CLM := by
      rw [mul_assoc L, (commute_entrywiseCLM_matLeftMulCLM N pauliSigma1CLM A).eq, ← mul_assoc]
    have h2 : LA * (L * entrywiseCLM N pauliSigma1CLM) =
        (LA * L) * entrywiseCLM N pauliSigma1CLM := by
      rw [mul_assoc]
    change (L * entrywiseCLM N pauliSigma1CLM + (m : ℂ) • entrywiseCLM N pauliSigma2CLM) * LA -
        LA * (L * entrywiseCLM N pauliSigma1CLM + (m : ℂ) • entrywiseCLM N pauliSigma2CLM) = _
    rw [add_mul, mul_add, h1, h2, ← hL, sub_mul]
    calc (L * LA) * entrywiseCLM N pauliSigma1CLM +
          (m : ℂ) • entrywiseCLM N pauliSigma2CLM * LA -
          ((LA * L) * entrywiseCLM N pauliSigma1CLM +
            LA * ((m : ℂ) • entrywiseCLM N pauliSigma2CLM))
        = ((L * LA) * entrywiseCLM N pauliSigma1CLM -
            (LA * L) * entrywiseCLM N pauliSigma1CLM) +
          ((m : ℂ) • entrywiseCLM N pauliSigma2CLM * LA -
            LA * ((m : ℂ) • entrywiseCLM N pauliSigma2CLM)) := by abel
      _ = (L * LA) * entrywiseCLM N pauliSigma1CLM -
            (LA * L) * entrywiseCLM N pauliSigma1CLM := by rw [hsm, add_zero]
  rw [hcomm]
  exact (commute_matLeftMulCLM_matRightMulCLM N (EuclideanSpace ℂ (Fin 2))
    (H * A - A * H) B).mul_left (commute_entrywiseCLM_matRightMulCLM N pauliSigma1CLM B)

/-- Even real structure `J(A ⊗ v) = Aᴴ ⊗ σ₃ v̄` of KO-dimension `0` (`koSigns 0 = (1, 1, 1)`) on
`massiveProductSpectralTriple N hH m`. -/
def massiveEvenRealStructure (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    EvenRealStructure (massiveProductSpectralTriple N hH m)
      (koEps 0) (koEpsPrime 0) (koEpsDoublePrime 0) where
  toRealStructure :=
    TauCeti.SpectralTriple.RealStructure.mk (matTensorConj N pauliRealConj)
      (koEps_sq 0) (koEpsPrime_sq 0)
      (fun X ↦ by
        change matTensorConj N pauliRealConj (matTensorConj N pauliRealConj X) = (1 : ℤ) • X
        ext i j; simp)
      (fun _ ↦ Submodule.mem_top)
      (fun ⟨X, _⟩ ↦ by
        change massiveDiracOp N H m (matTensorConj N pauliRealConj X) =
          (1 : ℤ) • matTensorConj N pauliRealConj (massiveDiracOp N H m X)
        rw [conj_massiveDiracOp N hH m X, one_zsmul])
      (fun A B ↦ by
        change Commute (matLeftMulRep N (EuclideanSpace ℂ (Fin 2)) A)
          (TauCeti.SpectralTriple.antiunitaryConjCLM (matTensorConj N pauliRealConj)
            (matLeftMulRep N (EuclideanSpace ℂ (Fin 2)) (star B)))
        rw [antiunitaryConjCLM_matLeftMulRep_star, matLeftMulRep_apply]
        exact commute_matLeftMulCLM_matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) A B)
      (fun A B ↦ by
        have hc : (massiveProductSpectralTriple N hH m).toSpectralTriple.commutator A =
            massiveDiracOp N H m * matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A -
              matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A * massiveDiracOp N H m := by
          refine ContinuousLinearMap.ext fun X ↦ ?_
          have h1 :=
            (massiveProductSpectralTriple N hH m).toSpectralTriple.apply_commutator_domain A
              ⟨X, Submodule.mem_top⟩
          have hrep : (massiveProductSpectralTriple N hH m).toSpectralTriple.rep A =
              matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A := matLeftMulRep_apply _ _ A
          have hdir : ∀ Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)),
              ((massiveProductSpectralTriple N hH m).toSpectralTriple.dirac
                ⟨Y, Submodule.mem_top⟩ :
                Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) =
              massiveDiracOp N H m Y := fun Y ↦ rfl
          change ((massiveProductSpectralTriple N hH m).toSpectralTriple.commutator A) X = _
          rw [h1, hdir, hrep]
          change massiveDiracOp N H m (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A X) -
              matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) A
                ((massiveProductSpectralTriple N hH m).toSpectralTriple.dirac
                  ⟨X, Submodule.mem_top⟩ :
                  Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) = _
          rw [hdir X]
          rfl
        rw [hc]
        change Commute _
          (TauCeti.SpectralTriple.antiunitaryConjCLM (matTensorConj N pauliRealConj)
            (matLeftMulRep N (EuclideanSpace ℂ (Fin 2)) (star B)))
        rw [antiunitaryConjCLM_matLeftMulRep_star]
        exact orderOne_massiveDiracOp N H A B m)
  epsDoublePrime_sq := koEpsDoublePrime_sq 0
  conj_grading X := by
    change matTensorConj N pauliRealConj (massiveGrading N X) =
      (1 : ℤ) • massiveGrading N (matTensorConj N pauliRealConj X)
    rw [conj_massiveGrading, one_zsmul]

end MassiveProductSpectralTriple

end Papers.arxiv_2405_05056
end
