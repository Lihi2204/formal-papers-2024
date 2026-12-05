module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2404_02433.Defs
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

/-!
# Preconditioned Conjugate Gradient and Reference Parameter Selection

Spectral similarity of symmetric positive definite preconditioned systems, generalized Rayleigh
condition number bounds, Preconditioned Conjugate Gradient (PCG) iteration invariants and Chebyshev
energy-norm convergence rates, extremal face conductivities, and linear programming selection of
optimal homogeneous reference parameters under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02433.precondCondNumber`, `Papers.arxiv_2404_02433.symmPrecondMatrix`,
  `Papers.arxiv_2404_02433.lem_cond_quad`, `Papers.arxiv_2404_02433.lem_cond_bilin`:
  preconditioned condition number, SPD square-root similarity, and Rayleigh sandwich bounds.
* `Papers.arxiv_2404_02433.PCGState`, `Papers.arxiv_2404_02433.pcgInit`,
  `Papers.arxiv_2404_02433.pcgStep`, `Papers.arxiv_2404_02433.pcgIterate`,
  `Papers.arxiv_2404_02433.energyNorm_pcgIterate_sub_le`: PCG algorithm and Chebyshev rate.
* `Papers.arxiv_2404_02433.RefLPDecision`, `Papers.arxiv_2404_02433.IsRefLPOptimal`,
  `Papers.arxiv_2404_02433.lpFromPositiveRef`,
  `Papers.arxiv_2404_02433.isRefLPOptimal_lpFromPositiveRef_iff`,
  `Papers.arxiv_2404_02433.maxRatio_le_lambdaUpper_div_lambdaLower`,
  `Papers.arxiv_2404_02433.lambdaUpper_div_lambdaLower_refOfLP_eq_maxRatio`,
  `Papers.arxiv_2404_02433.precondCondNumber_refOfLP_le_maxRatio`,
  `Papers.arxiv_2404_02433.optimalRefLP`, `Papers.arxiv_2404_02433.optimalReference`,
  `Papers.arxiv_2404_02433.precondCondNumber_optimalReference_le_maxRatio`,
  `Papers.arxiv_2404_02433.isIneqPrimalOptimal_refLPToSplit_iff`: reference-parameter LP,
  equivalence with minimizing `\Lambda'' / \Lambda'`, general LP-optimal contrast bound, closed-form
  geometric-mean solution, and `LinearProgramming` embedding.

## Source correspondence

* `main-text.tex` (`arXiv:2404.02433`, Section 3.1, lines 380–455):
  `\label{alg:pcg}`,
  `\label{alg:refer parameters}`.

## Formalization Notes

* Lemma 3.1 states bilinear bounds for all `z, q`; quadratic bounds on `z = q`
  hold and suffice (`lem_cond_quad`, with literal corollary `lem_cond_bilin`).
* Lines 416–417 divide the fifth entry of `\Lambda', \Lambda''` by `\kappa^{\mathrm{in}}` of the
  reference medium; `lambdaLower` and `lambdaUpper` divide by `ref.κOut`.
-/

public section
namespace Papers.arxiv_2404_02433
open Matrix NumericalAnalysis.DiscontinuousGalerkin
open scoped MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Preconditioned Spectrum, Condition Number, and SPD Square-Root Similarity -/

/-- Spectral condition number `\mathrm{Cond}(M^{-1} A)` of `M⁻¹ * A` over `ℝ`. -/
noncomputable def precondCondNumber {I : Type*} [Fintype I] [DecidableEq I]
    (M A : Matrix I I ℝ) : ℝ := sSup (spectrum ℝ (M⁻¹ * A)) / sInf (spectrum ℝ (M⁻¹ * A))
theorem precondCondNumber_def {I : Type*} [Fintype I] [DecidableEq I] (M A : Matrix I I ℝ) :
    precondCondNumber M A = sSup (spectrum ℝ (M⁻¹ * A)) / sInf (spectrum ℝ (M⁻¹ * A)) := by rfl
/-- Symmetrically split-preconditioned matrix `M^{-1/2} A M^{-1/2}` via `CFC.sqrt M`. -/
noncomputable def symmPrecondMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (M A : Matrix I I ℝ) : Matrix I I ℝ := (CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹
theorem symmPrecondMatrix_def {I : Type*} [Fintype I] [DecidableEq I] (M A : Matrix I I ℝ) :
    symmPrecondMatrix M A = (CFC.sqrt M)⁻¹ * A * (CFC.sqrt M)⁻¹ := by rfl

private lemma symm_mulVec_dotProduct {I : Type*} [Fintype I] {B : Matrix I I ℝ} (hB : B.IsSymm)
    (x y : I → ℝ) : dotProduct (B *ᵥ x) y = dotProduct x (B *ᵥ y) := by
  rw [dotProduct_comm, hB.dotProduct_mulVec_comm, dotProduct_comm]

section SPDSimilarity
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma isUnit_sqrt_of_posDef {M : Matrix I I ℝ} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  have := hM.posSemidef.nonneg
  have hdetM : M.det ≠ 0 := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  rw [← CFC.sq_sqrt M, pow_two, det_mul, mul_ne_zero_iff] at hdetM
  exact (CFC.sqrt M).isUnit_iff_isUnit_det.mpr hdetM.1.isUnit
private lemma inv_sqrt_mul_inv_sqrt {M : Matrix I I ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  set S := CFC.sqrt M; have := hM.posSemidef.nonneg
  have hdetS := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  symm; apply Matrix.inv_eq_right_inv; rw [← CFC.sq_sqrt M, pow_two, Matrix.mul_assoc,
    ← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hdetS, Matrix.one_mul, mul_nonsing_inv S hdetS]
private lemma isSymm_inv_sqrt (M : Matrix I I ℝ) : (CFC.sqrt M)⁻¹.IsSymm := by
  have hS : (CFC.sqrt M).IsHermitian := by simpa using (CFC.sqrt_nonneg M).1
  change ((CFC.sqrt M)⁻¹)ᵀ = _; rw [transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hS).eq]
/-- When `M` and `A` are symmetric positive definite, `symmPrecondMatrix M A` is SPD. -/
theorem posDef_symmPrecondMatrix {M A : Matrix I I ℝ} (hM : M.PosDef) (hA : A.PosDef) :
    (symmPrecondMatrix M A).PosDef := by
  set S := CFC.sqrt M; have hdetS := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  have hsymm : (symmPrecondMatrix M A).IsSymm := by
    change (symmPrecondMatrix M A)ᵀ = _; rw [symmPrecondMatrix_def, transpose_mul, transpose_mul,
      (isSymm_inv_sqrt M).eq, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  have hx' : S⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    rw [← one_mulVec x, ← mul_nonsing_inv S hdetS, ← mulVec_mulVec, h0, mulVec_zero])
  simp only [star_trivial, symmPrecondMatrix_def, ← mulVec_mulVec,
    ← symm_mulVec_dotProduct (isSymm_inv_sqrt M)]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx'
/-- Similarity invariance of the real spectrum between `M⁻¹ * A` and `symmPrecondMatrix M A`. -/
theorem spectrum_inv_mul_eq_symmPrecondMatrix {M : Matrix I I ℝ} (hM : M.PosDef)
    (A : Matrix I I ℝ) : spectrum ℝ (M⁻¹ * A) = spectrum ℝ (symmPrecondMatrix M A) := by
  rw [← inv_sqrt_mul_inv_sqrt hM, Matrix.mul_assoc, symmPrecondMatrix_def]
  exact spectrum_leftPrecond_eq_rightPrecond (isUnit_sqrt_of_posDef hM)
private lemma range_eigenvalues_congr {J : Type*} [Fintype J] {B : Matrix J J ℝ}
    (d₁ d₂ : DecidableEq J) (h₁ h₂ : B.IsHermitian) : Set.range (@IsHermitian.eigenvalues ℝ _ J _
      B d₁ h₁) = Set.range (@IsHermitian.eigenvalues ℝ _ J _ B d₂ h₂) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂; rfl
theorem sSup_spectrum_eq_maxEigenvalue {B : Matrix I I ℝ} (hB : B.PosDef) :
    sSup (spectrum ℝ B) = hB.isHermitian.isSymm.maxEigenvalue := by
  rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues, IsSymm.maxEigenvalue_def]
  exact congrArg sSup (range_eigenvalues_congr _ _ _ _)
theorem sInf_spectrum_eq_minEigenvalue {B : Matrix I I ℝ} (hB : B.PosDef) :
    sInf (spectrum ℝ B) = hB.isHermitian.isSymm.minEigenvalue := by
  rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues, IsSymm.minEigenvalue_def]
  exact congrArg sInf (range_eigenvalues_congr _ _ _ _)
/-- On a nonempty finite index type, `PosDef.spectralCond` coincides with `Matrix.l2CondNumber`. -/
theorem spectralCond_eq_l2CondNumber [Nonempty I] {B : Matrix I I ℝ} (hB : B.PosDef) :
    hB.spectralCond = B.l2CondNumber := by
  have hmax : hB.isHermitian.isSymm.maxEigenvalue = hB.isHermitian.maxEigenvalue := by
    rw [← sSup_spectrum_eq_maxEigenvalue hB, hB.isHermitian.spectrum_real_eq_range_eigenvalues,
      hB.isHermitian.maxEigenvalue_eq_sSup_range]
  have hmin : hB.isHermitian.isSymm.minEigenvalue = hB.isHermitian.minEigenvalue := by
    rw [← sInf_spectrum_eq_minEigenvalue hB, hB.isHermitian.spectrum_real_eq_range_eigenvalues,
      hB.isHermitian.minEigenvalue_eq_sInf_range]
  rw [PosDef.spectralCond_def, hmax, hmin, l2CondNumber_def,
    hB.posSemidef.l2_opNorm_eq_maxEigenvalue, hB.l2_opNorm_inv_eq_inv_minEigenvalue, div_eq_mul_inv]
/-- Equivalence between `precondCondNumber M A` and `spectralCond` of `symmPrecondMatrix M A`. -/
theorem precondCondNumber_eq_spectralCond_symmPrecond {M A : Matrix I I ℝ} (hM : M.PosDef)
    (hA : A.PosDef) : precondCondNumber M A = (posDef_symmPrecondMatrix hM hA).spectralCond := by
  rw [precondCondNumber_def, spectrum_inv_mul_eq_symmPrecondMatrix hM A,
    sSup_spectrum_eq_maxEigenvalue (posDef_symmPrecondMatrix hM hA),
    sInf_spectrum_eq_minEigenvalue (posDef_symmPrecondMatrix hM hA), PosDef.spectralCond_def]
theorem precondCondNumber_eq_l2CondNumber_symmPrecond [Nonempty I] {M A : Matrix I I ℝ}
    (hM : M.PosDef) (hA : A.PosDef) :
    precondCondNumber M A = (symmPrecondMatrix M A).l2CondNumber := by
  rw [precondCondNumber_eq_spectralCond_symmPrecond hM hA,
    spectralCond_eq_l2CondNumber (posDef_symmPrecondMatrix hM hA)]
theorem precondCondNumber_one_left {A : Matrix I I ℝ} (hA : A.PosDef) :
    precondCondNumber 1 A = hA.spectralCond := by
  rw [precondCondNumber_def, inv_one, Matrix.one_mul, sSup_spectrum_eq_maxEigenvalue hA,
    sInf_spectrum_eq_minEigenvalue hA, PosDef.spectralCond_def]
theorem precondCondNumber_one_left_eq_l2CondNumber [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) : precondCondNumber 1 A = A.l2CondNumber := by
  rw [precondCondNumber_one_left hA, spectralCond_eq_l2CondNumber hA]
end SPDSimilarity

/-! ### 2. Generalized Rayleigh Condition Number Bounds -/

/-- On a nonempty finite index set, SPD quadratic-form sandwich bounds force `Λ' ≤ Λ''`. -/
theorem le_of_posDef_dotProduct_bounds {I : Type*} [Fintype I] [Nonempty I]
    {M A : Matrix I I ℝ} (hM : M.PosDef) {Λ' Λ'' : ℝ}
    (hbounds : ∀ z : I → ℝ, Λ' * dotProduct z (M *ᵥ z) ≤ dotProduct z (A *ᵥ z) ∧
      dotProduct z (A *ᵥ z) ≤ Λ'' * dotProduct z (M *ᵥ z)) : Λ' ≤ Λ'' := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let v : I → ℝ := fun _ ↦ 1
  have hv0 : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h i₀)
  have hvM : 0 < dotProduct v (M *ᵥ v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv0
  exact le_of_mul_le_mul_right ((hbounds v).1.trans (hbounds v).2) hvM

/-- Generalized Rayleigh sandwich bound `precondCondNumber M A ≤ Λ'' / Λ'` for SPD `M` and `A`. -/
theorem precondCondNumber_le_of_dotProduct_bounds {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {M A : Matrix I I ℝ} (hM : M.PosDef) (hA : A.PosDef) {Λ' Λ'' : ℝ} (hΛ' : 0 < Λ')
    (hbounds : ∀ z : I → ℝ, Λ' * dotProduct z (M *ᵥ z) ≤ dotProduct z (A *ᵥ z) ∧
      dotProduct z (A *ᵥ z) ≤ Λ'' * dotProduct z (M *ᵥ z)) : precondCondNumber M A ≤ Λ'' / Λ' := by
  set S := CFC.sqrt M; have := hM.posSemidef.nonneg
  have hdetS := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  have hquadM : ∀ c : I → ℝ, dotProduct (S⁻¹ *ᵥ c) (M *ᵥ (S⁻¹ *ᵥ c)) = dotProduct c c := fun c ↦ by
    rw [← CFC.sq_sqrt M, pow_two, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv S hdetS,
      Matrix.mul_one, symm_mulVec_dotProduct (isSymm_inv_sqrt M), mulVec_mulVec,
      nonsing_inv_mul S hdetS, one_mulVec]
  have hquadA : ∀ c : I → ℝ, dotProduct (S⁻¹ *ᵥ c) (A *ᵥ (S⁻¹ *ᵥ c)) =
      dotProduct c (symmPrecondMatrix M A *ᵥ c) := fun c ↦ by
    rw [symmPrecondMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec,
      symm_mulVec_dotProduct (isSymm_inv_sqrt M)]
  rw [precondCondNumber_eq_spectralCond_symmPrecond hM hA]
  refine (posDef_symmPrecondMatrix hM hA).spectralCond_le_of_rayleigh_bounds hΛ'
    (fun c ↦ ?_) (fun c ↦ ?_)
  · have hlo := (hbounds (S⁻¹ *ᵥ c)).1; rwa [hquadM c, hquadA c] at hlo
  · have hhi := (hbounds (S⁻¹ *ᵥ c)).2; rwa [hquadM c, hquadA c] at hhi

/-- Quadratic-form preconditioned condition number estimate on the 3D TPFA voxel grid. -/
theorem lem_cond_quad {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {κx κy κz : GridIndex Nx Ny Nz → ℝ} (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx)
    (hκz : ∀ idx, 0 < κz idx) {ref : HomogeneousReference} (href : ref.IsPositive) {Λ' Λ'' : ℝ}
    (hΛ' : 0 < Λ') (hquad : ∀ z : GridIndex Nx Ny Nz → ℝ,
      Λ' * refBilinear ref z z ≤ tpfaBilinear κx κy κz z z ∧
      tpfaBilinear κx κy κz z z ≤ Λ'' * refBilinear ref z z) :
    precondCondNumber (refMatrix Nx Ny Nz ref) (tpfaMatrix κx κy κz) ≤ Λ'' / Λ' := by
  refine precondCondNumber_le_of_dotProduct_bounds (posDef_refMatrix Nx Ny Nz href)
    (posDef_tpfaMatrix hκx hκy hκz) hΛ' fun z ↦ ?_
  simpa only [dotProduct_refMatrix_mulVec, dotProduct_tpfaMatrix_mulVec] using hquad z

/-- Literal two-argument bilinear corollary of `lem_cond_quad`. -/
theorem lem_cond_bilin {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nz]
    {κx κy κz : GridIndex Nx Ny Nz → ℝ} (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx)
    (hκz : ∀ idx, 0 < κz idx) {ref : HomogeneousReference} (href : ref.IsPositive) {Λ' Λ'' : ℝ}
    (hΛ' : 0 < Λ') (hbilin : ∀ z q : GridIndex Nx Ny Nz → ℝ,
      Λ' * refBilinear ref z q ≤ tpfaBilinear κx κy κz z q ∧
      tpfaBilinear κx κy κz z q ≤ Λ'' * refBilinear ref z q) :
    precondCondNumber (refMatrix Nx Ny Nz ref) (tpfaMatrix κx κy κz) ≤ Λ'' / Λ' := by
  exact lem_cond_quad hκx hκy hκz href hΛ' fun z ↦ hbilin z z

/-! ### 3. PCG Recurrence and Chebyshev Convergence Rate -/

/-- State record `(p, r, w, z, ρ)` of the Preconditioned Conjugate Gradient loop. -/
@[ext] structure PCGState (I : Type*) where
  /-- Current approximate solution vector `p`. -/
  p : I → ℝ
  /-- Current residual vector `r`. -/
  r : I → ℝ
  /-- Current search direction vector `w`. -/
  w : I → ℝ
  /-- Preconditioned residual / auxiliary work vector `z`. -/
  z : I → ℝ
  /-- Preconditioned residual inner product `ρ = r ⬝ᵥ z`. -/
  ρ : ℝ
/-- Initialization of the PCG algorithm at initial iterate `p₀`. -/
noncomputable def pcgInit {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (MInv : (I → ℝ) → (I → ℝ)) (b p₀ : I → ℝ) : PCGState I :=
  let r₀ := b - A *ᵥ p₀; let z₀ := MInv r₀; ⟨p₀, r₀, z₀, z₀, dotProduct r₀ z₀⟩
theorem pcgInit_def {I : Type*} [Fintype I] (A : Matrix I I ℝ) (MInv : (I → ℝ) → (I → ℝ))
    (b p₀ : I → ℝ) : pcgInit A MInv b p₀ = ⟨p₀, b - A *ᵥ p₀, MInv (b - A *ᵥ p₀), MInv (b - A *ᵥ p₀),
      dotProduct (b - A *ᵥ p₀) (MInv (b - A *ᵥ p₀))⟩ := by rfl
/-- One iteration step of the PCG algorithm updating `(p, r, w, z, ρ)`. -/
noncomputable def pcgStep {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (MInv : (I → ℝ) → (I → ℝ)) (s : PCGState I) : PCGState I :=
  let zAw := A *ᵥ s.w; let α := s.ρ / dotProduct zAw s.w; let r' := s.r - α • zAw
  let z' := MInv r'; let ρ' := dotProduct r' z'; ⟨s.p + α • s.w, r', z' + (ρ' / s.ρ) • s.w, z', ρ'⟩
theorem pcgStep_def {I : Type*} [Fintype I] (A : Matrix I I ℝ) (MInv : (I → ℝ) → (I → ℝ))
    (s : PCGState I) : pcgStep A MInv s = let zAw := A *ᵥ s.w; let α := s.ρ / dotProduct zAw s.w
      let r' := s.r - α • zAw; let z' := MInv r'; let ρ' := dotProduct r' z'
      ⟨s.p + α • s.w, r', z' + (ρ' / s.ρ) • s.w, z', ρ'⟩ := by rfl
/-- Exact residual invariant `(pcgStep A MInv s).r = b - A *ᵥ (pcgStep A MInv s).p`. -/
theorem pcgStep_r_eq_sub_mulVec {I : Type*} [Fintype I] (A : Matrix I I ℝ)
    (MInv : (I → ℝ) → (I → ℝ)) {b : I → ℝ} {s : PCGState I} (hr : s.r = b - A *ᵥ s.p) :
    (pcgStep A MInv s).r = b - A *ᵥ (pcgStep A MInv s).p := by
  rw [pcgStep_def]; dsimp only; rw [hr, mulVec_add, mulVec_smul, sub_sub]
/-- The `n`-th PCG iterate in `EuclideanSpace ℝ I` via `CFC.sqrt M`. -/
noncomputable def pcgIterate {I : Type*} [Fintype I] [DecidableEq I] (M A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (n : ℕ) : EuclideanSpace ℝ I := (CFC.sqrt M)⁻¹.toEuclideanLin
  ((symmPrecondMatrix M A).cgIterate ((CFC.sqrt M)⁻¹.toEuclideanLin b)
    ((CFC.sqrt M).toEuclideanLin x₀) n)
theorem pcgIterate_def {I : Type*} [Fintype I] [DecidableEq I] (M A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (n : ℕ) : pcgIterate M A b x₀ n = (CFC.sqrt M)⁻¹.toEuclideanLin
      ((symmPrecondMatrix M A).cgIterate ((CFC.sqrt M)⁻¹.toEuclideanLin b)
        ((CFC.sqrt M).toEuclideanLin x₀) n) := by rfl

section PCGConvergence
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma toEuclideanLin_mul_apply_real (X Y : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec]
private lemma inv_sqrt_toEuclideanLin_cancel {M : Matrix I I ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ I) :
    (CFC.sqrt M)⁻¹.toEuclideanLin ((CFC.sqrt M).toEuclideanLin v) = v ∧
      (CFC.sqrt M).toEuclideanLin ((CFC.sqrt M)⁻¹.toEuclideanLin v) = v := by
  have hdet := (CFC.sqrt M).isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin v = v := WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
  exact ⟨by rw [← toEuclideanLin_mul_apply_real, nonsing_inv_mul _ hdet, h1],
    by rw [← toEuclideanLin_mul_apply_real, mul_nonsing_inv _ hdet, h1]⟩
@[simp] theorem pcgIterate_zero {M : Matrix I I ℝ} (hM : M.PosDef) (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) : pcgIterate M A b x₀ 0 = x₀ := by
  rw [pcgIterate_def, cgIterate_zero, (inv_sqrt_toEuclideanLin_cancel hM x₀).1]
private lemma energyNorm_symmPrecondMatrix_sqrt {M : Matrix I I ℝ} (hM : M.PosDef)
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (symmPrecondMatrix M A).energyNorm ((CFC.sqrt M).toEuclideanLin v) = A.energyNorm v := by
  set S := CFC.sqrt M; have hdetS := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  have hSh : Sᴴ = S := (by simpa using (CFC.sqrt_nonneg M).1 : S.IsHermitian).eq
  have hact : (symmPrecondMatrix M A).toEuclideanLin (S.toEuclideanLin v) =
      S⁻¹.toEuclideanLin (A.toEuclideanLin v) := by
    rw [symmPrecondMatrix_def, ← toEuclideanLin_mul_apply_real, Matrix.mul_assoc (S⁻¹ * A) S⁻¹ S,
      nonsing_inv_mul S hdetS, Matrix.mul_one, toEuclideanLin_mul_apply_real]
  rw [energyNorm_def, energyNorm_def, hact, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hSh,
    (inv_sqrt_toEuclideanLin_cancel hM (A.toEuclideanLin v)).2]
/-- Chebyshev `A`-energy convergence rate of Preconditioned Conjugate Gradient. -/
theorem energyNorm_pcgIterate_sub_le [Nonempty I] {M A : Matrix I I ℝ} (hM : M.PosDef)
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ I) (n : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b; let κ := precondCondNumber M A
    A.energyNorm (pcgIterate M A b x₀ n - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ n * A.energyNorm (x₀ - x_star) := by
  intro x_star κ; set S := CFC.sqrt M
  have hdetS := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef hM)
  have hdetA := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hinv : (symmPrecondMatrix M A)⁻¹ = S * A⁻¹ * S := Matrix.inv_eq_right_inv (by
    calc symmPrecondMatrix M A * (S * A⁻¹ * S)
        = S⁻¹ * (A * (S⁻¹ * S) * A⁻¹) * S := by
            rw [symmPrecondMatrix_def]; simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by rw [nonsing_inv_mul S hdetS, Matrix.mul_one, mul_nonsing_inv A hdetA,
                    Matrix.mul_one, nonsing_inv_mul S hdetS])
  have hsol : (symmPrecondMatrix M A)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin b) =
      S.toEuclideanLin x_star := by
    rw [hinv, ← toEuclideanLin_mul_apply_real, Matrix.mul_assoc (S * A⁻¹) S S⁻¹,
      mul_nonsing_inv S hdetS, Matrix.mul_one, toEuclideanLin_mul_apply_real]
  have hrate := energyNorm_cgIterate_sub_le_l2CondNumber (posDef_symmPrecondMatrix hM hA)
    (S⁻¹.toEuclideanLin b) (S.toEuclideanLin x₀) n; dsimp only at hrate
  rw [hsol, ← precondCondNumber_eq_l2CondNumber_symmPrecond hM hA, ← map_sub,
    energyNorm_symmPrecondMatrix_sqrt hM A (x₀ - x_star)] at hrate
  have hlhs : (symmPrecondMatrix M A).energyNorm
      ((symmPrecondMatrix M A).cgIterate (S⁻¹.toEuclideanLin b) (S.toEuclideanLin x₀) n -
        S.toEuclideanLin x_star) = A.energyNorm (pcgIterate M A b x₀ n - x_star) := by
    rw [← energyNorm_symmPrecondMatrix_sqrt hM A (pcgIterate M A b x₀ n - x_star), map_sub,
      pcgIterate_def, (inv_sqrt_toEuclideanLin_cancel hM _).2]
  rwa [hlhs] at hrate
end PCGConvergence

/-! ### 4. Extremal Conductivities and Linear Programming Parameter Selection -/

private lemma mul_refBilinear {Nx Ny Nz : ℕ} (c : ℝ) (ref : HomogeneousReference)
    (z : GridIndex Nx Ny Nz → ℝ) : c * refBilinear ref z z =
      refBilinear ⟨c * ref.κx, c * ref.κy, c * ref.κz, c * ref.κIn, c * ref.κOut⟩ z z := by
  by_cases h0 : 0 < Nz <;>
    simp [refBilinear_def, refBilinearStar_def, refBilinearIn_def, refBilinearOut_def, h0] <;> ring
private lemma quad_term_le {a b x : ℝ} (hab : a ≤ b) : a * (x * x) ≤ b * (x * x) := by
  exact mul_le_mul_of_nonneg_right hab (mul_self_nonneg x)
private lemma quad2_term_le {a b x : ℝ} (hab : a ≤ b) : 2 * a * (x * x) ≤ 2 * b * (x * x) := by
  exact quad_term_le (mul_le_mul_of_nonneg_left hab zero_le_two)
private lemma sum3_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {f g : A → B → C → ℝ}
    (h : ∀ i j k, f i j k ≤ g i j k) : (∑ i, ∑ j, ∑ k, f i j k) ≤ ∑ i, ∑ j, ∑ k, g i j k := by
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ h i j k
private lemma sum2_le {A B : Type*} [Fintype A] [Fintype B] {f g : A → B → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, g i j := by
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
private lemma add_le_log_iff_exp_mul_le {c lam k : ℝ} (hk : 0 < k) :
    c + lam ≤ Real.log k ↔ Real.exp lam * Real.exp c ≤ k := by
  rw [Real.le_log_iff_exp_le hk, Real.exp_add, mul_comm]
private lemma log_le_add_iff_le_exp_mul {c lam k : ℝ} (hk : 0 < k) :
    Real.log k ≤ c + lam ↔ k ≤ Real.exp lam * Real.exp c := by
  rw [Real.log_le_iff_le_exp hk, Real.exp_add, mul_comm]
private lemma exp_half_add_log_eq_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp ((Real.log a + Real.log b) / 2) = Real.sqrt (a * b) := by
  have hsq : Real.exp ((Real.log a + Real.log b) / 2) ^ 2 = a * b := by
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_add, Real.exp_log ha, Real.exp_log hb]
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
private lemma sub_neg_self (s : ℝ) : s - -s = 2 * s := by ring
private lemma two_mul_max (a b : ℝ) : 2 * max a b = max (2 * a) (2 * b) := by
  exact mul_max_of_nonneg a b zero_le_two

/-- Seven-variable decision vector of the logarithmic reference-parameter linear program. -/
@[ext] structure RefLPDecision where
  /-- Logarithmic `x`-direction reference conductivity `c^x`. -/
  cx : ℝ
  /-- Logarithmic `y`-direction reference conductivity `c^y`. -/
  cy : ℝ
  /-- Logarithmic `z`-direction reference conductivity `c^z`. -/
  cz : ℝ
  /-- Logarithmic inlet reference conductivity `c^{\mathrm{in}}`. -/
  cIn : ℝ
  /-- Logarithmic outlet reference conductivity `c^{\mathrm{out}}`. -/
  cOut : ℝ
  /-- Logarithmic lower spectral bound `\lambda'`. -/
  lamLower : ℝ
  /-- Logarithmic upper spectral bound `\lambda''`. -/
  lamUpper : ℝ
/-- Exponential recovery of homogeneous reference parameters from `d : RefLPDecision`. -/
noncomputable def refOfLP (d : RefLPDecision) : HomogeneousReference :=
  ⟨Real.exp d.cx, Real.exp d.cy, Real.exp d.cz, Real.exp d.cIn, Real.exp d.cOut⟩
theorem refOfLP_def (d : RefLPDecision) : refOfLP d =
    ⟨Real.exp d.cx, Real.exp d.cy, Real.exp d.cz, Real.exp d.cIn, Real.exp d.cOut⟩ := by rfl
@[simp, grind =] theorem refOfLP_κx (d : RefLPDecision) : (refOfLP d).κx = Real.exp d.cx := by rfl
@[simp, grind =] theorem refOfLP_κy (d : RefLPDecision) : (refOfLP d).κy = Real.exp d.cy := by rfl
@[simp, grind =] theorem refOfLP_κz (d : RefLPDecision) : (refOfLP d).κz = Real.exp d.cz := by rfl
@[simp] theorem refOfLP_κIn (d : RefLPDecision) : (refOfLP d).κIn = Real.exp d.cIn := by rfl
@[simp] theorem refOfLP_κOut (d : RefLPDecision) : (refOfLP d).κOut = Real.exp d.cOut := by rfl
theorem isPositive_refOfLP (d : RefLPDecision) : (refOfLP d).IsPositive := by
  rw [HomogeneousReference.isPositive_iff]
  exact ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩

section ExtremalAndLP
variable {Nx Ny Nz : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
/-- Minimum internal `x`-face harmonic conductivity `\kappa^x_{\min}` over the voxel grid. -/
noncomputable def kappaXMin (κx : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin (Nx - 1) × Fin Ny × Fin Nz ↦ harmonicFaceX κx f.1 f.2.1 f.2.2
/-- Maximum internal `x`-face harmonic conductivity `\kappa^x_{\max}` over the voxel grid. -/
noncomputable def kappaXMax (κx : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin (Nx - 1) × Fin Ny × Fin Nz ↦ harmonicFaceX κx f.1 f.2.1 f.2.2
/-- Minimum internal `y`-face harmonic conductivity `\kappa^y_{\min}` over the voxel grid. -/
noncomputable def kappaYMin (κy : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin (Ny - 1) × Fin Nz ↦ harmonicFaceY κy f.1 f.2.1 f.2.2
/-- Maximum internal `y`-face harmonic conductivity `\kappa^y_{\max}` over the voxel grid. -/
noncomputable def kappaYMax (κy : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin (Ny - 1) × Fin Nz ↦ harmonicFaceY κy f.1 f.2.1 f.2.2
/-- Minimum internal `z`-face harmonic conductivity `\kappa^z_{\min}` over the voxel grid. -/
noncomputable def kappaZMin (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny × Fin (Nz - 1) ↦ harmonicFaceZ κz f.1 f.2.1 f.2.2
/-- Maximum internal `z`-face harmonic conductivity `\kappa^z_{\max}` over the voxel grid. -/
noncomputable def kappaZMax (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny × Fin (Nz - 1) ↦ harmonicFaceZ κz f.1 f.2.1 f.2.2
/-- Minimum inlet boundary conductivity `\kappa^{\mathrm{in}}_{\min}` on `k = 0`. -/
noncomputable def kappaInMin (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny ↦ κz (f.1, f.2, ⟨0, by omega⟩)
/-- Maximum inlet boundary conductivity `\kappa^{\mathrm{in}}_{\max}` on `k = 0`. -/
noncomputable def kappaInMax (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny ↦ κz (f.1, f.2, ⟨0, by omega⟩)
/-- Minimum outlet boundary conductivity `\kappa^{\mathrm{out}}_{\min}` on `k = Nz - 1`. -/
noncomputable def kappaOutMin (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny ↦ κz (f.1, f.2, ⟨Nz - 1, by omega⟩)
/-- Maximum outlet boundary conductivity `\kappa^{\mathrm{out}}_{\max}` on `k = Nz - 1`. -/
noncomputable def kappaOutMax (κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    fun f : Fin Nx × Fin Ny ↦ κz (f.1, f.2, ⟨Nz - 1, by omega⟩)
@[simp] theorem le_kappaXMin_iff (κx : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    c ≤ kappaXMin hNx hNy hNz κx ↔ ∀ i j k, c ≤ harmonicFaceX κx i j k := by
  exact (Finset.le_inf'_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem kappaXMax_le_iff (κx : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    kappaXMax hNx hNy hNz κx ≤ c ↔ ∀ i j k, harmonicFaceX κx i j k ≤ c := by
  exact (Finset.sup'_le_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem le_kappaYMin_iff (κy : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    c ≤ kappaYMin hNx hNy hNz κy ↔ ∀ i j k, c ≤ harmonicFaceY κy i j k := by
  exact (Finset.le_inf'_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem kappaYMax_le_iff (κy : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    kappaYMax hNx hNy hNz κy ≤ c ↔ ∀ i j k, harmonicFaceY κy i j k ≤ c := by
  exact (Finset.sup'_le_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem le_kappaZMin_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    c ≤ kappaZMin hNx hNy hNz κz ↔ ∀ i j k, c ≤ harmonicFaceZ κz i j k := by
  exact (Finset.le_inf'_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem kappaZMax_le_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    kappaZMax hNx hNy hNz κz ≤ c ↔ ∀ i j k, harmonicFaceZ κz i j k ≤ c := by
  exact (Finset.sup'_le_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem le_kappaInMin_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    c ≤ kappaInMin hNx hNy hNz κz ↔ ∀ i j, c ≤ κz (i, j, ⟨0, by omega⟩) := by
  exact (Finset.le_inf'_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem kappaInMax_le_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    kappaInMax hNx hNy hNz κz ≤ c ↔ ∀ i j, κz (i, j, ⟨0, by omega⟩) ≤ c := by
  exact (Finset.sup'_le_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem le_kappaOutMin_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    c ≤ kappaOutMin hNx hNy hNz κz ↔ ∀ i j, c ≤ κz (i, j, ⟨Nz - 1, by omega⟩) := by
  exact (Finset.le_inf'_iff _ _).trans (by simp [Prod.forall])
@[simp] theorem kappaOutMax_le_iff (κz : GridIndex Nx Ny Nz → ℝ) (c : ℝ) :
    kappaOutMax hNx hNy hNz κz ≤ c ↔ ∀ i j, κz (i, j, ⟨Nz - 1, by omega⟩) ≤ c := by
  exact (Finset.sup'_le_iff _ _).trans (by simp [Prod.forall])
private lemma inf_pos_and_le_sup {α : Type*} [Fintype α] (a₀ : α) {f : α → ℝ} (hf : ∀ a, 0 < f a) :
    0 < Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ f ∧
      Finset.univ.inf' ⟨a₀, Finset.mem_univ a₀⟩ f ≤
        Finset.univ.sup' ⟨a₀, Finset.mem_univ a₀⟩ f := by
  exact ⟨(Finset.lt_inf'_iff _).mpr fun a _ ↦ hf a,
    (Finset.inf'_le _ (Finset.mem_univ a₀)).trans (Finset.le_sup' f (Finset.mem_univ a₀))⟩
private lemma kappaMin_pos_and_le {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    (0 < kappaXMin hNx hNy hNz κx ∧ kappaXMin hNx hNy hNz κx ≤ kappaXMax hNx hNy hNz κx) ∧
    (0 < kappaYMin hNx hNy hNz κy ∧ kappaYMin hNx hNy hNz κy ≤ kappaYMax hNx hNy hNz κy) ∧
    (0 < kappaZMin hNx hNy hNz κz ∧ kappaZMin hNx hNy hNz κz ≤ kappaZMax hNx hNy hNz κz) ∧
    (0 < kappaInMin hNx hNy hNz κz ∧ kappaInMin hNx hNy hNz κz ≤ kappaInMax hNx hNy hNz κz) ∧
    (0 < kappaOutMin hNx hNy hNz κz ∧ kappaOutMin hNx hNy hNz κz ≤ kappaOutMax hNx hNy hNz κz) := by
  refine ⟨inf_pos_and_le_sup (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) fun _ ↦ ?_,
    inf_pos_and_le_sup (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) fun _ ↦ ?_,
    inf_pos_and_le_sup (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) fun _ ↦ ?_,
    inf_pos_and_le_sup (⟨0, by omega⟩, ⟨0, by omega⟩) fun _ ↦ hκz _,
    inf_pos_and_le_sup (⟨0, by omega⟩, ⟨0, by omega⟩) fun _ ↦ hκz _⟩
  · rw [harmonicFaceX_def]; exact harmonicMean_pos (hκx _) (hκx _)
  · rw [harmonicFaceY_def]; exact harmonicMean_pos (hκy _) (hκy _)
  · rw [harmonicFaceZ_def]; exact harmonicMean_pos (hκz _) (hκz _)

/-- Lower Rayleigh ratio `\Lambda'` across all five face families using `ref.κOut`. -/
noncomputable def lambdaLower (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    ℝ := min (min (min (min (kappaXMin hNx hNy hNz κx / ref.κx) (kappaYMin hNx hNy hNz κy / ref.κy))
    (kappaZMin hNx hNy hNz κz / ref.κz)) (kappaInMin hNx hNy hNz κz / ref.κIn))
    (kappaOutMin hNx hNy hNz κz / ref.κOut)
theorem lambdaLower_def (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    lambdaLower hNx hNy hNz κx κy κz ref =
      min (min (min (min (kappaXMin hNx hNy hNz κx / ref.κx) (kappaYMin hNx hNy hNz κy / ref.κy))
        (kappaZMin hNx hNy hNz κz / ref.κz)) (kappaInMin hNx hNy hNz κz / ref.κIn))
        (kappaOutMin hNx hNy hNz κz / ref.κOut) := by rfl
/-- Upper Rayleigh ratio `\Lambda''` across all five face families using `ref.κOut`. -/
noncomputable def lambdaUpper (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    ℝ := max (max (max (max (kappaXMax hNx hNy hNz κx / ref.κx) (kappaYMax hNx hNy hNz κy / ref.κy))
    (kappaZMax hNx hNy hNz κz / ref.κz)) (kappaInMax hNx hNy hNz κz / ref.κIn))
    (kappaOutMax hNx hNy hNz κz / ref.κOut)
theorem lambdaUpper_def (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    lambdaUpper hNx hNy hNz κx κy κz ref =
      max (max (max (max (kappaXMax hNx hNy hNz κx / ref.κx) (kappaYMax hNx hNy hNz κy / ref.κy))
        (kappaZMax hNx hNy hNz κz / ref.κz)) (kappaInMax hNx hNy hNz κz / ref.κIn))
        (kappaOutMax hNx hNy hNz κz / ref.κOut) := by rfl
/-- Lower quadratic-form bound `lambdaLower * a_{\mathrm{ref}}(z, z) ≤ a(z, z)` for all `z`. -/
theorem lambdaLower_mul_refBilinear_le (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    {ref : HomogeneousReference} (href : ref.IsPositive) (z : GridIndex Nx Ny Nz → ℝ) :
    lambdaLower hNx hNy hNz κx κy κz ref * refBilinear ref z z ≤ tpfaBilinear κx κy κz z z := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  have hle := (lambdaLower_def hNx hNy hNz κx κy κz ref).le
  simp only [le_min_iff, le_div_iff₀ hx, le_div_iff₀ hy, le_div_iff₀ hz, le_div_iff₀ hIn,
    le_div_iff₀ hOut, le_kappaXMin_iff, le_kappaYMin_iff, le_kappaZMin_iff, le_kappaInMin_iff,
    le_kappaOutMin_iff] at hle
  rcases hle with ⟨⟨⟨⟨hx0, hy0⟩, hz0⟩, hIn0⟩, hOut0⟩; have : NeZero Nz := ⟨by omega⟩
  rw [mul_refBilinear, refBilinear_def, tpfaBilinear_def, refBilinearStar_def, tpfaBilinearStar_def,
    refBilinearIn_of_neZero, tpfaBilinearIn_of_neZero, refBilinearOut_of_neZero,
    tpfaBilinearOut_of_neZero]; simp only [Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hx0 i j k))
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hy0 i j k)))
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hz0 i j k)))
    (sum2_le fun i j ↦ by simpa only [mul_assoc] using quad2_term_le (hIn0 i j)))
    (sum2_le fun i j ↦ by simpa only [mul_assoc] using quad2_term_le (hOut0 i j))
/-- Upper quadratic-form bound `a(z, z) ≤ lambdaUpper * a_{\mathrm{ref}}(z, z)` for all `z`. -/
theorem tpfaBilinear_le_lambdaUpper_mul_refBilinear (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    {ref : HomogeneousReference} (href : ref.IsPositive) (z : GridIndex Nx Ny Nz → ℝ) :
    tpfaBilinear κx κy κz z z ≤ lambdaUpper hNx hNy hNz κx κy κz ref * refBilinear ref z z := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  have hle := (lambdaUpper_def hNx hNy hNz κx κy κz ref).symm.le
  simp only [max_le_iff, div_le_iff₀ hx, div_le_iff₀ hy, div_le_iff₀ hz, div_le_iff₀ hIn,
    div_le_iff₀ hOut, kappaXMax_le_iff, kappaYMax_le_iff, kappaZMax_le_iff, kappaInMax_le_iff,
    kappaOutMax_le_iff] at hle
  rcases hle with ⟨⟨⟨⟨hx0, hy0⟩, hz0⟩, hIn0⟩, hOut0⟩; have : NeZero Nz := ⟨by omega⟩
  rw [mul_refBilinear, refBilinear_def, tpfaBilinear_def, refBilinearStar_def, tpfaBilinearStar_def,
    refBilinearIn_of_neZero, tpfaBilinearIn_of_neZero, refBilinearOut_of_neZero,
    tpfaBilinearOut_of_neZero]; simp only [Finset.mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hx0 i j k))
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hy0 i j k)))
    (sum3_le fun i j k ↦ by simpa only [mul_assoc] using quad_term_le (hz0 i j k)))
    (sum2_le fun i j ↦ by simpa only [mul_assoc] using quad2_term_le (hIn0 i j)))
    (sum2_le fun i j ↦ by simpa only [mul_assoc] using quad2_term_le (hOut0 i j))
/-- Positivity and ordering `0 < lambdaLower ≤ lambdaUpper` for positive conductivities and
reference media. -/
theorem lambdaLower_pos_and_le_lambdaUpper {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    0 < lambdaLower hNx hNy hNz κx κy κz ref ∧
      lambdaLower hNx hNy hNz κx κy κz ref ≤ lambdaUpper hNx hNy hNz κx κy κz ref := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  obtain ⟨⟨hx0, hxle⟩, ⟨hy0, _⟩, ⟨hz0, _⟩, ⟨hIn0, _⟩, ⟨hOut0, _⟩⟩ :=
    kappaMin_pos_and_le hNx hNy hNz hκx hκy hκz
  refine ⟨by rw [lambdaLower_def]; positivity, ?_⟩
  rw [lambdaLower_def, lambdaUpper_def]
  exact ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))).trans ((div_le_div_of_nonneg_right hxle hx.le).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))))

/-- Condition number bound `precondCondNumber (refMatrix ...) (tpfaMatrix ...) ≤ Λ'' / Λ'`. -/
theorem precondCondNumber_le_lambdaUpper_div_lambdaLower {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    precondCondNumber (refMatrix Nx Ny Nz ref) (tpfaMatrix κx κy κz) ≤
      lambdaUpper hNx hNy hNz κx κy κz ref / lambdaLower hNx hNy hNz κx κy κz ref := by
  have : NeZero Nx := ⟨by omega⟩; have : NeZero Ny := ⟨by omega⟩; have : NeZero Nz := ⟨by omega⟩
  have hΛ' := (lambdaLower_pos_and_le_lambdaUpper hNx hNy hNz hκx hκy hκz href).1
  exact lem_cond_quad hκx hκy hκz href hΛ' fun z ↦
    ⟨lambdaLower_mul_refBilinear_le hNx hNy hNz κx κy κz href z,
      tpfaBilinear_le_lambdaUpper_mul_refBilinear hNx hNy hNz κx κy κz href z⟩

/-- Feasibility of `d : RefLPDecision` for the ten logarithmic linear inequality constraints. -/
def IsRefLPFeasible (κx κy κz : GridIndex Nx Ny Nz → ℝ) (d : RefLPDecision) : Prop :=
  d.cx + d.lamLower ≤ Real.log (kappaXMin hNx hNy hNz κx) ∧
  d.cy + d.lamLower ≤ Real.log (kappaYMin hNx hNy hNz κy) ∧
  d.cz + d.lamLower ≤ Real.log (kappaZMin hNx hNy hNz κz) ∧
  d.cIn + d.lamLower ≤ Real.log (kappaInMin hNx hNy hNz κz) ∧
  d.cOut + d.lamLower ≤ Real.log (kappaOutMin hNx hNy hNz κz) ∧
  Real.log (kappaXMax hNx hNy hNz κx) ≤ d.cx + d.lamUpper ∧
  Real.log (kappaYMax hNx hNy hNz κy) ≤ d.cy + d.lamUpper ∧
  Real.log (kappaZMax hNx hNy hNz κz) ≤ d.cz + d.lamUpper ∧
  Real.log (kappaInMax hNx hNy hNz κz) ≤ d.cIn + d.lamUpper ∧
  Real.log (kappaOutMax hNx hNy hNz κz) ≤ d.cOut + d.lamUpper
@[simp, grind =] theorem isRefLPFeasible_iff (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (d : RefLPDecision) : IsRefLPFeasible hNx hNy hNz κx κy κz d ↔
      d.cx + d.lamLower ≤ Real.log (kappaXMin hNx hNy hNz κx) ∧
      d.cy + d.lamLower ≤ Real.log (kappaYMin hNx hNy hNz κy) ∧
      d.cz + d.lamLower ≤ Real.log (kappaZMin hNx hNy hNz κz) ∧
      d.cIn + d.lamLower ≤ Real.log (kappaInMin hNx hNy hNz κz) ∧
      d.cOut + d.lamLower ≤ Real.log (kappaOutMin hNx hNy hNz κz) ∧
      Real.log (kappaXMax hNx hNy hNz κx) ≤ d.cx + d.lamUpper ∧
      Real.log (kappaYMax hNx hNy hNz κy) ≤ d.cy + d.lamUpper ∧
      Real.log (kappaZMax hNx hNy hNz κz) ≤ d.cz + d.lamUpper ∧
      Real.log (kappaInMax hNx hNy hNz κz) ≤ d.cIn + d.lamUpper ∧
      Real.log (kappaOutMax hNx hNy hNz κz) ≤ d.cOut + d.lamUpper := by rfl
/-- Optimality of `d : RefLPDecision` minimizing `lamUpper - lamLower` over feasible vectors. -/
def IsRefLPOptimal (κx κy κz : GridIndex Nx Ny Nz → ℝ) (d : RefLPDecision) : Prop :=
  IsRefLPFeasible hNx hNy hNz κx κy κz d ∧ ∀ d', IsRefLPFeasible hNx hNy hNz κx κy κz d' →
    d.lamUpper - d.lamLower ≤ d'.lamUpper - d'.lamLower
@[simp, grind =] theorem isRefLPOptimal_iff (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (d : RefLPDecision) : IsRefLPOptimal hNx hNy hNz κx κy κz d ↔
      IsRefLPFeasible hNx hNy hNz κx κy κz d ∧ ∀ d', IsRefLPFeasible hNx hNy hNz κx κy κz d' →
        d.lamUpper - d.lamLower ≤ d'.lamUpper - d'.lamLower := by rfl
/-- Exact log-exp equivalence between `IsRefLPFeasible` and the ten multiplicative bounds. -/
theorem isRefLPFeasible_iff_exp_bounds {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    (d : RefLPDecision) :
    (IsRefLPFeasible hNx hNy hNz κx κy κz d ↔
      Real.exp d.lamLower * (refOfLP d).κx ≤ kappaXMin hNx hNy hNz κx ∧
      Real.exp d.lamLower * (refOfLP d).κy ≤ kappaYMin hNx hNy hNz κy ∧
      Real.exp d.lamLower * (refOfLP d).κz ≤ kappaZMin hNx hNy hNz κz ∧
      Real.exp d.lamLower * (refOfLP d).κIn ≤ kappaInMin hNx hNy hNz κz ∧
      Real.exp d.lamLower * (refOfLP d).κOut ≤ kappaOutMin hNx hNy hNz κz ∧
      kappaXMax hNx hNy hNz κx ≤ Real.exp d.lamUpper * (refOfLP d).κx ∧
      kappaYMax hNx hNy hNz κy ≤ Real.exp d.lamUpper * (refOfLP d).κy ∧
      kappaZMax hNx hNy hNz κz ≤ Real.exp d.lamUpper * (refOfLP d).κz ∧
      kappaInMax hNx hNy hNz κz ≤ Real.exp d.lamUpper * (refOfLP d).κIn ∧
      kappaOutMax hNx hNy hNz κz ≤ Real.exp d.lamUpper * (refOfLP d).κOut) ∧
    Real.exp (d.lamUpper - d.lamLower) = Real.exp d.lamUpper / Real.exp d.lamLower := by
  obtain ⟨⟨hx0, hxl⟩, ⟨hy0, hyl⟩, ⟨hz0, hzl⟩, ⟨hIn0, hInl⟩, ⟨hOut0, hOutl⟩⟩ :=
    kappaMin_pos_and_le hNx hNy hNz hκx hκy hκz
  refine ⟨?_, Real.exp_sub d.lamUpper d.lamLower⟩
  simp only [isRefLPFeasible_iff, refOfLP_κx, refOfLP_κy, refOfLP_κz, refOfLP_κIn, refOfLP_κOut,
    add_le_log_iff_exp_mul_le hx0, add_le_log_iff_exp_mul_le hy0, add_le_log_iff_exp_mul_le hz0,
    add_le_log_iff_exp_mul_le hIn0, add_le_log_iff_exp_mul_le hOut0,
    log_le_add_iff_le_exp_mul (hx0.trans_le hxl), log_le_add_iff_le_exp_mul (hy0.trans_le hyl),
    log_le_add_iff_le_exp_mul (hz0.trans_le hzl), log_le_add_iff_le_exp_mul (hIn0.trans_le hInl),
    log_le_add_iff_le_exp_mul (hOut0.trans_le hOutl)]

/-- Every feasible LP decision `d` satisfies `lambdaUpper (refOfLP d) / lambdaLower (refOfLP d) ≤
exp (d.lamUpper - d.lamLower)`. -/
theorem lambdaUpper_div_lambdaLower_refOfLP_le_exp {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {d : RefLPDecision} (hd : IsRefLPFeasible hNx hNy hNz κx κy κz d) :
    lambdaUpper hNx hNy hNz κx κy κz (refOfLP d) /
      lambdaLower hNx hNy hNz κx κy κz (refOfLP d) ≤ Real.exp (d.lamUpper - d.lamLower) := by
  have hb := (isRefLPFeasible_iff_exp_bounds hNx hNy hNz hκx hκy hκz d).1.mp hd
  simp only [refOfLP_κx, refOfLP_κy, refOfLP_κz, refOfLP_κIn, refOfLP_κOut,
    ← le_div_iff₀ (Real.exp_pos _), ← div_le_iff₀ (Real.exp_pos _)] at hb
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hlo : Real.exp d.lamLower ≤ lambdaLower hNx hNy hNz κx κy κz (refOfLP d) := by
    rw [lambdaLower_def]; simp only [refOfLP_κx, refOfLP_κy, refOfLP_κz, refOfLP_κIn, refOfLP_κOut]
    exact le_min (le_min (le_min (le_min h1 h2) h3) h4) h5
  have hhi : lambdaUpper hNx hNy hNz κx κy κz (refOfLP d) ≤ Real.exp d.lamUpper := by
    rw [lambdaUpper_def]; simp only [refOfLP_κx, refOfLP_κy, refOfLP_κz, refOfLP_κIn, refOfLP_κOut]
    exact max_le (max_le (max_le (max_le h6 h7) h8) h9) h10
  rw [Real.exp_sub]
  exact div_le_div₀ (Real.exp_pos d.lamUpper).le hhi (Real.exp_pos d.lamLower) hlo

/-- Every feasible LP decision `d` bounds `precondCondNumber` by `exp (d.lamUpper - d.lamLower)`. -/
theorem precondCondNumber_le_exp_of_isRefLPFeasible {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {d : RefLPDecision} (hd : IsRefLPFeasible hNx hNy hNz κx κy κz d) :
    precondCondNumber (refMatrix Nx Ny Nz (refOfLP d)) (tpfaMatrix κx κy κz) ≤
      Real.exp (d.lamUpper - d.lamLower) :=
  (precondCondNumber_le_lambdaUpper_div_lambdaLower hNx hNy hNz hκx hκy hκz
    (isPositive_refOfLP d)).trans
    (lambdaUpper_div_lambdaLower_refOfLP_le_exp hNx hNy hNz hκx hκy hκz hd)

/-- Logarithmic lift mapping any positive reference medium `ref` to its canonical LP vector. -/
noncomputable def lpFromPositiveRef (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (ref : HomogeneousReference) : RefLPDecision :=
  ⟨Real.log ref.κx, Real.log ref.κy, Real.log ref.κz, Real.log ref.κIn, Real.log ref.κOut,
   Real.log (lambdaLower hNx hNy hNz κx κy κz ref),
   Real.log (lambdaUpper hNx hNy hNz κx κy κz ref)⟩

theorem lpFromPositiveRef_def (κx κy κz : GridIndex Nx Ny Nz → ℝ) (ref : HomogeneousReference) :
    lpFromPositiveRef hNx hNy hNz κx κy κz ref =
      ⟨Real.log ref.κx, Real.log ref.κy, Real.log ref.κz, Real.log ref.κIn, Real.log ref.κOut,
       Real.log (lambdaLower hNx hNy hNz κx κy κz ref),
       Real.log (lambdaUpper hNx hNy hNz κx κy κz ref)⟩ := by rfl

/-- `refOfLP` is a left inverse of `lpFromPositiveRef` on positive reference media. -/
theorem refOfLP_lpFromPositiveRef (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    refOfLP (lpFromPositiveRef hNx hNy hNz κx κy κz ref) = ref := by
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  exact HomogeneousReference.ext (Real.exp_log hx) (Real.exp_log hy) (Real.exp_log hz)
    (Real.exp_log hIn) (Real.exp_log hOut)

/-- For positive conductivities and `ref.IsPositive`, `lpFromPositiveRef` is LP-feasible with
`exp (lamUpper - lamLower) = lambdaUpper / lambdaLower`. -/
theorem isRefLPFeasible_lpFromPositiveRef {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    IsRefLPFeasible hNx hNy hNz κx κy κz (lpFromPositiveRef hNx hNy hNz κx κy κz ref) ∧
      Real.exp ((lpFromPositiveRef hNx hNy hNz κx κy κz ref).lamUpper -
        (lpFromPositiveRef hNx hNy hNz κx κy κz ref).lamLower) =
        lambdaUpper hNx hNy hNz κx κy κz ref / lambdaLower hNx hNy hNz κx κy κz ref := by
  obtain ⟨hΛ', hΛ⟩ := lambdaLower_pos_and_le_lambdaUpper hNx hNy hNz hκx hκy hκz href
  rcases (HomogeneousReference.isPositive_iff ref).mp href with ⟨hx, hy, hz, hIn, hOut⟩
  have hlo := le_refl (lambdaLower hNx hNy hNz κx κy κz ref)
  rw [lambdaLower_def] at hlo; simp only [le_min_iff] at hlo
  rcases hlo with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hhi := le_refl (lambdaUpper hNx hNy hNz κx κy κz ref)
  rw [lambdaUpper_def] at hhi; simp only [max_le_iff] at hhi
  rcases hhi with ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩
  refine ⟨(isRefLPFeasible_iff_exp_bounds hNx hNy hNz hκx hκy hκz _).1.mpr ?_, ?_⟩
  · rw [refOfLP_lpFromPositiveRef hNx hNy hNz κx κy κz href]
    dsimp only [lpFromPositiveRef]
    rw [Real.exp_log hΛ', Real.exp_log (hΛ'.trans_le hΛ)]
    exact ⟨(le_div_iff₀ hx).mp h1, (le_div_iff₀ hy).mp h2, (le_div_iff₀ hz).mp h3,
      (le_div_iff₀ hIn).mp h4, (le_div_iff₀ hOut).mp h5, (div_le_iff₀ hx).mp h6,
      (div_le_iff₀ hy).mp h7, (div_le_iff₀ hz).mp h8, (div_le_iff₀ hIn).mp h9,
      (div_le_iff₀ hOut).mp h10⟩
  · dsimp only [lpFromPositiveRef]
    rw [Real.exp_sub, Real.exp_log (hΛ'.trans_le hΛ), Real.exp_log hΛ']

/-- Minimizing `lambdaUpper / lambdaLower` over all positive reference media is equivalent under
`lpFromPositiveRef` to solving the logarithmic linear program `IsRefLPOptimal`. -/
theorem isRefLPOptimal_lpFromPositiveRef_iff {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    IsRefLPOptimal hNx hNy hNz κx κy κz (lpFromPositiveRef hNx hNy hNz κx κy κz ref) ↔
      ∀ {ref' : HomogeneousReference}, ref'.IsPositive →
        lambdaUpper hNx hNy hNz κx κy κz ref / lambdaLower hNx hNy hNz κx κy κz ref ≤
          lambdaUpper hNx hNy hNz κx κy κz ref' / lambdaLower hNx hNy hNz κx κy κz ref' := by
  obtain ⟨hfeas, hexp⟩ := isRefLPFeasible_lpFromPositiveRef hNx hNy hNz hκx hκy hκz href
  constructor
  · intro hopt ref' href'
    obtain ⟨hfeas', hexp'⟩ := isRefLPFeasible_lpFromPositiveRef hNx hNy hNz hκx hκy hκz href'
    rw [← hexp, ← hexp']
    exact Real.exp_le_exp.mpr (hopt.2 _ hfeas')
  · intro hmin
    refine ⟨hfeas, fun d' hd' ↦ Real.exp_le_exp.mp ?_⟩
    rw [hexp]
    exact (hmin (isPositive_refOfLP d')).trans
      (lambdaUpper_div_lambdaLower_refOfLP_le_exp hNx hNy hNz hκx hκy hκz hd')

/-- Closed-form midpoint LP decision vector with `\lambda''_* = -\lambda'_*`. -/
noncomputable def optimalRefLP (κx κy κz : GridIndex Nx Ny Nz → ℝ) : RefLPDecision :=
  let lx := (Real.log (kappaXMax hNx hNy hNz κx) - Real.log (kappaXMin hNx hNy hNz κx)) / 2
  let ly := (Real.log (kappaYMax hNx hNy hNz κy) - Real.log (kappaYMin hNx hNy hNz κy)) / 2
  let lz := (Real.log (kappaZMax hNx hNy hNz κz) - Real.log (kappaZMin hNx hNy hNz κz)) / 2
  let lIn := (Real.log (kappaInMax hNx hNy hNz κz) - Real.log (kappaInMin hNx hNy hNz κz)) / 2
  let lOut := (Real.log (kappaOutMax hNx hNy hNz κz) - Real.log (kappaOutMin hNx hNy hNz κz)) / 2
  let s := max (max (max (max lx ly) lz) lIn) lOut
  ⟨(Real.log (kappaXMin hNx hNy hNz κx) + Real.log (kappaXMax hNx hNy hNz κx)) / 2,
   (Real.log (kappaYMin hNx hNy hNz κy) + Real.log (kappaYMax hNx hNy hNz κy)) / 2,
   (Real.log (kappaZMin hNx hNy hNz κz) + Real.log (kappaZMax hNx hNy hNz κz)) / 2,
   (Real.log (kappaInMin hNx hNy hNz κz) + Real.log (kappaInMax hNx hNy hNz κz)) / 2,
   (Real.log (kappaOutMin hNx hNy hNz κz) + Real.log (kappaOutMax hNx hNy hNz κz)) / 2, -s, s⟩
/-- Closed-form geometric-mean optimal homogeneous reference medium. -/
noncomputable def optimalReference (κx κy κz : GridIndex Nx Ny Nz → ℝ) : HomogeneousReference :=
  ⟨Real.sqrt (kappaXMin hNx hNy hNz κx * kappaXMax hNx hNy hNz κx),
   Real.sqrt (kappaYMin hNx hNy hNz κy * kappaYMax hNx hNy hNz κy),
   Real.sqrt (kappaZMin hNx hNy hNz κz * kappaZMax hNx hNy hNz κz),
   Real.sqrt (kappaInMin hNx hNy hNz κz * kappaInMax hNx hNy hNz κz),
   Real.sqrt (kappaOutMin hNx hNy hNz κz * kappaOutMax hNx hNy hNz κz)⟩
theorem optimalReference_def (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    optimalReference hNx hNy hNz κx κy κz =
      ⟨Real.sqrt (kappaXMin hNx hNy hNz κx * kappaXMax hNx hNy hNz κx),
       Real.sqrt (kappaYMin hNx hNy hNz κy * kappaYMax hNx hNy hNz κy),
       Real.sqrt (kappaZMin hNx hNy hNz κz * kappaZMax hNx hNy hNz κz),
       Real.sqrt (kappaInMin hNx hNy hNz κz * kappaInMax hNx hNy hNz κz),
       Real.sqrt (kappaOutMin hNx hNy hNz κz * kappaOutMax hNx hNy hNz κz)⟩ := by rfl
/-- Maximum directional and boundary contrast ratio across the five face families. -/
noncomputable def maxRatio (κx κy κz : GridIndex Nx Ny Nz → ℝ) : ℝ :=
  max (max (max (max (kappaXMax hNx hNy hNz κx / kappaXMin hNx hNy hNz κx)
    (kappaYMax hNx hNy hNz κy / kappaYMin hNx hNy hNz κy))
    (kappaZMax hNx hNy hNz κz / kappaZMin hNx hNy hNz κz))
    (kappaInMax hNx hNy hNz κz / kappaInMin hNx hNy hNz κz))
    (kappaOutMax hNx hNy hNz κz / kappaOutMin hNx hNy hNz κz)
theorem maxRatio_def (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    maxRatio hNx hNy hNz κx κy κz =
      max (max (max (max (kappaXMax hNx hNy hNz κx / kappaXMin hNx hNy hNz κx)
        (kappaYMax hNx hNy hNz κy / kappaYMin hNx hNy hNz κy))
        (kappaZMax hNx hNy hNz κz / kappaZMin hNx hNy hNz κz))
        (kappaInMax hNx hNy hNz κz / kappaInMin hNx hNy hNz κz))
        (kappaOutMax hNx hNy hNz κz / kappaOutMin hNx hNy hNz κz) := by rfl
theorem isRefLPFeasible_optimalRefLP (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    IsRefLPFeasible hNx hNy hNz κx κy κz (optimalRefLP hNx hNy hNz κx κy κz) := by
  rw [isRefLPFeasible_iff]; dsimp only [optimalRefLP]
  have hs := le_refl (optimalRefLP hNx hNy hNz κx κy κz).lamUpper
  dsimp only [optimalRefLP] at hs; simp only [max_le_iff] at hs
  rcases hs with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
/-- `optimalRefLP` is globally optimal for the reference-parameter linear program. -/
theorem isRefLPOptimal_optimalRefLP (κx κy κz : GridIndex Nx Ny Nz → ℝ) :
    IsRefLPOptimal hNx hNy hNz κx κy κz (optimalRefLP hNx hNy hNz κx κy κz) := by
  refine ⟨isRefLPFeasible_optimalRefLP hNx hNy hNz κx κy κz, fun d' hd' ↦ ?_⟩
  rcases (isRefLPFeasible_iff hNx hNy hNz κx κy κz d').mp hd' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  dsimp only [optimalRefLP]; rw [sub_neg_self]; simp only [two_mul_max]
  refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_ <;> linarith
theorem refOfLP_optimalRefLP {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    refOfLP (optimalRefLP hNx hNy hNz κx κy κz) = optimalReference hNx hNy hNz κx κy κz := by
  obtain ⟨⟨hx0, hxl⟩, ⟨hy0, hyl⟩, ⟨hz0, hzl⟩, ⟨hIn0, hInl⟩, ⟨hOut0, hOutl⟩⟩ :=
    kappaMin_pos_and_le hNx hNy hNz hκx hκy hκz
  refine HomogeneousReference.ext ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [refOfLP, optimalRefLP, optimalReference]
  exacts [exp_half_add_log_eq_sqrt hx0 (hx0.trans_le hxl),
    exp_half_add_log_eq_sqrt hy0 (hy0.trans_le hyl),
    exp_half_add_log_eq_sqrt hz0 (hz0.trans_le hzl),
    exp_half_add_log_eq_sqrt hIn0 (hIn0.trans_le hInl),
    exp_half_add_log_eq_sqrt hOut0 (hOut0.trans_le hOutl)]
theorem isPositive_optimalReference {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    (optimalReference hNx hNy hNz κx κy κz).IsPositive := by
  rw [← refOfLP_optimalRefLP hNx hNy hNz hκx hκy hκz]; exact isPositive_refOfLP _
theorem exp_optimalRefLP_obj {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    Real.exp ((optimalRefLP hNx hNy hNz κx κy κz).lamUpper -
      (optimalRefLP hNx hNy hNz κx κy κz).lamLower) = maxRatio hNx hNy hNz κx κy κz := by
  obtain ⟨⟨hx0, hxl⟩, ⟨hy0, hyl⟩, ⟨hz0, hzl⟩, ⟨hIn0, hInl⟩, ⟨hOut0, hOutl⟩⟩ :=
    kappaMin_pos_and_le hNx hNy hNz hκx hκy hκz
  have hexp_max : ∀ a b : ℝ, Real.exp (max a b) = max (Real.exp a) (Real.exp b) :=
    fun _ _ ↦ Real.exp_monotone.map_max
  have h2div : ∀ a b : ℝ, 2 * ((a - b) / 2) = a - b := fun a b ↦ by ring
  dsimp only [optimalRefLP]; rw [sub_neg_self]
  simp only [two_mul_max, h2div, hexp_max, Real.exp_sub, Real.exp_log hx0,
    Real.exp_log (hx0.trans_le hxl), Real.exp_log hy0, Real.exp_log (hy0.trans_le hyl),
    Real.exp_log hz0, Real.exp_log (hz0.trans_le hzl), Real.exp_log hIn0,
    Real.exp_log (hIn0.trans_le hInl), Real.exp_log hOut0, Real.exp_log (hOut0.trans_le hOutl),
    maxRatio_def]

/-- `maxRatio` is the sharp global lower bound of `lambdaUpper / lambdaLower` over all positive
homogeneous reference media. -/
theorem maxRatio_le_lambdaUpper_div_lambdaLower {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {ref : HomogeneousReference} (href : ref.IsPositive) :
    maxRatio hNx hNy hNz κx κy κz ≤
      lambdaUpper hNx hNy hNz κx κy κz ref / lambdaLower hNx hNy hNz κx κy κz ref := by
  obtain ⟨hfeas, hexp⟩ := isRefLPFeasible_lpFromPositiveRef hNx hNy hNz hκx hκy hκz href
  have hle := (isRefLPOptimal_optimalRefLP hNx hNy hNz κx κy κz).2 _ hfeas
  rw [← exp_optimalRefLP_obj hNx hNy hNz hκx hκy hκz, ← hexp]
  exact Real.exp_le_exp.mpr hle

/-- Every LP-optimal decision vector achieves `exp (d.lamUpper - d.lamLower) = maxRatio`. -/
theorem exp_obj_eq_maxRatio_of_isRefLPOptimal {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {d : RefLPDecision} (hd : IsRefLPOptimal hNx hNy hNz κx κy κz d) :
    Real.exp (d.lamUpper - d.lamLower) = maxRatio hNx hNy hNz κx κy κz := by
  have h1 := hd.2 _ (isRefLPFeasible_optimalRefLP hNx hNy hNz κx κy κz)
  have h2 := (isRefLPOptimal_optimalRefLP hNx hNy hNz κx κy κz).2 d hd.1
  rw [← exp_optimalRefLP_obj hNx hNy hNz hκx hκy hκz]
  exact congrArg Real.exp (le_antisymm h1 h2)

/-- For every LP-optimal decision `d` returned by Algorithm 2, `refOfLP d` attains the minimum
ratio `maxRatio` and minimizes `lambdaUpper / lambdaLower` over all positive reference media. -/
theorem lambdaUpper_div_lambdaLower_refOfLP_eq_maxRatio {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {d : RefLPDecision} (hd : IsRefLPOptimal hNx hNy hNz κx κy κz d) :
    lambdaUpper hNx hNy hNz κx κy κz (refOfLP d) /
        lambdaLower hNx hNy hNz κx κy κz (refOfLP d) = maxRatio hNx hNy hNz κx κy κz ∧
      ∀ {ref' : HomogeneousReference}, ref'.IsPositive →
        lambdaUpper hNx hNy hNz κx κy κz (refOfLP d) /
            lambdaLower hNx hNy hNz κx κy κz (refOfLP d) ≤
          lambdaUpper hNx hNy hNz κx κy κz ref' /
            lambdaLower hNx hNy hNz κx κy κz ref' := by
  have hle : lambdaUpper hNx hNy hNz κx κy κz (refOfLP d) /
      lambdaLower hNx hNy hNz κx κy κz (refOfLP d) ≤ maxRatio hNx hNy hNz κx κy κz := by
    rw [← exp_obj_eq_maxRatio_of_isRefLPOptimal hNx hNy hNz hκx hκy hκz hd]
    exact lambdaUpper_div_lambdaLower_refOfLP_le_exp hNx hNy hNz hκx hκy hκz hd.1
  have hge := maxRatio_le_lambdaUpper_div_lambdaLower hNx hNy hNz hκx hκy hκz (isPositive_refOfLP d)
  have heq := le_antisymm hle hge
  exact ⟨heq, fun href' ↦ heq.le.trans
    (maxRatio_le_lambdaUpper_div_lambdaLower hNx hNy hNz hκx hκy hκz href')⟩

/-- Every LP-optimal decision `d` returned by Algorithm 2 yields a positive reference medium
`refOfLP d` bounding `precondCondNumber` by `maxRatio`. -/
theorem precondCondNumber_refOfLP_le_maxRatio {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    {d : RefLPDecision} (hd : IsRefLPOptimal hNx hNy hNz κx κy κz d) :
    precondCondNumber (refMatrix Nx Ny Nz (refOfLP d)) (tpfaMatrix κx κy κz) ≤
      maxRatio hNx hNy hNz κx κy κz := by
  rw [← exp_obj_eq_maxRatio_of_isRefLPOptimal hNx hNy hNz hκx hκy hκz hd]
  exact precondCondNumber_le_exp_of_isRefLPFeasible hNx hNy hNz hκx hκy hκz hd.1

/-- Preconditioning `tpfaMatrix` by `optimalReference` bounds `precondCondNumber` by `maxRatio`. -/
theorem precondCondNumber_optimalReference_le_maxRatio {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx) :
    precondCondNumber (refMatrix Nx Ny Nz (optimalReference hNx hNy hNz κx κy κz))
      (tpfaMatrix κx κy κz) ≤ maxRatio hNx hNy hNz κx κy κz := by
  rw [← refOfLP_optimalRefLP hNx hNy hNz hκx hκy hκz]
  exact precondCondNumber_refOfLP_le_maxRatio hNx hNy hNz hκx hκy hκz
    (isRefLPOptimal_optimalRefLP hNx hNy hNz κx κy κz)
end ExtremalAndLP

/-! ### 5. Embedding into `LinearProgramming.IsIneqPrimalOptimal` (`Fin 10 × Fin 14`) -/

private def vecOfRefLP (d : RefLPDecision) : Fin 7 → ℝ :=
  ![d.cx, d.cy, d.cz, d.cIn, d.cOut, d.lamLower, d.lamUpper]
private def liftSplit7 (w : Fin 7 → ℝ) : Fin 14 → ℝ :=
  ![w 0, w 1, w 2, w 3, w 4, w 5, w 6, -w 0, -w 1, -w 2, -w 3, -w 4, -w 5, -w 6]
private def refLPBaseRow : Fin 10 → Fin 7 → ℝ :=
  ![![-1, 0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, -1, 0], ![0, 0, -1, 0, 0, -1, 0],
    ![0, 0, 0, -1, 0, -1, 0], ![0, 0, 0, 0, -1, -1, 0], ![1, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1]]
/-- Reconstruction of a `RefLPDecision` from `14` split variables `u⁺ - u⁻ : Fin 14 → ℝ`. -/
def refLPFromSplit (x : Fin 14 → ℝ) : RefLPDecision :=
  ⟨x 0 - x 7, x 1 - x 8, x 2 - x 9, x 3 - x 10, x 4 - x 11, x 5 - x 12, x 6 - x 13⟩
/-- Nonnegative variable splitting `d ↦ (d⁺, d⁻) : Fin 14 → ℝ` of a `RefLPDecision`. -/
def refLPToSplit (d : RefLPDecision) (j : Fin 14) : ℝ :=
  if hj : j.1 < 7 then max (vecOfRefLP d ⟨j.1, hj⟩) 0
  else max (-vecOfRefLP d ⟨j.1 - 7, by omega⟩) 0
/-- Constraint matrix `A ∈ ℝ^{10 × 14}` of the reference-parameter LP in inequality form. -/
def refLPMatrix : Matrix (Fin 10) (Fin 14) ℝ := Matrix.of fun i ↦ liftSplit7 (refLPBaseRow i)
/-- Cost vector `c ∈ ℝ^{14}` encoding the objective `lamUpper - lamLower` on split variables. -/
def refLPCost : Fin 14 → ℝ := liftSplit7 ![0, 0, 0, 0, 0, -1, 1]
/-- Right-hand side vector `b ∈ ℝ^{10}` of logarithmic conductivity bounds for `refLPMatrix`. -/
noncomputable def refLPRhs {Nx Ny Nz : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) : Fin 10 → ℝ :=
  ![-Real.log (kappaXMin hNx hNy hNz κx), -Real.log (kappaYMin hNx hNy hNz κy),
    -Real.log (kappaZMin hNx hNy hNz κz), -Real.log (kappaInMin hNx hNy hNz κz),
    -Real.log (kappaOutMin hNx hNy hNz κz), Real.log (kappaXMax hNx hNy hNz κx),
    Real.log (kappaYMax hNx hNy hNz κy), Real.log (kappaZMax hNx hNy hNz κz),
    Real.log (kappaInMax hNx hNy hNz κz), Real.log (kappaOutMax hNx hNy hNz κz)]
private lemma max_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]
@[simp] theorem refLPFromSplit_refLPToSplit (d : RefLPDecision) :
    refLPFromSplit (refLPToSplit d) = d := by ext <;> exact max_sub_max_neg _
theorem refLPToSplit_nonneg (d : RefLPDecision) (j : Fin 14) : 0 ≤ refLPToSplit d j := by
  dsimp only [refLPToSplit]; split_ifs <;> exact le_max_right _ _
private lemma dotProduct_liftSplit7 (w : Fin 7 → ℝ) (x : Fin 14 → ℝ) :
    dotProduct (liftSplit7 w) x = dotProduct w (vecOfRefLP (refLPFromSplit x)) := by
  change (∑ j : Fin 14, _) = ∑ k : Fin 7, _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, liftSplit7, vecOfRefLP, refLPFromSplit,
    cons_val_zero, cons_val_succ]; ring_nf; rfl
theorem dotProduct_refLPCost (x : Fin 14 → ℝ) :
    dotProduct refLPCost x = (refLPFromSplit x).lamUpper - (refLPFromSplit x).lamLower := by
  change dotProduct (liftSplit7 ![0, 0, 0, 0, 0, -1, 1]) x = _; rw [dotProduct_liftSplit7]
  simp only [vecOfRefLP, cons_dotProduct_cons, dotProduct_of_isEmpty]; ring

section IneqEmbedding
variable {Nx Ny Nz : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz)
  (κx κy κz : GridIndex Nx Ny Nz → ℝ)
theorem isIneqPrimalFeasible_refLP_iff (x : Fin 14 → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible refLPMatrix (refLPRhs hNx hNy hNz κx κy κz) x ↔
      (∀ j, 0 ≤ x j) ∧ IsRefLPFeasible hNx hNy hNz κx κy κz (refLPFromSplit x) := by
  have hrow : ∀ i : Fin 10, (refLPMatrix *ᵥ x) i =
      dotProduct (refLPBaseRow i) (vecOfRefLP (refLPFromSplit x)) := fun i ↦
    dotProduct_liftSplit7 (refLPBaseRow i) x
  rw [LinearProgramming.isIneqPrimalFeasible_iff, and_comm, isRefLPFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, hrow, refLPRhs, refLPBaseRow,
    vecOfRefLP, cons_val_zero, cons_val_succ, cons_dotProduct_cons, dotProduct_of_isEmpty]
  constructor <;> rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem isIneqPrimalOptimal_refLP_iff (x : Fin 14 → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal refLPMatrix (refLPRhs hNx hNy hNz κx κy κz)
      refLPCost x ↔ (∀ j, 0 ≤ x j) ∧ IsRefLPOptimal hNx hNy hNz κx κy κz (refLPFromSplit x) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, isIneqPrimalFeasible_refLP_iff,
    isRefLPOptimal_iff, ← and_assoc]
  refine and_congr_right fun ⟨_, _⟩ ↦ ⟨fun hopt d' hd' ↦ ?_, fun hopt x' hx' ↦ ?_⟩
  · have h := hopt (refLPToSplit d') ((isIneqPrimalFeasible_refLP_iff hNx hNy hNz κx κy κz _).mpr
      ⟨refLPToSplit_nonneg d', by rwa [refLPFromSplit_refLPToSplit]⟩)
    rwa [dotProduct_refLPCost, dotProduct_refLPCost, refLPFromSplit_refLPToSplit] at h
  · rw [dotProduct_refLPCost, dotProduct_refLPCost]
    exact hopt _ ((isIneqPrimalFeasible_refLP_iff hNx hNy hNz κx κy κz x').mp hx').2
/-- Exact embedding of `IsRefLPOptimal` into `LinearProgramming.IsIneqPrimalOptimal`. -/
theorem isIneqPrimalOptimal_refLPToSplit_iff (d : RefLPDecision) :
    LinearProgramming.IsIneqPrimalOptimal refLPMatrix (refLPRhs hNx hNy hNz κx κy κz)
      refLPCost (refLPToSplit d) ↔ IsRefLPOptimal hNx hNy hNz κx κy κz d := by
  rw [isIneqPrimalOptimal_refLP_iff, refLPFromSplit_refLPToSplit,
    and_iff_right (refLPToSplit_nonneg d)]
theorem isIneqPrimalOptimal_optimalRefLP :
    LinearProgramming.IsIneqPrimalOptimal refLPMatrix (refLPRhs hNx hNy hNz κx κy κz)
      refLPCost (refLPToSplit (optimalRefLP hNx hNy hNz κx κy κz)) := by
  exact (isIneqPrimalOptimal_refLPToSplit_iff hNx hNy hNz κx κy κz _).mpr
    (isRefLPOptimal_optimalRefLP hNx hNy hNz κx κy κz)
end IneqEmbedding

end Papers.arxiv_2404_02433
