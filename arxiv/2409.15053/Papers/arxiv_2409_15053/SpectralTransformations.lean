module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Polynomial and Indicator Spectral Transformations of Real Symmetric Matrices

For real symmetric matrices $A \in \mathbb{R}^{n \times n}$ over an arbitrary finite index type
`n`, this module formalizes orthogonal spectral decompositions $A = V \Lambda V^T$, frame
independence of real and complex spectral transformations $f(A) = V f(\Lambda) V^T$, standard
shift-and-invert and power spectral transformations, polynomial spectral filters and exterior
magnitude separation, affine rescaling of $[\lambda_{\min}, \lambda_{\max}]$ onto $[-1, 1]$, and
the ideal indicator spectral filter $\phi = \mathbf{1}_{[\alpha, \beta]}$ together with its exact
point-spectral invariant-subspace projector identity.

## Main declarations

- **Orthogonal spectral decompositions and functional calculus**:
  `IsOrthogonalSpectralDecomp`, `exists_isOrthogonalSpectralDecomp`,
  `exists_isOrthogonalSpectralDecomp_of_isSymm`, `IsOrthogonalSpectralDecomp.isSymm`,
  `IsOrthogonalSpectralDecomp.isHermitian`, `IsOrthogonalSpectralDecomp.mul_eq_mul_diagonal`,
  `IsOrthogonalSpectralDecomp.spectrum_eq`, `IsOrthogonalSpectralDecomp.diagonal_comp_eq_cfc`,
  `cfc_eq_of_eqOn_spectrum`, `cfc_mulVec_of_mulVec_eq_smul`, `spectralTransformComplex`,
  `spectralTransformComplex_congr`,
  `IsOrthogonalSpectralDecomp.diagonal_comp_eq_spectralTransformComplex`,
  `isUnit_sub_smul_of_notMem_spectrum`, `cfc_sub_inv_eq_inv`,
  `IsOrthogonalSpectralDecomp.shift_and_invert`, `cfc_pow_eq_pow`,
  `IsOrthogonalSpectralDecomp.pow_eq`.
- **Polynomial spectral transformations and exterior separation**:
  `cfc_eval_polynomial`, `IsOrthogonalSpectralDecomp.aeval_eq`, `isHermitian_aeval`,
  `isSymm_aeval`, `spectrum_aeval_eq_image`, `aeval_mulVec_of_mulVec_eq_smul`,
  `IsExteriorSeparatingFilter`, `IsExteriorSeparatingFilter.abs_lt_of_mem_image`,
  `IsExteriorSeparatingFilter.disjoint_image`, `exists_isExteriorSeparatingFilter_fin_three`,
  `exists_not_isExteriorSeparatingFilter_fin_three`.
- **Affine spectral rescaling and extreme eigenvalues**:
  `spectralCenter`, `spectralHalfWidth`, `affineRescaleScalar`, `affineUnscaleScalar`,
  `affineRescaleMatrix`, `minEigenvalue`, `maxEigenvalue`, `spectrum_eq_range_eigenvaluesInc`,
  `minEigenvalue_mem_spectrum`, `maxEigenvalue_mem_spectrum`, `minEigenvalue_le_maxEigenvalue`,
  `spectrum_subset_Icc_min_max`, `minEigenvalue_eq_maxEigenvalue_iff`,
  `minEigenvalue_lt_maxEigenvalue_iff`, `affineUnscaleScalar_affineRescaleScalar`,
  `affineRescaleScalar_affineUnscaleScalar`, `affineRescaleScalar_left_endpoint`,
  `affineRescaleScalar_right_endpoint`, `strictMono_affineRescaleScalar`,
  `affineRescaleScalar_mem_Icc_iff`, `isHermitian_affineRescaleMatrix`,
  `isSymm_affineRescaleMatrix`, `cfc_affineRescaleScalar`,
  `mulVec_eq_smul_iff_affineRescaleMatrix`, `spectrum_affineRescaleMatrix`,
  `spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset`,
  `spectrum_affineRescaleMatrix_min_max_subset`.
- **Ideal indicator spectral filter and invariant subspaces**:
  `idealFilter`, `idealFilter_def`, `idealFilter_apply`, `idealFilterMatrix`,
  `idealFilterMatrix_def`, `isHermitian_idealFilterMatrix`, `isSymm_idealFilterMatrix`,
  `idealFilterMatrix_mul_self`, `IsOrthogonalSpectralDecomp.idealFilterMatrix_eq`,
  `idealFilterMatrix_mulVec_of_mulVec_eq_smul`, `spectrum_idealFilterMatrix`,
  `spectrum_idealFilterMatrix_subset`, `one_mem_spectrum_idealFilterMatrix_iff`,
  `zero_mem_spectrum_idealFilterMatrix_iff`, `toEuclideanLin_idealFilterMatrix`,
  `eigenspace_toEuclideanLin_idealFilterMatrix_one`,
  `eigenspace_toEuclideanLin_idealFilterMatrix_zero`, `range_toEuclideanLin_idealFilterMatrix`.

## Source correspondence

Coverage of `intro_paper.tex` (`lines 253–334`):
- Section 2.1 (`\label{sec:flp}`, `lines 253–284`):
  - Orthogonal spectral decomposition $A = V \Lambda V^T$ (`lines 254–260`):
    `IsOrthogonalSpectralDecomp`, `exists_isOrthogonalSpectralDecomp`,
    `exists_isOrthogonalSpectralDecomp_of_isSymm`, `IsOrthogonalSpectralDecomp.isSymm`,
    `IsOrthogonalSpectralDecomp.mul_eq_mul_diagonal`, `IsOrthogonalSpectralDecomp.spectrum_eq`.
  - Real and complex spectral transformations $f(A) = V f(\Lambda) V^T$ (`lines 260–266`):
    `IsOrthogonalSpectralDecomp.diagonal_comp_eq_cfc`, `spectralTransformComplex`,
    `IsOrthogonalSpectralDecomp.diagonal_comp_eq_spectralTransformComplex`.
  - Shift-and-invert $(z - \rho)^{-1}$ and power $z^k$ examples (`lines 267–268`):
    `isUnit_sub_smul_of_notMem_spectrum`, `cfc_sub_inv_eq_inv`,
    `IsOrthogonalSpectralDecomp.shift_and_invert`, `cfc_pow_eq_pow`,
    `IsOrthogonalSpectralDecomp.pow_eq`.
  - Polynomial spectral transformations $p(A)$ and exterior magnitude separation (`lines 270–277`):
    `cfc_eval_polynomial`, `IsOrthogonalSpectralDecomp.aeval_eq`, `isHermitian_aeval`,
    `spectrum_aeval_eq_image`, `IsExteriorSeparatingFilter`,
    `IsExteriorSeparatingFilter.abs_lt_of_mem_image`,
    `exists_isExteriorSeparatingFilter_fin_three`,
    `exists_not_isExteriorSeparatingFilter_fin_three`.
- Section 2.2 (`lines 286–334`):
  - Affine spectral rescaling `\label{transf}` onto $[-1, 1]$ (`lines 287–298`):
    `spectralCenter`, `spectralHalfWidth`, `affineRescaleScalar`, `affineUnscaleScalar`,
    `affineRescaleMatrix`, `minEigenvalue`, `maxEigenvalue`, `spectrum_subset_Icc_min_max`,
    `spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset`,
    `spectrum_affineRescaleMatrix_min_max_subset`.
  - Ideal indicator filter $\phi = \mathbf{1}_{[\alpha, \beta]}$ and invariant-subspace identity
    (`lines 304–327`): `idealFilter`, `idealFilterMatrix`,
    `idealFilterMatrix_mulVec_of_mulVec_eq_smul`, `spectrum_idealFilterMatrix`,
    `one_mem_spectrum_idealFilterMatrix_iff`, `zero_mem_spectrum_idealFilterMatrix_iff`,
    `toEuclideanLin_idealFilterMatrix`, `eigenspace_toEuclideanLin_idealFilterMatrix_one`,
    `eigenspace_toEuclideanLin_idealFilterMatrix_zero`, `range_toEuclideanLin_idealFilterMatrix`.

-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2409_15053

/-! ### Orthogonal Spectral Decompositions and Frame-Independent Functional Calculus -/

section SpectralDecomp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An orthogonal spectral decomposition $A = V \Lambda V^T$ of a real square matrix $A$,
where $V \in \mathrm{O}(n)$ is orthogonal and $\Lambda = \mathrm{diag}(\lambda)$ is real
diagonal. -/
def IsOrthogonalSpectralDecomp (A V : Matrix n n ℝ) (lam : n → ℝ) : Prop :=
  V ∈ Matrix.orthogonalGroup n ℝ ∧ A = V * Matrix.diagonal lam * Vᵀ

theorem isOrthogonalSpectralDecomp_def (A V : Matrix n n ℝ) (lam : n → ℝ) :
    IsOrthogonalSpectralDecomp A V lam =
      (V ∈ Matrix.orthogonalGroup n ℝ ∧ A = V * Matrix.diagonal lam * Vᵀ) := rfl

@[simp, grind =]
theorem isOrthogonalSpectralDecomp_iff (A V : Matrix n n ℝ) (lam : n → ℝ) :
    IsOrthogonalSpectralDecomp A V lam ↔
      V ∈ Matrix.orthogonalGroup n ℝ ∧ A = V * Matrix.diagonal lam * Vᵀ := Iff.rfl

/-- Every matrix admitting an orthogonal spectral decomposition $V \Lambda V^T$ is symmetric. -/
theorem IsOrthogonalSpectralDecomp.isSymm {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) : A.IsSymm := by
  rw [Matrix.IsSymm, hV.2, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Every matrix admitting an orthogonal spectral decomposition $V \Lambda V^T$ is Hermitian. -/
theorem IsOrthogonalSpectralDecomp.isHermitian {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) : A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hV.isSymm

/-- Every real Hermitian matrix admits an orthogonal spectral decomposition via its eigenvector
unitary and real eigenvalues. -/
theorem exists_isOrthogonalSpectralDecomp {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ (V : Matrix n n ℝ) (lam : n → ℝ), IsOrthogonalSpectralDecomp A V lam := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, hA.eigenvectorUnitary.2, ?_⟩
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

/-- Every real symmetric matrix admits an orthogonal spectral decomposition $A = V \Lambda V^T$. -/
theorem exists_isOrthogonalSpectralDecomp_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ (V : Matrix n n ℝ) (lam : n → ℝ), IsOrthogonalSpectralDecomp A V lam :=
  exists_isOrthogonalSpectralDecomp (Matrix.isHermitian_iff_isSymm.mpr hA)

/-- Intertwining relation $A V = V \mathrm{diag}(\lambda)$ for an orthogonal spectral
decomposition $A = V \mathrm{diag}(\lambda) V^T$. -/
theorem IsOrthogonalSpectralDecomp.mul_eq_mul_diagonal {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) :
    A * V = V * Matrix.diagonal lam := by
  rw [hV.2, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV.1, Matrix.mul_one]

/-- In any orthogonal spectral decomposition $A = V \mathrm{diag}(\lambda) V^T$, the real spectrum
of $A$ equals the range of $\lambda$. -/
theorem IsOrthogonalSpectralDecomp.spectrum_eq {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) :
    spectrum ℝ A = Set.range lam := by
  let u : Matrix.unitaryGroup n ℝ := ⟨V, hV.1⟩
  have hA : A = (u : Matrix n n ℝ) * Matrix.diagonal lam * (star u : Matrix n n ℝ) := hV.2
  rw [hA, Unitary.spectrum_star_right_conjugate, spectrum_diagonal]

private lemma toEuclideanLin_diagonal_basisFun (d : n → ℝ) (i : n) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.basisFun n ℝ i) =
      d i • EuclideanSpace.basisFun n ℝ i := by
  ext j
  simp only [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, PiLp.ofLp_single,
    Matrix.diagonal_mulVec_single, mul_one, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs with hji
  · subst hji; ring
  · ring

private lemma cfc_diagonal_real (f : ℝ → ℝ) (lam : n → ℝ) :
    cfc f (Matrix.diagonal lam) = Matrix.diagonal (f ∘ lam) := by
  have hD : (Matrix.diagonal lam).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam)
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun n ℝ).toBasis.ext fun i ↦ ?_
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f
    (toEuclideanLin_diagonal_basisFun lam i)
  simp only [OrthonormalBasis.coe_toBasis, RCLike.ofReal_real_eq_id, id_eq] at hcfc ⊢
  rw [hcfc, ← Function.comp_apply (f := f), ← toEuclideanLin_diagonal_basisFun (f ∘ lam) i]

/-- Frame independence of real spectral transformations: for every orthogonal decomposition
$A = V \mathrm{diag}(\lambda) V^T$ and every function $f : \mathbb{R} \to \mathbb{R}$,
$V \mathrm{diag}(f \circ \lambda) V^T$ equals `cfc f A`. -/
theorem IsOrthogonalSpectralDecomp.diagonal_comp_eq_cfc {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) (f : ℝ → ℝ) :
    V * Matrix.diagonal (f ∘ lam) * Vᵀ = cfc f A := by
  have hD : (Matrix.diagonal lam).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal lam)
  have hinter := hV.isHermitian.cfc_mul_eq_mul_cfc hD hV.mul_eq_mul_diagonal f
  rw [cfc_diagonal_real] at hinter
  calc V * Matrix.diagonal (f ∘ lam) * Vᵀ
      = cfc f A * V * Vᵀ := by rw [hinter]
    _ = cfc f A * (V * Vᵀ) := Matrix.mul_assoc _ _ _
    _ = cfc f A := by rw [(Matrix.mem_orthogonalGroup_iff n ℝ).mp hV.1, Matrix.mul_one]

/-- A real spectral transformation `cfc f A` depends only on the values of $f$ on the real
spectrum of $A$. -/
theorem cfc_eq_of_eqOn_spectrum {A : Matrix n n ℝ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (spectrum ℝ A)) : cfc f A = cfc g A :=
  cfc_congr hfg

/-- For a real Hermitian matrix $A$, `cfc f A` scales every eigenvector of $A$ with eigenvalue
$\lambda$ by $f(\lambda)$. -/
theorem cfc_mulVec_of_mulVec_eq_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    {lam : ℝ} {v : n → ℝ} (hv : A *ᵥ v = lam • v) :
    cfc f A *ᵥ v = f lam • v := by
  have hx : A.toEuclideanLin (WithLp.toLp 2 v) = (lam : ℝ) • WithLp.toLp 2 v :=
    WithLp.ofLp_injective 2 hv
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    RCLike.ofReal_real_eq_id, id_eq] using
    congrArg (WithLp.ofLp (p := 2)) (hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx)

/-- Complex-valued spectral transformation $f(A) \in \mathbb{C}^{n \times n}$ of a real square
matrix $A$ for $f : \mathbb{R} \to \mathbb{C}$, defined from the real and imaginary parts via the
real continuous functional calculus. -/
noncomputable def spectralTransformComplex (f : ℝ → ℂ) (A : Matrix n n ℝ) : Matrix n n ℂ :=
  (cfc (fun x ↦ (f x).re) A).map Complex.ofReal +
    Complex.I • (cfc (fun x ↦ (f x).im) A).map Complex.ofReal

theorem spectralTransformComplex_def (f : ℝ → ℂ) (A : Matrix n n ℝ) :
    spectralTransformComplex f A =
      (cfc (fun x ↦ (f x).re) A).map Complex.ofReal +
        Complex.I • (cfc (fun x ↦ (f x).im) A).map Complex.ofReal := rfl

@[simp]
theorem spectralTransformComplex_ofReal_comp (g : ℝ → ℝ) (A : Matrix n n ℝ) :
    spectralTransformComplex (fun x ↦ (g x : ℂ)) A = (cfc g A).map Complex.ofReal := by
  rw [spectralTransformComplex_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, cfc_const_zero]
  have h0 : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := Matrix.map_zero _ Complex.ofReal_zero
  rw [h0, smul_zero, add_zero]

/-- The complex spectral transformation `spectralTransformComplex f A` depends only on the
restriction of $f$ to `spectrum ℝ A`. -/
theorem spectralTransformComplex_congr {A : Matrix n n ℝ} {f g : ℝ → ℂ}
    (hfg : Set.EqOn f g (spectrum ℝ A)) :
    spectralTransformComplex f A = spectralTransformComplex g A := by
  have hre : cfc (fun x ↦ (f x).re) A = cfc (fun x ↦ (g x).re) A :=
    cfc_congr fun x hx ↦ congrArg Complex.re (hfg hx)
  have him : cfc (fun x ↦ (f x).im) A = cfc (fun x ↦ (g x).im) A :=
    cfc_congr fun x hx ↦ congrArg Complex.im (hfg hx)
  rw [spectralTransformComplex_def, spectralTransformComplex_def, hre, him]

/-- Frame independence of complex spectral transformations: for every orthogonal decomposition
$A = V \mathrm{diag}(\lambda) V^T$ and every $f : \mathbb{R} \to \mathbb{C}$,
$V \mathrm{diag}(f \circ \lambda) V^T$ over $\mathbb{C}$ equals `spectralTransformComplex f A`. -/
theorem IsOrthogonalSpectralDecomp.diagonal_comp_eq_spectralTransformComplex
    {A V : Matrix n n ℝ} {lam : n → ℝ} (hV : IsOrthogonalSpectralDecomp A V lam) (f : ℝ → ℂ) :
    V.map Complex.ofReal * Matrix.diagonal (f ∘ lam) * (Vᵀ).map Complex.ofReal =
      spectralTransformComplex f A := by
  rw [spectralTransformComplex_def,
    ← hV.diagonal_comp_eq_cfc (fun x ↦ (f x).re),
    ← hV.diagonal_comp_eq_cfc (fun x ↦ (f x).im)]
  have hmap (d : n → ℝ) :
      (V * Matrix.diagonal d * Vᵀ).map Complex.ofReal =
        V.map Complex.ofReal * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (Vᵀ).map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix (V * Matrix.diagonal d * Vᵀ) = _
    rw [map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply]
    rw [Matrix.diagonal_map (map_zero Complex.ofRealHom)]
    rfl
  rw [hmap, hmap]
  have hsplit : Matrix.diagonal (f ∘ lam) =
      Matrix.diagonal (fun i ↦ ((f (lam i)).re : ℂ)) +
        Complex.I • Matrix.diagonal (fun i ↦ ((f (lam i)).im : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Function.comp_apply, smul_eq_mul, mul_comm Complex.I]
      exact (Complex.re_add_im (f (lam i))).symm
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- If a shift $\rho \in \mathbb{R}$ lies outside `spectrum ℝ A`, then $A - \rho I$ is an
invertible unit in `Matrix n n ℝ`. -/
theorem isUnit_sub_smul_of_notMem_spectrum {A : Matrix n n ℝ} {ρ : ℝ}
    (hρ : ρ ∉ spectrum ℝ A) : IsUnit (A - ρ • (1 : Matrix n n ℝ)) := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hρ
  simpa only [neg_sub] using hρ.neg

/-- Shift-and-invert functional calculus identity: for Hermitian $A$ and $\rho \notin \sigma(A)$,
`cfc (fun z ↦ (z - ρ)⁻¹) A = (A - ρ • 1)⁻¹`. -/
theorem cfc_sub_inv_eq_inv {A : Matrix n n ℝ} (hA : A.IsHermitian) {ρ : ℝ}
    (hρ : ρ ∉ spectrum ℝ A) :
    cfc (fun z : ℝ ↦ (z - ρ)⁻¹) A = (A - ρ • (1 : Matrix n n ℝ))⁻¹ := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn g
  have hden : ∀ z ∈ spectrum ℝ A, z - ρ ≠ 0 := fun z hz h0 ↦ hρ (sub_eq_zero.mp h0 ▸ hz)
  have hlin : cfc (fun z : ℝ ↦ z - ρ) A = A - ρ • (1 : Matrix n n ℝ) := by
    have hsub : (fun z : ℝ ↦ z - ρ) = fun z : ℝ ↦ z + -ρ := funext fun z ↦ sub_eq_add_neg z ρ
    rw [hsub, cfc_add_const (-ρ) (fun z : ℝ ↦ z) A (hcont _) hA.isSelfAdjoint,
      cfc_id' ℝ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]
  rw [cfc_inv (fun z : ℝ ↦ z - ρ) A hden (hcont _) hA.isSelfAdjoint, hlin,
    Matrix.nonsing_inv_eq_ringInverse]

/-- Orthogonal spectral decomposition form of the shift-and-invert transformation
$(A - \rho I)^{-1} = V \mathrm{diag}((\lambda_i - \rho)^{-1}) V^T$. -/
theorem IsOrthogonalSpectralDecomp.shift_and_invert {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) {ρ : ℝ} (hρ : ρ ∉ spectrum ℝ A) :
    V * Matrix.diagonal (fun i ↦ (lam i - ρ)⁻¹) * Vᵀ = (A - ρ • (1 : Matrix n n ℝ))⁻¹ :=
  (hV.diagonal_comp_eq_cfc (fun z : ℝ ↦ (z - ρ)⁻¹)).trans (cfc_sub_inv_eq_inv hV.isHermitian hρ)

/-- Subspace-iteration power functional calculus identity: for Hermitian $A$ and $k \in \mathbb{N}$,
`cfc (fun z ↦ z ^ k) A = A ^ k`. -/
theorem cfc_pow_eq_pow {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) :
    cfc (fun z : ℝ ↦ z ^ k) A = A ^ k :=
  cfc_pow_id A k hA.isSelfAdjoint

/-- Orthogonal spectral decomposition form of the matrix power transformation
$A^k = V \mathrm{diag}(\lambda_i^k) V^T$. -/
theorem IsOrthogonalSpectralDecomp.pow_eq {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) (k : ℕ) :
    V * Matrix.diagonal (fun i ↦ lam i ^ k) * Vᵀ = A ^ k :=
  (hV.diagonal_comp_eq_cfc (fun z : ℝ ↦ z ^ k)).trans (cfc_pow_eq_pow hV.isHermitian k)

/-! ### Polynomial Spectral Transformations and Exterior Magnitude Separation -/

/-- Polynomial spectral transformations agree with polynomial algebra evaluation:
for Hermitian $A$ and $p \in \mathbb{R}[X]$, `cfc (fun z ↦ p.eval z) A = Polynomial.aeval A p`. -/
theorem cfc_eval_polynomial {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    cfc (fun z : ℝ ↦ p.eval z) A = Polynomial.aeval A p :=
  cfc_polynomial p A hA.isSelfAdjoint

/-- Orthogonal spectral decomposition form of a polynomial filter:
$V \mathrm{diag}(p(\lambda_i)) V^T = p(A)$. -/
theorem IsOrthogonalSpectralDecomp.aeval_eq {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) (p : ℝ[X]) :
    V * Matrix.diagonal (fun i ↦ p.eval (lam i)) * Vᵀ = Polynomial.aeval A p :=
  (hV.diagonal_comp_eq_cfc (fun z : ℝ ↦ p.eval z)).trans
    (cfc_eval_polynomial hV.isHermitian p)

/-- Applying a real polynomial to a real Hermitian matrix yields a Hermitian matrix. -/
theorem isHermitian_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsHermitian := by
  rw [← cfc_eval_polynomial hA p]
  exact cfc_predicate (fun z : ℝ ↦ p.eval z) A

/-- Applying a real polynomial to a real Hermitian matrix yields a symmetric matrix. -/
theorem isSymm_aeval {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsSymm :=
  (isHermitian_aeval hA p).isSymm

/-- Spectral mapping theorem for real polynomial transformations of a real Hermitian matrix:
$\sigma(p(A)) = p(\sigma(A))$. -/
theorem spectrum_aeval_eq_image {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X]) :
    spectrum ℝ (Polynomial.aeval A p) = p.eval '' spectrum ℝ A := by
  rw [← cfc_eval_polynomial hA p]
  exact cfc_map_spectrum (fun z : ℝ ↦ p.eval z) A hA.isSelfAdjoint
    (A.finite_real_spectrum.continuousOn _)

/-- A polynomial filter $p(A)$ scales every eigenvector of $A$ with eigenvalue $\lambda$ by
$p(\lambda)$. -/
theorem aeval_mulVec_of_mulVec_eq_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : ℝ[X])
    {lam : ℝ} {v : n → ℝ} (hv : A *ᵥ v = lam • v) :
    Polynomial.aeval A p *ᵥ v = p.eval lam • v := by
  rw [← cfc_eval_polynomial hA p]
  exact cfc_mulVec_of_mulVec_eq_smul hA (fun z : ℝ ↦ p.eval z) hv

/-- Exterior magnitude separation for a filter polynomial $p \in \mathbb{R}[X]$ on a target
interval $[\alpha, \beta]$ for a matrix $A$: every eigenvalue of $A$ outside $[\alpha, \beta]$ is
mapped by $p$ to strictly smaller magnitude than every eigenvalue of $A$ inside
$[\alpha, \beta]$. -/
def IsExteriorSeparatingFilter (p : ℝ[X]) (α β : ℝ) (A : Matrix n n ℝ) : Prop :=
  ∀ ⦃lam mu : ℝ⦄, lam ∈ spectrum ℝ A → lam ∈ Set.Icc α β →
    mu ∈ spectrum ℝ A → mu ∉ Set.Icc α β → |p.eval mu| < |p.eval lam|

theorem isExteriorSeparatingFilter_def (p : ℝ[X]) (α β : ℝ) (A : Matrix n n ℝ) :
    IsExteriorSeparatingFilter p α β A =
      (∀ ⦃lam mu : ℝ⦄, lam ∈ spectrum ℝ A → lam ∈ Set.Icc α β →
        mu ∈ spectrum ℝ A → mu ∉ Set.Icc α β → |p.eval mu| < |p.eval lam|) := rfl

@[simp, grind =]
theorem isExteriorSeparatingFilter_iff (p : ℝ[X]) (α β : ℝ) (A : Matrix n n ℝ) :
    IsExteriorSeparatingFilter p α β A ↔
      ∀ ⦃lam mu : ℝ⦄, lam ∈ spectrum ℝ A → lam ∈ Set.Icc α β →
        mu ∈ spectrum ℝ A → mu ∉ Set.Icc α β → |p.eval mu| < |p.eval lam| := Iff.rfl

/-- Under `IsExteriorSeparatingFilter p α β A`, every eigenvalue of $p(A)$ arising from
$\sigma(A) \setminus [\alpha, \beta]$ has strictly smaller absolute value than every eigenvalue of
$p(A)$ arising from $\sigma(A) \cap [\alpha, \beta]$, and both lie in $\sigma(p(A))$. -/
theorem IsExteriorSeparatingFilter.abs_lt_of_mem_image {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {p : ℝ[X]} {α β : ℝ} (hp : IsExteriorSeparatingFilter p α β A)
    {θ_in θ_out : ℝ}
    (hin : θ_in ∈ p.eval '' (spectrum ℝ A ∩ Set.Icc α β))
    (hout : θ_out ∈ p.eval '' (spectrum ℝ A \ Set.Icc α β)) :
    θ_in ∈ spectrum ℝ (Polynomial.aeval A p) ∧
      θ_out ∈ spectrum ℝ (Polynomial.aeval A p) ∧
      |θ_out| < |θ_in| := by
  rcases hin with ⟨lam, ⟨hlamA, hlamI⟩, rfl⟩
  rcases hout with ⟨mu, ⟨hmuA, hmuI⟩, rfl⟩
  rw [spectrum_aeval_eq_image hA p]
  exact ⟨⟨lam, hlamA, rfl⟩, ⟨mu, hmuA, rfl⟩, hp hlamA hlamI hmuA hmuI⟩

/-- Under `IsExteriorSeparatingFilter p α β A`, the transformed desired spectrum
$p(\sigma(A) \cap [\alpha, \beta])$ and transformed unwanted spectrum
$p(\sigma(A) \setminus [\alpha, \beta])$ are disjoint. -/
theorem IsExteriorSeparatingFilter.disjoint_image {A : Matrix n n ℝ} {p : ℝ[X]} {α β : ℝ}
    (hp : IsExteriorSeparatingFilter p α β A) :
    Disjoint (p.eval '' (spectrum ℝ A ∩ Set.Icc α β))
      (p.eval '' (spectrum ℝ A \ Set.Icc α β)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨lam, ⟨hlamA, hlamI⟩, rfl⟩ ⟨mu, ⟨hmuA, hmuI⟩, h_eq⟩
  change p.eval mu = p.eval lam at h_eq
  have hlt := hp hlamA hlamI hmuA hmuI
  rw [h_eq] at hlt
  exact lt_irrefl _ hlt

end SpectralDecomp

section FilterWitnesses

/-- Nontrivial `Fin 3` positive witness for `IsExteriorSeparatingFilter`: the symmetric diagonal
matrix $\mathrm{diag}(-1, 0, 1)$ has both interior spectrum in $[-1/2, 1/2]$ and exterior spectrum
outside $[-1/2, 1/2]$, separated in magnitude by $p(X) = 1 - X^2$. -/
theorem exists_isExteriorSeparatingFilter_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ[X]) (α β : ℝ),
      A.IsHermitian ∧
      (spectrum ℝ A ∩ Set.Icc α β).Nonempty ∧
      (spectrum ℝ A \ Set.Icc α β).Nonempty ∧
      IsExteriorSeparatingFilter p α β A := by
  let d : Fin 3 → ℝ := ![-1, 0, 1]
  refine ⟨Matrix.diagonal d, 1 - Polynomial.X ^ 2, -1 / 2, 1 / 2,
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d), ?_, ?_, ?_⟩
  · exact ⟨0, by rw [spectrum_diagonal]; exact ⟨1, rfl⟩, by norm_num⟩
  · exact ⟨1, by rw [spectrum_diagonal]; exact ⟨2, rfl⟩, by norm_num⟩
  · intro lam mu hlamA hlamI hmuA hmuI
    rw [spectrum_diagonal] at hlamA hmuA
    rcases hlamA with ⟨i, rfl⟩
    rcases hmuA with ⟨j, rfl⟩
    fin_cases i
    · norm_num [d, Set.mem_Icc] at hlamI
    · fin_cases j
      · norm_num [d]
      · norm_num [d, Set.mem_Icc] at hmuI
      · norm_num [d]
    · norm_num [d, Set.mem_Icc] at hlamI

/-- Nontrivial `Fin 3` negative witness for `IsExteriorSeparatingFilter`: on the same symmetric
matrix $\mathrm{diag}(-1, 0, 1)$ and target interval $[-1/2, 1/2]$, the polynomial $p(X) = X^2$
maps the desired eigenvalue $0$ to smaller magnitude than the exterior eigenvalues $\pm 1$. -/
theorem exists_not_isExteriorSeparatingFilter_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ[X]) (α β : ℝ),
      A.IsHermitian ∧
      (spectrum ℝ A ∩ Set.Icc α β).Nonempty ∧
      (spectrum ℝ A \ Set.Icc α β).Nonempty ∧
      ¬ IsExteriorSeparatingFilter p α β A := by
  let d : Fin 3 → ℝ := ![-1, 0, 1]
  refine ⟨Matrix.diagonal d, Polynomial.X ^ 2, -1 / 2, 1 / 2,
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d), ?_, ?_, ?_⟩
  · exact ⟨0, by rw [spectrum_diagonal]; exact ⟨1, rfl⟩, by norm_num⟩
  · exact ⟨1, by rw [spectrum_diagonal]; exact ⟨2, rfl⟩, by norm_num⟩
  · intro hp
    have h0 : (0 : ℝ) ∈ spectrum ℝ (Matrix.diagonal d) := by rw [spectrum_diagonal]; exact ⟨1, rfl⟩
    have h1 : (1 : ℝ) ∈ spectrum ℝ (Matrix.diagonal d) := by rw [spectrum_diagonal]; exact ⟨2, rfl⟩
    have hlt := hp h0 (by norm_num) h1 (by norm_num)
    norm_num at hlt

end FilterWitnesses

/-! ### Affine Spectral Rescaling onto $[-1, 1]$ and Extreme Eigenvalues -/

section AffineRescaling

/-- Midpoint $c = (\lambda_{\min} + \lambda_{\max}) / 2$ of a spectral interval
$[\lambda_{\min}, \lambda_{\max}]$. -/
noncomputable def spectralCenter (lam_min lam_max : ℝ) : ℝ :=
  (lam_min + lam_max) / 2

/-- Half-width $e = (\lambda_{\max} - \lambda_{\min}) / 2$ of a spectral interval
$[\lambda_{\min}, \lambda_{\max}]$. -/
noncomputable def spectralHalfWidth (lam_min lam_max : ℝ) : ℝ :=
  (lam_max - lam_min) / 2

/-- Scalar affine rescaling $z \mapsto (z - c) / e$ mapping $[\lambda_{\min}, \lambda_{\max}]$
onto $[-1, 1]$ when $\lambda_{\min} < \lambda_{\max}$. -/
noncomputable def affineRescaleScalar (lam_min lam_max z : ℝ) : ℝ :=
  (z - spectralCenter lam_min lam_max) / spectralHalfWidth lam_min lam_max

/-- Inverse scalar affine map $w \mapsto c + e w$ mapping $[-1, 1]$ back onto
$[\lambda_{\min}, \lambda_{\max}]$. -/
noncomputable def affineUnscaleScalar (lam_min lam_max w : ℝ) : ℝ :=
  spectralCenter lam_min lam_max + spectralHalfWidth lam_min lam_max * w

theorem spectralCenter_def (lam_min lam_max : ℝ) :
    spectralCenter lam_min lam_max = (lam_min + lam_max) / 2 := rfl

theorem spectralHalfWidth_def (lam_min lam_max : ℝ) :
    spectralHalfWidth lam_min lam_max = (lam_max - lam_min) / 2 := rfl

theorem affineRescaleScalar_def (lam_min lam_max z : ℝ) :
    affineRescaleScalar lam_min lam_max z =
      (z - spectralCenter lam_min lam_max) / spectralHalfWidth lam_min lam_max := rfl

theorem affineUnscaleScalar_def (lam_min lam_max w : ℝ) :
    affineUnscaleScalar lam_min lam_max w =
      spectralCenter lam_min lam_max + spectralHalfWidth lam_min lam_max * w := rfl

@[simp, grind =]
theorem spectralHalfWidth_pos {lam_min lam_max : ℝ} :
    0 < spectralHalfWidth lam_min lam_max ↔ lam_min < lam_max := by
  rw [spectralHalfWidth_def]
  constructor <;> intro h <;> linarith

/-- Left-inverse law: unscaling after rescaling recovers $z$ whenever
$\lambda_{\min} < \lambda_{\max}$. -/
theorem affineUnscaleScalar_affineRescaleScalar {lam_min lam_max : ℝ}
    (hlt : lam_min < lam_max) (z : ℝ) :
    affineUnscaleScalar lam_min lam_max (affineRescaleScalar lam_min lam_max z) = z := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  rw [affineUnscaleScalar_def, affineRescaleScalar_def, mul_div_cancel₀ _ he, add_sub_cancel]

/-- Right-inverse law: rescaling after unscaling recovers $w$ whenever
$\lambda_{\min} < \lambda_{\max}$. -/
theorem affineRescaleScalar_affineUnscaleScalar {lam_min lam_max : ℝ}
    (hlt : lam_min < lam_max) (w : ℝ) :
    affineRescaleScalar lam_min lam_max (affineUnscaleScalar lam_min lam_max w) = w := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  rw [affineRescaleScalar_def, affineUnscaleScalar_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ he]

/-- The affine scalar rescaling maps the left endpoint $\lambda_{\min}$ to $-1$. -/
@[simp, grind =]
theorem affineRescaleScalar_left_endpoint {lam_min lam_max : ℝ} (hlt : lam_min < lam_max) :
    affineRescaleScalar lam_min lam_max lam_min = -1 := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  have hnum : lam_min - spectralCenter lam_min lam_max = -spectralHalfWidth lam_min lam_max := by
    rw [spectralCenter_def, spectralHalfWidth_def]; ring
  rw [affineRescaleScalar_def, hnum, neg_div_self he]

/-- The affine scalar rescaling maps the right endpoint $\lambda_{\max}$ to $1$. -/
@[simp, grind =]
theorem affineRescaleScalar_right_endpoint {lam_min lam_max : ℝ} (hlt : lam_min < lam_max) :
    affineRescaleScalar lam_min lam_max lam_max = 1 := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  have hnum : lam_max - spectralCenter lam_min lam_max = spectralHalfWidth lam_min lam_max := by
    rw [spectralCenter_def, spectralHalfWidth_def]; ring
  rw [affineRescaleScalar_def, hnum, div_self he]

/-- For $\lambda_{\min} < \lambda_{\max}$, `affineRescaleScalar lam_min lam_max` is strictly
increasing. -/
theorem strictMono_affineRescaleScalar {lam_min lam_max : ℝ} (hlt : lam_min < lam_max) :
    StrictMono (affineRescaleScalar lam_min lam_max) := by
  intro x y hxy
  rw [affineRescaleScalar_def, affineRescaleScalar_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy _) (spectralHalfWidth_pos.mpr hlt)

/-- For $\lambda_{\min} < \lambda_{\max}$, a real number $z$ lies in
$[\lambda_{\min}, \lambda_{\max}]$ if and only if its rescaled value lies in $[-1, 1]$. -/
theorem affineRescaleScalar_mem_Icc_iff {lam_min lam_max : ℝ} (hlt : lam_min < lam_max) {z : ℝ} :
    affineRescaleScalar lam_min lam_max z ∈ Set.Icc (-1) 1 ↔ z ∈ Set.Icc lam_min lam_max := by
  have hmono := strictMono_affineRescaleScalar hlt
  simp only [Set.mem_Icc]
  rw [← affineRescaleScalar_left_endpoint hlt, ← affineRescaleScalar_right_endpoint hlt,
    hmono.le_iff_le, hmono.le_iff_le]

end AffineRescaling

section AffineRescaleMatrixBasic

variable {n : Type*} [DecidableEq n]

/-- Matrix affine rescaling $(A - c I) / e = e^{-1} (A - c I)$ associated to a spectral interval
$[\lambda_{\min}, \lambda_{\max}]$. For non-scalar symmetric matrices with
$\lambda_{\min} < \lambda_{\max}$, $e > 0$ and this rescales the spectrum into $[-1, 1]$. -/
noncomputable def affineRescaleMatrix (lam_min lam_max : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (spectralHalfWidth lam_min lam_max)⁻¹ • (A - spectralCenter lam_min lam_max • 1)

theorem affineRescaleMatrix_def (lam_min lam_max : ℝ) (A : Matrix n n ℝ) :
    affineRescaleMatrix lam_min lam_max A =
      (spectralHalfWidth lam_min lam_max)⁻¹ • (A - spectralCenter lam_min lam_max • 1) := rfl

/-- Affine rescaling preserves Hermiticity of a real matrix. -/
theorem isHermitian_affineRescaleMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (lam_min lam_max : ℝ) : (affineRescaleMatrix lam_min lam_max A).IsHermitian := by
  rw [affineRescaleMatrix_def, Matrix.isHermitian_iff_isSymm]
  exact ((hA.isSymm).sub (Matrix.isSymm_one.smul _)).smul _

/-- Affine rescaling preserves symmetry of a real matrix. -/
theorem isSymm_affineRescaleMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (lam_min lam_max : ℝ) : (affineRescaleMatrix lam_min lam_max A).IsSymm :=
  (isHermitian_affineRescaleMatrix hA lam_min lam_max).isSymm

end AffineRescaleMatrixBasic

section AffineRescaleMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Algebraically smallest eigenvalue $\lambda_{\min}(A)$ of a real Hermitian matrix $A$ on a
nonempty finite index type. -/
noncomputable def minEigenvalue {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩

/-- Algebraically largest eigenvalue $\lambda_{\max}(A)$ of a real Hermitian matrix $A$ on a
nonempty finite index type. -/
noncomputable def maxEigenvalue {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) : ℝ :=
  hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem minEigenvalue_def {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    minEigenvalue hA = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl

theorem maxEigenvalue_def {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    maxEigenvalue hA =
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- The real spectrum of a Hermitian matrix equals the range of its ascending eigenvalue
enumeration `eigenvaluesInc`. -/
theorem spectrum_eq_range_eigenvaluesInc {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    spectrum ℝ A = Set.range hA.eigenvaluesInc := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.spectrum_real_eq_range_eigenvalues]
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨(e.symm j).rev, ?_⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
      ← hA.eigenvalues_apply_equivOfCardEq, e.apply_symm_apply]
  · rintro ⟨i, rfl⟩
    refine ⟨e i.rev, ?_⟩
    rw [hA.eigenvalues_apply_equivOfCardEq, Matrix.IsHermitian.eigenvaluesInc_def]

/-- The smallest eigenvalue $\lambda_{\min}(A)$ belongs to the real spectrum of $A$. -/
theorem minEigenvalue_mem_spectrum {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    minEigenvalue hA ∈ spectrum ℝ A := by
  rw [spectrum_eq_range_eigenvaluesInc hA, minEigenvalue_def]
  exact ⟨⟨0, Fintype.card_pos⟩, rfl⟩

/-- The largest eigenvalue $\lambda_{\max}(A)$ belongs to the real spectrum of $A$. -/
theorem maxEigenvalue_mem_spectrum {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    maxEigenvalue hA ∈ spectrum ℝ A := by
  rw [spectrum_eq_range_eigenvaluesInc hA, maxEigenvalue_def]
  exact ⟨⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, rfl⟩

/-- The smallest eigenvalue of a real Hermitian matrix is at most its largest eigenvalue. -/
theorem minEigenvalue_le_maxEigenvalue {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    minEigenvalue hA ≤ maxEigenvalue hA :=
  hA.eigenvaluesInc_mono (Fin.zero_le _)

/-- Every real eigenvalue of a real Hermitian matrix $A$ lies in the closed interval
$[\lambda_{\min}(A), \lambda_{\max}(A)]$. -/
theorem spectrum_subset_Icc_min_max {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ Set.Icc (minEigenvalue hA) (maxEigenvalue hA) := by
  rw [spectrum_eq_range_eigenvaluesInc hA]
  rintro _ ⟨i, rfl⟩
  refine ⟨hA.eigenvaluesInc_mono (Fin.zero_le i), hA.eigenvaluesInc_mono ?_⟩
  rw [Fin.le_def]
  have hi := i.2
  dsimp
  omega

/-- The extreme eigenvalues of a real Hermitian matrix on a nonempty index type coincide if and
only if $A = \lambda_{\min}(A) I$. -/
theorem minEigenvalue_eq_maxEigenvalue_iff {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    minEigenvalue hA = maxEigenvalue hA ↔ A = minEigenvalue hA • (1 : Matrix n n ℝ) := by
  constructor
  · intro heq
    have heig : hA.eigenvalues = fun _ ↦ minEigenvalue hA := by
      ext j
      have hmem := spectrum_subset_Icc_min_max hA (hA.eigenvalues_mem_spectrum_real j)
      rw [← heq, Set.Icc_self, Set.mem_singleton_iff] at hmem
      exact hmem
    conv_lhs => rw [hA.spectral_theorem]
    have hdiag : Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hA.eigenvalues) =
        minEigenvalue hA • (1 : Matrix n n ℝ) := by
      rw [heig]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Unitary.coe_star, Unitary.coe_mul_star_self]
  · intro hscalar
    have hmem : maxEigenvalue hA ∈ spectrum ℝ (minEigenvalue hA • (1 : Matrix n n ℝ)) :=
      hscalar ▸ maxEigenvalue_mem_spectrum hA
    by_contra hne
    have hunit : IsUnit ((maxEigenvalue hA - minEigenvalue hA) • (1 : Matrix n n ℝ)) := by
      refine isUnit_iff_exists_inv.mpr ⟨(maxEigenvalue hA - minEigenvalue hA)⁻¹ • 1, ?_⟩
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul, one_mul]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_smul] at hmem
    exact hmem hunit

/-- Strict separation $\lambda_{\min}(A) < \lambda_{\max}(A)$ holds if and only if $A$ is not equal
to $\lambda_{\min}(A) I$. -/
theorem minEigenvalue_lt_maxEigenvalue_iff {A : Matrix n n ℝ} [Nonempty n] (hA : A.IsHermitian) :
    minEigenvalue hA < maxEigenvalue hA ↔ A ≠ minEigenvalue hA • (1 : Matrix n n ℝ) := by
  rw [lt_iff_le_and_ne, and_iff_right (minEigenvalue_le_maxEigenvalue hA), ne_eq,
    minEigenvalue_eq_maxEigenvalue_iff hA]

/-- For a real Hermitian matrix $A$, `affineRescaleMatrix lam_min lam_max A` agrees with the
continuous functional calculus of `affineRescaleScalar lam_min lam_max`. -/
theorem cfc_affineRescaleScalar {A : Matrix n n ℝ} (hA : A.IsHermitian) (lam_min lam_max : ℝ) :
    cfc (affineRescaleScalar lam_min lam_max) A = affineRescaleMatrix lam_min lam_max A := by
  have hcont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn g
  have hfun : affineRescaleScalar lam_min lam_max =
      fun z : ℝ ↦ (spectralHalfWidth lam_min lam_max)⁻¹ *
        (z + -spectralCenter lam_min lam_max) := by
    ext z
    rw [affineRescaleScalar_def, div_eq_inv_mul, sub_eq_add_neg]
  rw [hfun, cfc_const_mul _ _ A (hcont _),
    cfc_add_const (-spectralCenter lam_min lam_max) (fun z : ℝ ↦ z) A (hcont _) hA.isSelfAdjoint,
    cfc_id' ℝ A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, neg_smul, ← sub_eq_add_neg,
    affineRescaleMatrix_def]

/-- For $\lambda_{\min} < \lambda_{\max}$, $v$ is an eigenvector of $A$ with eigenvalue $z$ if and
only if $v$ is an eigenvector of `affineRescaleMatrix lam_min lam_max A` with eigenvalue
`affineRescaleScalar lam_min lam_max z`. -/
theorem mulVec_eq_smul_iff_affineRescaleMatrix {A : Matrix n n ℝ} {lam_min lam_max : ℝ}
    (hlt : lam_min < lam_max) {z : ℝ} {v : n → ℝ} :
    A *ᵥ v = z • v ↔
      affineRescaleMatrix lam_min lam_max A *ᵥ v =
        affineRescaleScalar lam_min lam_max z • v := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  rw [affineRescaleMatrix_def, affineRescaleScalar_def, div_eq_inv_mul, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul, sub_smul]
  constructor
  · intro hv
    rw [hv]
  · intro hv
    have hsub : A *ᵥ v - spectralCenter lam_min lam_max • v =
        z • v - spectralCenter lam_min lam_max • v := by
      simpa only [smul_inv_smul₀ he] using congrArg ((spectralHalfWidth lam_min lam_max) • ·) hv
    exact sub_left_inj.mp hsub

/-- For $\lambda_{\min} < \lambda_{\max}$, the real spectrum of the affinely rescaled matrix equals
the image of `spectrum ℝ A` under `affineRescaleScalar lam_min lam_max`. -/
theorem spectrum_affineRescaleMatrix {A : Matrix n n ℝ} {lam_min lam_max : ℝ}
    (hlt : lam_min < lam_max) :
    spectrum ℝ (affineRescaleMatrix lam_min lam_max A) =
      affineRescaleScalar lam_min lam_max '' spectrum ℝ A := by
  have he : spectralHalfWidth lam_min lam_max ≠ 0 := (spectralHalfWidth_pos.mpr hlt).ne'
  ext w
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_image]
  have hident : spectralHalfWidth lam_min lam_max •
      (w • (1 : Matrix n n ℝ) - affineRescaleMatrix lam_min lam_max A) =
        affineUnscaleScalar lam_min lam_max w • (1 : Matrix n n ℝ) - A := by
    rw [affineRescaleMatrix_def, smul_sub, smul_smul, smul_inv_smul₀ he,
      sub_sub_eq_add_sub, add_comm, ← add_smul, ← affineUnscaleScalar_def]
  have hsmul_unit {c : ℝ} (hc : c ≠ 0) {M : Matrix n n ℝ} (hu : IsUnit M) : IsUnit (c • M) := by
    rcases isUnit_iff_exists_inv.mp hu with ⟨B, hB⟩
    refine isUnit_iff_exists_inv.mpr ⟨c⁻¹ • B, ?_⟩
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, hB]
  have hunit_iff : IsUnit (w • (1 : Matrix n n ℝ) - affineRescaleMatrix lam_min lam_max A) ↔
      IsUnit (affineUnscaleScalar lam_min lam_max w • (1 : Matrix n n ℝ) - A) := by
    constructor
    · intro hu
      rw [← hident]
      exact hsmul_unit he hu
    · intro hu
      rw [← hident] at hu
      simpa only [inv_smul_smul₀ he] using hsmul_unit (inv_ne_zero he) hu
  rw [hunit_iff]
  constructor
  · intro hw
    exact ⟨affineUnscaleScalar lam_min lam_max w, hw,
      affineRescaleScalar_affineUnscaleScalar hlt w⟩
  · rintro ⟨z, hz, rfl⟩
    rwa [affineUnscaleScalar_affineRescaleScalar hlt z]

/-- For $\lambda_{\min} < \lambda_{\max}$, the spectrum of $A$ lies in
$[\lambda_{\min}, \lambda_{\max}]$ if and only if the spectrum of
`affineRescaleMatrix lam_min lam_max A` lies in $[-1, 1]$. -/
theorem spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset {A : Matrix n n ℝ}
    {lam_min lam_max : ℝ} (hlt : lam_min < lam_max) :
    spectrum ℝ A ⊆ Set.Icc lam_min lam_max ↔
      spectrum ℝ (affineRescaleMatrix lam_min lam_max A) ⊆ Set.Icc (-1) 1 := by
  rw [spectrum_affineRescaleMatrix hlt, Set.image_subset_iff]
  constructor <;> intro h z hz
  · exact (affineRescaleScalar_mem_Icc_iff hlt).mpr (h hz)
  · exact (affineRescaleScalar_mem_Icc_iff hlt).mp (h hz)

/-- Rescaling a real Hermitian matrix $A$ by its own extreme eigenvalues
$\lambda_{\min}(A) < \lambda_{\max}(A)$ maps its entire spectrum into $[-1, 1]$, with both $-1$ and
$1$ attained in the rescaled spectrum. -/
theorem spectrum_affineRescaleMatrix_min_max_subset {A : Matrix n n ℝ} [Nonempty n]
    (hA : A.IsHermitian) (hlt : minEigenvalue hA < maxEigenvalue hA) :
    spectrum ℝ (affineRescaleMatrix (minEigenvalue hA) (maxEigenvalue hA) A) ⊆ Set.Icc (-1) 1 ∧
      (-1 : ℝ) ∈ spectrum ℝ (affineRescaleMatrix (minEigenvalue hA) (maxEigenvalue hA) A) ∧
      (1 : ℝ) ∈ spectrum ℝ (affineRescaleMatrix (minEigenvalue hA) (maxEigenvalue hA) A) := by
  refine ⟨(spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset hlt).mp
    (spectrum_subset_Icc_min_max hA), ?_, ?_⟩
  · rw [spectrum_affineRescaleMatrix hlt]
    exact ⟨minEigenvalue hA, minEigenvalue_mem_spectrum hA, affineRescaleScalar_left_endpoint hlt⟩
  · rw [spectrum_affineRescaleMatrix hlt]
    exact ⟨maxEigenvalue hA, maxEigenvalue_mem_spectrum hA, affineRescaleScalar_right_endpoint hlt⟩

end AffineRescaleMatrix

/-! ### Ideal Indicator Spectral Filter and Point-Spectral Invariant Subspace -/

section IdealFilter

/-- Ideal indicator filter $\phi_{[\alpha, \beta]} = \mathbf{1}_{[\alpha, \beta]}$ taking value $1$
on $[\alpha, \beta]$ and $0$ outside $[\alpha, \beta]$. -/
noncomputable def idealFilter (α β : ℝ) : ℝ → ℝ :=
  (Set.Icc α β).indicator 1

theorem idealFilter_def (α β : ℝ) :
    idealFilter α β = (Set.Icc α β).indicator 1 := rfl

@[simp, grind =]
theorem idealFilter_apply (α β z : ℝ) :
    idealFilter α β z = if z ∈ Set.Icc α β then 1 else 0 := by
  rw [idealFilter_def, Set.indicator_apply, Pi.one_apply]

/-- Pointwise idempotence of the ideal indicator filter $\phi_{[\alpha, \beta]}$. -/
theorem idealFilter_mul_self (α β z : ℝ) :
    idealFilter α β z * idealFilter α β z = idealFilter α β z := by
  by_cases hz : z ∈ Set.Icc α β <;> simp [hz]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ideal spectral filter matrix $\phi(A) = \mathrm{cfc}(\mathbf{1}_{[\alpha, \beta]}, A)$ of a
real square matrix $A$ on the interval $[\alpha, \beta]$. -/
noncomputable def idealFilterMatrix (α β : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc (idealFilter α β) A

theorem idealFilterMatrix_def (α β : ℝ) (A : Matrix n n ℝ) :
    idealFilterMatrix α β A = cfc (idealFilter α β) A := rfl

/-- The ideal filter matrix $\phi(A)$ is Hermitian. -/
theorem isHermitian_idealFilterMatrix (α β : ℝ) (A : Matrix n n ℝ) :
    (idealFilterMatrix α β A).IsHermitian :=
  cfc_predicate (idealFilter α β) A

/-- The ideal filter matrix $\phi(A)$ is symmetric. -/
@[simp]
theorem isSymm_idealFilterMatrix (α β : ℝ) (A : Matrix n n ℝ) :
    (idealFilterMatrix α β A).IsSymm :=
  (isHermitian_idealFilterMatrix α β A).isSymm

/-- The ideal filter matrix $\phi(A)$ is idempotent: $\phi(A)^2 = \phi(A)$. -/
@[simp, grind =]
theorem idealFilterMatrix_mul_self (α β : ℝ) (A : Matrix n n ℝ) :
    idealFilterMatrix α β A * idealFilterMatrix α β A = idealFilterMatrix α β A := by
  rw [idealFilterMatrix_def,
    ← cfc_mul (idealFilter α β) (idealFilter α β) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun z _ ↦ idealFilter_mul_self α β z

/-- Orthogonal spectral decomposition form of the ideal filter matrix:
$\phi(A) = V \mathrm{diag}(\mathbf{1}_{[\alpha, \beta]}(\lambda_i)) V^T$. -/
theorem IsOrthogonalSpectralDecomp.idealFilterMatrix_eq {A V : Matrix n n ℝ} {lam : n → ℝ}
    (hV : IsOrthogonalSpectralDecomp A V lam) (α β : ℝ) :
    V * Matrix.diagonal (fun i ↦ if lam i ∈ Set.Icc α β then 1 else 0) * Vᵀ =
      idealFilterMatrix α β A := by
  have hcomp : (fun i ↦ if lam i ∈ Set.Icc α β then (1 : ℝ) else 0) = idealFilter α β ∘ lam :=
    funext fun i ↦ (idealFilter_apply α β (lam i)).symm
  rw [hcomp, idealFilterMatrix_def]
  exact hV.diagonal_comp_eq_cfc (idealFilter α β)

/-- When acting on an eigenvector $v$ of a real Hermitian matrix $A$ with eigenvalue $\lambda$,
$\phi(A)$ fixes $v$ if $\lambda \in [\alpha, \beta]$ and annihilates $v$ otherwise. -/
theorem idealFilterMatrix_mulVec_of_mulVec_eq_smul {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) {lam : ℝ} {v : n → ℝ} (hv : A *ᵥ v = lam • v) :
    idealFilterMatrix α β A *ᵥ v = (if lam ∈ Set.Icc α β then (1 : ℝ) else 0) • v := by
  rw [idealFilterMatrix_def, cfc_mulVec_of_mulVec_eq_smul hA (idealFilter α β) hv,
    idealFilter_apply]

/-- Spectral mapping theorem for the ideal filter matrix of a real Hermitian matrix $A$:
$\sigma(\phi(A)) = \phi(\sigma(A))$. -/
theorem spectrum_idealFilterMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian) (α β : ℝ) :
    spectrum ℝ (idealFilterMatrix α β A) = idealFilter α β '' spectrum ℝ A :=
  cfc_map_spectrum (idealFilter α β) A hA.isSelfAdjoint (A.finite_real_spectrum.continuousOn _)

/-- Every eigenvalue of $\phi(A)$ for a real Hermitian matrix $A$ belongs to $\{0, 1\}$. -/
theorem spectrum_idealFilterMatrix_subset {A : Matrix n n ℝ} (hA : A.IsHermitian) (α β : ℝ) :
    spectrum ℝ (idealFilterMatrix α β A) ⊆ {0, 1} := by
  rw [spectrum_idealFilterMatrix hA α β]
  rintro _ ⟨z, -, rfl⟩
  rw [idealFilter_apply]
  by_cases hz : z ∈ Set.Icc α β <;> simp [hz]

/-- The value $1$ lies in $\sigma(\phi(A))$ if and only if $A$ has at least one eigenvalue in the
desired interval $[\alpha, \beta]$. -/
theorem one_mem_spectrum_idealFilterMatrix_iff {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) :
    (1 : ℝ) ∈ spectrum ℝ (idealFilterMatrix α β A) ↔ (spectrum ℝ A ∩ Set.Icc α β).Nonempty := by
  rw [spectrum_idealFilterMatrix hA α β]
  constructor
  · rintro ⟨z, hzA, hz1⟩
    rw [idealFilter_apply] at hz1
    by_cases hzI : z ∈ Set.Icc α β
    · exact ⟨z, hzA, hzI⟩
    · simp [hzI] at hz1
  · rintro ⟨z, hzA, hzI⟩
    exact ⟨z, hzA, by simp [hzI]⟩

/-- The value $0$ lies in $\sigma(\phi(A))$ if and only if $A$ has at least one unwanted eigenvalue
outside $[\alpha, \beta]$. -/
theorem zero_mem_spectrum_idealFilterMatrix_iff {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) :
    (0 : ℝ) ∈ spectrum ℝ (idealFilterMatrix α β A) ↔ (spectrum ℝ A \ Set.Icc α β).Nonempty := by
  rw [spectrum_idealFilterMatrix hA α β]
  constructor
  · rintro ⟨z, hzA, hz0⟩
    rw [idealFilter_apply] at hz0
    by_cases hzI : z ∈ Set.Icc α β
    · simp [hzI] at hz0
    · exact ⟨z, hzA, hzI⟩
  · rintro ⟨z, hzA, hzI⟩
    exact ⟨z, hzA, by simp [hzI]⟩

/-- The Euclidean linear operator of $\phi(A)$ is the orthogonal projection (`starProjection`) onto
the point-spectral invariant subspace of $A$ associated to $[\alpha, \beta]$. -/
theorem toEuclideanLin_idealFilterMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian) (α β : ℝ) :
    (idealFilterMatrix α β A).toEuclideanLin =
      (Module.End.pointSpectralSubspace A.toEuclideanLin (Set.Icc α β)).starProjection := by
  rw [idealFilterMatrix_def, idealFilter_def]
  exact hA.toEuclideanLin_cfc_indicator (Set.Icc α β)

/-- Exact invariant-subspace identity: for a real Hermitian matrix $A$, the eigenspace of
$\phi(A)$ for eigenvalue $1$ coincides with the point-spectral invariant subspace of $A$ for
eigenvalues in $[\alpha, \beta]$. -/
theorem eigenspace_toEuclideanLin_idealFilterMatrix_one {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) :
    Module.End.eigenspace (idealFilterMatrix α β A).toEuclideanLin 1 =
      Module.End.pointSpectralSubspace A.toEuclideanLin (Set.Icc α β) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, toEuclideanLin_idealFilterMatrix hA α β, one_smul,
    ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff]

/-- Companion invariant-subspace identity at $0$: for a real Hermitian matrix $A$, the kernel
(eigenspace at $0$) of $\phi(A)$ coincides with the point-spectral invariant subspace of $A$ for
unwanted eigenvalues outside $[\alpha, \beta]$. -/
theorem eigenspace_toEuclideanLin_idealFilterMatrix_zero {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) :
    Module.End.eigenspace (idealFilterMatrix α β A).toEuclideanLin 0 =
      Module.End.pointSpectralSubspace A.toEuclideanLin (Set.Icc α β)ᶜ := by
  rw [Module.End.eigenspace_zero, toEuclideanLin_idealFilterMatrix hA α β,
    Submodule.ker_starProjection,
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).orthogonal_pointSpectralSubspace]

/-- For a real Hermitian matrix $A$, the range of $\phi(A)$ on Euclidean space equals the
point-spectral invariant subspace of $A$ for eigenvalues in $[\alpha, \beta]$. -/
theorem range_toEuclideanLin_idealFilterMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (α β : ℝ) :
    LinearMap.range (idealFilterMatrix α β A).toEuclideanLin =
      Module.End.pointSpectralSubspace A.toEuclideanLin (Set.Icc α β) := by
  rw [toEuclideanLin_idealFilterMatrix hA α β]
  exact Submodule.range_starProjection _

end IdealFilter

end Papers.arxiv_2409_15053
