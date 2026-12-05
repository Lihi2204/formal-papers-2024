module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Exponential, Spectral, Circulant, and Perturbation Preliminaries

This module formalizes Chapter 2, Section 2.1 (Theorems 2.1–2.3) of Vivek Kaushik, *Cyclicity
Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), together with spectral
perturbation theorems for simple top eigenvalues of Hermitian and real skew-symmetric matrices.

## Main declarations

- **Theorem 2.1**: `commute_exp_self`, `isUnit_exp_real`, `inv_exp_real`, `exp_transpose_real`,
  `differentiable_exp_smul_real`, `hasDerivAt_exp_smul_real`.
- **Theorem 2.2**: `conjTranspose_eq_neg_iff_isHermitian`, `isHermitian_I_smul_map_ofReal`,
  `exists_orthonormalBasis_eigenvectors_of_isHermitian_or_skewHermitian`,
  `eigenvalue_im_eq_zero_of_isHermitian`, `eigenvalue_re_eq_zero_of_skewHermitian`,
  `isSymm_eigenvalue_im_eq_zero`, `skewSymm_eigenvalue_re_eq_zero`.
- **Theorem 2.3**: `fourierRoot`, `circulantMode`, `circulantModeEuclidean`,
  `circulantEigenvalue`, `sum_fourierRoot_zpow`, `rowCirculant_mulVec_circulantMode`,
  `star_circulantMode`, `star_circulantMode_dotProduct`, `orthonormal_circulantModeEuclidean`,
  `circulantModeBasis`, `sum_vecMulVec_circulantMode_eq_one`, `rowCirculant_pow_eq_sum`,
  `exp_smul_rowCirculant_eq_sum`, `exp_smul_map_ofReal_rowCirculant_eq_sum`,
  `exists_rowCirculant_eq_exp_smul`.
- **Spectral perturbation**: `tendsto_hermitian_top_eigenvector_of_tendsto`,
  `tendsto_skewSymm_leading_eigenvector_of_tendsto`.

## Source correspondence

Corresponds to `Chapter2/ch2-preliminaries.tex`
(`arXiv:2409.12102v1`): `\label{thm: Matrix Exponential Properties}`,
`\label{thm: Hermitian and skew-Hermitian Matrix Properties}`, and
`\label{thm: Circulant Matrix Properties}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Filter Matrix Topology

/-! ### 1. Matrix Exponential Properties (Theorem 2.1) -/

section MatrixExponentialProperties

variable {N : ℕ}

/-- For any `A : Matrix (Fin N) (Fin N) ℝ`, `NormedSpace.exp A` commutes with `A`. -/
theorem commute_exp_self (A : Matrix (Fin N) (Fin N) ℝ) : Commute (NormedSpace.exp A) A :=
  (Commute.refl A).exp_left

/-- For any `A : Matrix (Fin N) (Fin N) ℝ`, `NormedSpace.exp A` is invertible. -/
theorem isUnit_exp_real (A : Matrix (Fin N) (Fin N) ℝ) : IsUnit (NormedSpace.exp A) :=
  Matrix.isUnit_exp A

/-- The inverse of `NormedSpace.exp A` equals `NormedSpace.exp (-A)`. -/
theorem inv_exp_real (A : Matrix (Fin N) (Fin N) ℝ) :
    (NormedSpace.exp A)⁻¹ = NormedSpace.exp (-A) :=
  (Matrix.exp_neg A).symm

/-- Matrix transposition commutes with `NormedSpace.exp`: `(NormedSpace.exp A)ᵀ = exp Aᵀ`. -/
theorem exp_transpose_real (A : Matrix (Fin N) (Fin N) ℝ) :
    (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ :=
  (Matrix.exp_transpose A).symm

/-- For any `A : Matrix (Fin N) (Fin N) ℝ`, `t ↦ NormedSpace.exp (t • A)` is differentiable. -/
theorem differentiable_exp_smul_real (A : Matrix (Fin N) (Fin N) ℝ) :
    Differentiable ℝ (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  exact differentiable_exp_smul_const ℝ A

/-- For any `A : Matrix (Fin N) (Fin N) ℝ` and `t : ℝ`, `s ↦ NormedSpace.exp (s • A)` has
derivative `A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A` at `t`. -/
theorem hasDerivAt_exp_smul_real (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t ∧
      A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  have h1 := hasDerivAt_exp_smul_const' A t
  have h2 := hasDerivAt_exp_smul_const A t
  exact ⟨h1, h1.unique h2⟩

end MatrixExponentialProperties

/-! ### 2. Hermitian and Skew-Hermitian Matrix Properties (Theorem 2.2) -/

section HermitianAndSkewHermitian

variable {N : ℕ}

/-- A complex matrix `A : Matrix (Fin N) (Fin N) ℂ` is skew-Hermitian (`Aᴴ = -A`) if and only if
`Complex.I • A` is Hermitian. -/
theorem conjTranspose_eq_neg_iff_isHermitian (A : Matrix (Fin N) (Fin N) ℂ) :
    Aᴴ = -A ↔ (Complex.I • A).IsHermitian := by
  constructor
  · intro hA
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I, hA,
      smul_neg, neg_smul, neg_neg]
  · intro hIA
    have h := congrArg (Complex.I • ·) hIA.eq
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, smul_smul, smul_smul] at h
    simpa [Complex.I_mul_I] using h

/-- If `Ω : Matrix (Fin N) (Fin N) ℝ` is real skew-symmetric (`Ωᵀ = -Ω`), then
`Complex.I • Ω.map Complex.ofReal` is Hermitian. -/
theorem isHermitian_I_smul_map_ofReal {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ωᵀ = -Ω) :
    (Complex.I • Ω.map Complex.ofReal).IsHermitian := by
  rw [← conjTranspose_eq_neg_iff_isHermitian]
  ext i j
  have hij : Ω j i = -Ω i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ i) j
  simp [hij]

/-- If `A : Matrix (Fin N) (Fin N) ℂ` is Hermitian or skew-Hermitian, then there exists an
orthonormal basis of `EuclideanSpace ℂ (Fin N)` consisting of eigenvectors of `A`. -/
theorem exists_orthonormalBasis_eigenvectors_of_isHermitian_or_skewHermitian
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian ∨ Aᴴ = -A) :
    ∃ (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (lam : Fin N → ℂ),
      ∀ j : Fin N, A *ᵥ (b j).ofLp = lam j • (b j).ofLp := by
  rcases hA with hH | hS
  · refine ⟨hH.eigenvectorBasis, fun j ↦ (hH.eigenvalues j : ℂ), fun j ↦ ?_⟩
    simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis j
  · have hIA : (Complex.I • A).IsHermitian := (conjTranspose_eq_neg_iff_isHermitian A).mp hS
    refine ⟨hIA.eigenvectorBasis, fun j ↦ -Complex.I * (hIA.eigenvalues j : ℂ), fun j ↦ ?_⟩
    have heig : (Complex.I • A) *ᵥ (hIA.eigenvectorBasis j).ofLp =
        (hIA.eigenvalues j : ℂ) • (hIA.eigenvectorBasis j).ofLp := by
      simpa [RCLike.real_smul_eq_coe_smul] using hIA.mulVec_eigenvectorBasis j
    have hmul : (-Complex.I) * Complex.I = 1 := by simp
    simpa only [Matrix.smul_mulVec, smul_smul, hmul, one_smul] using
      congrArg ((-Complex.I) • ·) heig

/-- Every eigenvalue of a Hermitian matrix `A : Matrix (Fin N) (Fin N) ℂ` has imaginary part `0`. -/
theorem eigenvalue_im_eq_zero_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ.im = 0 := by
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hvE : vE ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hTv : A.toEuclideanLin vE = μ • vE := by ext i; exact congrFun heig i
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) vE vE
  rw [hTv, inner_smul_left, inner_smul_right] at hsym
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr hvE) hsym)

/-- Every eigenvalue `μ` of a skew-Hermitian matrix `A : Matrix (Fin N) (Fin N) ℂ` (`Aᴴ = -A`)
satisfies `μ.re = 0`, and hence `μ = 0 ∨ (μ.re = 0 ∧ μ.im ≠ 0)`. -/
theorem eigenvalue_re_eq_zero_of_skewHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᴴ = -A) {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ.re = 0 ∧ (μ = 0 ∨ (μ.re = 0 ∧ μ.im ≠ 0)) := by
  have hIA : (Complex.I • A).IsHermitian := (conjTranspose_eq_neg_iff_isHermitian A).mp hA
  have hI_eig : (Complex.I • A) *ᵥ v = (Complex.I * μ) • v := by
    rw [Matrix.smul_mulVec, heig, smul_smul]
  have hre : μ.re = 0 := by
    simpa [Complex.mul_im] using eigenvalue_im_eq_zero_of_isHermitian hIA hv hI_eig
  refine ⟨hre, ?_⟩
  by_cases him0 : μ.im = 0
  · exact Or.inl (Complex.ext hre him0)
  · exact Or.inr ⟨hre, him0⟩

/-- Every complex eigenvalue `μ` of a real symmetric matrix `A : Matrix (Fin N) (Fin N) ℝ` has
imaginary part `0`. -/
theorem isSymm_eigenvalue_im_eq_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ v = μ • v) :
    μ.im = 0 := by
  refine eigenvalue_im_eq_zero_of_isHermitian ?_ hv heig
  rw [Matrix.IsHermitian]; ext i j
  have hij : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  simp [hij]

/-- Every complex eigenvalue `μ` of a real skew-symmetric matrix `A : Matrix (Fin N) (Fin N) ℝ`
(`Aᵀ = -A`) satisfies `μ.re = 0`, and hence `μ = 0 ∨ (μ.re = 0 ∧ μ.im ≠ 0)`. -/
theorem skewSymm_eigenvalue_re_eq_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = -A)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ v = μ • v) :
    μ.re = 0 ∧ (μ = 0 ∨ (μ.re = 0 ∧ μ.im ≠ 0)) :=
  eigenvalue_re_eq_zero_of_skewHermitian
    ((conjTranspose_eq_neg_iff_isHermitian _).mpr (isHermitian_I_smul_map_ofReal hA)) hv heig

end HermitianAndSkewHermitian

/-! ### 3. Circulant Matrix Spectral Theory (Theorem 2.3) -/

section CirculantSpectral

/-- The `n`-th `N`-th root of unity `ω_n = exp (2 * π * i * n / N)` for `n : Fin N`. -/
def fourierRoot (N : ℕ) (n : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℕ) / N)

/-- Definitional unfolding of `fourierRoot`. -/
theorem fourierRoot_def (N : ℕ) (n : Fin N) :
    fourierRoot N n = Complex.exp (2 * Real.pi * Complex.I * (n : ℕ) / N) := rfl

@[simp, grind =]
theorem fourierRoot_zero (N : ℕ) [NeZero N] : fourierRoot N 0 = 1 := by
  simp [fourierRoot_def]

@[simp, grind =]
theorem fourierRoot_pow_card (N : ℕ) [NeZero N] (n : Fin N) : fourierRoot N n ^ N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fourierRoot_def, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I * (n : ℕ) / N) =
      ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

@[simp, grind =]
theorem star_fourierRoot (N : ℕ) (n : Fin N) :
    star (fourierRoot N n) = Complex.exp (-(2 * Real.pi * Complex.I * (n : ℕ) / N)) := by
  rw [fourierRoot_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

@[simp, grind =]
theorem fourierRoot_neg (N : ℕ) [NeZero N] (n : Fin N) :
    fourierRoot N (-n) = star (fourierRoot N n) := by
  rw [fourierRoot_def, star_fourierRoot]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < (n : ℕ) := Nat.pos_of_ne_zero fun h ↦ hn (Fin.ext h)
    have hval : ((-n : Fin N) : ℕ) = N - (n : ℕ) := by
      rw [Fin.val_neg']; simp [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N) hn_pos)]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [hval, Nat.cast_sub n.isLt.le,
      show 2 * Real.pi * Complex.I * ((N : ℂ) - (n : ℂ)) / N =
        2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * (n : ℕ) / N) by
        field_simp [hN0]; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- The `n`-th normalized Fourier mode vector `w_n = N^{-1/2} (1, ω_n, ..., ω_n^{N-1})`. -/
def circulantMode (N : ℕ) (n : Fin N) : Fin N → ℂ :=
  fun j ↦ (1 / Real.sqrt N : ℂ) * fourierRoot N n ^ (j : ℕ)

/-- Definitional unfolding of `circulantMode`. -/
theorem circulantMode_def (N : ℕ) (n : Fin N) :
    circulantMode N n = fun (j : Fin N) ↦ (1 / Real.sqrt N : ℂ) * fourierRoot N n ^ (j : ℕ) :=
  rfl

@[simp, grind =]
theorem circulantMode_apply (N : ℕ) (n j : Fin N) :
    circulantMode N n j = (1 / Real.sqrt N : ℂ) * fourierRoot N n ^ (j : ℕ) := rfl

/-- The `n`-th normalized Fourier mode viewed as an element of `EuclideanSpace ℂ (Fin N)`. -/
def circulantModeEuclidean (N : ℕ) (n : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (circulantMode N n)

/-- Definitional unfolding of `circulantModeEuclidean`. -/
theorem circulantModeEuclidean_def (N : ℕ) (n : Fin N) :
    circulantModeEuclidean N n = WithLp.toLp 2 (circulantMode N n) := rfl

@[simp, grind =]
theorem circulantModeEuclidean_apply (N : ℕ) (n j : Fin N) :
    circulantModeEuclidean N n j = circulantMode N n j := rfl

@[simp, grind =]
theorem circulantModeEuclidean_ofLp (N : ℕ) (n : Fin N) :
    (circulantModeEuclidean N n).ofLp = circulantMode N n := rfl

/-- The eigenvalue `μ_n = ∑ p, a p * ω_n^p` of `rowCirculant a` associated with `circulantMode N n`.
-/
def circulantEigenvalue {N : ℕ} (a : Fin N → ℂ) (n : Fin N) : ℂ :=
  ∑ p : Fin N, a p * fourierRoot N n ^ (p : ℕ)

/-- Definitional unfolding of `circulantEigenvalue`. -/
theorem circulantEigenvalue_def {N : ℕ} (a : Fin N → ℂ) (n : Fin N) :
    circulantEigenvalue a n = ∑ p : Fin N, a p * fourierRoot N n ^ (p : ℕ) := rfl

@[simp, grind =]
theorem circulantEigenvalue_eq_eval {N : ℕ} (a : Fin N → ℂ) (n : Fin N) :
    circulantEigenvalue a n = (circulantPoly a).eval (fourierRoot N n) := by
  rw [circulantEigenvalue_def, eval_circulantPoly]

/-- Discrete orthogonality of `N`-th roots of unity: for `[NeZero N]` and `q : ℤ`,
`(1 / N : ℂ) * ∑ n : Fin N, fourierRoot N n ^ q = if (N : ℤ) ∣ q then 1 else 0`. -/
theorem sum_fourierRoot_zpow (N : ℕ) [NeZero N] (q : ℤ) :
    (1 / N : ℂ) * ∑ n : Fin N, fourierRoot N n ^ q = if (N : ℤ) ∣ q then 1 else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * q / N)
  have hζ_eq : ∀ n : Fin N, fourierRoot N n ^ q = ζ ^ (n : ℕ) := fun n ↦ by
    rw [fourierRoot_def, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hζ_eq]
  have hζ_pow : ζ ^ N = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul,
      show (N : ℂ) * (2 * Real.pi * Complex.I * q / N) = (q : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp [hN0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]; push_cast
      rw [show 2 * Real.pi * Complex.I * ((N : ℂ) * (k : ℂ)) / N =
            (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hN0]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul := congrArg (· * (N : ℂ)) hk
      rw [show 2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ) * (N : ℂ) =
            2 * Real.pi * Complex.I * (q : ℂ) by field_simp [hN0],
        show ((k : ℂ) * (2 * Real.pi * Complex.I)) * (N : ℂ) =
            (2 * Real.pi * Complex.I) * ((k * N : ℤ) : ℂ) by push_cast; ring] at hmul
      exact hdvd ⟨k, by rw [Int.cast_injective (α := ℂ) (mul_left_cancel₀ h2piI hmul), mul_comm]⟩
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self, mul_eq_zero] at hgeom
    have hsum0 := hgeom.resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [← Fin.sum_univ_eq_sum_range] at hsum0; rw [hsum0, mul_zero]

/-- For `[NeZero N]`, `circulantMode N n` is an eigenvector of `rowCirculant a` with eigenvalue
`circulantEigenvalue a n`. -/
theorem rowCirculant_mulVec_circulantMode {N : ℕ} [NeZero N] (a : Fin N → ℂ) (n : Fin N) :
    rowCirculant a *ᵥ circulantMode N n = circulantEigenvalue a n • circulantMode N n := by
  have h1 := rowCirculant_mulVec_pow (fourierRoot_pow_card N n) a
  have hmode : circulantMode N n =
      (1 / Real.sqrt N : ℂ) • (fun k : Fin N ↦ fourierRoot N n ^ (k : ℕ)) := rfl
  rw [hmode, Matrix.mulVec_smul, h1, smul_comm, ← circulantEigenvalue_eq_eval]

/-- Complex conjugation maps the Fourier mode `circulantMode N n` to `circulantMode N (-n)`. -/
@[simp, grind =]
theorem star_circulantMode (N : ℕ) [NeZero N] (n : Fin N) :
    star (circulantMode N n) = circulantMode N (-n) := by
  ext j
  simp only [Pi.star_apply, circulantMode_apply, star_mul', star_div₀, star_one,
    Complex.star_def, Complex.conj_ofReal, star_pow]
  rw [← Complex.star_def, fourierRoot_neg]

/-- Orthonormality of the Fourier modes in dot-product form:
`star (circulantMode N m) ⬝ᵥ circulantMode N n = if m = n then 1 else 0`. -/
theorem star_circulantMode_dotProduct (N : ℕ) [NeZero N] (m n : Fin N) :
    star (circulantMode N m) ⬝ᵥ circulantMode N n = if m = n then 1 else 0 := by
  have hsqrt : (1 / Real.sqrt N : ℂ) * (1 / Real.sqrt N : ℂ) = (1 / N : ℂ) := by
    rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_pos.mpr (NeZero.pos N)).le, Complex.ofReal_natCast]
  have hdot : star (circulantMode N m) ⬝ᵥ circulantMode N n =
      (1 / N : ℂ) * ∑ j : Fin N, fourierRoot N j ^ ((n : ℤ) - (m : ℤ)) := by
    simp only [dotProduct, Pi.star_apply, circulantMode_apply, star_mul', star_div₀, star_one,
      star_pow, star_fourierRoot, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp :
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℕ) / N)) ^ (j : ℕ) *
            fourierRoot N n ^ (j : ℕ) = fourierRoot N j ^ ((n : ℤ) - (m : ℤ)) := by
      rw [fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    rw [← hsqrt, ← hexp]; ring
  rw [hdot, sum_fourierRoot_zpow]
  have hdvd : (N : ℤ) ∣ (n : ℤ) - (m : ℤ) ↔ m = n := by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hm : (m : ℤ) < N := Int.ofNat_lt.mpr m.isLt
    have hn : (n : ℤ) < N := Int.ofNat_lt.mpr n.isLt
    have hk0 : k = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [NeZero.pos N]
    rw [hk0, mul_zero, sub_eq_zero] at hk
    exact Fin.ext (Int.ofNat.inj hk.symm)
  simp [hdvd]

/-- For `[NeZero N]`, the Fourier mode vectors `circulantModeEuclidean N` form an orthonormal
family in `EuclideanSpace ℂ (Fin N)`. -/
theorem orthonormal_circulantModeEuclidean (N : ℕ) [NeZero N] :
    Orthonormal ℂ (circulantModeEuclidean N) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact star_circulantMode_dotProduct N m n

/-- Orthonormal basis of `EuclideanSpace ℂ (Fin N)` formed by the normalized Fourier modes
`circulantModeEuclidean N` for `[NeZero N]`. -/
def circulantModeBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_circulantModeEuclidean N)
    (by simp)).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_circulantModeEuclidean N)

@[simp, grind =]
theorem coe_circulantModeBasis (N : ℕ) [NeZero N] (n : Fin N) :
    (circulantModeBasis N n : EuclideanSpace ℂ (Fin N)) = circulantModeEuclidean N n := by
  simp [circulantModeBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma eq_of_mulVec_circulantMode {N : ℕ} [NeZero N] {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ m : Fin N, A *ᵥ circulantMode N m = B *ᵥ circulantMode N m) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext fun v ↦ ?_
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hv : v = ∑ m : Fin N, (circulantModeBasis N).repr vE m • circulantMode N m := by
    simpa only [vE, WithLp.ofLp_sum, WithLp.ofLp_smul, coe_circulantModeBasis,
      circulantModeEuclidean_ofLp, WithLp.ofLp_toLp, OrthonormalBasis.repr_apply_apply] using
      (congrArg WithLp.ofLp ((circulantModeBasis N).sum_repr' vE)).symm
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h m]

private lemma vecMulVec_circulantMode_mulVec {N : ℕ} [NeZero N] (n m : Fin N) :
    Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) *ᵥ circulantMode N m =
      if n = m then circulantMode N m else 0 := by
  rw [Matrix.vecMulVec_mulVec, ← star_circulantMode, star_circulantMode_dotProduct]
  split_ifs with hnm <;> simp [hnm]

/-- Resolution of the identity into rank-one Fourier mode projections:
`∑ n, vecMulVec (circulantMode N n) (circulantMode N (-n)) = 1`. -/
theorem sum_vecMulVec_circulantMode_eq_one (N : ℕ) [NeZero N] :
    ∑ n : Fin N, Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) =
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
  refine eq_of_mulVec_circulantMode fun m ↦ ?_
  rw [Matrix.sum_mulVec, Matrix.one_mulVec]
  simp_rw [vecMulVec_circulantMode_mulVec, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Spectral power decomposition of a complex row-circulant matrix for `[NeZero N]`. -/
theorem rowCirculant_pow_eq_sum {N : ℕ} [NeZero N] (a : Fin N → ℂ) (k : ℕ) :
    (rowCirculant a) ^ k =
      ∑ n : Fin N, (circulantEigenvalue a n) ^ k •
        Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) := by
  refine eq_of_mulVec_circulantMode fun m ↦ ?_
  have hlhs : ((rowCirculant a) ^ k) *ᵥ circulantMode N m =
      (circulantEigenvalue a m) ^ k • circulantMode N m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        rowCirculant_mulVec_circulantMode, smul_smul, pow_succ', mul_comm]
  rw [hlhs, Matrix.sum_mulVec]
  have hterm : ∀ n : Fin N,
      ((circulantEigenvalue a n) ^ k •
          Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n))) *ᵥ circulantMode N m =
        if n = m then (circulantEigenvalue a m) ^ k • circulantMode N m else 0 := fun n ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_circulantMode_mulVec]
    split_ifs with hnm
    · subst hnm; rfl
    · simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Spectral decomposition of the matrix exponential `NormedSpace.exp (t • rowCirculant a)`. -/
theorem exp_smul_rowCirculant_eq_sum {N : ℕ} [NeZero N] (a : Fin N → ℂ) (t : ℝ) :
    NormedSpace.exp (t • rowCirculant a) =
      ∑ n : Fin N, Complex.exp (circulantEigenvalue a n * t) •
        Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) := by
  open scoped Matrix.Norms.L2Operator in
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • rowCirculant a)
  have hterm : ∀ k : ℕ,
      (k.factorial⁻¹ : ℂ) • ((t • rowCirculant a) ^ k) =
        ∑ n : Fin N, ((k.factorial⁻¹ : ℂ) * (circulantEigenvalue a n * t) ^ k) •
          Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) := fun k ↦ by
    rw [smul_pow, rowCirculant_pow_eq_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow, mul_pow]
    ring
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun n _ ↦ by
    have hscalar : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) * (circulantEigenvalue a n * t) ^ k)
        (Complex.exp (circulantEigenvalue a n * t)) := by
      simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (circulantEigenvalue a n * t)
    exact hscalar.smul_const (Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)))
  simp_rw [← hterm] at hsum_all
  exact hsum.unique hsum_all

/-- Spectral decomposition of `NormedSpace.exp (t • (rowCirculant a).map Complex.ofReal)`. -/
theorem exp_smul_map_ofReal_rowCirculant_eq_sum {N : ℕ} [NeZero N] (a : Fin N → ℝ) (t : ℝ) :
    NormedSpace.exp (t • (rowCirculant a).map Complex.ofReal) =
      ∑ n : Fin N, Complex.exp (circulantEigenvalue (Complex.ofReal ∘ a) n * t) •
        Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) := by
  have hmap : (rowCirculant a).map Complex.ofReal = rowCirculant (Complex.ofReal ∘ a) := by
    ext i j; simp [rowCirculant_apply]
  rw [hmap, exp_smul_rowCirculant_eq_sum]

/-- For any `a : Fin N → ℝ` and `t : ℝ`, `NormedSpace.exp (t • rowCirculant a)` is again a
row-circulant matrix. -/
theorem exists_rowCirculant_eq_exp_smul {N : ℕ} (a : Fin N → ℝ) (t : ℝ) :
    ∃ c : Fin N → ℝ, NormedSpace.exp (t • rowCirculant a) = rowCirculant c := by
  cases N with
  | zero => exact ⟨0, by ext i; exact Fin.elim0 i⟩
  | succ M =>
    let L : (Fin (M + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
      { toFun := rowCirculant, map_add' := rowCirculant_add,
        map_smul' := fun r x ↦ by rw [RingHom.id_apply]; exact rowCirculant_smul r x }
    let S : Submodule ℝ (Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) := LinearMap.range L
    have hpow : ∀ k : ℕ, (t • rowCirculant a) ^ k ∈ S := fun k ↦ by
      induction k with
      | zero => exact pow_zero (t • rowCirculant a) ▸ ⟨Pi.single 0 1, rowCirculant_single_one⟩
      | succ k ih =>
        obtain ⟨c, hc⟩ := ih
        have hc' : rowCirculant c = (t • rowCirculant a) ^ k := hc
        have hmul : rowCirculant c * rowCirculant (t • a) ∈ S := by
          refine ⟨fun j ↦ ∑ p : Fin (M + 1), c p * (t • a) (j - p), ?_⟩
          change rowCirculant (fun j ↦ ∑ p : Fin (M + 1), c p * (t • a) (j - p)) =
            rowCirculant c * rowCirculant (t • a)
          ext i j; simp only [Matrix.mul_apply, rowCirculant_apply]
          refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun p ↦ ?_
          simp [Equiv.coe_addRight, sub_sub, add_comm p i]
        simpa [pow_succ, ← hc', rowCirculant_smul] using hmul
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨c, hc⟩ := S.isClosed_of_finiteDimensional.mem_of_tendsto
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • rowCirculant a)).tendsto_sum_nat
      (Eventually.of_forall fun n ↦ S.sum_mem fun k _ ↦ S.smul_mem _ (hpow k))
    exact ⟨c, hc.symm⟩

end CirculantSpectral

/-! ### 4. Spectral Perturbation for Simple Top Eigenvalues -/

section SpectralPerturbation

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

private lemma re_inner_toEuclideanLin_le_eigenvalues₀_zero {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℂ (Fin (m + 1))) :
    (⟪x, M.toEuclideanLin x⟫_ℂ).re ≤ hM.eigenvalues₀ 0 * ‖x‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hquad : ⟪x, M.toEuclideanLin x⟫_ℂ =
      ∑ i : Fin (m + 1), (hM.eigenvalues i : ℂ) * (‖⟪b i, x⟫_ℂ‖ : ℂ) ^ 2 := by
    conv_lhs => rw [(b.sum_repr' x).symm]
    exact hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis fun i ↦ ⟪b i, x⟫_ℂ
  rw [hquad, Complex.re_sum, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)

private lemma eigenvalues₀_zero_smul_of_pos {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hB : ((c : ℂ) • A).IsHermitian) :
    hB.eigenvalues₀ 0 = c * hA.eigenvalues₀ 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  have htop_re : ∀ {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hM : M.IsHermitian),
      (⟪hM.eigenvectorBasis (e 0), M.toEuclideanLin (hM.eigenvectorBasis (e 0))⟫_ℂ).re =
        hM.eigenvalues₀ 0 := fun hM ↦ by
    rw [hM.toEuclideanLin_eigenvectorBasis (e 0), hM.eigenvalues_apply_equivOfCardEq 0,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 (e 0)]
    simp
  have hsmul_re : ∀ x, (⟪x, ((c : ℂ) • A).toEuclideanLin x⟫_ℂ).re =
      c * (⟪x, A.toEuclideanLin x⟫_ℂ).re := fun x ↦ by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  refine le_antisymm ?_ ?_
  · rw [← htop_re hB, hsmul_re]
    have h1 := re_inner_toEuclideanLin_le_eigenvalues₀_zero hA (hB.eigenvectorBasis (e 0))
    rw [hB.eigenvectorBasis.orthonormal.1 (e 0), one_pow, mul_one] at h1
    exact mul_le_mul_of_nonneg_left h1 hc.le
  · rw [← htop_re hA, ← hsmul_re]
    have h1 := re_inner_toEuclideanLin_le_eigenvalues₀_zero hB (hA.eigenvectorBasis (e 0))
    rwa [hA.eigenvectorBasis.orthonormal.1 (e 0), one_pow, mul_one] at h1

private lemma spectral_gap_proj_bound {m : ℕ}
    {H₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hH₀ : H₀.IsHermitian)
    (hgap : hH₀.eigenvalues₀ 1 < hH₀.eigenvalues₀ 0)
    {v₀ : EuclideanSpace ℂ (Fin (m + 2))} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : H₀ *ᵥ v₀.ofLp = (hH₀.eigenvalues₀ 0 : ℂ) • v₀.ofLp)
    (x : EuclideanSpace ℂ (Fin (m + 2))) :
    (hH₀.eigenvalues₀ 0 - hH₀.eigenvalues₀ 1) * ‖x - ⟪v₀, x⟫_ℂ • v₀‖ ≤
      ‖H₀.toEuclideanLin x - (hH₀.eigenvalues₀ 0 : ℂ) • x‖ := by
  let b := hH₀.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 2))))
  let i₀ : Fin (m + 2) := e 0
  let l₀ : ℝ := hH₀.eigenvalues₀ 0
  let l₁ : ℝ := hH₀.eigenvalues₀ 1
  have hsym : H₀.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀
  have hT₀_v₀ : H₀.toEuclideanLin v₀ = (l₀ : ℂ) • v₀ := by ext j; exact congrFun hv₀_eig j
  have heig_le : ∀ i : Fin (m + 2), i ≠ i₀ → hH₀.eigenvalues i ≤ l₁ := fun i hi ↦ by
    have hne : e.symm i ≠ 0 := fun h0 ↦ hi (by simpa [i₀] using congrArg e h0)
    have hpos : 0 < (e.symm i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have h1val : ((1 : Fin (Fintype.card (Fin (m + 2)))) : ℕ) = 1 := by
      change 1 % Fintype.card (Fin (m + 2)) = 1
      rw [Fintype.card_fin]; exact Nat.mod_eq_of_lt (by omega)
    have h1le : (1 : Fin (Fintype.card (Fin (m + 2)))) ≤ e.symm i := by
      rw [Fin.le_iff_val_le_val, h1val]; exact hpos
    exact hH₀.eigenvalues₀_antitone h1le
  have hv₀_orth : ∀ i : Fin (m + 2), i ≠ i₀ → ⟪b i, v₀⟫_ℂ = 0 := fun i hi ↦ by
    have h1 := hsym (b i) v₀
    rw [hH₀.toEuclideanLin_eigenvectorBasis i, hT₀_v₀, inner_smul_left, inner_smul_right] at h1
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal] at h1
    have hne : (hH₀.eigenvalues i : ℂ) - (l₀ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [heig_le i hi]
    exact (mul_eq_zero.mp (by rw [sub_mul, h1, sub_self])).resolve_left hne
  have hv₀_eq : v₀ = ⟪b i₀, v₀⟫_ℂ • b i₀ := by
    have hrepr := (b.sum_repr' v₀).symm
    rwa [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hv₀_orth i hi])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hrepr
  have hc₀_norm : ‖⟪b i₀, v₀⟫_ℂ‖ = 1 := by
    have h1 := congrArg norm hv₀_eq
    rw [hv₀_norm, norm_smul, b.orthonormal.1 i₀, mul_one] at h1; exact h1.symm
  have hproj : ⟪v₀, x⟫_ℂ • v₀ = ⟪b i₀, x⟫_ℂ • b i₀ := by
    conv_lhs => rw [hv₀_eq]
    rw [inner_smul_left, smul_smul]
    have hstar : (starRingEnd ℂ) ⟪b i₀, v₀⟫_ℂ * ⟪b i₀, v₀⟫_ℂ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc₀_norm, one_pow,
        Complex.ofReal_one]
    rw [show (starRingEnd ℂ) ⟪b i₀, v₀⟫_ℂ * ⟪b i₀, x⟫_ℂ * ⟪b i₀, v₀⟫_ℂ =
        ((starRingEnd ℂ) ⟪b i₀, v₀⟫_ℂ * ⟪b i₀, v₀⟫_ℂ) * ⟪b i₀, x⟫_ℂ by ring, hstar, one_mul]
  let w : EuclideanSpace ℂ (Fin (m + 2)) := x - ⟪v₀, x⟫_ℂ • v₀
  let y : EuclideanSpace ℂ (Fin (m + 2)) := H₀.toEuclideanLin x - (l₀ : ℂ) • x
  have hsq : ((l₀ - l₁) * ‖w‖) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right w, ← b.sum_sq_norm_inner_right y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hyi : ⟪b i, y⟫_ℂ = ((hH₀.eigenvalues i - l₀ : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
      change ⟪b i, H₀.toEuclideanLin x - (l₀ : ℂ) • x⟫_ℂ = _
      rw [inner_sub_right, ← hsym (b i) x, hH₀.toEuclideanLin_eigenvectorBasis i,
        inner_smul_left, inner_smul_right]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal, Complex.ofReal_sub,
        sub_mul, b]
    by_cases hi : i = i₀
    · subst hi
      have hwi : ⟪b i₀, w⟫_ℂ = 0 := by
        change ⟪b i₀, x - ⟪v₀, x⟫_ℂ • v₀⟫_ℂ = 0
        rw [hproj, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.1 i₀]; simp
      rw [hwi, norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
    · have hwi : ⟪b i, w⟫_ℂ = ⟪b i, x⟫_ℂ := by
        change ⟪b i, x - ⟪v₀, x⟫_ℂ • v₀⟫_ℂ = ⟪b i, x⟫_ℂ
        rw [hproj, inner_sub_right, inner_smul_right, b.orthonormal.2 hi, mul_zero, sub_zero]
      rw [hwi, hyi, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hgap_i : l₀ - l₁ ≤ |hH₀.eigenvalues i - l₀| := by
        rw [abs_of_nonpos (by linarith [heig_le i hi])]; linarith [heig_le i hi]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hgap_i 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg y)

/-- **Hermitian simple top-eigenvector perturbation.** Let
`H : α → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ` be a family of Hermitian matrices converging along
`l` to a Hermitian matrix `H₀` with simple top eigenvalue `hH₀.eigenvalues₀ 1 < hH₀.eigenvalues₀ 0`.
If `v₀` is a unit top eigenvector of `H₀` and `u a` is eventually a unit top eigenvector of `H a`,
then:
1. `(hH a).eigenvalues₀ 0 → hH₀.eigenvalues₀ 0` along `l`;
2. `‖u a - ⟪v₀, u a⟫_ℂ • v₀‖ → 0` along `l`;
3. If `u a` is eventually phase-aligned with `v₀` (`0 ≤ (⟪v₀, u a⟫_ℂ).re ∧ (⟪v₀, u a⟫_ℂ).im = 0`),
   then `u → v₀` along `l`. -/
theorem tendsto_hermitian_top_eigenvector_of_tendsto {α : Type*} {l : Filter α} {m : ℕ}
    {H : α → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    {H₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hH : ∀ a, (H a).IsHermitian) (hH₀ : H₀.IsHermitian) (hlim : Tendsto H l (𝓝 H₀))
    (hgap : hH₀.eigenvalues₀ 1 < hH₀.eigenvalues₀ 0)
    {v₀ : EuclideanSpace ℂ (Fin (m + 2))} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : H₀ *ᵥ v₀.ofLp = (hH₀.eigenvalues₀ 0 : ℂ) • v₀.ofLp)
    {u : α → EuclideanSpace ℂ (Fin (m + 2))} (hu_norm : ∀ᶠ a in l, ‖u a‖ = 1)
    (hu_eig : ∀ᶠ a in l, H a *ᵥ (u a).ofLp = ((hH a).eigenvalues₀ 0 : ℂ) • (u a).ofLp) :
    Tendsto (fun a ↦ (hH a).eigenvalues₀ 0) l (𝓝 (hH₀.eigenvalues₀ 0)) ∧
      Tendsto (fun a ↦ ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖) l (𝓝 0) ∧
      ((∀ᶠ a in l, 0 ≤ (⟪v₀, u a⟫_ℂ).re ∧ (⟪v₀, u a⟫_ℂ).im = 0) → Tendsto u l (𝓝 v₀)) := by
  let ε : α → ℝ := fun a ↦ ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ‖H a i j - H₀ i j‖
  have hsum0 : ∀ (s : Finset (Fin (m + 2))) (f : Fin (m + 2) → α → ℝ),
      (∀ i ∈ s, Tendsto (f i) l (𝓝 0)) → Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      simpa using (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hε0 : Tendsto ε l (𝓝 0) :=
    hsum0 Finset.univ (fun i a ↦ ∑ j : Fin (m + 2), ‖H a i j - H₀ i j‖) fun i _ ↦
      hsum0 Finset.univ (fun j a ↦ ‖H a i j - H₀ i j‖) fun j _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp
          (((continuous_id.matrix_elem i j).tendsto H₀).comp hlim)
  have hentry_le : ∀ a i j, ‖H a i j - H₀ i j‖ ≤ ε a := fun a i j ↦
    (Finset.single_le_sum (f := fun j' ↦ ‖H a i j' - H₀ i j'‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖H a i' j' - H₀ i' j'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hweyl : ∀ a, |(hH a).eigenvalues₀ 0 - hH₀.eigenvalues₀ 0| ≤
      (Fintype.card (Fin (m + 2)) : ℝ) * ε a := fun a ↦
    (hH a).abs_eigenvalues₀_sub_le_of_entry_le hH₀ (hentry_le a) 0
  have htop : Tendsto (fun a ↦ (hH a).eigenvalues₀ 0) l (𝓝 (hH₀.eigenvalues₀ 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hweyl a)
      (by simpa using hε0.const_mul (Fintype.card (Fin (m + 2)) : ℝ))
  have hproj : Tendsto (fun a ↦ ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖) l (𝓝 0) := by
    have hgap_pos : 0 < hH₀.eigenvalues₀ 0 - hH₀.eigenvalues₀ 1 := sub_pos.mpr hgap
    have hbound : ∀ᶠ a in l, ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖ ≤
        (2 * (Fintype.card (Fin (m + 2)) : ℝ) / (hH₀.eigenvalues₀ 0 - hH₀.eigenvalues₀ 1)) *
          ε a := by
      filter_upwards [hu_norm, hu_eig] with a hun hue
      have hsp := spectral_gap_proj_bound hH₀ hgap hv₀_norm hv₀_eig (u a)
      have hTa : (H a).toEuclideanLin (u a) = ((hH a).eigenvalues₀ 0 : ℂ) • u a := by
        ext j; exact congrFun hue j
      have hres_eq : H₀.toEuclideanLin (u a) - (hH₀.eigenvalues₀ 0 : ℂ) • u a =
          (H₀ - H a).toEuclideanLin (u a) +
            (((hH a).eigenvalues₀ 0 - hH₀.eigenvalues₀ 0 : ℝ) : ℂ) • u a := by
        rw [map_sub, LinearMap.sub_apply, hTa, Complex.ofReal_sub, sub_smul]; abel
      have hdiff_le : ‖(H₀ - H a).toEuclideanLin (u a)‖ ≤
          (Fintype.card (Fin (m + 2)) : ℝ) * ε a := by
        have h1 := Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := H₀ - H a)
          (fun i j ↦ by simpa [Matrix.sub_apply, norm_sub_rev] using hentry_le a i j) (u a)
        rwa [hun, mul_one] at h1
      have htri := norm_add_le ((H₀ - H a).toEuclideanLin (u a))
        ((((hH a).eigenvalues₀ 0 - hH₀.eigenvalues₀ 0 : ℝ) : ℂ) • u a)
      rw [← hres_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hun, mul_one] at htri
      rw [div_mul_eq_mul_div, le_div_iff₀' hgap_pos]
      linarith [hweyl a]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using hε0.const_mul
      (2 * (Fintype.card (Fin (m + 2)) : ℝ) / (hH₀.eigenvalues₀ 0 - hH₀.eigenvalues₀ 1))
  refine ⟨htop, hproj, fun hphase ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ᶠ a in l,
      ‖u a - v₀‖ ≤ ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖ + ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖ ^ 2 := by
    filter_upwards [hu_norm, hphase] with a hun ⟨hre_nn, him0⟩
    set w := u a - ⟪v₀, u a⟫_ℂ • v₀
    set r := (⟪v₀, u a⟫_ℂ).re
    have hcoeff : ⟪v₀, u a⟫_ℂ = (r : ℂ) := Complex.ext rfl (by simpa using him0)
    have horth : ⟪w, ⟪v₀, u a⟫_ℂ • v₀⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
        hv₀_norm, inner_conj_symm]; simp
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (⟪v₀, u a⟫_ℂ • v₀) horth
    have hproj_norm : ‖⟪v₀, u a⟫_ℂ • v₀‖ = r := by
      rw [hcoeff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nn,
        hv₀_norm, mul_one]
    rw [sub_add_cancel, hun, hproj_norm] at hpyth
    have h1_sub : 1 - r ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hsplit : u a - v₀ = w + ((r : ℂ) - 1) • v₀ := by
      dsimp [w]; rw [hcoeff, sub_smul, one_smul]; abel
    have hrem : ‖((r : ℂ) - 1) • v₀‖ = 1 - r := by
      rw [norm_smul, hv₀_norm, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [norm_nonneg w]), neg_sub]
    rw [hsplit]; linarith [norm_add_le w (((r : ℂ) - 1) • v₀)]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
  simpa using hproj.add (hproj.pow 2)

/-- **Skew-symmetric scaled leading-eigenvector perturbation.** Let `Q` be a family of real
skew-symmetric matrices and `c : α → ℝ` an eventually positive scaling such that `c a • Q a → A₀`
along `l`, where `A₀` is real skew-symmetric and `Complex.I • A₀.map Complex.ofReal` has a simple
top eigenvalue. If `v₀` is a unit top eigenvector of `Complex.I • A₀.map Complex.ofReal` and `u a`
is eventually a unit top eigenvector of `Complex.I • (Q a).map Complex.ofReal`, then:
1. `c a * (isHermitian_I_smul_map_ofReal (hQ a)).eigenvalues₀ 0` converges to
   `(isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0`;
2. `‖u a - ⟪v₀, u a⟫_ℂ • v₀‖ → 0` along `l`;
3. If `u a` is eventually phase-aligned with `v₀`, then `u → v₀` along `l`. -/
theorem tendsto_skewSymm_leading_eigenvector_of_tendsto {α : Type*} {l : Filter α} {m : ℕ}
    {Q : α → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {A₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} {c : α → ℝ}
    (hQ : ∀ a, (Q a)ᵀ = -Q a) (hA₀ : A₀ᵀ = -A₀) (hc : ∀ᶠ a in l, 0 < c a)
    (hlim : Tendsto (fun a ↦ c a • Q a) l (𝓝 A₀))
    (hgap : (isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 1 <
      (isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0)
    {v₀ : EuclideanSpace ℂ (Fin (m + 2))} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_eig : (Complex.I • A₀.map Complex.ofReal) *ᵥ v₀.ofLp =
      ((isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0 : ℂ) • v₀.ofLp)
    {u : α → EuclideanSpace ℂ (Fin (m + 2))} (hu_norm : ∀ᶠ a in l, ‖u a‖ = 1)
    (hu_eig : ∀ᶠ a in l, (Complex.I • (Q a).map Complex.ofReal) *ᵥ (u a).ofLp =
      ((isHermitian_I_smul_map_ofReal (hQ a)).eigenvalues₀ 0 : ℂ) • (u a).ofLp) :
    Tendsto (fun a ↦ c a * (isHermitian_I_smul_map_ofReal (hQ a)).eigenvalues₀ 0) l
        (𝓝 ((isHermitian_I_smul_map_ofReal hA₀).eigenvalues₀ 0)) ∧
      Tendsto (fun a ↦ ‖u a - ⟪v₀, u a⟫_ℂ • v₀‖) l (𝓝 0) ∧
      ((∀ᶠ a in l, 0 ≤ (⟪v₀, u a⟫_ℂ).re ∧ (⟪v₀, u a⟫_ℂ).im = 0) → Tendsto u l (𝓝 v₀)) := by
  let H : α → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun a ↦
    Complex.I • (c a • Q a).map Complex.ofReal
  have hH : ∀ a, (H a).IsHermitian := fun a ↦
    isHermitian_I_smul_map_ofReal (by rw [Matrix.transpose_smul, hQ a, smul_neg])
  have hH_eq : ∀ a, H a = (c a : ℂ) • (Complex.I • (Q a).map Complex.ofReal) := fun a ↦ by
    ext i j
    simp only [H, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  have hH_lim : Tendsto H l (𝓝 (Complex.I • A₀.map Complex.ofReal)) :=
    (((continuous_id.matrix_map Complex.continuous_ofReal).tendsto A₀).comp hlim).const_smul _
  have heig_scale : ∀ᶠ a in l,
      (hH a).eigenvalues₀ 0 = c a * (isHermitian_I_smul_map_ofReal (hQ a)).eigenvalues₀ 0 := by
    filter_upwards [hc] with a hca
    have hB : ((c a : ℂ) • (Complex.I • (Q a).map Complex.ofReal)).IsHermitian := by
      rw [← hH_eq a]; exact hH a
    rw [eigenvalues₀_congr (hH a) hB (hH_eq a) 0]
    exact eigenvalues₀_zero_smul_of_pos (isHermitian_I_smul_map_ofReal (hQ a)) hca hB
  have hu_eig_H : ∀ᶠ a in l, H a *ᵥ (u a).ofLp = ((hH a).eigenvalues₀ 0 : ℂ) • (u a).ofLp := by
    filter_upwards [heig_scale, hu_eig] with a hsc hue
    rw [hsc]; conv_lhs => rw [hH_eq a]
    rw [Matrix.smul_mulVec, hue, smul_smul, Complex.ofReal_mul]
  obtain ⟨htop, hproj, halign⟩ := tendsto_hermitian_top_eigenvector_of_tendsto hH
    (isHermitian_I_smul_map_ofReal hA₀) hH_lim hgap hv₀_norm hv₀_eig hu_norm hu_eig_H
  exact ⟨htop.congr' heig_scale, hproj, halign⟩

end SpectralPerturbation

end Papers.arxiv_2409_12102
