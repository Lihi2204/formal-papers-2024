module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N. Chaudhury, "FISTA
   Iterates Converge Linearly for Denoiser-Driven Regularization", arXiv:2411.10808,
   https://arxiv.org/abs/2411.10808. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Spectral Preliminaries and Time-Varying Linear Dynamical Systems

This module formalizes under standard Lean axioms the spectral preliminaries, admissible linear
denoiser conditions, norm-independent linear convergence of sequences in finite-dimensional
Euclidean space, and contraction of time-varying affine linear dynamical systems from Sinha and
Chaudhury (`arXiv:2411.10808v1`).

## Main declarations

* `Papers.arxiv_2411_10808.allOnesVec`: the all-ones vector in `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2411_10808.complexSpectrum`: the complex spectrum `spectrum ℂ (B.map (↑))` of a
  real square matrix `B`.
* `Papers.arxiv_2411_10808.realSpectralRadius`: the spectral radius of a real square matrix
  evaluated over `ℂ` as a nonnegative real number.
* `Papers.arxiv_2411_10808.fixedPointSubspace`: the fixed-point subspace
  `ker (toEuclideanLin W - id)` of a matrix `W`.
* `Papers.arxiv_2411_10808.symmMaxEigenvalue`, `Papers.arxiv_2411_10808.gramMaxEigenvalue`:
  the largest eigenvalue of a symmetric matrix `M` and of the Gram matrix `Aᵀ * A`.
* `Papers.arxiv_2411_10808.IsAdmissibleDenoiser`: spectral inclusion in `[0, 1]` together with
  trivial intersection `ker A ⊓ fixedPointSubspace W = ⊥`.
* `Papers.arxiv_2411_10808.ConvergesLinearlyTo`,
  `Papers.arxiv_2411_10808.convergesLinearlyTo_iff_norm`,
  `Papers.arxiv_2411_10808.convergesLinearlyTo_iff_forall_norm`: linear convergence with respect
  to some vector-space norm on `ℝ^d` and its equivalence across all norms on `ℝ^d`.
* `Papers.arxiv_2411_10808.affineOrbit`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_affineOrbit`: global linear
  convergence of time-varying affine dynamical systems `z_{k+1} = R_k z_k + s` when `R_k → R_∞`
  with `ρ(R_∞) < 1` and a common fixed point exists.

## Source correspondence

* Section 1.3 (`manuscript.tex`, line 264): `allOnesVec`, `complexSpectrum`, `realSpectralRadius`,
  `fixedPointSubspace`, `symmMaxEigenvalue`, `gramMaxEigenvalue`.
* Assumption 1 (`\label{RNP}`, lines 293–297): `IsAdmissibleDenoiser`.
* Section 3.1 (`manuscript.tex`, lines 374–376): `ConvergesLinearlyTo`,
  `convergesLinearlyTo_iff_norm`, `convergesLinearlyTo_iff_forall_norm`.
* Lemma 3.1 (`\label{lemma1}`, lines 379–424): `affineOrbit`,
  `convergesLinearlyTo_affineOrbit_of_forall_fixed`,
  `existsUnique_convergesLinearlyTo_affineOrbit`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_10808

/-! ### Vectors, Complex Spectrum, Spectral Radius, Fixed Points, and Eigenvalue Bounds -/

/-- The all-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (1 : Fin n → ℝ)

/-- Definitional characterization of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) : allOnesVec n = WithLp.toLp 2 (1 : Fin n → ℝ) := rfl

/-- Underlying coordinate function of `allOnesVec`. -/
@[simp, grind =]
theorem ofLp_allOnesVec (n : ℕ) : (allOnesVec n).ofLp = 1 := rfl

/-- Coordinate evaluation of `allOnesVec` at index `i`. -/
@[simp, grind =]
theorem allOnesVec_apply {n : ℕ} (i : Fin n) : (allOnesVec n).ofLp i = 1 := rfl

/-- In positive dimension, `allOnesVec n` is nonzero. -/
theorem allOnesVec_ne_zero {n : ℕ} [NeZero n] : allOnesVec n ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp 0) h
  simp at h0

/-- The complex spectrum of a real `n × n` matrix `B`, defined as `spectrum ℂ (B.map (↑))`. -/
def complexSpectrum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  spectrum ℂ (B.map Complex.ofReal)

/-- Definitional characterization of `complexSpectrum`. -/
theorem complexSpectrum_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    complexSpectrum B = spectrum ℂ (B.map Complex.ofReal) := rfl

/-- A complex number `z` belongs to `complexSpectrum B` if and only if `B.map (↑)` admits a nonzero
complex eigenvector with eigenvalue `z`. -/
@[simp, grind =]
theorem mem_complexSpectrum_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} :
    z ∈ complexSpectrum B ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ B.map Complex.ofReal *ᵥ v = z • v :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul

/-- In positive dimension, the complex spectrum of any real square matrix is nonempty. -/
theorem complexSpectrum_nonempty {n : ℕ} [NeZero n] (B : Matrix (Fin n) (Fin n) ℝ) :
    (complexSpectrum B).Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (B.map Complex.ofReal)

/-- In dimension zero, the complex spectrum is empty. -/
@[simp]
theorem complexSpectrum_eq_empty_of_zero (B : Matrix (Fin 0) (Fin 0) ℝ) :
    complexSpectrum B = ∅ := by
  ext z
  simp only [mem_complexSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv
  exact absurd (Subsingleton.elim v 0) hv

/-- Similarity by a real invertible matrix unit preserves `complexSpectrum`. -/
theorem complexSpectrum_conj_units {n : ℕ} (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    complexSpectrum ((Q : Matrix (Fin n) (Fin n) ℝ) * B * (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℝ)) =
      complexSpectrum B := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  let q : Matrix (Fin n) (Fin n) ℝ := Q
  let qInv : Matrix (Fin n) (Fin n) ℝ := ↑Q⁻¹
  have hQinv : φ q * φ qInv = 1 := by rw [← map_mul, Q.mul_inv, map_one]
  have hQinv' : φ qInv * φ q = 1 := by rw [← map_mul, Q.inv_mul, map_one]
  have hconj : (q * B * qInv).map Complex.ofReal = φ q * φ B * φ qInv := by
    change φ (q * B * qInv) = φ q * φ B * φ qInv
    simp only [map_mul]
  ext z
  simp only [mem_complexSpectrum_iff]
  change (∃ v, v ≠ 0 ∧ (q * B * qInv).map Complex.ofReal *ᵥ v = z • v) ↔
    (∃ w, w ≠ 0 ∧ φ B *ᵥ w = z • w)
  rw [hconj]
  constructor
  · rintro ⟨v, hv, hEig⟩
    refine ⟨φ qInv *ᵥ v, fun h0 ↦ hv ?_, ?_⟩
    · calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (φ q * φ qInv) *ᵥ v := by rw [hQinv]
        _ = φ q *ᵥ (φ qInv *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc φ B *ᵥ (φ qInv *ᵥ v) = (1 * φ B) *ᵥ (φ qInv *ᵥ v) := by rw [Matrix.one_mul]
        _ = ((φ qInv * φ q) * φ B) *ᵥ (φ qInv *ᵥ v) := by rw [hQinv']
        _ = φ qInv *ᵥ ((φ q * φ B * φ qInv) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = φ qInv *ᵥ (z • v) := by rw [hEig]
        _ = z • (φ qInv *ᵥ v) := Matrix.mulVec_smul _ z v
  · rintro ⟨w, hw, hEig⟩
    refine ⟨φ q *ᵥ w, fun h0 ↦ hw ?_, ?_⟩
    · calc w = 1 *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (φ qInv * φ q) *ᵥ w := by rw [hQinv']
        _ = φ qInv *ᵥ (φ q *ᵥ w) := (Matrix.mulVec_mulVec w _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc (φ q * φ B * φ qInv) *ᵥ (φ q *ᵥ w)
          = (φ q * φ B * (φ qInv * φ q)) *ᵥ w := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = φ q *ᵥ (φ B *ᵥ w) := by rw [hQinv', Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = z • (φ q *ᵥ w) := by rw [hEig, Matrix.mulVec_smul]

/-- Similarity `P * B * P⁻¹` by a nonsingular real matrix `P` preserves `complexSpectrum`. -/
theorem complexSpectrum_conj_isUnit {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    complexSpectrum (P * B * P⁻¹) = complexSpectrum B := by
  obtain ⟨Q, rfl⟩ := hP
  rw [← Matrix.coe_units_inv]
  exact complexSpectrum_conj_units Q B

/-- If a real scalar `r` lies in `complexSpectrum B`, then `B` admits a nonzero real eigenvector in
`EuclideanSpace ℝ (Fin n)` with eigenvalue `r`. -/
theorem exists_real_eigenvector_of_ofReal_mem_complexSpectrum {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : (r : ℂ) ∈ complexSpectrum B) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Matrix.toEuclideanLin B v = r • v := by
  obtain ⟨w, hw, hBw⟩ := mem_complexSpectrum_iff.mp hr
  let wRe : Fin n → ℝ := fun i ↦ (w i).re
  let wIm : Fin n → ℝ := fun i ↦ (w i).im
  have hRe : B *ᵥ wRe = r • wRe := by
    ext i
    have hi := congrArg Complex.re (congrFun hBw i)
    simpa [Matrix.mulVec, dotProduct, wRe, Complex.re_sum] using hi
  have hIm : B *ᵥ wIm = r • wIm := by
    ext i
    have hi := congrArg Complex.im (congrFun hBw i)
    simpa [Matrix.mulVec, dotProduct, wIm, Complex.im_sum] using hi
  have hne : wRe ≠ 0 ∨ wIm ≠ 0 := by
    by_contra! h
    exact hw (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases hne with hne | hne
  · exact ⟨WithLp.toLp 2 wRe, fun h0 ↦ hne (congrArg WithLp.ofLp h0),
      PiLp.ext fun i ↦ congrFun hRe i⟩
  · exact ⟨WithLp.toLp 2 wIm, fun h0 ↦ hne (congrArg WithLp.ofLp h0),
      PiLp.ext fun i ↦ congrFun hIm i⟩

/-- A real number `r` belongs to `spectrum ℝ B` if and only if `(r : ℂ)` belongs to
`complexSpectrum B`. -/
theorem ofReal_mem_complexSpectrum_iff_mem_spectrum_real {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} :
    (r : ℂ) ∈ complexSpectrum B ↔ r ∈ spectrum ℝ B := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · intro hr
    obtain ⟨v, hv, hBv⟩ := exists_real_eigenvector_of_ofReal_mem_complexSpectrum hr
    exact ⟨v.ofLp, fun h0 ↦ hv (WithLp.ofLp_injective 2 h0), congrArg WithLp.ofLp hBv⟩
  · rintro ⟨v, hv, hBv⟩
    refine mem_complexSpectrum_iff.mpr ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
    · exact fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
    · ext i
      simpa [Matrix.mulVec, dotProduct] using congrArg (Complex.ofReal : ℝ → ℂ) (congrFun hBv i)

/-- The complex spectrum of a real symmetric (`IsHermitian`) matrix is the image under `ℝ → ℂ` of
the range of its real eigenvalues. -/
theorem complexSpectrum_eq_image_eigenvalues {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) :
    complexSpectrum B = Complex.ofReal '' Set.range hB.eigenvalues := by
  ext z
  constructor
  · intro hz
    have hz' : z ∈ spectrum ℂ (B.map Complex.ofReal) := hz
    rw [(hB.map_ofReal).spectrum_eq_image_range] at hz'
    obtain ⟨r, _, rfl⟩ := hz'
    exact ⟨r, hB.spectrum_real_eq_range_eigenvalues ▸
      ofReal_mem_complexSpectrum_iff_mem_spectrum_real.mp hz, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    rw [← hB.spectrum_real_eq_range_eigenvalues] at hr
    exact ofReal_mem_complexSpectrum_iff_mem_spectrum_real.mpr hr

/-- A real symmetric matrix is positive semidefinite if and only if its complex spectrum is
contained in `[0, ∞)`. -/
theorem isHermitian_posSemidef_iff_complexSpectrum_subset_Ici {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    B.PosSemidef ↔ complexSpectrum B ⊆ Complex.ofReal '' Set.Ici 0 := by
  rw [hB.posSemidef_iff_eigenvalues_nonneg, complexSpectrum_eq_image_eigenvalues hB,
    Set.image_subset_image_iff Complex.ofReal_injective, Set.range_subset_iff]
  rfl

/-- A real symmetric matrix is positive definite if and only if its complex spectrum is contained in
`(0, ∞)`. -/
theorem isHermitian_posDef_iff_complexSpectrum_subset_Ioi {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    B.PosDef ↔ complexSpectrum B ⊆ Complex.ofReal '' Set.Ioi 0 := by
  rw [hB.posDef_iff_eigenvalues_pos, complexSpectrum_eq_image_eigenvalues hB,
    Set.image_subset_image_iff Complex.ofReal_injective, Set.range_subset_iff]
  rfl

/-- The spectral radius of a real square matrix `B`, computed over `ℂ` as a real number. -/
noncomputable def realSpectralRadius {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (B.map Complex.ofReal)).toReal

/-- Definitional characterization of `realSpectralRadius`. -/
theorem realSpectralRadius_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius B = (spectralRadius ℂ (B.map Complex.ofReal)).toReal := rfl

open scoped Matrix.Norms.Operator in
private theorem linfty_norm_map_ofReal_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖(B.map Complex.ofReal) ^ k‖ = ‖B ^ k‖ := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hpow : (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := (map_pow φ B k).symm
  rw [hpow, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp

open scoped Matrix.Norms.Operator in
/-- With respect to the `ℓ^∞` matrix operator norm, `realSpectralRadius B` coincides with the
Gelfand radius `gelfandRadius B`. -/
theorem realSpectralRadius_eq_gelfandRadius {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius B = gelfandRadius B := by
  have hg := gelfandRadius_eq_of_norm_pow_eq (linfty_norm_map_ofReal_pow B)
  rw [realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius, hg,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg B)]

/-- Coercing `realSpectralRadius B` to `ℝ≥0∞` recovers `spectralRadius ℂ (B.map (↑))`. -/
@[simp]
theorem ofReal_realSpectralRadius {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ENNReal.ofReal (realSpectralRadius B) = spectralRadius ℂ (B.map Complex.ofReal) := by
  open scoped Matrix.Norms.Operator in
  rw [realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

/-- The spectral radius of any real square matrix is nonnegative. -/
theorem realSpectralRadius_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ realSpectralRadius B :=
  ENNReal.toReal_nonneg

/-- Every eigenvalue in `complexSpectrum B` has modulus at most `realSpectralRadius B`. -/
theorem norm_le_realSpectralRadius_of_mem_complexSpectrum {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {z : ℂ} (hz : z ∈ complexSpectrum B) :
    ‖z‖ ≤ realSpectralRadius B := by
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (B.map Complex.ofReal)) ↦ (‖k‖₊ : ℝ≥0∞)) z hz
  rw [← ofReal_realSpectralRadius, ← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg B)).mp hle

/-- In positive dimension, `complexSpectrum B` contains an element whose norm attains
`realSpectralRadius B`. -/
theorem exists_mem_complexSpectrum_norm_eq_realSpectralRadius {n : ℕ} [NeZero n]
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z ∈ complexSpectrum B, ‖z‖ = realSpectralRadius B := by
  open scoped Matrix.Norms.Operator in
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnNorm_eq_spectralRadius (B.map Complex.ofReal)
  exact ⟨z, hz, by rw [realSpectralRadius_def, ← hzr]; simp⟩

/-- For `r > 0`, `realSpectralRadius B < r` holds if and only if every `z ∈ complexSpectrum B`
satisfies `‖z‖ < r`. -/
theorem realSpectralRadius_lt_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 < r) :
    realSpectralRadius B < r ↔ ∀ z ∈ complexSpectrum B, ‖z‖ < r := by
  refine ⟨fun h z hz ↦ (norm_le_realSpectralRadius_of_mem_complexSpectrum hz).trans_lt h,
    fun h ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [realSpectralRadius_def] using hr
  · have : NeZero n := ⟨hn⟩
    obtain ⟨z, hz, hzr⟩ := exists_mem_complexSpectrum_norm_eq_realSpectralRadius B
    exact hzr ▸ h z hz

/-- If `complexSpectrum B ⊆ [0, 1)`, then `realSpectralRadius B < 1`. -/
theorem realSpectralRadius_lt_one_of_complexSpectrum_subset_Ico {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : complexSpectrum B ⊆ Complex.ofReal '' Set.Ico 0 1) :
    realSpectralRadius B < 1 := by
  rw [realSpectralRadius_lt_iff zero_lt_one]
  intro z hz
  obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := h hz
  simpa [Complex.norm_real, abs_of_nonneg ht₀] using ht₁

/-- If `realSpectralRadius B < 1`, then `1 - B` is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_one_sub_of_realSpectralRadius_lt_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : realSpectralRadius B < 1) : IsUnit (1 - B) := by
  have hnotmem : (1 : ℂ) ∉ complexSpectrum B := fun h1 ↦ by
    have hle := norm_le_realSpectralRadius_of_mem_complexSpectrum h1
    simp at hle
    linarith
  rw [complexSpectrum_def, spectrum.mem_iff, not_not, map_one] at hnotmem
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hmap : (1 : Matrix (Fin n) (Fin n) ℂ) - B.map Complex.ofReal = φ (1 - B) := by
    change 1 - φ B = φ (1 - B); rw [map_sub, map_one]
  rw [hmap, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hnotmem
  have hdet : (φ (1 - B)).det = ((1 - B).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (1 - B)).symm
  rw [hdet] at hnotmem
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun h0 ↦ hnotmem (by simp [h0])

/-- If `realSpectralRadius B < 1`, then `1 - Matrix.toEuclideanLin B` is invertible as a linear
endomorphism of `EuclideanSpace ℝ (Fin n)`. -/
theorem isUnit_one_sub_toEuclideanLin_of_realSpectralRadius_lt_one {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : realSpectralRadius B < 1) :
    IsUnit (1 - Matrix.toEuclideanLin B) := by
  let e := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : e (1 - B) = 1 - Matrix.toEuclideanLin B := by rw [map_sub, map_one]; rfl
  exact he ▸ (isUnit_one_sub_of_realSpectralRadius_lt_one h).map e.toMonoidHom

/-- Matrices with the same complex spectrum have the same `realSpectralRadius`. -/
theorem realSpectralRadius_eq_of_complexSpectrum_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : complexSpectrum A = complexSpectrum B) :
    realSpectralRadius A = realSpectralRadius B := by
  rw [realSpectralRadius_def, realSpectralRadius_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital]
  change (⨆ k ∈ complexSpectrum A, (‖k‖₊ : ℝ≥0∞)).toReal =
    (⨆ k ∈ complexSpectrum B, (‖k‖₊ : ℝ≥0∞)).toReal
  rw [h]

/-- Similarity by a real invertible matrix unit preserves `realSpectralRadius`. -/
theorem realSpectralRadius_conj_units {n : ℕ} (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius ((Q : Matrix (Fin n) (Fin n) ℝ) * B * (↑Q⁻¹ : Matrix (Fin n) (Fin n) ℝ)) =
      realSpectralRadius B :=
  realSpectralRadius_eq_of_complexSpectrum_eq (complexSpectrum_conj_units Q B)

/-- Similarity `P * B * P⁻¹` by a nonsingular real matrix `P` preserves `realSpectralRadius`. -/
theorem realSpectralRadius_conj_isUnit {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius (P * B * P⁻¹) = realSpectralRadius B :=
  realSpectralRadius_eq_of_complexSpectrum_eq (complexSpectrum_conj_isUnit hP B)

/-- The subspace of fixed points `{x ∈ ℝ^n | W x = x}` of a real square matrix `W`. -/
noncomputable def fixedPointSubspace {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (Matrix.toEuclideanLin W - LinearMap.id)

/-- Definitional characterization of `fixedPointSubspace`. -/
theorem fixedPointSubspace_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    fixedPointSubspace W = LinearMap.ker (Matrix.toEuclideanLin W - LinearMap.id) := rfl

/-- Membership in `fixedPointSubspace W` is equivalent to `Matrix.toEuclideanLin W x = x`. -/
@[simp, grind =]
theorem mem_fixedPointSubspace_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fixedPointSubspace W ↔ Matrix.toEuclideanLin W x = x := by
  rw [fixedPointSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- Membership in `fixedPointSubspace W` in terms of `Matrix.mulVec` on coordinates. -/
theorem mem_fixedPointSubspace_iff_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fixedPointSubspace W ↔ W *ᵥ x.ofLp = x.ofLp := by
  rw [mem_fixedPointSubspace_iff, ← (WithLp.ofLp_injective 2).eq_iff]; rfl

theorem repr_eigenvectorBasis_toEuclideanLin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (hM.eigenvectorBasis.repr (Matrix.toEuclideanLin M x)).ofLp i =
      hM.eigenvalues i * (hM.eigenvectorBasis.repr x).ofLp i := by
  have hsymm : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have heig : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i :=
    PiLp.ext fun j ↦ congrFun (hM.mulVec_eigenvectorBasis i) j
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, ← hsymm, heig,
    real_inner_smul_left]

/-- The largest eigenvalue of a symmetric (`IsHermitian`) `n × n` real matrix `M`, defaulting to
`0` when `n = 0`. -/
noncomputable def symmMaxEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h hM.eigenvalues else 0

/-- Definitional characterization of `symmMaxEigenvalue`. -/
theorem symmMaxEigenvalue_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    symmMaxEigenvalue M hM =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h hM.eigenvalues
      else 0 := rfl

/-- Every eigenvalue of `M` is bounded above by `symmMaxEigenvalue M hM`. -/
theorem eigenvalues_le_symmMaxEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (i : Fin n) :
    hM.eigenvalues i ≤ symmMaxEigenvalue M hM := by
  rw [symmMaxEigenvalue_def]
  split_ifs with h
  · exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)
  · exact absurd ⟨i, Finset.mem_univ i⟩ h

/-- In positive dimension, `symmMaxEigenvalue M hM` is attained as an eigenvalue of `M`. -/
theorem symmMaxEigenvalue_mem_range_eigenvalues {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    symmMaxEigenvalue M hM ∈ Set.range hM.eigenvalues := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rw [symmMaxEigenvalue_def, dite_eq_left hne]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne hM.eigenvalues
  exact ⟨i, hi.symm⟩

/-- The maximum eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem symmMaxEigenvalue_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hM_psd : M.PosSemidef) :
    0 ≤ symmMaxEigenvalue M hM := by
  rw [symmMaxEigenvalue_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (hM_psd.eigenvalues_nonneg i).trans (Finset.le_sup' hM.eigenvalues hi)
  · exact le_rfl

/-- The maximum eigenvalue of a nonzero positive semidefinite matrix is strictly positive. -/
theorem symmMaxEigenvalue_pos_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hM_psd : M.PosSemidef) (hM0 : M ≠ 0) :
    0 < symmMaxEigenvalue M hM := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hM.eigenvalues_eq_zero_iff.not.mpr hM0)
  exact (lt_of_le_of_ne (hM_psd.eigenvalues_nonneg i) (Ne.symm hi)).trans_le
    (eigenvalues_le_symmMaxEigenvalue M hM i)

/-- Rayleigh quotient upper bound: `⟪x, M x⟫ ≤ λ_max(M) ‖x‖²` for symmetric `M`. -/
theorem inner_toEuclideanLin_le_symmMaxEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin M x⟫_ℝ ≤ symmMaxEigenvalue M hM * ‖x‖ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hinner : ⟪x, Matrix.toEuclideanLin M x⟫_ℝ =
      ∑ i : Fin n, hM.eigenvalues i * ((b.repr x).ofLp i) ^ 2 := by
    rw [← b.repr.inner_map_map x (Matrix.toEuclideanLin M x), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_eigenvectorBasis_toEuclideanLin hM x i]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ((b.repr x).ofLp i) ^ 2 := by
    rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]; simp
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_symmMaxEigenvalue M hM i) (sq_nonneg _)

/-- `Aᵀ * A` is Hermitian for any real matrix `A`. -/
theorem isHermitian_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A

/-- `Aᵀ * A` is positive semidefinite for any real matrix `A`. -/
theorem posSemidef_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- The largest eigenvalue `λ_max(Aᵀ A)` of the Gram matrix `Aᵀ * A`. -/
noncomputable def gramMaxEigenvalue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  symmMaxEigenvalue (Aᵀ * A) (isHermitian_transpose_mul_self A)

/-- Definitional characterization of `gramMaxEigenvalue`. -/
theorem gramMaxEigenvalue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    gramMaxEigenvalue A = symmMaxEigenvalue (Aᵀ * A) (isHermitian_transpose_mul_self A) := rfl

/-- For any real matrix `A` and vector `x`, `‖A x‖² = ⟪x, (Aᵀ A) x⟫`. -/
theorem norm_toEuclideanLin_sq_eq_inner_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 = ⟪x, Matrix.toEuclideanLin (Aᵀ * A) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ((Aᵀ * A) *ᵥ x.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_comm ((Aᵀ * A) *ᵥ x.ofLp) x.ofLp, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]

/-- `(Aᵀ * A) x = 0` holds if and only if `A x = 0`. -/
theorem toEuclideanLin_transpose_mul_self_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (Aᵀ * A) x = 0 ↔ Matrix.toEuclideanLin A x = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun h ↦ PiLp.ext fun i ↦ ?_⟩
  · rw [norm_toEuclideanLin_sq_eq_inner_gram, h, inner_zero_right]
  · have hx : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp h
    change ((Aᵀ * A) *ᵥ x.ofLp) i = 0
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, Pi.zero_apply]

/-- The maximum Gram eigenvalue `gramMaxEigenvalue A` is always nonnegative. -/
theorem gramMaxEigenvalue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ gramMaxEigenvalue A :=
  symmMaxEigenvalue_nonneg _ (posSemidef_transpose_mul_self A)

/-- For any nonzero matrix `A`, `gramMaxEigenvalue A` is strictly positive. -/
theorem gramMaxEigenvalue_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < gramMaxEigenvalue A := by
  refine symmMaxEigenvalue_pos_of_ne_zero _ (posSemidef_transpose_mul_self A) fun h0 ↦ hA ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_eq_zero.mp h0

/-- Operator norm bound `‖A x‖² ≤ λ_max(Aᵀ A) ‖x‖²`. -/
theorem norm_toEuclideanLin_sq_le_gramMaxEigenvalue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ gramMaxEigenvalue A * ‖x‖ ^ 2 := by
  rw [norm_toEuclideanLin_sq_eq_inner_gram, gramMaxEigenvalue_def]
  exact inner_toEuclideanLin_le_symmMaxEigenvalue (Aᵀ * A) (isHermitian_transpose_mul_self A) x

/-! ### Admissible Linear Denoiser Condition -/

/-- A linear denoiser `W` and forward operator `A` form an admissible pair when all complex
eigenvalues of `W` lie in `[0, 1]` and `ker A ∩ fix W = {0}`. -/
def IsAdmissibleDenoiser {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1 ∧
    LinearMap.ker (Matrix.toEuclideanLin A) ⊓ fixedPointSubspace W = ⊥

/-- Definitional characterization of `IsAdmissibleDenoiser`. -/
theorem isAdmissibleDenoiser_def {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsAdmissibleDenoiser W A =
      (complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1 ∧
        LinearMap.ker (Matrix.toEuclideanLin A) ⊓ fixedPointSubspace W = ⊥) := rfl

/-- Logical equivalence unfolding `IsAdmissibleDenoiser`. -/
@[simp, grind =]
theorem isAdmissibleDenoiser_iff {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    IsAdmissibleDenoiser W A ↔
      complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1 ∧
        LinearMap.ker (Matrix.toEuclideanLin A) ⊓ fixedPointSubspace W = ⊥ := Iff.rfl

/-- An admissible denoiser has complex spectrum contained in `[0, 1]`. -/
theorem IsAdmissibleDenoiser.spectrum_subset {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : IsAdmissibleDenoiser W A) :
    complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1 := h.1

/-- Under `IsAdmissibleDenoiser W A`, the only vector in `ker A` fixed by `W` is `0`. -/
theorem IsAdmissibleDenoiser.eq_zero_of_ker_of_fixed {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : IsAdmissibleDenoiser W A) {x : EuclideanSpace ℝ (Fin n)}
    (hA : Matrix.toEuclideanLin A x = 0) (hW : Matrix.toEuclideanLin W x = x) :
    x = 0 := by
  have hx : x ∈ LinearMap.ker (Matrix.toEuclideanLin A) ⊓ fixedPointSubspace W :=
    ⟨hA, mem_fixedPointSubspace_iff.mpr hW⟩
  rwa [h.2, Submodule.mem_bot] at hx

/-- Constructor for `IsAdmissibleDenoiser` from spectral inclusion and pointwise triviality of
`ker A ∩ fix W`. -/
theorem isAdmissibleDenoiser_of_forall {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hσ : complexSpectrum W ⊆ Complex.ofReal '' Set.Icc 0 1)
    (h0 : ∀ x : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin A x = 0 → Matrix.toEuclideanLin W x = x → x = 0) :
    IsAdmissibleDenoiser W A :=
  ⟨hσ, eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot ℝ).mpr (h0 x hx.1 (mem_fixedPointSubspace_iff.mp hx.2))⟩

/-! ### Norm-Independent Linear Convergence and Time-Varying Affine Dynamical Systems -/

/-- A sequence `x : ℕ → EuclideanSpace ℝ (Fin d)` converges linearly to `xStar` if there exist a
vector-space norm on `EuclideanSpace ℝ (Fin d)` (sharing its standard `ℝ`-vector space operations),
an index `K ≥ 1`, a constant `C > 0`, and a rate `β ∈ [0, 1)` such that the error in that norm is
at most `C * β ^ k` for all `k ≥ K`. -/
def ConvergesLinearlyTo {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (ng : NormedAddCommGroup (EuclideanSpace ℝ (Fin d))),
    ∃ (ns : @NormedSpace ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toSeminormedAddCommGroup),
      (∀ u v, @Add.add _ ng.toAdd u v = u + v) ∧
      (∀ (r : ℝ) u,
        @SMul.smul _ _
          (@NormedSpace.toModule ℝ _ _ ng.toSeminormedAddCommGroup ns).toSMul r u = r • u) ∧
      ∃ (K : ℕ) (C β : ℝ), 1 ≤ K ∧ 0 < C ∧ β ∈ Set.Ico 0 1 ∧
        ∀ k ≥ K, @Norm.norm _ ng.toNorm (x k - xStar) ≤ C * β ^ k

/-- Definitional characterization of `ConvergesLinearlyTo`. -/
theorem convergesLinearlyTo_def {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    ConvergesLinearlyTo x xStar =
      (∃ (ng : NormedAddCommGroup (EuclideanSpace ℝ (Fin d))),
        ∃ (ns : @NormedSpace ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toSeminormedAddCommGroup),
          (∀ u v, @Add.add _ ng.toAdd u v = u + v) ∧
          (∀ (r : ℝ) u,
            @SMul.smul _ _
              (@NormedSpace.toModule ℝ _ _ ng.toSeminormedAddCommGroup ns).toSMul r u = r • u) ∧
          ∃ (K : ℕ) (C β : ℝ), 1 ≤ K ∧ 0 < C ∧ β ∈ Set.Ico 0 1 ∧
            ∀ k ≥ K, @Norm.norm _ ng.toNorm (x k - xStar) ≤ C * β ^ k) := rfl

private theorem norm_equiv_euclidean {d : ℕ}
    (ng : NormedAddCommGroup (EuclideanSpace ℝ (Fin d)))
    (ns : @NormedSpace ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toSeminormedAddCommGroup)
    (hAdd : ∀ u v, @Add.add _ ng.toAdd u v = u + v)
    (hSMul : ∀ (r : ℝ) u,
      @SMul.smul _ _
        (@NormedSpace.toModule ℝ _ _ ng.toSeminormedAddCommGroup ns).toSMul r u = r • u) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ v : EuclideanSpace ℝ (Fin d),
      @Norm.norm _ ng.toNorm v ≤ c₁ * ‖v‖ ∧ ‖v‖ ≤ c₂ * @Norm.norm _ ng.toNorm v := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := @Norm.norm _ ng.toNorm
  have hp_add : ∀ u w, p (u + w) ≤ p u + p w := fun u w ↦ by
    rw [← hAdd u w]
    exact @norm_add_le _ ng.toSeminormedAddCommGroup.toSeminormedAddGroup u w
  have hp_smul : ∀ (r : ℝ) u, p (r • u) = ‖r‖ * p u := fun r u ↦ by
    let sm := (@NormedSpace.toModule ℝ _ _ ng.toSeminormedAddCommGroup ns).toSMul
    have hnsm : @NormSMulClass ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toNorm sm :=
      @NormedSpace.toNormSMulClass ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toSeminormedAddCommGroup ns
    have hsm : p (@SMul.smul ℝ _ sm r u) = ‖r‖ * p u :=
      @norm_smul ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toNorm _ hnsm r u
    rwa [hSMul r u] at hsm
  have hp_zero : p 0 = 0 := by simpa using hp_smul 0 0
  have hp_nonneg : ∀ u, 0 ≤ p u := fun u ↦
    @norm_nonneg _ ng.toSeminormedAddCommGroup.toSeminormedAddGroup u
  have hp_eq_zero : ∀ u, p u = 0 ↔ u = 0 := fun u ↦ by
    have h0eq : @Zero.zero _ ng.toZero = (0 : EuclideanSpace ℝ (Fin d)) := by
      have hz := hAdd (@Zero.zero _ ng.toZero) (@Zero.zero _ ng.toZero)
      have hz0 : @Add.add _ ng.toAdd (@Zero.zero _ ng.toZero) (@Zero.zero _ ng.toZero) =
          @Zero.zero _ ng.toZero := @add_zero _ ng.toAddZeroClass _
      rw [hz0] at hz
      have h00 : @Zero.zero _ ng.toZero + @Zero.zero _ ng.toZero = @Zero.zero _ ng.toZero := hz.symm
      simpa using congrArg (· - @Zero.zero _ ng.toZero) h00
    rw [← h0eq]
    exact @norm_eq_zero _ ng.toNormedAddGroup u
  have hp_sum : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℝ (Fin d)),
      p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hp_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hp_add _ _).trans (by linarith)
  let c₁ : ℝ := 1 + ∑ i : Fin d, p (EuclideanSpace.single i 1)
  have hc₁_pos : 0 < c₁ := by
    have hsum : 0 ≤ ∑ i : Fin d, p (EuclideanSpace.single i 1) :=
      Finset.sum_nonneg fun i _ ↦ hp_nonneg _
    linarith
  have h_upper : ∀ v : EuclideanSpace ℝ (Fin d), p v ≤ c₁ * ‖v‖ := fun v ↦ by
    have hv : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1 :=
      PiLp.ext fun j ↦ by simp [Pi.single_apply]
    calc p v = p (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1) := congrArg p hv
      _ ≤ ∑ i : Fin d, p (v.ofLp i • EuclideanSpace.single i 1) := hp_sum _ _
      _ = ∑ i : Fin d, ‖v.ofLp i‖ * p (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ hp_smul _ _
      _ ≤ ∑ i : Fin d, ‖v‖ * p (EuclideanSpace.single i 1) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (hp_nonneg _)
      _ = (∑ i : Fin d, p (EuclideanSpace.single i 1)) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ c₁ * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨c₁, hc₁_pos, 1, zero_lt_one, fun v ↦ ⟨h_upper v, ?_⟩⟩
    rw [Subsingleton.elim v 0, norm_zero]
    exact mul_nonneg zero_le_one (hp_nonneg 0)
  · have hp_cont : Continuous p := by
      rw [Metric.continuous_iff]
      intro u ε hε
      refine ⟨ε / c₁, div_pos hε hc₁_pos, fun w hwu ↦ ?_⟩
      have h1 : p w - p u ≤ p (w - u) := by
        have := hp_add (w - u) u; rw [sub_add_cancel] at this; linarith
      have h2 : p u - p w ≤ p (w - u) := by
        have := hp_add (u - w) w; rw [sub_add_cancel] at this
        have hneg : u - w = (-1 : ℝ) • (w - u) := by simp
        rw [hneg, hp_smul, norm_neg, norm_one, one_mul] at this; linarith
      rw [Real.dist_eq]
      calc |p w - p u| ≤ p (w - u) := abs_le.mpr ⟨by linarith, h1⟩
        _ ≤ c₁ * ‖w - u‖ := h_upper (w - u)
        _ = c₁ * dist w u := by rw [dist_eq_norm]
        _ < c₁ * (ε / c₁) := mul_lt_mul_of_pos_left hwu hc₁_pos
        _ = ε := mul_div_cancel₀ ε hc₁_pos.ne'
    let toVec : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
    have htoVec_cont : Continuous toVec := PiLp.continuous_toLp 2 _
    let K : Set (Fin d → ℝ) := {w : Fin d → ℝ | ‖toVec w‖ = 1}
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_norm.comp htoVec_cont) continuous_const
    have hK_sub : K ⊆ Metric.closedBall (0 : Fin d → ℝ) 1 := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def]
      have h1 : ‖toVec w‖ = 1 := hw
      have hle : ∀ i : Fin d, ‖w i‖₊ ≤ (1 : ℝ≥0) := fun i ↦ by
        have happly : ‖w i‖ ≤ ‖toVec w‖ := PiLp.norm_apply_le (toVec w) i
        rw [h1] at happly
        exact NNReal.coe_le_coe.mp happly
      exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ hle i)
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset
      hK_closed hK_sub
    let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hK_ne : K.Nonempty := ⟨(EuclideanSpace.single i₀ (1 : ℝ)).ofLp, by simp [K, toVec]⟩
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (hp_cont.comp htoVec_cont).continuousOn
    let u₀ : EuclideanSpace ℝ (Fin d) := toVec w₀
    have hu₀_norm : ‖u₀‖ = 1 := hw₀_mem
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hpu₀_pos : 0 < p u₀ :=
      lt_of_le_of_ne (hp_nonneg u₀) (Ne.symm ((hp_eq_zero u₀).not.mpr hu₀_ne))
    refine ⟨c₁, hc₁_pos, (p u₀)⁻¹, inv_pos.mpr hpu₀_pos, fun v ↦ ⟨h_upper v, ?_⟩⟩
    by_cases hv : v = 0
    · simp only [hv, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hpu₀_pos.le) (hp_nonneg 0)
    · have hv_pos : 0 < ‖v‖ := by
        rw [lt_iff_le_and_ne]
        refine ⟨norm_nonneg v, fun h0 ↦ hv ?_⟩
        exact PiLp.ext fun i ↦ by
          have hi := (norm_le_zero_iff.mp ((PiLp.norm_apply_le v i).trans h0.symm.le))
          simpa using hi
      have hmem : (‖v‖⁻¹ • v).ofLp ∈ K := by
        simp [K, toVec, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hmin : p u₀ ≤ p (‖v‖⁻¹ • v) := hw₀_min hmem
      rw [hp_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin hv_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul, mul_comm] at hmul
      exact (le_inv_mul_iff₀' hpu₀_pos).mpr (by simpa [mul_comm] using hmul)

/-- Norm-independence of linear convergence: `ConvergesLinearlyTo x xStar` holds if and only if it
holds with respect to the standard Euclidean `ℓ²` norm. -/
theorem convergesLinearlyTo_iff_norm {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    ConvergesLinearlyTo x xStar ↔
      ∃ K ≥ 1, ∃ C > 0, ∃ β ∈ Set.Ico 0 1, ∀ k ≥ K, ‖x k - xStar‖ ≤ C * β ^ k := by
  constructor
  · rintro ⟨ng, ns, hAdd, hSMul, K, C, β, hK, hC, hβ, hbound⟩
    obtain ⟨_, _, c₂, hc₂, heq⟩ := norm_equiv_euclidean ng ns hAdd hSMul
    refine ⟨K, hK, c₂ * C, mul_pos hc₂ hC, β, hβ, fun k hk ↦ ?_⟩
    calc ‖x k - xStar‖ ≤ c₂ * @Norm.norm _ ng.toNorm (x k - xStar) := (heq (x k - xStar)).2
      _ ≤ c₂ * (C * β ^ k) := mul_le_mul_of_nonneg_left (hbound k hk) hc₂.le
      _ = (c₂ * C) * β ^ k := (mul_assoc c₂ C (β ^ k)).symm
  · rintro ⟨K, hK, C, hC, β, hβ, hbound⟩
    exact ⟨inferInstance, inferInstance, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      K, C, β, hK, hC, hβ, hbound⟩

/-- `ConvergesLinearlyTo x xStar` holds if and only if linear convergence holds in every
vector-space norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem convergesLinearlyTo_iff_forall_norm {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    ConvergesLinearlyTo x xStar ↔
      ∀ (ng : NormedAddCommGroup (EuclideanSpace ℝ (Fin d)))
        (ns : @NormedSpace ℝ (EuclideanSpace ℝ (Fin d)) _ ng.toSeminormedAddCommGroup),
        (∀ u v, @Add.add _ ng.toAdd u v = u + v) →
        (∀ (r : ℝ) u,
          @SMul.smul _ _
            (@NormedSpace.toModule ℝ _ _ ng.toSeminormedAddCommGroup ns).toSMul r u = r • u) →
        ∃ K ≥ 1, ∃ C > 0, ∃ β ∈ Set.Ico 0 1,
          ∀ k ≥ K, @Norm.norm _ ng.toNorm (x k - xStar) ≤ C * β ^ k := by
  rw [convergesLinearlyTo_iff_norm]
  refine ⟨fun ⟨K, hK, C, hC, β, hβ, hbound⟩ ng ns hAdd hSMul ↦ ?_,
    fun hall ↦ hall inferInstance inferInstance (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
  obtain ⟨c₁, hc₁, _, _, heq⟩ := norm_equiv_euclidean ng ns hAdd hSMul
  refine ⟨K, hK, c₁ * C, mul_pos hc₁ hC, β, hβ, fun k hk ↦ ?_⟩
  calc @Norm.norm _ ng.toNorm (x k - xStar) ≤ c₁ * ‖x k - xStar‖ := (heq (x k - xStar)).1
    _ ≤ c₁ * (C * β ^ k) := mul_le_mul_of_nonneg_left (hbound k hk) hc₁.le
    _ = (c₁ * C) * β ^ k := (mul_assoc c₁ C (β ^ k)).symm

/-- Linear convergence implies topological convergence `Filter.Tendsto x Filter.atTop (nhds xStar)`.
-/
theorem ConvergesLinearlyTo.tendsto {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : ConvergesLinearlyTo x xStar) :
    Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  obtain ⟨K, _, C, _, β, hβ, hbound⟩ := convergesLinearlyTo_iff_norm.mp h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ C * β ^ k) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).const_mul C
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨K, hbound⟩) hgeom

/-- Limits under `ConvergesLinearlyTo` are unique. -/
theorem ConvergesLinearlyTo.unique {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ConvergesLinearlyTo x x₁) (h₂ : ConvergesLinearlyTo x x₂) :
    x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Shifting a sequence by `m` indices preserves `ConvergesLinearlyTo`. -/
@[simp]
theorem convergesLinearlyTo_shift_iff {d : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (m : ℕ) :
    ConvergesLinearlyTo (fun k ↦ x (k + m)) xStar ↔ ConvergesLinearlyTo x xStar := by
  rw [convergesLinearlyTo_iff_norm, convergesLinearlyTo_iff_norm]
  constructor
  · rintro ⟨K, hK, C, hC, β₀, hβ₀, hbound⟩
    let β : ℝ := max β₀ (1 / 2)
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right β₀ (1 / 2))
    have hβ_lt : β < 1 := max_lt hβ₀.2 (by norm_num)
    refine ⟨K + m, by omega, C * (β⁻¹) ^ m, by positivity, β, ⟨hβ_pos.le, hβ_lt⟩, fun n hn ↦ ?_⟩
    have hnm : K ≤ n - m := by omega
    have heq : n - m + m = n := Nat.sub_add_cancel (by omega)
    have hpow : β ^ (n - m) = (β⁻¹) ^ m * β ^ n := by
      calc β ^ (n - m) = β ^ (n - m) * ((β ^ m)⁻¹ * β ^ m) := by
            rw [inv_mul_cancel₀ (pow_ne_zero m hβ_pos.ne'), mul_one]
        _ = (β ^ m)⁻¹ * (β ^ (n - m) * β ^ m) := by ring
        _ = (β⁻¹) ^ m * β ^ n := by rw [← pow_add, heq, inv_pow]
    calc ‖x n - xStar‖ = ‖x (n - m + m) - xStar‖ := by rw [heq]
      _ ≤ C * β₀ ^ (n - m) := hbound (n - m) hnm
      _ ≤ C * β ^ (n - m) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hβ₀.1 (le_max_left β₀ (1 / 2)) (n - m)) hC.le
      _ = C * (β⁻¹) ^ m * β ^ n := by rw [hpow, mul_assoc]
  · rintro ⟨K, hK, C, hC, β, hβ, hbound⟩
    refine ⟨K, hK, C, hC, β, hβ, fun k hk ↦ ?_⟩
    calc ‖x (k + m) - xStar‖ ≤ C * β ^ (k + m) := hbound (k + m) (by omega)
      _ = C * (β ^ k * β ^ m) := by rw [pow_add]
      _ ≤ C * (β ^ k * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hβ.1 hβ.2.le) (pow_nonneg hβ.1 k)) hC.le
      _ = C * β ^ k := by rw [mul_one]

/-- Orbit `z_{k+1} = R_k z_k + s` of a time-varying affine dynamical system starting from `z₀`. -/
noncomputable def affineOrbit {d : ℕ} (R : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (s z₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | k + 1 => Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) + s

/-- Characterization of `affineOrbit` at every step `k`. -/
theorem affineOrbit_def {d : ℕ} (R : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (s z₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    affineOrbit R s z₀ k =
      match k with
      | 0 => z₀
      | k + 1 => Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) + s := by
  cases k <;> rfl

/-- Initial state of `affineOrbit`. -/
@[simp, grind =]
theorem affineOrbit_zero {d : ℕ} (R : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (s z₀ : EuclideanSpace ℝ (Fin d)) :
    affineOrbit R s z₀ 0 = z₀ := rfl

/-- One-step recursion of `affineOrbit`. -/
@[simp, grind =]
theorem affineOrbit_succ {d : ℕ} (R : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (s z₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    affineOrbit R s z₀ (k + 1) = Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) + s := rfl

open scoped Matrix.Norms.Operator in
private theorem norm_toEuclideanLin_le_card_mul_linfty {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ (d : ℝ) * ‖M‖ * ‖x‖ := by
  have hcoord : ∀ i : Fin d, ‖(M *ᵥ x.ofLp) i‖ ≤ ‖M‖ * ‖x‖ := fun i ↦ by
    have hsup : ∑ j : Fin d, ‖M i j‖ ≤ ‖M‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hnn : ∑ j : Fin d, ‖M i j‖₊ ≤
          (Finset.univ : Finset (Fin d)).sup (fun r : Fin d ↦ ∑ j : Fin d, ‖M r j‖₊) :=
        Finset.le_sup (f := fun r : Fin d ↦ ∑ j : Fin d, ‖M r j‖₊) (Finset.mem_univ i)
      simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hnn
    calc ‖(M *ᵥ x.ofLp) i‖
        = ‖∑ j : Fin d, M i j * x.ofLp j‖ := rfl
      _ ≤ ∑ j : Fin d, ‖M i j * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖ := by simp [norm_mul]
      _ ≤ ∑ j : Fin d, ‖M i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
      _ = (∑ j : Fin d, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖M‖ * ‖x‖ := mul_le_mul_of_nonneg_right hsup (norm_nonneg x)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.le_mul_self d
  calc (∑ i : Fin d, ‖(M *ᵥ x.ofLp) i‖ ^ 2)
      ≤ ∑ _ : Fin d, (‖M‖ * ‖x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hcoord i)
    _ = (d : ℝ) * (‖M‖ * ‖x‖) ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * (‖M‖ * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_right hd_sq (sq_nonneg _)
    _ = ((d : ℝ) * ‖M‖ * ‖x‖) ^ 2 := by ring

open scoped Matrix.Norms.Operator in
private theorem tendsto_linfty_sub_zero_of_tendsto {d : ℕ} {R : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {R_inf : Matrix (Fin d) (Fin d) ℝ} (hlim : Filter.Tendsto R Filter.atTop (𝓝 R_inf)) :
    Filter.Tendsto (fun k ↦ ‖R k - R_inf‖) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_ne d 0 with rfl | hd
  · exact Filter.Eventually.of_forall fun _ ↦ by simpa [Matrix.linfty_opNorm_def] using hε
  · have hpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsmall : ∀ i j : Fin d, ∀ᶠ k in Filter.atTop, ‖R k i j - R_inf i j‖ < ε / (2 * d) := by
      intro i j
      have hij : Filter.Tendsto (fun k ↦ R k i j - R_inf i j) Filter.atTop (𝓝 0) := by
        simpa using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j).sub_const (R_inf i j))
      filter_upwards [(Metric.tendsto_nhds.mp hij) (ε / (2 * d)) (by positivity)] with k hk
      simpa [Real.dist_eq] using hk
    have hall : ∀ᶠ k in Filter.atTop, ∀ i j : Fin d, ‖R k i j - R_inf i j‖ < ε / (2 * d) :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hsmall i j
    filter_upwards [hall] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle : ‖R k - R_inf‖ ≤ ε / 2 := by
      rw [Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin d)).sup
          fun i : Fin d ↦ ∑ j : Fin d, ‖(R k - R_inf) i j‖₊) ≤ Real.toNNReal (ε / 2) := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_sum]
        calc (∑ j : Fin d, ‖(R k - R_inf) i j‖) ≤ ∑ _ : Fin d, ε / (2 * d) :=
              Finset.sum_le_sum fun j _ ↦ (hk i j).le
          _ = (d : ℝ) * (ε / (2 * d)) := by simp
          _ = ε / 2 := by field_simp [hpos.ne']
      exact (NNReal.coe_le_coe.mpr hsup).trans (by rw [Real.coe_toNNReal _ (by positivity)])
    linarith

/-- If `zStar` is a common fixed point of `z ↦ R_k z + s` for all `k`, `R_k → R_∞`, and
`realSpectralRadius R_∞ < 1`, then `(1 - R_∞) zStar = s` and `affineOrbit R s z₀` converges
linearly to `zStar` from any initial state `z₀`. -/
theorem convergesLinearlyTo_affineOrbit_of_forall_fixed {d : ℕ}
    {R : ℕ → Matrix (Fin d) (Fin d) ℝ} {R_inf : Matrix (Fin d) (Fin d) ℝ}
    {s zStar : EuclideanSpace ℝ (Fin d)}
    (hρ : realSpectralRadius R_inf < 1)
    (hlim : Filter.Tendsto R Filter.atTop (𝓝 R_inf))
    (hfix : ∀ k : ℕ, Matrix.toEuclideanLin (R k) zStar + s = zStar) :
    (1 - Matrix.toEuclideanLin R_inf) zStar = s ∧
      ∀ z₀ : EuclideanSpace ℝ (Fin d), ConvergesLinearlyTo (affineOrbit R s z₀) zStar := by
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      Matrix.toEuclideanLin M zStar + s) := by
    refine Continuous.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      continuous_const
    change Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j : Fin d, M i j * zStar.ofLp j)
    fun_prop
  have hfix_inf : Matrix.toEuclideanLin R_inf zStar + s = zStar :=
    tendsto_nhds_unique (((hcont.tendsto R_inf).comp hlim).congr hfix) tendsto_const_nhds
  refine ⟨?_, fun z₀ ↦ ?_⟩
  · calc (1 - Matrix.toEuclideanLin R_inf) zStar
        = zStar - Matrix.toEuclideanLin R_inf zStar := by simp [LinearMap.sub_apply]
      _ = (Matrix.toEuclideanLin R_inf zStar + s) - Matrix.toEuclideanLin R_inf zStar := by
        congr 1; exact hfix_inf.symm
      _ = s := add_sub_cancel_left _ _
  · open scoped Matrix.Norms.Operator in
    let ρ := realSpectralRadius R_inf
    have hρ₀ : 0 ≤ ρ := realSpectralRadius_nonneg R_inf
    let β₀ : ℝ := (3 * ρ + 1) / 4
    let β₁ : ℝ := (ρ + 1) / 2
    let β : ℝ := (ρ + 3) / 4
    have hρ_β₀ : ρ < β₀ := by dsimp [β₀]; linarith
    have hβ₀_pos : 0 < β₀ := by dsimp [β₀]; linarith
    have hβ₀_β₁ : β₀ < β₁ := by dsimp [β₀, β₁]; linarith
    have hβ₁_pos : 0 < β₁ := by dsimp [β₁]; linarith
    have hβ₁_β : β₁ < β := by dsimp [β₁, β]; linarith
    have hβ_pos : 0 < β := by dsimp [β]; linarith
    have hβ_lt : β < 1 := by dsimp [β]; linarith
    have hg_lt : gelfandRadius R_inf < β₀ := realSpectralRadius_eq_gelfandRadius R_inf ▸ hρ_β₀
    obtain ⟨D, hD_pos, hD⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt R_inf hg_lt
    let q : ℝ := β₀ / β₁
    have hq_nonneg : 0 ≤ q := div_nonneg hβ₀_pos.le hβ₁_pos.le
    have hq_lt : q < 1 := (div_lt_one hβ₁_pos).mpr hβ₀_β₁
    have hgeom : Summable (fun m : ℕ ↦ q ^ m) := summable_geometric_of_lt_one hq_nonneg hq_lt
    let term : EuclideanSpace ℝ (Fin d) → ℕ → ℝ :=
      fun x m ↦ (β₁⁻¹) ^ m * ‖Matrix.toEuclideanLin (R_inf ^ m) x‖
    have hterm_nonneg : ∀ x m, 0 ≤ term x m := fun _ _ ↦ by positivity
    have hterm_le : ∀ x m, term x m ≤ ((d : ℝ) * D * ‖x‖) * q ^ m := fun x m ↦ by
      dsimp [term, q]
      calc (β₁⁻¹) ^ m * ‖Matrix.toEuclideanLin (R_inf ^ m) x‖
          ≤ (β₁⁻¹) ^ m * ((d : ℝ) * ‖R_inf ^ m‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_card_mul_linfty _ x) (by positivity)
        _ ≤ (β₁⁻¹) ^ m * ((d : ℝ) * (D * β₀ ^ m) * ‖x‖) := by gcongr; exact hD m
        _ = ((d : ℝ) * D * ‖x‖) * (β₀ / β₁) ^ m := by rw [div_eq_mul_inv, mul_pow]; ring
    have hsumm : ∀ x, Summable (term x) := fun x ↦
      Summable.of_nonneg_of_le (hterm_nonneg x) (hterm_le x) (hgeom.mul_left _)
    let ν : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑' m : ℕ, term x m
    let C₁ : ℝ := (d : ℝ) * D * (1 - q)⁻¹ + 1
    have hC₁_pos : 0 < C₁ := by have : 0 < 1 - q := sub_pos.mpr hq_lt; positivity
    have hν_lower : ∀ x, ‖x‖ ≤ ν x := fun x ↦ by
      have h0 : term x 0 = ‖x‖ := by dsimp [term]; simp
      exact h0 ▸ (hsumm x).le_tsum 0 fun m _ ↦ hterm_nonneg x m
    have hν_upper : ∀ x, ν x ≤ C₁ * ‖x‖ := fun x ↦ by
      calc ν x ≤ ∑' m : ℕ, ((d : ℝ) * D * ‖x‖) * q ^ m :=
            (hsumm x).tsum_le_tsum (hterm_le x) (hgeom.mul_left _)
        _ = ((d : ℝ) * D * ‖x‖) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
        _ = ((d : ℝ) * D * (1 - q)⁻¹) * ‖x‖ := by ring
        _ ≤ C₁ * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (norm_nonneg x)
    have hν_add : ∀ x y, ν (x + y) ≤ ν x + ν y := fun x y ↦ by
      rw [← (hsumm x).tsum_add (hsumm y)]
      refine (hsumm (x + y)).tsum_le_tsum (fun m ↦ ?_) ((hsumm x).add (hsumm y))
      dsimp [term]
      rw [map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have hν_Rinf : ∀ x, ν (Matrix.toEuclideanLin R_inf x) ≤ β₁ * ν x := fun x ↦ by
      have hsplit : ν x = term x 0 + ∑' m : ℕ, term x (m + 1) := (hsumm x).tsum_eq_zero_add
      have hshift : ∀ m : ℕ, term x (m + 1) = β₁⁻¹ * term (Matrix.toEuclideanLin R_inf x) m := by
        intro m
        dsimp [term]
        have hmul : Matrix.toEuclideanLin (R_inf ^ (m + 1)) x =
            Matrix.toEuclideanLin (R_inf ^ m) (Matrix.toEuclideanLin R_inf x) :=
          PiLp.ext fun i ↦ by
            change ((R_inf ^ (m + 1)) *ᵥ x.ofLp) i = ((R_inf ^ m) *ᵥ (R_inf *ᵥ x.ofLp)) i
            rw [pow_succ, Matrix.mulVec_mulVec]
        rw [pow_succ', hmul, mul_assoc]
      simp_rw [hshift] at hsplit
      rw [tsum_mul_left] at hsplit
      have h0 : 0 ≤ term x 0 := hterm_nonneg x 0
      have hmul := mul_le_mul_of_nonneg_left (by linarith : β₁⁻¹ * ν _ ≤ ν x) hβ₁_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ₁_pos.ne', one_mul] at hmul
    let ε : ℝ := (β - β₁) / (C₁ * ((d : ℝ) + 1))
    have hε_pos : 0 < ε := by have : 0 < β - β₁ := sub_pos.mpr hβ₁_β; positivity
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (tendsto_linfty_sub_zero_of_tendsto hlim)) ε hε_pos)
    let K : ℕ := max K₀ 1
    have hν_Rk : ∀ k ≥ K, ∀ x, ν (Matrix.toEuclideanLin (R k) x) ≤ β * ν x := fun k hk x ↦ by
      have hnorm_lt : ‖R k - R_inf‖ ≤ ε := by
        have hd := hK₀ k ((le_max_left K₀ 1).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
        exact hd.le
      have hdecomp : Matrix.toEuclideanLin (R k) x =
          Matrix.toEuclideanLin R_inf x + Matrix.toEuclideanLin (R k - R_inf) x := by
        rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
      rw [hdecomp]
      have hsub_β : 0 ≤ β - β₁ := (sub_pos.mpr hβ₁_β).le
      calc ν (Matrix.toEuclideanLin R_inf x + Matrix.toEuclideanLin (R k - R_inf) x)
          ≤ ν (Matrix.toEuclideanLin R_inf x) + ν (Matrix.toEuclideanLin (R k - R_inf) x) :=
            hν_add _ _
        _ ≤ β₁ * ν x + C₁ * ‖Matrix.toEuclideanLin (R k - R_inf) x‖ :=
            add_le_add (hν_Rinf x) (hν_upper _)
        _ ≤ β₁ * ν x + C₁ * ((d : ℝ) * ‖R k - R_inf‖ * ‖x‖) := by
          gcongr; exact norm_toEuclideanLin_le_card_mul_linfty _ x
        _ ≤ β₁ * ν x + C₁ * (((d : ℝ) + 1) * ε * ‖x‖) := by gcongr; linarith
        _ = β₁ * ν x + (β - β₁) * ‖x‖ := by
          dsimp [ε]
          have hne : C₁ * ((d : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
        _ ≤ β₁ * ν x + (β - β₁) * ν x :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hν_lower x) hsub_β) _
        _ = β * ν x := by ring
    let err : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ affineOrbit R s z₀ k - zStar
    have herr_succ : ∀ k, err (k + 1) = Matrix.toEuclideanLin (R k) (err k) := fun k ↦ by
      change affineOrbit R s z₀ (k + 1) - zStar = Matrix.toEuclideanLin (R k) (err k)
      rw [affineOrbit_succ]
      calc Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) + s - zStar
          = Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) + s -
              (Matrix.toEuclideanLin (R k) zStar + s) := by rw [hfix k]
        _ = Matrix.toEuclideanLin (R k) (affineOrbit R s z₀ k) -
              Matrix.toEuclideanLin (R k) zStar := by abel
        _ = Matrix.toEuclideanLin (R k) (err k) := (map_sub _ _ _).symm
    have herr_iter : ∀ j : ℕ, ν (err (K + j)) ≤ ν (err K) * β ^ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, herr_succ]
        calc ν (Matrix.toEuclideanLin (R (K + j)) (err (K + j)))
            ≤ β * ν (err (K + j)) := hν_Rk (K + j) (Nat.le_add_right K j) _
          _ ≤ β * (ν (err K) * β ^ j) := mul_le_mul_of_nonneg_left ih hβ_pos.le
          _ = ν (err K) * β ^ (j + 1) := by rw [pow_succ]; ring
    rw [convergesLinearlyTo_iff_norm]
    let C : ℝ := max 1 (ν (err K) * (β⁻¹) ^ K)
    refine ⟨K, le_max_right K₀ 1, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      β, ⟨hβ_pos.le, hβ_lt⟩, fun k hk ↦ ?_⟩
    have hk_eq : K + (k - K) = k := Nat.add_sub_of_le hk
    have hpow : β ^ (k - K) = (β⁻¹) ^ K * β ^ k := by
      calc β ^ (k - K) = β ^ (k - K) * ((β ^ K)⁻¹ * β ^ K) := by
            rw [inv_mul_cancel₀ (pow_ne_zero K hβ_pos.ne'), mul_one]
        _ = (β ^ K)⁻¹ * (β ^ (k - K) * β ^ K) := by ring
        _ = (β⁻¹) ^ K * β ^ k := by rw [← pow_add, add_comm (k - K) K, hk_eq, inv_pow]
    calc ‖affineOrbit R s z₀ k - zStar‖ ≤ ν (err k) := hν_lower (err k)
      _ = ν (err (K + (k - K))) := by rw [hk_eq]
      _ ≤ ν (err K) * β ^ (k - K) := herr_iter (k - K)
      _ = (ν (err K) * (β⁻¹) ^ K) * β ^ k := by rw [hpow, mul_assoc]
      _ ≤ C * β ^ k := mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hβ_pos.le k)

/-- Global linear convergence to a unique limit for time-varying affine dynamical systems
`z_{k+1} = R_k z_k + s` satisfying `realSpectralRadius R_∞ < 1`, `R_k → R_∞`, and nonempty common
fixed-point set. -/
theorem existsUnique_convergesLinearlyTo_affineOrbit {d : ℕ}
    {R : ℕ → Matrix (Fin d) (Fin d) ℝ} {R_inf : Matrix (Fin d) (Fin d) ℝ}
    {s : EuclideanSpace ℝ (Fin d)}
    (hρ : realSpectralRadius R_inf < 1)
    (hlim : Filter.Tendsto R Filter.atTop (𝓝 R_inf))
    (hfix : (⋂ k : ℕ, Function.fixedPoints (fun z ↦ Matrix.toEuclideanLin (R k) z + s)).Nonempty) :
    ∃! zStar : EuclideanSpace ℝ (Fin d),
      ∀ z₀ : EuclideanSpace ℝ (Fin d), ConvergesLinearlyTo (affineOrbit R s z₀) zStar := by
  obtain ⟨zStar, hzStar⟩ := hfix
  have hz : ∀ k : ℕ, Matrix.toEuclideanLin (R k) zStar + s = zStar :=
    fun k ↦ Set.mem_iInter.mp hzStar k
  have hconv := (convergesLinearlyTo_affineOrbit_of_forall_fixed hρ hlim hz).2
  exact ⟨zStar, hconv, fun _ hz' ↦ (hz' 0).unique (hconv 0)⟩

end Papers.arxiv_2411_10808
