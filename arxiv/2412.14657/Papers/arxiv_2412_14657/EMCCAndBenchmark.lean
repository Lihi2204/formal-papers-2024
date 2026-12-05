module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohua Yue, Liang Liu, Boya Di,
   "Directivity-Aware Degrees of Freedom Analysis for Extremely Large-Scale MIMO",
   arXiv:2412.14657 (v1), https://arxiv.org/abs/2412.14657. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2412_14657.WavenumberChannel

/-!
# EMCC Wavenumber Channel Estimation and Ten-Wavelength Lattice Benchmark

This module formalizes the EM-simulation-based coupling coefficient (EMCC) numerical estimation
algorithm from Section III-C of the source paper, its planar-array bridge to the Fourier transform
matrix $\mathbf{\Phi}_T$, its canonical least-squares optimality via `Matrix.IsLeastSquaresSol`,
and the $10\lambda \times 10\lambda$ benchmark wavenumber lattice cardinality and
continuum-versus-discrete separation from Section IV.

## Main declarations

* `Papers.arxiv_2412_14657.multipathSpatialChannel`,
  `Papers.arxiv_2412_14657.wavenumberFourierSeries`,
  `Papers.arxiv_2412_14657.wavenumberBasisMatrix`: spatial-domain multipath channel synthesis,
  finite wavenumber Fourier series expansion, and planar-wave basis matrix $\mathbf{E}$.
* `Papers.arxiv_2412_14657.wavenumberBasisMatrix_eq_sqrt_mul_star_fourierTransformMatrix`,
  `Papers.arxiv_2412_14657.conjTranspose_mul_wavenumberBasisMatrix_of_orthonormal`,
  `Papers.arxiv_2412_14657.isUnit_conjTranspose_mul_wavenumberBasisMatrix_of_orthonormal`:
  planar-array bridge relating $\mathbf{E}$ to $\sqrt{N_T}\,\overline{\mathbf{\Phi}_T}$ and
  invertibility of $\mathbf{E}^H \mathbf{E}$ under semi-unitarity of $\mathbf{\Phi}_T$.
* `Papers.arxiv_2412_14657.lsWavenumberEstimator`,
  `Papers.arxiv_2412_14657.lsWavenumberEstimator_mulVec`,
  `Papers.arxiv_2412_14657.sum_norm_sq_sub_lsWavenumberEstimator_le`,
  `Papers.arxiv_2412_14657.isLeastSquaresSol_lsWavenumberEstimator`,
  `Papers.arxiv_2412_14657.isLeastSquaresSol_iff_eq_lsWavenumberEstimator`,
  `Papers.arxiv_2412_14657.empiricalCouplingVariance`: least-squares wavenumber channel
  estimator, unique global `Matrix.IsLeastSquaresSol` characterization on `EuclideanSpace`, and
  empirical coupling variance normalization.
* `Papers.arxiv_2412_14657.tenWavelengthWavenumberLattice`,
  `Papers.arxiv_2412_14657.wavenumberIndexFinset_ten_wavelength_eq`,
  `Papers.arxiv_2412_14657.card_wavenumberIndexFinset_ten_wavelength`,
  `Papers.arxiv_2412_14657.edofUpperBound_ten_wavelength_lt_card_wavenumberIndexFinset`:
  exact count $|\bm{\varepsilon}_T| = 317$ for the $10\lambda \times 10\lambda$ benchmark array
  and strict separation $\eta_u = 314 < 317 = \min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|)$.

## Source correspondence

* Section III-C (Eqs. 21–23) of
  `main_final_v0.tex` (`arXiv:2412.14657v1`):
  - EMCC multipath channel realization (Step ii, Eq. 21), Fourier basis matrix $\mathbf{E}$
    (Eq. 22), least-squares estimator $\tilde{\mathbf{h}} = (\mathbf{E}^H\mathbf{E})^{-1}
    \mathbf{E}^H\mathbf{h}$ (Eq. 23), and empirical coupling variance estimator (Step iii).
* Section II-B (`\label{equ::dofub}`, Eq. 11) and Section IV of
  `main_final_v0.tex` (`arXiv:2412.14657v1`):
  - $10\lambda \times 10\lambda$ wavenumber lattice benchmark (`317` discrete modes versus
    $\eta_u = \lfloor 100\pi \rfloor = 314$).

## Formalization Notes

See `README.md#formalization-notes` for the strict separation
$\eta_u = 314 < 317 = \min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|)$ on the
$10\lambda \times 10\lambda$ benchmark aperture, refuting the identification in Eq. 11 of $\eta_u$
with the discrete number of wavenumber-domain coupling coefficients.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2412_14657

/-! ### EMCC Numerical Method and Least-Squares Wavenumber Channel Estimation -/

/-- Spatial-domain multipath channel response at array coordinates $(x, y)$ in the EMCC
construction:
$h(x, y) = \frac{1}{\sqrt{S}} \sum_{s=1}^{S} \sqrt{G(\theta_{T,s}, \phi_{T,s})}
  \exp(i (k_{x,s} x + k_{y,s} y))$. -/
noncomputable def multipathSpatialChannel (S : ℕ) (G : Fin S → ℝ) (kx ky : Fin S → ℝ)
    (x y : ℝ) : ℂ :=
  (1 / Real.sqrt (S : ℝ) : ℂ) *
    ∑ s : Fin S,
      (Real.sqrt (G s) : ℂ) * Complex.exp (Complex.I * ((kx s * x + ky s * y : ℝ) : ℂ))

theorem multipathSpatialChannel_def (S : ℕ) (G : Fin S → ℝ) (kx ky : Fin S → ℝ) (x y : ℝ) :
    multipathSpatialChannel S G kx ky x y =
      (1 / Real.sqrt (S : ℝ) : ℂ) *
        ∑ s : Fin S,
          (Real.sqrt (G s) : ℂ) * Complex.exp (Complex.I * ((kx s * x + ky s * y : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem multipathSpatialChannel_origin (S : ℕ) (G : Fin S → ℝ) (kx ky : Fin S → ℝ) :
    multipathSpatialChannel S G kx ky 0 0 =
      (1 / Real.sqrt (S : ℝ) : ℂ) * ∑ s : Fin S, (Real.sqrt (G s) : ℂ) := by
  simp [multipathSpatialChannel]

/-- Finite wavenumber-domain Fourier series expansion of the spatial channel over the transmit
wavenumber lattice $\varepsilon_T$:
$\sum_{(m_x, m_y) \in \varepsilon_T} h_a(m_x, m_y)
  \exp\left(i 2\pi \left(\frac{x m_x}{L_{T,x}} + \frac{y m_y}{L_{T,y}}\right)\right)$. -/
noncomputable def wavenumberFourierSeries {ιT : Type*} [Fintype ιT] (Lx Ly : ℝ)
    (m : ιT → ℤ × ℤ) (ha : ιT → ℂ) (x y : ℝ) : ℂ :=
  ∑ a : ιT,
    ha a *
      Complex.exp
        (Complex.I * ((2 * Real.pi * (x * ((m a).1 : ℝ) / Lx + y * ((m a).2 : ℝ) / Ly) : ℝ) : ℂ))

theorem wavenumberFourierSeries_def {ιT : Type*} [Fintype ιT] (Lx Ly : ℝ)
    (m : ιT → ℤ × ℤ) (ha : ιT → ℂ) (x y : ℝ) :
    wavenumberFourierSeries Lx Ly m ha x y =
      ∑ a : ιT,
        ha a *
          Complex.exp
            (Complex.I *
              ((2 * Real.pi * (x * ((m a).1 : ℝ) / Lx + y * ((m a).2 : ℝ) / Ly) : ℝ) : ℂ)) := by
  rfl

/-- Wavenumber Fourier basis matrix $\mathbf{E} \in \mathbb{C}^{N_T \times n_T}$ whose $(i, a)$
entry evaluates the planar-wave phase factor at transmit element position `pos i` and wavenumber
lattice index `m a`. -/
noncomputable def wavenumberBasisMatrix {NT : ℕ} {ιT : Type*} (Lx Ly : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ) : Matrix (Fin NT) ιT ℂ :=
  fun i a ↦
    Complex.exp
      (Complex.I *
        ((2 * Real.pi *
          ((pos i).1 * ((m a).1 : ℝ) / Lx + (pos i).2 * ((m a).2 : ℝ) / Ly) : ℝ) : ℂ))

@[simp, grind =]
theorem wavenumberBasisMatrix_apply {NT : ℕ} {ιT : Type*} (Lx Ly : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ) (i : Fin NT) (a : ιT) :
    wavenumberBasisMatrix Lx Ly pos m i a =
      Complex.exp
        (Complex.I *
          ((2 * Real.pi *
            ((pos i).1 * ((m a).1 : ℝ) / Lx + (pos i).2 * ((m a).2 : ℝ) / Ly) : ℝ) : ℂ)) := by
  rfl

/-- Applying the wavenumber basis matrix $\mathbf{E}$ to a coefficient vector `ha` evaluates the
wavenumber Fourier series at each transmit antenna position `pos i`. -/
theorem wavenumberBasisMatrix_mulVec_apply {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (Lx Ly : ℝ) (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ) (ha : ιT → ℂ) (i : Fin NT) :
    (wavenumberBasisMatrix Lx Ly pos m).mulVec ha i =
      wavenumberFourierSeries Lx Ly m ha (pos i).1 (pos i).2 := by
  simp only [Matrix.mulVec, dotProduct, wavenumberBasisMatrix_apply, wavenumberFourierSeries_def,
    mul_comm]

/-- Every entry of the wavenumber basis matrix $\mathbf{E}$ has unit complex modulus. -/
theorem norm_wavenumberBasisMatrix_apply {NT : ℕ} {ιT : Type*} (Lx Ly : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ) (i : Fin NT) (a : ιT) :
    ‖wavenumberBasisMatrix Lx Ly pos m i a‖ = 1 := by
  rw [wavenumberBasisMatrix_apply, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Planar-array bridge between the wavenumber Fourier basis matrix $\mathbf{E}$ and the
plane-wave Fourier transform matrix $\mathbf{\Phi}_T$: for a planar array lying in the $z = 0$
plane with $N_T > 0$ elements, every entry satisfies
$\mathbf{E}_{i, a} = \sqrt{N_T}\,\overline{(\mathbf{\Phi}_T)_{i, a}}$. -/
theorem wavenumberBasisMatrix_eq_sqrt_mul_star_fourierTransformMatrix
    {NT : ℕ} {ιT : Type*} (hNT : 0 < NT) (Lx Ly k : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ) (i : Fin NT) (a : ιT) :
    wavenumberBasisMatrix Lx Ly pos m i a =
      (Real.sqrt (NT : ℝ) : ℂ) *
        star (fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m i a) := by
  rw [wavenumberBasisMatrix_apply, fourierTransformMatrix_apply]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (NT : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNT)
  have hsqrt_ne : (Real.sqrt (NT : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
  set θ : ℝ :=
    2 * Real.pi * ((pos i).1 * ((m a).1 : ℝ) / Lx + (pos i).2 * ((m a).2 : ℝ) / Ly)
  have hphase :
      (sampledWavenumber Lx Ly (m a)).1 * (pos i).1 +
          (sampledWavenumber Lx Ly (m a)).2 * (pos i).2 +
          longitudinalWavenumber k (sampledWavenumber Lx Ly (m a)).1
            (sampledWavenumber Lx Ly (m a)).2 * 0 = θ := by
    rw [sampledWavenumber_fst, sampledWavenumber_snd, mul_zero, add_zero]
    dsimp [θ]
    ring
  dsimp only
  rw [hphase, star_mul']
  have hstar_scale : star (1 / Real.sqrt (NT : ℝ) : ℂ) = (1 / Real.sqrt (NT : ℝ) : ℂ) := by
    simp
  have hstar_exp :
      star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  rw [hstar_scale, hstar_exp, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]

/-- Gram matrix identity for the planar-array wavenumber basis matrix $\mathbf{E}$: when the
planar plane-wave transform matrix $\mathbf{\Phi}_T$ has orthonormal columns
($\mathbf{\Phi}_T^H \mathbf{\Phi}_T = \mathbf{I}$) and $N_T > 0$, we have
$\mathbf{E}^H \mathbf{E} = N_T \mathbf{I}$. -/
theorem conjTranspose_mul_wavenumberBasisMatrix_of_orthonormal
    {NT : ℕ} {ιT : Type*} [DecidableEq ιT] (hNT : 0 < NT) (Lx Ly k : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ)
    (hΦ : (fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m)ᴴ *
      fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m = 1) :
    (wavenumberBasisMatrix Lx Ly pos m)ᴴ * wavenumberBasisMatrix Lx Ly pos m = (NT : ℂ) • 1 := by
  let Φ := fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m
  have hsqrt_sq : (Real.sqrt (NT : ℝ) : ℂ) * (Real.sqrt (NT : ℝ) : ℂ) = (NT : ℂ) := by
    have hreal : Real.sqrt (NT : ℝ) * Real.sqrt (NT : ℝ) = (NT : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg NT)
    exact_mod_cast hreal
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum :
      ∑ i : Fin NT,
        (wavenumberBasisMatrix Lx Ly pos m)ᴴ a i * wavenumberBasisMatrix Lx Ly pos m i b =
      (NT : ℂ) * (Φᴴ * Φ) b a := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      wavenumberBasisMatrix_eq_sqrt_mul_star_fourierTransformMatrix hNT Lx Ly k pos m i a,
      wavenumberBasisMatrix_eq_sqrt_mul_star_fourierTransformMatrix hNT Lx Ly k pos m i b]
    have hstar_sqrt : star (Real.sqrt (NT : ℝ) : ℂ) = (Real.sqrt (NT : ℝ) : ℂ) := by simp
    change star ((Real.sqrt (NT : ℝ) : ℂ) * star (Φ i a)) *
        ((Real.sqrt (NT : ℝ) : ℂ) * star (Φ i b)) =
      (NT : ℂ) * (star (Φ i b) * Φ i a)
    rw [star_mul', star_star, hstar_sqrt, ← hsqrt_sq]
    ring
  rw [hsum, hΦ]
  simp [Matrix.one_apply, eq_comm]

/-- Invertibility of $\mathbf{E}^H \mathbf{E}$ for a planar array with $N_T > 0$ elements and
semi-unitary plane-wave transform matrix $\mathbf{\Phi}_T^H \mathbf{\Phi}_T = \mathbf{I}$. -/
theorem isUnit_conjTranspose_mul_wavenumberBasisMatrix_of_orthonormal
    {NT : ℕ} {ιT : Type*} [Fintype ιT] [DecidableEq ιT] (hNT : 0 < NT) (Lx Ly k : ℝ)
    (pos : Fin NT → ℝ × ℝ) (m : ιT → ℤ × ℤ)
    (hΦ : (fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m)ᴴ *
      fourierTransformMatrix Lx Ly k (fun j ↦ ((pos j).1, (pos j).2, 0)) m = 1) :
    IsUnit ((wavenumberBasisMatrix Lx Ly pos m)ᴴ * wavenumberBasisMatrix Lx Ly pos m) := by
  rw [conjTranspose_mul_wavenumberBasisMatrix_of_orthonormal hNT Lx Ly k pos m hΦ,
    ← Algebra.algebraMap_eq_smul_one]
  have hNT_ne : (NT : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  exact (isUnit_iff_ne_zero.mpr hNT_ne).map (algebraMap ℂ (Matrix ιT ιT ℂ))

/-- Least-squares wavenumber-domain channel estimator:
$\tilde{\mathbf{h}} = (\mathbf{E}^H \mathbf{E})^{-1} \mathbf{E}^H \mathbf{h}$. -/
noncomputable def lsWavenumberEstimator {NT : ℕ} {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ) : ιT → ℂ :=
  ((E.conjTranspose * E)⁻¹ * E.conjTranspose).mulVec h

theorem lsWavenumberEstimator_def {NT : ℕ} {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ) :
    lsWavenumberEstimator E h = ((E.conjTranspose * E)⁻¹ * E.conjTranspose).mulVec h := by
  rfl

/-- Exact recovery of noiseless wavenumber-domain channel coefficients under the least-squares
estimator when $\mathbf{E}^H \mathbf{E}$ is invertible. -/
theorem lsWavenumberEstimator_mulVec {NT : ℕ} {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    (E : Matrix (Fin NT) ιT ℂ) (ha : ιT → ℂ) (hE : IsUnit (E.conjTranspose * E)) :
    lsWavenumberEstimator E (E.mulVec ha) = ha := by
  have hdet : IsUnit (E.conjTranspose * E).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  rw [lsWavenumberEstimator, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Normal equations for the least-squares wavenumber channel estimator:
$\mathbf{E}^H \mathbf{E} \tilde{\mathbf{h}} = \mathbf{E}^H \mathbf{h}$. -/
theorem conjTranspose_mulVec_lsWavenumberEstimator {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (hE : IsUnit (E.conjTranspose * E)) :
    E.conjTranspose.mulVec (E.mulVec (lsWavenumberEstimator E h)) =
      E.conjTranspose.mulVec h := by
  have hdet : IsUnit (E.conjTranspose * E).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  rw [lsWavenumberEstimator, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Residual orthogonality of the least-squares wavenumber channel estimator: the residual
$\mathbf{E} \tilde{\mathbf{h}} - \mathbf{h}$ is orthogonal to the column space of $\mathbf{E}$. -/
theorem conjTranspose_mulVec_sub_lsWavenumberEstimator {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (hE : IsUnit (E.conjTranspose * E)) :
    E.conjTranspose.mulVec (E.mulVec (lsWavenumberEstimator E h) - h) = 0 := by
  rw [Matrix.mulVec_sub, conjTranspose_mulVec_lsWavenumberEstimator E h hE, sub_self]

private theorem norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star w * z).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem sum_star_mulVec_mul_eq_zero {NT : ℕ} {ιT : Type*} [Fintype ιT]
    (E : Matrix (Fin NT) ιT ℂ) (w : ιT → ℂ) (r : Fin NT → ℂ)
    (hr : E.conjTranspose.mulVec r = 0) :
    ∑ i : Fin NT, star (E.mulVec w i) * r i = 0 := by
  have h1 :
      ∑ i : Fin NT, star (E.mulVec w i) * r i =
        ∑ a : ιT, star (w a) * (E.conjTranspose.mulVec r a) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun i _ ↦ ?_))
    ring
  rw [h1, hr]
  simp

/-- Pythagorean residual decomposition for the least-squares wavenumber channel estimator: for any
candidate wavenumber coefficient vector `v`,
$\|\mathbf{E} \mathbf{v} - \mathbf{h}\|_2^2 =
  \|\mathbf{E} \tilde{\mathbf{h}} - \mathbf{h}\|_2^2 +
  \|\mathbf{E} (\mathbf{v} - \tilde{\mathbf{h}})\|_2^2$. -/
theorem sum_norm_sq_sub_eq_add_lsWavenumberEstimator {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (v : ιT → ℂ) (hE : IsUnit (E.conjTranspose * E)) :
    ∑ i : Fin NT, ‖(E.mulVec v - h) i‖ ^ 2 =
      ∑ i : Fin NT, ‖(E.mulVec (lsWavenumberEstimator E h) - h) i‖ ^ 2 +
        ∑ i : Fin NT, ‖(E.mulVec (v - lsWavenumberEstimator E h)) i‖ ^ 2 := by
  let hHat := lsWavenumberEstimator E h
  let r := E.mulVec hHat - h
  let d := E.mulVec (v - hHat)
  have hdecomp : ∀ i : Fin NT, (E.mulVec v - h) i = r i + d i := by
    intro i
    have hsub : E.mulVec (v - hHat) = E.mulVec v - E.mulVec hHat := Matrix.mulVec_sub E v hHat
    dsimp [r, d]
    rw [hsub]
    simp [Pi.sub_apply]
  have horth : ∑ i : Fin NT, star (d i) * r i = 0 :=
    sum_star_mulVec_mul_eq_zero E (v - hHat) r
      (conjTranspose_mulVec_sub_lsWavenumberEstimator E h hE)
  have horth_re : ∑ i : Fin NT, (star (d i) * r i).re = 0 := by
    rw [← Complex.re_sum, horth, Complex.zero_re]
  calc
    ∑ i : Fin NT, ‖(E.mulVec v - h) i‖ ^ 2
        = ∑ i : Fin NT, ‖r i + d i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [hdecomp i]
    _ = ∑ i : Fin NT, (‖r i‖ ^ 2 + ‖d i‖ ^ 2 + 2 * (star (d i) * r i).re) := by
          refine Finset.sum_congr rfl (fun i _ ↦ norm_add_sq_complex (r i) (d i))
    _ = (∑ i : Fin NT, ‖r i‖ ^ 2 + ∑ i : Fin NT, ‖d i‖ ^ 2) +
          2 * ∑ i : Fin NT, (star (d i) * r i).re := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : Fin NT, ‖r i‖ ^ 2 + ∑ i : Fin NT, ‖d i‖ ^ 2 := by
          rw [horth_re, mul_zero, add_zero]

/-- Least-squares optimality of `lsWavenumberEstimator`: $\tilde{\mathbf{h}}$ minimizes the
squared Euclidean residual $\|\mathbf{E} \mathbf{v} - \mathbf{h}\|_2^2$ over all wavenumber
coefficient vectors $\mathbf{v}$. -/
theorem sum_norm_sq_sub_lsWavenumberEstimator_le {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (v : ιT → ℂ) (hE : IsUnit (E.conjTranspose * E)) :
    ∑ i : Fin NT, ‖(E.mulVec (lsWavenumberEstimator E h) - h) i‖ ^ 2 ≤
      ∑ i : Fin NT, ‖(E.mulVec v - h) i‖ ^ 2 := by
  rw [sum_norm_sq_sub_eq_add_lsWavenumberEstimator E h v hE]
  have hnonneg : 0 ≤ ∑ i : Fin NT, ‖(E.mulVec (v - lsWavenumberEstimator E h)) i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  linarith

/-- Canonical `Matrix.IsLeastSquaresSol` bridge: when $\mathbf{E}^H \mathbf{E}$ is invertible,
`lsWavenumberEstimator E h` is a global Euclidean least-squares minimizer of
$\|\mathbf{E} \mathbf{x} - \mathbf{h}\|_2$ on `EuclideanSpace ℂ ιT`. -/
theorem isLeastSquaresSol_lsWavenumberEstimator {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (hE : IsUnit (E.conjTranspose * E)) :
    E.IsLeastSquaresSol (WithLp.toLp 2 h) (WithLp.toLp 2 (lsWavenumberEstimator E h)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simpa [Matrix.mulVec_mulVec] using conjTranspose_mulVec_lsWavenumberEstimator E h hE

/-- Unique global least-squares characterization: when $\mathbf{E}^H \mathbf{E}$ is invertible,
`WithLp.toLp 2 (lsWavenumberEstimator E h)` is the unique `Matrix.IsLeastSquaresSol` minimizer
of `(E, WithLp.toLp 2 h)` in `EuclideanSpace ℂ ιT`. -/
theorem isLeastSquaresSol_iff_eq_lsWavenumberEstimator {NT : ℕ} {ιT : Type*}
    [Fintype ιT] [DecidableEq ιT] (E : Matrix (Fin NT) ιT ℂ) (h : Fin NT → ℂ)
    (hE : IsUnit (E.conjTranspose * E)) (x : EuclideanSpace ℂ ιT) :
    E.IsLeastSquaresSol (WithLp.toLp 2 h) x ↔
      x = WithLp.toLp 2 (lsWavenumberEstimator E h) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ isLeastSquaresSol_lsWavenumberEstimator E h hE⟩
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hx
  have hdet : IsUnit (E.conjTranspose * E).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  apply WithLp.ofLp_injective 2
  calc x.ofLp
      = (1 : Matrix ιT ιT ℂ).mulVec x.ofLp := (Matrix.one_mulVec _).symm
    _ = ((E.conjTranspose * E)⁻¹ * (E.conjTranspose * E)).mulVec x.ofLp := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (E.conjTranspose * E)⁻¹.mulVec ((E.conjTranspose * E).mulVec x.ofLp) := by
        rw [Matrix.mulVec_mulVec]
    _ = (E.conjTranspose * E)⁻¹.mulVec (E.conjTranspose.mulVec h) := by
        simpa using congrArg (fun v ↦ (E.conjTranspose * E)⁻¹.mulVec v) hx
    _ = ((E.conjTranspose * E)⁻¹ * E.conjTranspose).mulVec h :=
        Matrix.mulVec_mulVec _ _ _
    _ = (WithLp.toLp 2 (lsWavenumberEstimator E h)).ofLp := rfl

/-- Empirical coupling variance estimator in the EMCC algorithm: given $I$ wavenumber channel
realizations $\{\tilde{\mathbf{h}}_1, \dots, \tilde{\mathbf{h}}_I\}$ with
$h_a(m_x, m_y) \sim \mathcal{CN}(0, 2 \sigma_T^2(m_x, m_y))$, the coupling coefficient
$\sigma_T^2(m_x, m_y)$ is estimated as $\frac{1}{2 I} \sum_{l=1}^{I} |\tilde{h}_l(m_x, m_y)|^2$. -/
noncomputable def empiricalCouplingVariance {I : ℕ} {ιT : Type*}
    (samples : Fin I → ιT → ℂ) (a : ιT) : ℝ :=
  (1 / (2 * (I : ℝ))) * ∑ l : Fin I, ‖samples l a‖ ^ 2

theorem empiricalCouplingVariance_def {I : ℕ} {ιT : Type*}
    (samples : Fin I → ιT → ℂ) (a : ιT) :
    empiricalCouplingVariance samples a =
      (1 / (2 * (I : ℝ))) * ∑ l : Fin I, ‖samples l a‖ ^ 2 := by
  rfl

/-- The empirical coupling variance estimate is always non-negative. -/
theorem empiricalCouplingVariance_nonneg {I : ℕ} {ιT : Type*}
    (samples : Fin I → ιT → ℂ) (a : ιT) :
    0 ≤ empiricalCouplingVariance samples a := by
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

/-- Consistency of the empirical coupling variance normalization: when the sample second moment
equals $2 \sigma_T^2(a)$ across $I > 0$ realizations, `empiricalCouplingVariance` recovers
$\sigma_T^2(a)$. -/
theorem empiricalCouplingVariance_of_sum_norm_sq {I : ℕ} {ιT : Type*}
    (samples : Fin I → ιT → ℂ) (σTSq : ιT → ℝ) (a : ιT) (hI : 0 < I)
    (hMean : (∑ l : Fin I, ‖samples l a‖ ^ 2) / (I : ℝ) = 2 * σTSq a) :
    empiricalCouplingVariance samples a = σTSq a := by
  have hIR : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hI)
  have hSum : ∑ l : Fin I, ‖samples l a‖ ^ 2 = 2 * σTSq a * (I : ℝ) :=
    (div_eq_iff hIR).mp hMean
  rw [empiricalCouplingVariance, hSum]
  field_simp [hIR]

/-- Pointwise second-moment specialization of `empiricalCouplingVariance`: if each realization has
squared magnitude $2 \sigma_T^2(a)$ and $I > 0$, then `empiricalCouplingVariance` equals
$\sigma_T^2(a)$. -/
theorem empiricalCouplingVariance_of_norm_sq_eq {I : ℕ} {ιT : Type*}
    (samples : Fin I → ιT → ℂ) (σTSq : ιT → ℝ) (a : ιT) (hI : 0 < I)
    (hSamples : ∀ l : Fin I, ‖samples l a‖ ^ 2 = 2 * σTSq a) :
    empiricalCouplingVariance samples a = σTSq a := by
  apply empiricalCouplingVariance_of_sum_norm_sq samples σTSq a hI
  have hIR : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hI)
  simp [hSamples, mul_div_cancel_left₀ _ hIR]

/-! ### Ten-Wavelength Aperture Wavenumber Lattice Benchmark and Continuum Separation -/

/-- Wavenumber lattice index set $\varepsilon_T = \{(m_x, m_y) \in \mathbb{Z}^2 :
m_x^2 + m_y^2 \le 100\}$ for the benchmark $10\lambda \times 10\lambda$ transmit and receive
planar arrays. -/
def tenWavelengthWavenumberLattice : Finset (ℤ × ℤ) :=
  (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
    (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 ≤ 100)

theorem tenWavelengthWavenumberLattice_def :
    tenWavelengthWavenumberLattice =
      (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 ≤ 100) := by
  rfl

/-- For an antenna array of aperture $10\lambda \times 10\lambda$, the wavenumber-domain disk
$m_x^2 + m_y^2 \le 10^2$ contains exactly $317$ integer lattice modes. -/
theorem card_tenWavelengthWavenumberLattice :
    ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
      (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 ≤ 100)).card = 317 := by
  rw [Finset.card_filter, Finset.sum_product]
  decide

@[simp, grind =]
theorem card_tenWavelengthWavenumberLattice_eq :
    tenWavelengthWavenumberLattice.card = 317 :=
  card_tenWavelengthWavenumberLattice

/-- Exact lattice bridge: for any wavelength $\lambda > 0$, the general elliptic discrete
wavenumber index set `wavenumberIndexFinset` on the $10\lambda \times 10\lambda$ square aperture
coincides with `tenWavelengthWavenumberLattice`. -/
theorem wavenumberIndexFinset_ten_wavelength_eq {wavelength : ℝ} (hw : 0 < wavelength) :
    wavenumberIndexFinset (10 * wavelength) (10 * wavelength) wavelength =
      tenWavelengthWavenumberLattice := by
  have h10 : 0 < 10 * wavelength := by positivity
  ext m
  rw [mem_wavenumberIndexFinset_iff h10 h10 hw, mem_wavenumberIndexSet_wavenumber_iff hw,
    tenWavelengthWavenumberLattice_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc]
  have hw_ne : wavelength ≠ 0 := hw.ne'
  have hcancel : ∀ z : ℤ, (z : ℝ) * wavelength / (10 * wavelength) = (z : ℝ) / 10 := fun z ↦ by
    field_simp [hw_ne]
  rw [hcancel m.1, hcancel m.2]
  have hineq :
      ((m.1 : ℝ) / 10) ^ 2 + ((m.2 : ℝ) / 10) ^ 2 ≤ 1 ↔ m.1 ^ 2 + m.2 ^ 2 ≤ 100 := by
    have hreal :
        ((m.1 : ℝ) / 10) ^ 2 + ((m.2 : ℝ) / 10) ^ 2 ≤ 1 ↔
          (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 ≤ 100 := by
      constructor <;> intro h <;> linarith
    rw [hreal]
    exact_mod_cast Iff.rfl
  rw [hineq]
  refine ⟨fun h ↦ ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩, fun h ↦ h.2⟩ <;> nlinarith

/-- For any wavelength $\lambda > 0$, the discrete wavenumber index set of a
$10\lambda \times 10\lambda$ planar array has exact cardinality $317$. -/
theorem card_wavenumberIndexFinset_ten_wavelength {wavelength : ℝ} (hw : 0 < wavelength) :
    (wavenumberIndexFinset (10 * wavelength) (10 * wavelength) wavelength).card = 317 := by
  rw [wavenumberIndexFinset_ten_wavelength_eq hw, card_tenWavelengthWavenumberLattice_eq]

/-- Explicit counterexample separating the continuum EDoF upper bound $\eta_u$ from the discrete
wavenumber lattice cardinality: on the $10\lambda \times 10\lambda$ benchmark aperture with any
$\lambda > 0$, $\eta_u = \lfloor 100\pi \rfloor = 314 < 317 =
\min(|\bm{\varepsilon}_T|, |\bm{\varepsilon}_R|)$. -/
theorem edofUpperBound_ten_wavelength_lt_card_wavenumberIndexFinset
    {wavelength : ℝ} (hw : 0 < wavelength) :
    edofUpperBound (10 * wavelength) (10 * wavelength)
        (10 * wavelength) (10 * wavelength) wavelength <
      min (wavenumberIndexFinset (10 * wavelength) (10 * wavelength) wavelength).card
        (wavenumberIndexFinset (10 * wavelength) (10 * wavelength) wavelength).card := by
  rw [edofUpperBound_ten_wavelength hw, card_wavenumberIndexFinset_ten_wavelength hw]
  norm_num

end Papers.arxiv_2412_14657
