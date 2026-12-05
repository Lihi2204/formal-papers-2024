module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Particle-in-Fourier and Particle-in-Cell Matrix Operators

Formalization under standard Lean axioms of the spatial particle-to-Fourier and
particle-to-grid matrix operators, Fourier Poisson multipliers, adjoint-quadratic force
bounds, momentum conservation, unitary 3D discrete Fourier transforms, and Nyquist
aliasing lower bounds from Sections 3 and 5.1--5.3 of Muralikrishnan and Speck,
*Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
Algorithm for Particle-in-Fourier Schemes* (`arXiv:2407.00485`).

## Main declarations

- **Adjoint-quadratic matrix perturbation bounds (`ParticleInFourier` namespace)**:
  `l2_opNorm_conjTranspose_mul_sub_le`, `frobenius_norm_conjTranspose_mul_sub_le`,
  and `linfty_opNorm_conjTranspose_mul_sub_le`.
- **3D Fourier mode grid, B-spline shape transforms, and Poisson multiplier
  (`ParticleInFourier` namespace)**:
  `Mode3D`, `card_mode3D`, `modeWavevec`, `two_pi_div_le_norm_modeWavevec`, `centeredModeInt`,
  `centeredWavevec`, `cicBasis1D`, `cicShape3D`, `bsplineFourierWeight`,
  `bsplineFourierWeight_zero`, `abs_bsplineFourierWeight_le_one`, `shapeDiagMatrix`,
  `poissonFourierEntry`, `poissonFourierMatrix`, `star_poissonFourierEntry`,
  `conjTranspose_poissonFourierMatrix`, `norm_poissonFourierEntry_le`, and
  `l2_opNorm_poissonFourierMatrix_modeWavevec_le`.
- **PIF scatter/gather operators and NUDFT matrix (`ParticleInFourier` namespace)**:
  `pifScatter`, `pifGather`, `nudftMatrix`, `nudftMatrix_apply`,
  `nudftMatrix_quadForm_eq_pifGather`, `sum_re_conjTranspose_poissonFourierMatrix_mul_eq_zero`,
  `l2_opNorm_nudftMatrix_le`, and `sqrt_div_le_l2_opNorm_nudftMatrix`.
- **3D unitary DFT, FFT-PIC matrix, Nyquist aliasing, and `ℓ^∞` counterexample
  (`ParticleInFourier` namespace)**:
  `unitaryDFT3D`, `conjTranspose_mul_unitaryDFT3D`, `mul_conjTranspose_unitaryDFT3D`, `picMatrix`,
  `picMatrix_eq_unitaryDFT3D_mul`, `l2_opNorm_picMatrix`, `picZeroGridMatrix`,
  `pic_zero_aliasing_lower_bound`, and `not_linfty_opNorm_rhs_bound_nudft_pif`.

## Source correspondence

- Section 3 (`parapif.tex`, lines 198--224): `\eqnlab{scatter_pif}` (`pifScatter`),
  `\eqnlab{gather_pif}` (`pifGather`), mode lattice `K_N` and B-spline shape weights
  (`Mode3D`, `modeWavevec`, `cicBasis1D`, `cicShape3D`, `bsplineFourierWeight`).
- Section 5.1 (`parapif.tex`, lines 309--338): `\eqnlab{ppif}` (`nudftMatrix`, `shapeDiagMatrix`),
  Fourier Poisson multiplier (`poissonFourierEntry`, `poissonFourierMatrix`), scatter-gather
  equivalence (`nudftMatrix_quadForm_eq_pifGather`), and momentum conservation
  (`sum_re_conjTranspose_poissonFourierMatrix_mul_eq_zero`).
- Section 5.2 (`parapif.tex`, lines 339--364): Lemma 5.1 (`\lemlab{rhs_bound}`,
  `l2_opNorm_conjTranspose_mul_sub_le`, `frobenius_norm_conjTranspose_mul_sub_le`,
  `linfty_opNorm_conjTranspose_mul_sub_le`).
- Section 5.3 (`parapif.tex`, lines 366--383): `\eqnlab{ppic}` (`unitaryDFT3D`, `picMatrix`,
  `picZeroGridMatrix`).

## Formalization Notes

1. **Adjoint norm symmetry in Lemma 5.1 (`\lemlab{rhs_bound}`, lines 341--363)**:
   Section 5.2 states that `‖Pᴴ * L * P - P_hᴴ * L * P_h‖ ≤ ‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖)`
   holds in any norm using `‖Pᴴ‖ = ‖P‖`. This holds in adjoint-invariant submultiplicative norms
   (`l2_opNorm_conjTranspose_mul_sub_le`, `frobenius_norm_conjTranspose_mul_sub_le`), whereas in
   the `ℓ^∞ → ℓ^∞` operator norm (`Matrix.Norms.Operator`) it fails strictly on genuine 3D
   NUDFT-PIF matrices (`not_linfty_opNorm_rhs_bound_nudft_pif`); the general bound without adjoint
   symmetry is `linfty_opNorm_conjTranspose_mul_sub_le`.
2. **Particle-count scaling of `‖P‖` and Nyquist aliasing at grid nodes (Section 5.4,
   lines 414--423)**:
   In `Matrix.Norms.L2Operator`, `‖nudftMatrix L S_k wavevec x‖` satisfies the universal lower
   bound `√(N_p / L^3)` (`sqrt_div_le_l2_opNorm_nudftMatrix`), and when all particles sit at
   `x = 0`, `‖P - P_h‖` satisfies the mesh-independent Nyquist aliasing lower bound
   `(1 - (2 / π)^(m + 1)) * √(N_p / L^3)` for all even `N ≥ 2` (`pic_zero_aliasing_lower_bound`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

/-! ### Adjoint-quadratic perturbation bounds -/

private lemma conjTranspose_mul_sub_decomp {R m n : Type*} [Ring R] [StarRing R] [Fintype m]
    (L : Matrix m m R) (P P_h : Matrix m n R) :
    Pᴴ * L * P - P_hᴴ * L * P_h = Pᴴ * L * (P - P_h) + (P - P_h)ᴴ * L * P_h := by
  rw [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, sub_add_sub_cancel]

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- In the Euclidean `ℓ² → ℓ²` operator norm, the difference between two symmetric
adjoint-quadratic products `Pᴴ * L * P` and `P_hᴴ * L * P_h` is bounded by
`‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖)`. -/
theorem l2_opNorm_conjTranspose_mul_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (L : Matrix m m 𝕜) (P P_h : Matrix m n 𝕜) :
    ‖Pᴴ * L * P - P_hᴴ * L * P_h‖ ≤ ‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
  rw [conjTranspose_mul_sub_decomp]
  calc
    ‖Pᴴ * L * (P - P_h) + (P - P_h)ᴴ * L * P_h‖
      ≤ ‖Pᴴ * L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ * L‖ * ‖P_h‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
    _ ≤ ‖Pᴴ‖ * ‖L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖L‖ * ‖P_h‖ := by
        gcongr <;> exact Matrix.l2_opNorm_mul _ _
    _ = ‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
        rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]; ring

end L2OpNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius matrix norm, the difference between `Pᴴ * L * P` and `P_hᴴ * L * P_h`
is bounded by `‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖)`. -/
theorem frobenius_norm_conjTranspose_mul_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (L : Matrix m m 𝕜) (P P_h : Matrix m n 𝕜) :
    ‖Pᴴ * L * P - P_hᴴ * L * P_h‖ ≤ ‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
  rw [conjTranspose_mul_sub_decomp]
  calc
    ‖Pᴴ * L * (P - P_h) + (P - P_h)ᴴ * L * P_h‖
      ≤ ‖Pᴴ * L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ * L‖ * ‖P_h‖ :=
        (norm_add_le _ _).trans
          (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
    _ ≤ ‖Pᴴ‖ * ‖L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖L‖ * ‖P_h‖ := by
        gcongr <;> exact Matrix.frobenius_norm_mul _ _
    _ = ‖L‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) := by
        rw [Matrix.frobenius_norm_conjTranspose, Matrix.frobenius_norm_conjTranspose]; ring

end FrobeniusNorm

section LinftyOpNorm

open scoped Matrix.Norms.Operator

/-- In the `ℓ^∞ → ℓ^∞` operator norm, where `‖Aᴴ‖` need not equal `‖A‖`, the difference
between `Pᴴ * L * P` and `P_hᴴ * L * P_h` satisfies the general submultiplicative bound
`‖L‖ * (‖Pᴴ‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖P_h‖)`. -/
theorem linfty_opNorm_conjTranspose_mul_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (L : Matrix m m 𝕜) (P P_h : Matrix m n 𝕜) :
    ‖Pᴴ * L * P - P_hᴴ * L * P_h‖ ≤ ‖L‖ * (‖Pᴴ‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖P_h‖) := by
  rw [conjTranspose_mul_sub_decomp]
  calc
    ‖Pᴴ * L * (P - P_h) + (P - P_h)ᴴ * L * P_h‖
      ≤ ‖Pᴴ * L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ * L‖ * ‖P_h‖ :=
        (norm_add_le _ _).trans
          (add_le_add (Matrix.linfty_opNorm_mul _ _) (Matrix.linfty_opNorm_mul _ _))
    _ ≤ ‖Pᴴ‖ * ‖L‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖L‖ * ‖P_h‖ := by
        gcongr <;> exact Matrix.linfty_opNorm_mul _ _
    _ = ‖L‖ * (‖Pᴴ‖ * ‖P - P_h‖ + ‖(P - P_h)ᴴ‖ * ‖P_h‖) := by ring

end LinftyOpNorm

/-! ### 3D Fourier mode grid, B-spline shape transforms, and Poisson multiplier -/

/-- Three-dimensional finite mode/grid index space `{0, ..., N - 1}^3` with `N` modes per axis. -/
abbrev Mode3D (N : ℕ) : Type := Fin 3 → Fin N

/-- The total number of 3D Fourier modes (or spatial grid points) in `Mode3D N` is `N ^ 3`. -/
theorem card_mode3D (N : ℕ) : Fintype.card (Mode3D N) = N ^ 3 := by simp

/-- Unshifted 3D Fourier wavevector `k_d = (2π / L) * k_d` in `{(2π / L)[0, N - 1]}^3`. -/
noncomputable def modeWavevec {N : ℕ} (L : ℝ) (k : Mode3D N) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun d ↦ (2 * Real.pi / L) * ((k d : ℕ) : ℝ))

theorem modeWavevec_def {N : ℕ} (L : ℝ) (k : Mode3D N) :
    modeWavevec L k = WithLp.toLp 2 (fun d ↦ (2 * Real.pi / L) * ((k d : ℕ) : ℝ)) := by rfl

@[simp, grind =]
theorem modeWavevec_apply {N : ℕ} (L : ℝ) (k : Mode3D N) (d : Fin 3) :
    modeWavevec L k d = (2 * Real.pi / L) * ((k d : ℕ) : ℝ) := by rfl

@[simp]
theorem modeWavevec_zero {N : ℕ} [NeZero N] (L : ℝ) : modeWavevec L (0 : Mode3D N) = 0 := by
  ext d; simp

/-- For positive domain length `L`, `modeWavevec L k` vanishes iff every coordinate index is `0`. -/
theorem modeWavevec_eq_zero_iff {N : ℕ} {L : ℝ} (hL : 0 < L) (k : Mode3D N) :
    modeWavevec L k = 0 ↔ ∀ d, (k d : ℕ) = 0 := by
  have hfac : 2 * Real.pi / L ≠ 0 := by positivity
  simp [PiLp.ext_iff, hfac]

/-- Every nonzero wavevector in `modeWavevec L` has Euclidean norm at least `2π / L`. -/
theorem two_pi_div_le_norm_modeWavevec {N : ℕ} {L : ℝ} (hL : 0 < L) {k : Mode3D N}
    (hk : modeWavevec L k ≠ 0) : 2 * Real.pi / L ≤ ‖modeWavevec L k‖ := by
  have hnot : ¬ ∀ d, (k d : ℕ) = 0 := by rwa [← modeWavevec_eq_zero_iff hL]
  push Not at hnot
  obtain ⟨d, hd⟩ := hnot
  have hd1 : (1 : ℝ) ≤ ((k d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  calc
    2 * Real.pi / L ≤ (2 * Real.pi / L) * ((k d : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) hd1
    _ ≤ ‖modeWavevec L k d‖ := by rw [modeWavevec_apply, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖modeWavevec L k‖ := PiLp.norm_apply_le (modeWavevec L k) d

/-- Centered integer Fourier wavenumber folding `{0, ..., N - 1}` onto
`{-⌊N / 2⌋, ..., ⌈N / 2⌉ - 1}`. -/
def centeredModeInt (N : ℕ) (m : Fin N) : ℤ :=
  if (m : ℕ) < (N + 1) / 2 then (m : ℤ) else (m : ℤ) - (N : ℤ)

theorem centeredModeInt_def (N : ℕ) (m : Fin N) :
    centeredModeInt N m = if (m : ℕ) < (N + 1) / 2 then (m : ℤ) else (m : ℤ) - (N : ℤ) := by rfl

@[simp]
theorem centeredModeInt_zero (N : ℕ) [NeZero N] : centeredModeInt N 0 = 0 := by
  have hN : 0 < N := NeZero.pos N
  simp [centeredModeInt, show 0 < (N + 1) / 2 by omega]

/-- Centered 3D Fourier wavevector with coordinates `(2π / L) * centeredModeInt N (k d)`. -/
noncomputable def centeredWavevec {N : ℕ} (L : ℝ) (k : Mode3D N) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun d ↦ (2 * Real.pi / L) * (centeredModeInt N (k d) : ℝ))

theorem centeredWavevec_def {N : ℕ} (L : ℝ) (k : Mode3D N) :
    centeredWavevec L k =
      WithLp.toLp 2 (fun d ↦ (2 * Real.pi / L) * (centeredModeInt N (k d) : ℝ)) := by rfl

@[simp, grind =]
theorem centeredWavevec_apply {N : ℕ} (L : ℝ) (k : Mode3D N) (d : Fin 3) :
    centeredWavevec L k d = (2 * Real.pi / L) * (centeredModeInt N (k d) : ℝ) := by rfl

@[simp]
theorem centeredWavevec_zero {N : ℕ} [NeZero N] (L : ℝ) :
    centeredWavevec L (0 : Mode3D N) = 0 := by ext d; simp

/-- One-dimensional linear cardinal B-spline (cloud-in-cell tent) basis `max 0 (1 - |ξ|)`. -/
noncomputable def cicBasis1D (ξ : ℝ) : ℝ := max 0 (1 - |ξ|)

theorem cicBasis1D_def (ξ : ℝ) : cicBasis1D ξ = max 0 (1 - |ξ|) := by rfl

theorem cicBasis1D_nonneg (ξ : ℝ) : 0 ≤ cicBasis1D ξ := by exact le_max_left 0 (1 - |ξ|)

theorem cicBasis1D_le_one (ξ : ℝ) : cicBasis1D ξ ≤ 1 := by
  exact max_le zero_le_one (sub_le_self 1 (abs_nonneg ξ))

@[simp]
theorem cicBasis1D_zero : cicBasis1D 0 = 1 := by simp [cicBasis1D]

/-- Three-dimensional tensor-product cloud-in-cell shape function
`h⁻¹ ^ 3 * ∏ d, cicBasis1D (y d / h)`. -/
noncomputable def cicShape3D (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  h⁻¹ ^ 3 * ∏ d : Fin 3, cicBasis1D (y d / h)

theorem cicShape3D_def (h : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    cicShape3D h y = h⁻¹ ^ 3 * ∏ d : Fin 3, cicBasis1D (y d / h) := by rfl

theorem cicShape3D_nonneg {h : ℝ} (hh : 0 ≤ h) (y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ cicShape3D h y := by
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ cicBasis1D_nonneg _)

@[simp]
theorem cicShape3D_zero (h : ℝ) : cicShape3D h 0 = h⁻¹ ^ 3 := by simp [cicShape3D]

/-- Analytical 3D Fourier transform `∏_{d = 0}^2 sinc(k_d * h / 2)^(m + 1)` of the tensor-product
cardinal B-spline shape function of order `m` on mesh spacing `h`. -/
noncomputable def bsplineFourierWeight (m : ℕ) (h : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ d : Fin 3, (Real.sinc (k d * h / 2)) ^ (m + 1)

theorem bsplineFourierWeight_def (m : ℕ) (h : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    bsplineFourierWeight m h k = ∏ d : Fin 3, (Real.sinc (k d * h / 2)) ^ (m + 1) := by rfl

@[simp]
theorem bsplineFourierWeight_zero (m : ℕ) (h : ℝ) : bsplineFourierWeight m h 0 = 1 := by
  simp [bsplineFourierWeight]

/-- The analytical Fourier transform of a 3D cardinal B-spline of any order `m` has magnitude
at most `1`. -/
theorem abs_bsplineFourierWeight_le_one (m : ℕ) (h : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    |bsplineFourierWeight m h k| ≤ 1 := by
  have hb (d : Fin 3) : |Real.sinc (k d * h / 2)| ^ (m + 1) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  rw [bsplineFourierWeight_def, Fin.prod_univ_three, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (hb 2)).trans
    ((mul_le_of_le_one_right (by positivity) (hb 1)).trans (hb 0))

/-- Diagonal `N^3 × N^3` Fourier-space shape matrix with diagonal entries `S_k`. -/
def shapeDiagMatrix {N : ℕ} (S_k : Mode3D N → ℂ) : Matrix (Mode3D N) (Mode3D N) ℂ :=
  Matrix.diagonal S_k

theorem shapeDiagMatrix_def {N : ℕ} (S_k : Mode3D N → ℂ) :
    shapeDiagMatrix S_k = Matrix.diagonal S_k := by rfl

/-- Directional Fourier multiplier `-i k_d / ‖k‖^2` mapping charge density modes to the `d`-th
component of the self-consistent electric field, with zero mean field at `k = 0`. -/
noncomputable def poissonFourierEntry (k : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) : ℂ :=
  if k = 0 then 0 else (-Complex.I * (k d : ℂ)) / ((‖k‖ ^ 2 : ℝ) : ℂ)

theorem poissonFourierEntry_def (k : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    poissonFourierEntry k d =
      if k = 0 then 0 else (-Complex.I * (k d : ℂ)) / ((‖k‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Each Fourier Poisson multiplier `-i k_d / ‖k‖^2` is negated under complex conjugation. -/
theorem star_poissonFourierEntry (k : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    star (poissonFourierEntry k d) = -poissonFourierEntry k d := by
  by_cases hk : k = 0 <;> simp [poissonFourierEntry, hk, neg_div]

private lemma re_poissonFourierEntry (k : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    (poissonFourierEntry k d).re = 0 := by
  have h := congrArg Complex.re (star_poissonFourierEntry k d)
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at h; linarith

/-- Pointwise spectral bound `‖poissonFourierEntry k d‖ ≤ ‖k‖⁻¹`, valid for all `k` including
`k = 0`. -/
theorem norm_poissonFourierEntry_le (k : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    ‖poissonFourierEntry k d‖ ≤ ‖k‖⁻¹ := by
  rw [poissonFourierEntry_def]
  split_ifs with hk
  · simp [hk]
  · have hpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖k‖)]
    calc
      ‖k d‖ / ‖k‖ ^ 2 ≤ ‖k‖ / ‖k‖ ^ 2 := by gcongr; exact PiLp.norm_apply_le k d
      _ = ‖k‖⁻¹ := by rw [sq, div_mul_eq_div_div, div_self hpos.ne', one_div]

/-- Diagonal `N^3 × N^3` Fourier Poisson matrix along coordinate `d`. -/
noncomputable def poissonFourierMatrix {N : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    Matrix (Mode3D N) (Mode3D N) ℂ :=
  Matrix.diagonal (fun l ↦ poissonFourierEntry (wavevec l) d)

theorem poissonFourierMatrix_def {N : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    poissonFourierMatrix wavevec d =
      Matrix.diagonal (fun l ↦ poissonFourierEntry (wavevec l) d) := by rfl

/-- The Fourier Poisson matrix is skew-Hermitian: `Lᴴ = -L`. -/
@[simp]
theorem conjTranspose_poissonFourierMatrix {N : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    (poissonFourierMatrix wavevec d)ᴴ = -poissonFourierMatrix wavevec d := by
  ext l p
  by_cases h : l = p
  · subst h; simp [poissonFourierMatrix, -RCLike.star_def, star_poissonFourierEntry]
  · simp [poissonFourierMatrix, h, Ne.symm h]

section PoissonOpNorm

open scoped Matrix.Norms.L2Operator

/-- Resolution-independent `ℓ² → ℓ²` operator norm bound
`‖poissonFourierMatrix (modeWavevec L) d‖ ≤ L / (2π)` on `[0, L]^3` for every mode count `N`. -/
theorem l2_opNorm_poissonFourierMatrix_modeWavevec_le {N : ℕ} {L : ℝ} (hL : 0 < L) (d : Fin 3) :
    ‖poissonFourierMatrix (modeWavevec (N := N) L) d‖ ≤ L / (2 * Real.pi) := by
  rw [poissonFourierMatrix_def, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ ?_
  by_cases hk : modeWavevec L l = 0
  · simp only [poissonFourierEntry_def, hk, ↓reduceIte, norm_zero]; positivity
  · exact (norm_poissonFourierEntry_le _ _).trans
      ((inv_anti₀ (by positivity) (two_pi_div_le_norm_modeWavevec hL hk)).trans_eq (inv_div _ _))

end PoissonOpNorm

/-! ### PIF scatter/gather operators and the NUDFT matrix -/

/-- Exact Particle-in-Fourier charge-density scatter `(q_e * S_k l / L^3) * ∑_j exp(-i ⟪k_l, x_j⟫)`
from `N_p` particle positions `x` directly onto Fourier mode `l`. -/
noncomputable def pifScatter {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) : ℂ :=
  ((q_e : ℂ) * S_k l / ((L ^ 3 : ℝ) : ℂ)) *
    ∑ j : Fin N_p, Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ))

theorem pifScatter_def {N N_p : ℕ} (L q_e : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) :
    pifScatter L q_e S_k wavevec x l = ((q_e : ℂ) * S_k l / ((L ^ 3 : ℝ) : ℂ)) *
      ∑ j : Fin N_p, Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) := by rfl

/-- Exact Particle-in-Fourier electric-field gather `∑_l E_k(l, d) * S_k(l) * exp(i ⟪k_l, pos⟫)`
interpolating Fourier field modes `E_k` to spatial position `pos` along coordinate `d`. -/
noncomputable def pifGather {N : ℕ} (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_k : Mode3D N → Fin 3 → ℂ) (pos : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) : ℂ :=
  ∑ l : Mode3D N, E_k l d * S_k l * Complex.exp (Complex.I * ((⟪wavevec l, pos⟫_ℝ : ℝ) : ℂ))

theorem pifGather_def {N : ℕ} (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (E_k : Mode3D N → Fin 3 → ℂ) (pos : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    pifGather S_k wavevec E_k pos d =
      ∑ l : Mode3D N, E_k l d * S_k l *
        Complex.exp (Complex.I * ((⟪wavevec l, pos⟫_ℝ : ℝ) : ℂ)) := by rfl

/-- Exact `N^3 × N_p` NUDFT Particle-in-Fourier interpolation matrix with entries
`∑_p (√(L^3))⁻¹ * (shapeDiagMatrix S_k)_{l, p} * exp(-i ⟪k_p, x_j⟫)`. -/
noncomputable def nudftMatrix {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) : Matrix (Mode3D N) (Fin N_p) ℂ :=
  Matrix.of fun l j ↦
    ∑ p : Mode3D N, (Real.sqrt (L ^ 3) : ℂ)⁻¹ * shapeDiagMatrix S_k l p *
      Complex.exp (-Complex.I * ((⟪wavevec p, x j⟫_ℝ : ℝ) : ℂ))

theorem nudftMatrix_def {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    nudftMatrix L S_k wavevec x = Matrix.of fun l j ↦
      ∑ p : Mode3D N, (Real.sqrt (L ^ 3) : ℂ)⁻¹ * shapeDiagMatrix S_k l p *
        Complex.exp (-Complex.I * ((⟪wavevec p, x j⟫_ℝ : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem nudftMatrix_apply {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) (j : Fin N_p) :
    nudftMatrix L S_k wavevec x l j =
      (Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l *
        Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) := by
  rw [nudftMatrix_def, Matrix.of_apply, Finset.sum_eq_single l]
  · simp [shapeDiagMatrix]
  · intro p _ hp; rw [shapeDiagMatrix_def, Matrix.diagonal_apply_ne S_k hp.symm, mul_zero, zero_mul]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma norm_nudftMatrix_apply {N N_p : ℕ} (L : ℝ) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (l : Mode3D N) (j : Fin N_p) :
    ‖nudftMatrix L S_k wavevec x l j‖ = (Real.sqrt (L ^ 3))⁻¹ * ‖S_k l‖ := by
  have hexp : ‖Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ) =
      ((-⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [nudftMatrix_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp, mul_one]

/-- Exact equivalence between the matrix-vector electrostatic field evaluation
`((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun _ ↦ q_e) i` and the three-stage PIF
scatter-Poisson-gather pipeline for real-valued Fourier shape weights `S_k`. -/
theorem nudftMatrix_quadForm_eq_pifGather {N N_p : ℕ} {L : ℝ} (hL : 0 < L) (q_e : ℝ)
    (S_k : Mode3D N → ℝ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) (d : Fin 3) (i : Fin N_p) :
    (((nudftMatrix L (fun l ↦ (S_k l : ℂ)) wavevec x)ᴴ * poissonFourierMatrix wavevec d *
      nudftMatrix L (fun l ↦ (S_k l : ℂ)) wavevec x) *ᵥ fun _ ↦ (q_e : ℂ)) i =
      pifGather (fun l ↦ (S_k l : ℂ)) wavevec
        (fun l d' ↦ poissonFourierEntry (wavevec l) d' *
          pifScatter L q_e (fun m ↦ (S_k m : ℂ)) wavevec x l) (x i) d := by
  set P := nudftMatrix L (fun l ↦ (S_k l : ℂ)) wavevec x
  have hL3_pos : 0 < L ^ 3 := by positivity
  have hinv_mul :
      (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (Real.sqrt (L ^ 3) : ℂ)⁻¹ = (((L ^ 3 : ℝ) : ℂ))⁻¹ := by
    rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt hL3_pos.le
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    pifGather_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_apply, poissonFourierMatrix_def, Matrix.mulVec_diagonal]
  have hPv : (P *ᵥ fun _ : Fin N_p ↦ (q_e : ℂ)) l =
      (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (S_k l : ℂ) * (q_e : ℂ) *
        ∑ j : Fin N_p, Complex.exp (-Complex.I * ((⟪wavevec l, x j⟫_ℝ : ℝ) : ℂ)) := by
    simp only [Matrix.mulVec, dotProduct, P, nudftMatrix_apply]
    rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hPli : star (P l i) = (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (S_k l : ℂ) *
      Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) := by
    have hconj_exp : star (Complex.exp (-Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
    rw [show P l i = (Real.sqrt (L ^ 3) : ℂ)⁻¹ * (S_k l : ℂ) *
      Complex.exp (-Complex.I * ((⟪wavevec l, x i⟫_ℝ : ℝ) : ℂ)) from nudftMatrix_apply _ _ _ _ _ _,
      star_mul', star_mul', star_inv₀, hconj_exp]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [hPv, hPli, pifScatter_def, div_eq_mul_inv, ← hinv_mul]; ring

/-- Exact zero net electrostatic self-force (total momentum conservation): because
`poissonFourierMatrix wavevec d` is skew-Hermitian, for any particle-to-mode matrix `P` and
real particle charges `q`, the charge-weighted sum of real force components vanishes identically. -/
theorem sum_re_conjTranspose_poissonFourierMatrix_mul_eq_zero {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (d : Fin 3)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) (q : Fin N_p → ℝ) :
    ∑ i : Fin N_p, q i *
      (((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ fun j ↦ (q j : ℂ)) i).re = 0 := by
  set qC : Fin N_p → ℂ := fun j ↦ (q j : ℂ)
  set v : Mode3D N → ℂ := P *ᵥ qC
  have hrew : (∑ i : Fin N_p, q i * (((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ qC) i).re) =
      (∑ i : Fin N_p, qC i * ((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ qC) i).re := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [qC, Complex.mul_re]
  have hquad : (∑ i : Fin N_p, qC i * ((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ qC) i) =
      ∑ l : Mode3D N, poissonFourierEntry (wavevec l) d * ((‖v l‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ∑ i : Fin N_p, qC i * ((Pᴴ * poissonFourierMatrix wavevec d * P) *ᵥ qC) i
        = ∑ i : Fin N_p, ∑ l : Mode3D N,
            qC i * (star (P l i) * (poissonFourierEntry (wavevec l) d * v l)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              show P *ᵥ qC = v from rfl, poissonFourierMatrix_def, Matrix.mulVec, dotProduct,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [Matrix.conjTranspose_apply, Matrix.mulVec_diagonal]
      _ = ∑ l : Mode3D N, poissonFourierEntry (wavevec l) d *
            ((∑ i : Fin N_p, star (P l i * qC i)) * v l) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [qC, star_mul', RCLike.star_def, Complex.conj_ofReal]; ring
      _ = ∑ l : Mode3D N, poissonFourierEntry (wavevec l) d * ((‖v l‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun l _ ↦ by
            have hsum : (∑ i : Fin N_p, star (P l i * qC i)) = star (v l) := by
              simp [v, Matrix.mulVec, dotProduct]
            rw [hsum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hrew, hquad, Complex.re_sum]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [Complex.mul_re, re_poissonFourierEntry, Complex.ofReal_re, Complex.ofReal_im]; ring

section NudftOpNorm

open scoped Matrix.Norms.L2Operator

private lemma constant_row_le_l2_opNorm {m : Type*} [Fintype m] {N_p : ℕ} (hNp : 0 < N_p)
    (A : Matrix m (Fin N_p) ℂ) (i : m) (c : ℂ) (hi : ∀ j : Fin N_p, A i j = c) :
    Real.sqrt (N_p : ℝ) * ‖c‖ ≤ ‖A‖ := by
  let u : EuclideanSpace ℂ (Fin N_p) := WithLp.toLp 2 (fun _ : Fin N_p ↦ (1 : ℂ))
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := by exact_mod_cast hNp
  have hu_norm : ‖u‖ = Real.sqrt (N_p : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq]; simp [u]
  let w : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm (A *ᵥ u.ofLp)
  have hwi : w i = (N_p : ℂ) * c := by
    change (A *ᵥ u.ofLp) i = (N_p : ℂ) * c; simp [Matrix.mulVec, dotProduct, u, hi]
  have hbound : (N_p : ℝ) * ‖c‖ ≤ ‖A‖ * Real.sqrt (N_p : ℝ) := by
    calc
      (N_p : ℝ) * ‖c‖ = ‖w i‖ := by rw [hwi]; simp
      _ ≤ ‖w‖ := PiLp.norm_apply_le w i
      _ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
      _ = ‖A‖ * Real.sqrt (N_p : ℝ) := by rw [hu_norm]
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr hNp_pos)] at hbound
  rwa [mul_div_right_comm, Real.div_sqrt] at hbound

/-- Upper bound on the Euclidean `ℓ² → ℓ²` operator norm of the exact NUDFT-PIF matrix:
`‖nudftMatrix L S_k wavevec x‖ ≤ √((N_p / L^3) * ∑_l ‖S_k l‖^2)`. -/
theorem l2_opNorm_nudftMatrix_le {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (S_k : Mode3D N → ℂ) (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3))
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    ‖nudftMatrix L S_k wavevec x‖ ≤
      Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2) := by
  classical
  set A := nudftMatrix L S_k wavevec x
  set T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Mode3D N) (n := Fin N_p)).trans
    LinearMap.toContinuousLinearMap A
  set C := Real.sqrt ((N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2)
  rw [Matrix.l2_opNorm_def]
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp ?_
  have hL3_pos : 0 < L ^ 3 := by positivity
  have hC_sq : C ^ 2 = (N_p : ℝ) / L ^ 3 * ∑ l : Mode3D N, ‖S_k l‖ ^ 2 :=
    Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hTv_apply (l : Mode3D N) : (T v) l = (A *ᵥ v.ofLp) l := rfl
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hC_sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [hTv_apply, Matrix.mulVec, dotProduct]
  have hsum_norm : ‖∑ j : Fin N_p, A l j * v j‖ ≤ ∑ j : Fin N_p, ‖A l j‖ * ‖v j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))
  have hrow_sq : ∑ j : Fin N_p, ‖A l j‖ ^ 2 = (N_p : ℝ) / L ^ 3 * ‖S_k l‖ ^ 2 := by
    simp_rw [A, norm_nudftMatrix_apply, mul_pow, inv_pow, Real.sq_sqrt hL3_pos.le]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  calc
    ‖∑ j : Fin N_p, A l j * v j‖ ^ 2
      ≤ (∑ j : Fin N_p, ‖A l j‖ * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
    _ ≤ (∑ j : Fin N_p, ‖A l j‖ ^ 2) * ∑ j : Fin N_p, ‖v j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A l j‖) (fun j ↦ ‖v j‖)
    _ = (N_p : ℝ) / L ^ 3 * ‖S_k l‖ ^ 2 * ‖v‖ ^ 2 := by rw [hrow_sq, EuclideanSpace.norm_sq_eq]

/-- Universal particle-count lower bound on `nudftMatrix`: whenever `0 < N_p`, `0 < L`, and there
is a neutral zero-wavevector mode `l₀` with unit shape weight `‖S_k l₀‖ = 1`, every particle
configuration `x` satisfies `√(N_p / L^3) ≤ ‖nudftMatrix L S_k wavevec x‖` in
`Matrix.Norms.L2Operator`. -/
theorem sqrt_div_le_l2_opNorm_nudftMatrix {N N_p : ℕ} (hNp : 0 < N_p) {L : ℝ} (hL : 0 < L)
    {S_k : Mode3D N → ℂ} {wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)}
    (h₀ : ∃ l₀ : Mode3D N, wavevec l₀ = 0 ∧ ‖S_k l₀‖ = 1)
    (x : Fin N_p → EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt ((N_p : ℝ) / L ^ 3) ≤ ‖nudftMatrix L S_k wavevec x‖ := by
  obtain ⟨l₀, hl₀, hS₀⟩ := h₀
  have hsqrt_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (pow_pos hL 3)
  have hbound := constant_row_le_l2_opNorm hNp (nudftMatrix L S_k wavevec x) l₀
    ((Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l₀) fun j ↦ by simp [nudftMatrix_apply, hl₀]
  have hc_norm : ‖(Real.sqrt (L ^ 3) : ℂ)⁻¹ * S_k l₀‖ = (Real.sqrt (L ^ 3))⁻¹ := by
    rw [norm_mul, hS₀, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  rwa [hc_norm, ← div_eq_mul_inv, ← Real.sqrt_div (Nat.cast_nonneg N_p)] at hbound

end NudftOpNorm

/-! ### Unitary 3D discrete Fourier transform, FFT-PIC matrix, and Nyquist aliasing -/

/-- Unitary 3D discrete Fourier transform matrix on `Mode3D N` with entries
`(√(N^3))⁻¹ * exp(-i ∑_d (2π / N) * l_d * p_d)`. -/
noncomputable def unitaryDFT3D (N : ℕ) : Matrix (Mode3D N) (Mode3D N) ℂ :=
  Matrix.of fun l p ↦
    (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ))

theorem unitaryDFT3D_def (N : ℕ) :
    unitaryDFT3D N = Matrix.of fun l p ↦ (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem unitaryDFT3D_apply (N : ℕ) (l p : Mode3D N) :
    unitaryDFT3D N l p = (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) := by rfl

private lemma sum_cexp_dft_orthog {N : ℕ} [NeZero N] (a b : Fin N) :
    (∑ k : Fin N, Complex.exp (Complex.I *
        ((2 * Real.pi / (N : ℝ)) * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * ((k : ℕ) : ℝ) : ℂ))) =
      if a = b then (N : ℂ) else 0 := by
  split_ifs with hab
  · subst hab; simp
  · have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hN_complex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    set m : ℤ := (a : ℤ) - (b : ℤ)
    set ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℂ))
    have hterm : ∀ k : Fin N, Complex.exp (Complex.I *
        ((2 * Real.pi / (N : ℝ)) * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * ((k : ℕ) : ℝ) : ℂ)) =
        ζ ^ (k : ℕ) := fun k ↦ by
      rw [← Complex.exp_nat_mul]; congr 1
      simp only [m, Int.cast_sub, Int.cast_natCast]; push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ζ ^ k) N]
    have hζ_ne_one : ζ ≠ 1 := by
      intro hζ
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hζ
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : ((m : ℝ) / (N : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [← hn]; push_cast; ring
      have hdiv_real : (m : ℝ) / (N : ℝ) = (n : ℝ) := by
        exact_mod_cast mul_right_cancel₀ h2piI hmul
      have hm_int : m = n * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_real).mp hdiv_real
      have hm_ne : m ≠ 0 := fun hm0 ↦ hab (Fin.ext (by omega))
      have hn_ne : n ≠ 0 := fun hn0 ↦ hm_ne (by simp [hm_int, hn0])
      have hnatAbs : N ≤ m.natAbs := by
        rw [hm_int, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left N (Int.natAbs_pos.mpr hn_ne)
      have := a.isLt; have := b.isLt; dsimp only [m] at hnatAbs; omega
    have hζ_pow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul, show (N : ℂ) * (Complex.I *
        ((2 * Real.pi * (m : ℝ) / (N : ℝ)) : ℂ)) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        by push_cast; field_simp [hN_complex]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne_one N, hζ_pow, sub_self, zero_div]

/-- Exact unitarity `(unitaryDFT3D N)ᴴ * unitaryDFT3D N = 1` for every nonzero grid size `N`. -/
theorem conjTranspose_mul_unitaryDFT3D (N : ℕ) [NeZero N] :
    (unitaryDFT3D N)ᴴ * unitaryDFT3D N = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_mul :
      (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ * (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ = ((N : ℂ) ^ 3)⁻¹ := by
    rw [← mul_inv]; congr 1
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ l : Mode3D N, (unitaryDFT3D N)ᴴ p l * unitaryDFT3D N l q = ((N : ℂ) ^ 3)⁻¹ *
      ∏ d : Fin 3, Complex.exp (Complex.I *
        ((2 * Real.pi / (N : ℝ)) * (((p d : ℕ) : ℝ) - ((q d : ℕ) : ℝ)) * ((l d : ℕ) : ℝ) : ℂ)) := by
    intro l
    rw [Matrix.conjTranspose_apply, unitaryDFT3D_apply, unitaryDFT3D_apply, star_mul', star_inv₀,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) =
        Complex.I * ∑ d : Fin 3,
          ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ) := by
      simp [map_sum, map_ofNat]
    rw [hconj, mul_mul_mul_comm, hinv_mul, ← Complex.exp_add, ← Complex.exp_sum]; congr 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [(Fintype.prod_sum (fun (d : Fin 3) (k : Fin N) ↦ Complex.exp (Complex.I *
    ((2 * Real.pi / (N : ℝ)) * (((p d : ℕ) : ℝ) - ((q d : ℕ) : ℝ)) * ((k : ℕ) : ℝ) : ℂ)))).symm]
  simp_rw [sum_cexp_dft_orthog]
  split_ifs with hpq
  · subst hpq
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hN_ne)
  · have hnot : ¬ ∀ d : Fin 3, p d = q d := fun hall ↦ hpq (funext hall)
    push Not at hnot
    obtain ⟨d₀, hd₀⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]), mul_zero]

/-- Exact right-unitarity `unitaryDFT3D N * (unitaryDFT3D N)ᴴ = 1` for every nonzero `N`. -/
theorem mul_conjTranspose_unitaryDFT3D (N : ℕ) [NeZero N] :
    unitaryDFT3D N * (unitaryDFT3D N)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_unitaryDFT3D N)

/-- FFT-based Particle-in-Cell coarse propagator matrix `P_h` mapping real-space grid shape
deposition `S` (`N^3 × N_p`) to Fourier space via the unitary 3D discrete Fourier transform. -/
noncomputable def picMatrix {N N_p : ℕ} (S : Matrix (Mode3D N) (Fin N_p) ℂ) :
    Matrix (Mode3D N) (Fin N_p) ℂ :=
  Matrix.of fun l j ↦
    ∑ p : Mode3D N, (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) * S p j

theorem picMatrix_def {N N_p : ℕ} (S : Matrix (Mode3D N) (Fin N_p) ℂ) :
    picMatrix S = Matrix.of fun l j ↦ ∑ p : Mode3D N, (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) * S p j := by rfl

@[simp, grind =]
theorem picMatrix_apply {N N_p : ℕ} (S : Matrix (Mode3D N) (Fin N_p) ℂ)
    (l : Mode3D N) (j : Fin N_p) :
    picMatrix S l j = ∑ p : Mode3D N, (Real.sqrt ((N : ℝ) ^ 3) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * ((p d : ℕ) : ℝ) : ℂ)) * S p j := by rfl

/-- Matrix factorization `picMatrix S = unitaryDFT3D N * S` separating real-space grid scatter `S`
from the uniform 3D discrete Fourier transform. -/
theorem picMatrix_eq_unitaryDFT3D_mul {N N_p : ℕ} (S : Matrix (Mode3D N) (Fin N_p) ℂ) :
    picMatrix S = unitaryDFT3D N * S := by
  ext l j; simp [Matrix.mul_apply, picMatrix_apply, unitaryDFT3D_apply]

section PicOpNorm

open scoped Matrix.Norms.L2Operator

/-- In the Euclidean `ℓ² → ℓ²` operator norm, the FFT-PIC matrix `picMatrix S` has the exact
same operator norm as its real-space grid deposition matrix `S`. -/
theorem l2_opNorm_picMatrix {N N_p : ℕ} [NeZero N] (S : Matrix (Mode3D N) (Fin N_p) ℂ) :
    ‖picMatrix S‖ = ‖S‖ := by
  have hsq : ‖picMatrix S‖ * ‖picMatrix S‖ = ‖S‖ * ‖S‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      picMatrix_eq_unitaryDFT3D_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Sᴴ, conjTranspose_mul_unitaryDFT3D, Matrix.mul_one]
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Real-space PIC grid deposition matrix on `[0, L]^3` with cell volume `(L / N)^3` when all
`N_p` particles sit at `x_j = 0`: supported solely on grid node `p = 0` with entry
`(√((L / N)^3))⁻¹`. -/
noncomputable def picZeroGridMatrix {N N_p : ℕ} (L : ℝ) : Matrix (Mode3D N) (Fin N_p) ℂ :=
  Matrix.of fun p _ ↦
    if ∀ d : Fin 3, (p d : ℕ) = 0 then (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ else 0

theorem picZeroGridMatrix_def {N N_p : ℕ} (L : ℝ) :
    picZeroGridMatrix (N := N) (N_p := N_p) L = Matrix.of fun p _ ↦
      if ∀ d : Fin 3, (p d : ℕ) = 0 then (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ else 0 := by rfl

@[simp]
theorem picZeroGridMatrix_apply {N N_p : ℕ} [NeZero N] (L : ℝ) (p : Mode3D N) (j : Fin N_p) :
    picZeroGridMatrix L p j =
      if p = 0 then (Real.sqrt ((L / (N : ℝ)) ^ 3) : ℂ)⁻¹ else 0 := by
  by_cases hp : p = 0
  · subst hp; simp [picZeroGridMatrix_def]
  · have hnot : ¬ ∀ d : Fin 3, p d = 0 := fun hall ↦ hp (funext hall)
    simp [picZeroGridMatrix_def, hp, hnot]

private lemma picMatrix_picZeroGridMatrix_apply {N N_p : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L)
    (l : Mode3D N) (j : Fin N_p) :
    picMatrix (picZeroGridMatrix (N := N) (N_p := N_p) L) l j = (Real.sqrt (L ^ 3) : ℂ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  rw [picMatrix_apply, Finset.sum_eq_single (0 : Mode3D N)]
  · have hsum0 : (∑ d : Fin 3,
        ((2 * Real.pi / (N : ℝ)) * ((l d : ℕ) : ℝ) * (((0 : Mode3D N) d : ℕ) : ℝ) : ℂ)) = 0 := by
      simp
    rw [hsum0]
    simp only [mul_zero, Complex.exp_zero, mul_one, picZeroGridMatrix_apply, ↓reduceIte, ← mul_inv]
    congr 1
    have hmul : Real.sqrt ((N : ℝ) ^ 3) * Real.sqrt ((L / (N : ℝ)) ^ 3) = Real.sqrt (L ^ 3) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hN_pos.ne']
    exact_mod_cast hmul
  · intro p _ hp; simp [picZeroGridMatrix_apply, hp]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Deterministic Nyquist aliasing lower bound between exact NUDFT-PIF and FFT-PIC at `x = 0`:
for every even mode count `N ≥ 2`, domain length `0 < L`, particle count `0 < N_p`, and B-spline
order `m`, the `ℓ² → ℓ²` operator norm of `P - P_h` is bounded below by the mesh-independent
quantity `(1 - (2 / π)^(m + 1)) * √(N_p / L^3)`. -/
theorem pic_zero_aliasing_lower_bound {N N_p : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    {L : ℝ} (hL : 0 < L) (hNp : 0 < N_p) (m : ℕ) :
    (1 - (2 / Real.pi) ^ (m + 1)) * Real.sqrt ((N_p : ℝ) / L ^ 3) ≤
      ‖nudftMatrix L
          (fun l ↦ (bsplineFourierWeight m (L / (N : ℝ)) (modeWavevec L l) : ℂ))
          (modeWavevec L) (fun _ : Fin N_p ↦ 0) -
        picMatrix (picZeroGridMatrix (N := N) (N_p := N_p) L)‖ := by
  have hN_ne : NeZero N := ⟨by omega⟩
  have hN_real : (N : ℝ) ≠ 0 := by exact_mod_cast hN_ne.out
  let l_nyq : Mode3D N := ![⟨N / 2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  have hhalf : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hEven; rw [show (k + k) / 2 = k by omega]; push_cast; ring
  have hS_nyq :
      bsplineFourierWeight m (L / (N : ℝ)) (modeWavevec L l_nyq) = (2 / Real.pi) ^ (m + 1) := by
    rw [bsplineFourierWeight_def, Fin.prod_univ_three]
    have hd0 : modeWavevec L l_nyq 0 * (L / (N : ℝ)) / 2 = Real.pi / 2 := by
      simp only [modeWavevec_apply, l_nyq, Matrix.cons_val_zero, hhalf]
      field_simp [hL.ne', hN_real]
    have hd1 : modeWavevec L l_nyq 1 * (L / (N : ℝ)) / 2 = 0 := by simp [modeWavevec_apply, l_nyq]
    have hd2 : modeWavevec L l_nyq 2 * (L / (N : ℝ)) / 2 = 0 := by simp [modeWavevec_apply, l_nyq]
    have hsinc_pi2 : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
      rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]
    rw [hd0, hd1, hd2, hsinc_pi2, Real.sinc_zero, one_pow, mul_one, mul_one]
  set D := nudftMatrix L
      (fun l ↦ (bsplineFourierWeight m (L / (N : ℝ)) (modeWavevec L l) : ℂ))
      (modeWavevec L) (fun _ : Fin N_p ↦ 0) -
    picMatrix (picZeroGridMatrix (N := N) (N_p := N_p) L)
  set c : ℂ := (Real.sqrt (L ^ 3) : ℂ)⁻¹ * ((((2 / Real.pi) ^ (m + 1) - 1 : ℝ)) : ℂ)
  have hrow : ∀ j : Fin N_p, D l_nyq j = c := fun j ↦ by
    simp only [D, Matrix.sub_apply, nudftMatrix_apply, inner_zero_right, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, picMatrix_picZeroGridMatrix_apply hL, hS_nyq, c]
    push_cast; ring
  have hbound := constant_row_le_l2_opNorm hNp D l_nyq c hrow
  have hlt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hpow : (2 / Real.pi) ^ (m + 1) < 1 :=
    pow_lt_one₀ (by positivity) hlt1 (Nat.succ_ne_zero m)
  have hpos_att : 0 ≤ 1 - (2 / Real.pi) ^ (m + 1) := by linarith
  have hc_norm : ‖c‖ = (1 - (2 / Real.pi) ^ (m + 1)) * (Real.sqrt (L ^ 3))⁻¹ := by
    simp only [c, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    rw [abs_sub_comm, abs_of_nonneg hpos_att, mul_comm]
  rw [hc_norm] at hbound
  calc
    (1 - (2 / Real.pi) ^ (m + 1)) * Real.sqrt ((N_p : ℝ) / L ^ 3)
      = Real.sqrt (N_p : ℝ) * ((1 - (2 / Real.pi) ^ (m + 1)) * (Real.sqrt (L ^ 3))⁻¹) := by
        rw [Real.sqrt_div (Nat.cast_nonneg N_p), div_eq_mul_inv]; ring
    _ ≤ ‖D‖ := hbound

end PicOpNorm

/-! ### Counterexample to symmetric adjoint-quadratic perturbation bound in `ℓ^∞ → ℓ^∞` -/

section LinftyCounterexample

open scoped Matrix.Norms.Operator

private lemma row_sum_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (i : m) : (∑ j : n, ‖A i j‖) ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  simp only [← coe_nnNorm, ← NNReal.coe_sum, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)

private lemma linfty_opNorm_le_of_row_sum_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C) (hrows : ∀ i : m, (∑ j : n, ‖A i j‖) ≤ C) :
    ‖A‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  lift C to NNReal using hC
  rw [NNReal.coe_le_coe]
  exact Finset.sup_le fun i _ ↦ by
    simpa only [← coe_nnNorm, ← NNReal.coe_sum, NNReal.coe_le_coe] using hrows i

/-- Counterexample in the submultiplicative `ℓ^∞ → ℓ^∞` operator norm (`Matrix.Norms.Operator`)
on genuine 3D NUDFT-PIF matrices: for even mode count `N = 6` (`216` modes), `N_p = 2` particles
at the origin, `L = 2π`, cloud-in-cell (`m = 1`) B-spline Fourier weights,
`P := nudftMatrix L S_k (modeWavevec L) x`, `P_h := (1 / 2) • P`, and
`L_mat := poissonFourierMatrix (modeWavevec L) 0`, the symmetric perturbation bound fails
strictly (`‖L_mat‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) < ‖Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h‖`). -/
theorem not_linfty_opNorm_rhs_bound_nudft_pif :
    let L : ℝ := 2 * Real.pi
    let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let S_k : Mode3D 6 → ℂ := fun l ↦ (bsplineFourierWeight 1 (L / 6) (modeWavevec L l) : ℂ)
    let P : Matrix (Mode3D 6) (Fin 2) ℂ := nudftMatrix L S_k (modeWavevec L) x
    let P_h : Matrix (Mode3D 6) (Fin 2) ℂ := (1 / 2 : ℂ) • P
    let L_mat : Matrix (Mode3D 6) (Mode3D 6) ℂ := poissonFourierMatrix (modeWavevec (N := 6) L) 0
    ‖L_mat‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) < ‖Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h‖ := by
  intro L x S_k P P_h L_mat
  have hL : 0 < L := by positivity
  have hL3 : 0 < L ^ 3 := by positivity
  have hk_coord : ∀ (l : Mode3D 6) (d : Fin 3), modeWavevec L l d = ((l d : ℕ) : ℝ) := fun l d ↦ by
    simp only [modeWavevec_apply, L]; field_simp [Real.pi_ne_zero]
  have hLmat_le : ‖L_mat‖ ≤ 1 := by
    rw [show L_mat = poissonFourierMatrix (modeWavevec (N := 6) L) 0 from rfl,
      poissonFourierMatrix_def, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l ↦ ?_
    by_cases hk : modeWavevec (N := 6) L l = 0
    · simp [poissonFourierEntry, hk]
    · have h1 : 1 ≤ ‖modeWavevec (N := 6) L l‖ := by
        have h := two_pi_div_le_norm_modeWavevec hL hk
        rwa [show 2 * Real.pi / L = 1 from div_self hL.ne'] at h
      exact (norm_poissonFourierEntry_le _ _).trans (inv_le_one_of_one_le₀ h1)
  have hP_le : ‖P‖ ≤ 2 * (Real.sqrt (L ^ 3))⁻¹ := by
    refine linfty_opNorm_le_of_row_sum_le P (by positivity) fun l ↦ ?_
    rw [Fin.sum_univ_two]
    have hb : ∀ j : Fin 2, ‖P l j‖ ≤ (Real.sqrt (L ^ 3))⁻¹ := fun j ↦ by
      rw [show P l j = nudftMatrix L S_k (modeWavevec L) x l j from rfl, norm_nudftMatrix_apply]
      exact mul_le_of_le_one_right (by positivity)
        (by simpa [S_k, Real.norm_eq_abs] using abs_bsplineFourierWeight_le_one 1 (L / 6) _)
    linarith [hb 0, hb 1]
  have hlhs_le : ‖L_mat‖ * ‖P - P_h‖ * (‖P‖ + ‖P_h‖) ≤ 3 * (L ^ 3)⁻¹ := by
    have hP_sub : P - P_h = (1 / 2 : ℂ) • P := by
      ext l j; simp only [P_h, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hP_sq : ‖P‖ ^ 2 ≤ 4 * (L ^ 3)⁻¹ :=
      (pow_le_pow_left₀ (norm_nonneg P) hP_le 2).trans_eq
        (by rw [mul_pow, inv_pow, Real.sq_sqrt hL3.le]; ring)
    rw [hP_sub, show P_h = (1 / 2 : ℂ) • P from rfl, norm_smul, hhalf]
    calc
      ‖L_mat‖ * (1 / 2 * ‖P‖) * (‖P‖ + 1 / 2 * ‖P‖) = ‖L_mat‖ * ((3 / 4) * ‖P‖ ^ 2) := by ring
      _ ≤ 1 * ((3 / 4) * (4 * (L ^ 3)⁻¹)) := by gcongr
      _ = 3 * (L ^ 3)⁻¹ := by ring
  let s : Mode3D 6 → ℝ := fun l ↦ bsplineFourierWeight 1 (L / 6) (modeWavevec L l)
  let w : Mode3D 6 → ℝ := fun l ↦
    if modeWavevec L l = 0 then 0 else (s l) ^ 2 * ((l 0 : ℕ) : ℝ) / ‖modeWavevec L l‖ ^ 2
  have hw_nonneg : ∀ l : Mode3D 6, 0 ≤ w l := fun l ↦ by
    simp only [w]; split_ifs with hk0
    · exact le_rfl
    · positivity
  have hQ_entry : ∀ j : Fin 2, (Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h) 0 j =
      (-Complex.I) * (((3 / 4) * (L ^ 3)⁻¹ * ∑ l : Mode3D 6, w l : ℝ) : ℂ) := fun j ↦ by
    have hM : Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h = (3 / 4 : ℂ) • (Pᴴ * L_mat * P) := by
      have hPh_q : P_hᴴ * L_mat * P_h = (1 / 4 : ℂ) • (Pᴴ * L_mat * P) := by
        simp only [P_h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
      rw [hPh_q]; ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hM, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply]
    have hsq_inv : (Real.sqrt (L ^ 3))⁻¹ * (Real.sqrt (L ^ 3))⁻¹ = (L ^ 3)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hL3.le]
    have hterm : ∀ l : Mode3D 6,
        Pᴴ 0 l * (L_mat * P) l j = (-Complex.I) * (((L ^ 3)⁻¹ * w l : ℝ) : ℂ) := fun l ↦ by
      rw [Matrix.conjTranspose_apply, show L_mat = Matrix.diagonal
        (fun m ↦ poissonFourierEntry (modeWavevec L m) 0) from rfl, Matrix.diagonal_mul]
      have hPl : ∀ r : Fin 2, P l r = (((Real.sqrt (L ^ 3))⁻¹ * s l : ℝ) : ℂ) := fun r ↦ by
        simp [P, S_k, s, x, nudftMatrix_apply]
      rw [hPl 0, hPl j, RCLike.star_def, Complex.conj_ofReal]
      simp only [w, poissonFourierEntry_def]; split_ifs with hk0
      · simp
      · have hnsq_ne : ((‖modeWavevec L l‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hk0)
        rw [hk_coord l 0]; push_cast [← hsq_inv]; field_simp [hnsq_ne]
    simp_rw [hterm, ← Finset.mul_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_sum, ← Finset.mul_sum]; ring
  have hrhs_ge : (3 / 2) * (L ^ 3)⁻¹ * (∑ l : Mode3D 6, w l) ≤
      ‖Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h‖ := by
    have hrow0 := row_sum_le_linfty_opNorm (Pᴴ * L_mat * P - P_hᴴ * L_mat * P_h) 0
    rw [Fin.sum_univ_two, hQ_entry 0, hQ_entry 1] at hrow0
    have hsum_nonneg : 0 ≤ (3 / 4) * (L ^ 3)⁻¹ * ∑ l : Mode3D 6, w l :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ hw_nonneg l)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hsum_nonneg] at hrow0; linarith
  let m1 : Mode3D 6 := ![1, 0, 0]; let m2 : Mode3D 6 := ![1, 1, 0]; let m3 : Mode3D 6 := ![1, 0, 1]
  let m4 : Mode3D 6 := ![2, 0, 0]; let m5 : Mode3D 6 := ![2, 1, 0]; let m6 : Mode3D 6 := ![2, 0, 1]
  have hsinc1 : (Real.sinc (1 * (L / 6) / 2)) ^ 2 = 9 / Real.pi ^ 2 := by
    rw [show 1 * (L / 6) / 2 = Real.pi / 6 by simp only [L]; ring,
      Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_six]; field_simp [Real.pi_ne_zero]; ring
  have hsinc2 : (Real.sinc (2 * (L / 6) / 2)) ^ 2 = 27 / (4 * Real.pi ^ 2) := by
    rw [show 2 * (L / 6) / 2 = Real.pi / 3 by simp only [L]; ring,
      Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_three, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]; field_simp [Real.pi_ne_zero]; ring
  have hsinc0 : (Real.sinc (0 * (L / 6) / 2)) ^ 2 = 1 := by simp
  have hw_eval : ∀ (a b c : Fin 6), (a : ℕ) ≠ 0 → w ![a, b, c] =
      ((Real.sinc (((a : ℕ) : ℝ) * (L / 6) / 2)) ^ 2 *
        (Real.sinc (((b : ℕ) : ℝ) * (L / 6) / 2)) ^ 2 *
        (Real.sinc (((c : ℕ) : ℝ) * (L / 6) / 2)) ^ 2) ^ 2 * ((a : ℕ) : ℝ) /
      (((a : ℕ) : ℝ) ^ 2 + ((b : ℕ) : ℝ) ^ 2 + ((c : ℕ) : ℝ) ^ 2) := fun a b c ha ↦ by
    have hk0 : modeWavevec L (![a, b, c] : Mode3D 6) ≠ 0 := by
      rw [ne_eq, modeWavevec_eq_zero_iff hL]; exact fun hall ↦ ha (hall 0)
    have hnsq : ‖modeWavevec L (![a, b, c] : Mode3D 6)‖ ^ 2 =
        ((a : ℕ) : ℝ) ^ 2 + ((b : ℕ) : ℝ) ^ 2 + ((c : ℕ) : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [hk_coord, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs]
    simp only [w, hk0, ↓reduceIte, hnsq, s, bsplineFourierWeight_def, Fin.prod_univ_three,
      hk_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  have hw1 : w m1 = 81 / Real.pi ^ 4 := by
    rw [hw_eval 1 0 0 (by decide)]; simp only [Fin.val_one, Fin.val_zero, Nat.cast_one,
      Nat.cast_zero, hsinc1, hsinc0]; field_simp [Real.pi_ne_zero]; ring
  have hw2 : w m2 = 6561 / (2 * Real.pi ^ 8) := by
    rw [hw_eval 1 1 0 (by decide)]; simp only [Fin.val_one, Fin.val_zero, Nat.cast_one,
      Nat.cast_zero, hsinc1, hsinc0]; field_simp [Real.pi_ne_zero]; ring
  have hw3 : w m3 = w m2 := by rw [hw_eval 1 0 1 (by decide), hw_eval 1 1 0 (by decide)]; ring
  have hw4 : w m4 = 729 / (32 * Real.pi ^ 4) := by
    rw [hw_eval 2 0 0 (by decide)]; simp only [Fin.val_two, Fin.val_zero, Nat.cast_ofNat,
      Nat.cast_zero, hsinc2, hsinc0]; field_simp [Real.pi_ne_zero]; ring
  have hw5 : w m5 = 59049 / (40 * Real.pi ^ 8) := by
    rw [hw_eval 2 1 0 (by decide)]; simp only [Fin.val_two, Fin.val_one, Fin.val_zero,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, hsinc2, hsinc1, hsinc0]; field_simp; ring
  have hw6 : w m6 = w m5 := by rw [hw_eval 2 0 1 (by decide), hw_eval 2 1 0 (by decide)]; ring
  have hne : ∀ {u v : Mode3D 6} (d : Fin 3), u d ≠ v d → u ≠ v := fun d h heq ↦ h (congrFun heq d)
  have hnodup : ([m1, m2, m3, m4, m5, m6] : List (Mode3D 6)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hne 1 (by decide), hne 2 (by decide), hne 0 (by decide), hne 0 (by decide),
      hne 0 (by decide)⟩, ⟨hne 1 (by decide), hne 0 (by decide), hne 0 (by decide),
      hne 0 (by decide)⟩, ⟨hne 0 (by decide), hne 0 (by decide), hne 0 (by decide)⟩,
      ⟨hne 1 (by decide), hne 2 (by decide)⟩, hne 1 (by decide)⟩
  have hsub_le : w m1 + w m2 + w m3 + w m4 + w m5 + w m6 ≤ ∑ l : Mode3D 6, w l := by
    let S6 : Finset (Mode3D 6) := ([m1, m2, m3, m4, m5, m6] : List (Mode3D 6)).toFinset
    have hS6_sum : ∑ l ∈ S6, w l = w m1 + w m2 + w m3 + w m4 + w m5 + w m6 := by
      rw [List.sum_toFinset _ hnodup]; simp [add_assoc]
    exact hS6_sum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S6)
      fun l _ _ ↦ hw_nonneg l
  have hsum_gt_two : 2 < ∑ l : Mode3D 6, w l := by
    have hpi4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 4 ≠ 0)
    have hpi8 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 8 ≠ 0)
    have hterm4 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3321 / 32) (by positivity) hpi4
    have hterm8 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 190269 / 20) (by positivity) hpi8
    have h6_eq : w m1 + w m2 + w m3 + w m4 + w m5 + w m6 =
        (3321 / 32 : ℝ) / Real.pi ^ 4 + (190269 / 20 : ℝ) / Real.pi ^ 8 := by
      rw [hw3, hw6, hw1, hw2, hw4, hw5]; ring
    linarith [show (2 : ℝ) < (3321 / 32) / (3.15 : ℝ) ^ 4 + (190269 / 20) / (3.15 : ℝ) ^ 8
      by norm_num]
  have hinv_pos : 0 < (L ^ 3)⁻¹ := inv_pos.mpr hL3
  exact hlhs_le.trans_lt ((by nlinarith : 3 * (L ^ 3)⁻¹ <
    (3 / 2) * (L ^ 3)⁻¹ * ∑ l : Mode3D 6, w l).trans_le hrhs_ge)

end LinftyCounterexample

end ParticleInFourier

end Papers.arxiv_2407_00485
