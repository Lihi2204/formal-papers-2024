module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Gunsaulus, Carl De Vries, William
   Brown, Youngro Lee, Madhusudan Vijayakumar, Ossama Abdelkhalik, "Sub-Optimal Fast Fourier
   Series Approximation for Initial Trajectory Design", arXiv:2401.16963,
   https://arxiv.org/abs/2401.16963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2: Finite Fourier Series Shape-Based Method

Formalization of Section 2 (Finite Fourier Series Shape-Based Method) of
Gunsaulus, De Vries, Brown, Lee, Vijayakumar, and Abdelkhalik,
"Sub-Optimal Fast Fourier Series Approximation for Initial Trajectory Design" (`arXiv:2401.16963`),
corresponding to `main.tex` (lines 43–74).

## Main declarations

- `ffsSeries`, `ffsDeriv1`, `ffsDeriv2`: finite Fourier series in time `t` on `[0, T]` with `N`
  harmonics, closed-form first and second derivatives, `ContDiff ℝ ⊤`, `HasDerivAt`, `deriv`,
  and `deriv^[2]` / `iteratedDeriv 2` identities.
- `FFSCoeffs`, `FFSTrajectory`: bundled harmonic coefficient containers with `ℝ`-module
  structure and coupled 2D polar trajectories `(r(t), θ(t))` with `rDot`, `rDDot`, `θDot`,
  `θDDot`.
- `ffsSeries_eq_zero_iff`, `FFSCoeffs.eval_inj`, `FFSTrajectory.shape_eq_iff`,
  `ffsBasisVec_linearIndependent`: linear independence of the Fourier basis for `T ≠ 0` and
  injectivity from Fourier coefficients to trajectory shapes.
- `ffsBasisVec`, `FFSCoeffs.toVec`, `ffsDesignMatrix`, `ffsSquareMatrix`,
  `ffsDesignMatrix_split_mulVec`, `ffsSquare_eq_mulVec_add`, `eq3_dim_iff`,
  `table2_orbit_raising_dim_mismatch`: matrix-vector discretization and boundary-elimination
  decomposition.
- `bcSolvedCoeffs`, `withLowHarmonics_boundary_iff`, `exists_ffsCoeffs_satisfying_boundary`,
  `exists_unique_ffsCoeffs_satisfying_boundary`, `table1_orbit_raising_witness`: constructive
  existence and uniqueness of `(a₁, a₂, b₁, b₂)` matching endpoint positions and velocities at
  `t = 0` and `t = T` for `n_r ≥ 2` and `T ≠ 0`.

## Source correspondence

- Radial finite Fourier series: `ffsSeries`, `FFSCoeffs.eval`,
  `FFSTrajectory.r`.
- Polar-angle finite Fourier series: `FFSTrajectory.θ`.
- Distinct coefficients yield distinct trajectory shapes (`main.tex` Section 2):
  `ffsSeries_eq_zero_iff`, `FFSCoeffs.eval_eq_iff`, `FFSTrajectory.shape_eq_iff`.
- Matrix-vector form after boundary-condition elimination (Eq. (3), `main.tex` Section 2):
  `ffsDesignMatrix_split_mulVec`, `ffsSquare_eq_mulVec_add`,
  `exists_ffsCoeffs_satisfying_boundary`.

## Formalization Notes

In `main.tex` (Section 2, Eq. (3)), the discretized representation
`r(t) = [A] * X + B` describes `A` as a square `(2 * n_r + 1) × (2 * n_r + 1)` matrix and `B`
as a `(2 * n_r + 1)`-row vector representing the boundary-solved coefficients. When the state is
discretized at `m` points (denoted `DP` in the paper, e.g. `DP = 160` with `n_r = 2` in Table 2,
where `2 * n_r + 1 = 5 ≠ 160`), the discretized state vector `tᵢ ↦ r(tᵢ)` has length `m`, `A` is
in general a rectangular `m × (2 * n_r + 1)` matrix (`ffsDesignMatrix`), and `B = A *ᵥ B_coeff`
is an `m`-row vector giving the contribution of the boundary-eliminated coefficients. The output
and matrix dimensions match `(2 * n_r + 1)` if and only if `m = 2 * n_r + 1` (`eq3_dim_iff`,
`table2_orbit_raising_dim_mismatch`).
-/

@[expose] public section

namespace Papers.arxiv_2401_16963

open scoped Matrix

/-! ### Finite Fourier Series and Derivatives -/

/-- Finite Fourier series with `N` harmonics on time scale `T`:
`a0 / 2 + ∑ n ∈ [1, N], (a n * cos (n * π * t / T) + b n * sin (n * π * t / T))`. -/
noncomputable def ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  a0 / 2 + ∑ n ∈ Finset.Icc 1 N,
    (a n * Real.cos ((n : ℝ) * Real.pi * t / T) +
     b n * Real.sin ((n : ℝ) * Real.pi * t / T))

/-- Defining formula for `ffsSeries`. -/
theorem ffsSeries_def (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries N T a0 a b t = a0 / 2 + ∑ n ∈ Finset.Icc 1 N,
      (a n * Real.cos ((n : ℝ) * Real.pi * t / T) +
       b n * Real.sin ((n : ℝ) * Real.pi * t / T)) := rfl

/-- With `0` harmonics, `ffsSeries` reduces to the constant term `a0 / 2`. -/
@[simp]
theorem ffsSeries_zero_terms (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries 0 T a0 a b t = a0 / 2 := by simp [ffsSeries]

/-- Adding one harmonic `N + 1` to `ffsSeries`. -/
theorem ffsSeries_succ (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries (N + 1) T a0 a b t = ffsSeries N T a0 a b t +
      (a (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * t / T) +
       b (N + 1) * Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by
  simp only [ffsSeries, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  ring

/-- Evaluation of `ffsSeries` at initial time `t = 0`. -/
@[simp]
theorem ffsSeries_at_zero (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) :
    ffsSeries N T a0 a b 0 = a0 / 2 + ∑ n ∈ Finset.Icc 1 N, a n := by simp [ffsSeries]

/-- Evaluation of `ffsSeries` at `t = T` (half-period of the fundamental mode) when `T ≠ 0`. -/
theorem ffsSeries_at_half_period (N : ℕ) {T : ℝ} (hT : T ≠ 0) (a0 : ℝ) (a b : ℕ → ℝ) :
    ffsSeries N T a0 a b T = a0 / 2 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * a n := by
  simp only [ffsSeries]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_div_cancel_right₀ ((n : ℝ) * Real.pi) hT, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

/-- Evaluation of `ffsSeries` at `t = 2 * T` equals the value at `t = 0` when `T ≠ 0`. -/
theorem ffsSeries_at_period (N : ℕ) {T : ℝ} (hT : T ≠ 0) (a0 : ℝ) (a b : ℕ → ℝ) :
    ffsSeries N T a0 a b (2 * T) = ffsSeries N T a0 a b 0 := by
  simp only [ffsSeries]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have harg : (n : ℝ) * Real.pi * (2 * T) / T = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp
  rw [harg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_mul]
  norm_num

/-- Negating `T` and the sine coefficients `b` leaves `ffsSeries` unchanged. -/
theorem ffsSeries_neg_period (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries N (-T) a0 a (fun n => -b n) t = ffsSeries N T a0 a b t := by
  simp only [ffsSeries, div_neg]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Real.cos_neg, Real.sin_neg]; ring

/-- `ffsSeries` with all coefficients zero vanishes identically. -/
@[simp]
theorem ffsSeries_zero (N : ℕ) (T t : ℝ) : ffsSeries N T 0 0 0 t = 0 := by simp [ffsSeries]

/-- Additivity of `ffsSeries` in its coefficients `(a0, a, b)`. -/
theorem ffsSeries_add (N : ℕ) (T a0₁ a0₂ : ℝ) (a₁ a₂ b₁ b₂ : ℕ → ℝ) (t : ℝ) :
    ffsSeries N T (a0₁ + a0₂) (a₁ + a₂) (b₁ + b₂) t =
      ffsSeries N T a0₁ a₁ b₁ t + ffsSeries N T a0₂ a₂ b₂ t := by
  simp only [ffsSeries, Pi.add_apply, add_div]
  have hs : ∑ n ∈ Finset.Icc 1 N,
      ((a₁ n + a₂ n) * Real.cos ((n : ℝ) * Real.pi * t / T) +
       (b₁ n + b₂ n) * Real.sin ((n : ℝ) * Real.pi * t / T)) =
      ∑ n ∈ Finset.Icc 1 N,
        ((a₁ n * Real.cos ((n : ℝ) * Real.pi * t / T) +
          b₁ n * Real.sin ((n : ℝ) * Real.pi * t / T)) +
         (a₂ n * Real.cos ((n : ℝ) * Real.pi * t / T) +
          b₂ n * Real.sin ((n : ℝ) * Real.pi * t / T))) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [hs, Finset.sum_add_distrib]; ring

/-- Scalar multiplication of coefficients scales `ffsSeries`. -/
theorem ffsSeries_smul (N : ℕ) (T c a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries N T (c * a0) (fun n => c * a n) (fun n => c * b n) t =
      c * ffsSeries N T a0 a b t := by
  simp only [ffsSeries, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun n _ => by ring

/-- Negation of coefficients negates `ffsSeries`. -/
theorem ffsSeries_neg (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsSeries N T (-a0) (-a) (-b) t = -ffsSeries N T a0 a b t := by
  simp only [ffsSeries, Pi.neg_apply, neg_div, neg_add, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun n _ => by ring

/-- Subtractivity of `ffsSeries` in its coefficients `(a0, a, b)`. -/
theorem ffsSeries_sub (N : ℕ) (T a0₁ a0₂ : ℝ) (a₁ a₂ b₁ b₂ : ℕ → ℝ) (t : ℝ) :
    ffsSeries N T (a0₁ - a0₂) (a₁ - a₂) (b₁ - b₂) t =
      ffsSeries N T a0₁ a₁ b₁ t - ffsSeries N T a0₂ a₂ b₂ t := by
  simp only [ffsSeries, Pi.sub_apply, sub_div]
  have hs : ∑ n ∈ Finset.Icc 1 N,
      ((a₁ n - a₂ n) * Real.cos ((n : ℝ) * Real.pi * t / T) +
       (b₁ n - b₂ n) * Real.sin ((n : ℝ) * Real.pi * t / T)) =
      ∑ n ∈ Finset.Icc 1 N,
        ((a₁ n * Real.cos ((n : ℝ) * Real.pi * t / T) +
          b₁ n * Real.sin ((n : ℝ) * Real.pi * t / T)) -
         (a₂ n * Real.cos ((n : ℝ) * Real.pi * t / T) +
          b₂ n * Real.sin ((n : ℝ) * Real.pi * t / T))) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [hs, Finset.sum_sub_distrib]; ring

/-- `ffsSeries` depends only on `a0` and `(a n, b n)` for `n ∈ Finset.Icc 1 N`. -/
theorem ffsSeries_congr {N : ℕ} {T a0₁ a0₂ : ℝ} {a₁ a₂ b₁ b₂ : ℕ → ℝ}
    (h0 : a0₁ = a0₂) (hab : ∀ n ∈ Finset.Icc 1 N, a₁ n = a₂ n ∧ b₁ n = b₂ n) (t : ℝ) :
    ffsSeries N T a0₁ a₁ b₁ t = ffsSeries N T a0₂ a₂ b₂ t := by
  simp only [ffsSeries, h0]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(hab n hn).1, (hab n hn).2]

/-- Closed-form first time derivative of `ffsSeries N T a0 a b`. -/
noncomputable def ffsDeriv1 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    ((n : ℝ) * Real.pi / T) *
      (b n * Real.cos ((n : ℝ) * Real.pi * t / T) -
       a n * Real.sin ((n : ℝ) * Real.pi * t / T))

theorem ffsDeriv1_def (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv1 N T a b t = ∑ n ∈ Finset.Icc 1 N,
      ((n : ℝ) * Real.pi / T) *
        (b n * Real.cos ((n : ℝ) * Real.pi * t / T) -
         a n * Real.sin ((n : ℝ) * Real.pi * t / T)) := rfl

theorem ffsDeriv1_eq_ffsSeries (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv1 N T a b t =
      ffsSeries N T 0
        (fun n => ((n : ℝ) * Real.pi / T) * b n)
        (fun n => -((n : ℝ) * Real.pi / T) * a n) t := by
  simp only [ffsDeriv1, ffsSeries, zero_div, zero_add]
  exact Finset.sum_congr rfl fun n _ => by ring

@[simp] theorem ffsDeriv1_zero_terms (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv1 0 T a b t = 0 := by simp [ffsDeriv1]

theorem ffsDeriv1_succ (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv1 (N + 1) T a b t = ffsDeriv1 N T a b t +
      (((N + 1 : ℕ) : ℝ) * Real.pi / T) *
        (b (N + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * Real.pi * t / T) -
         a (N + 1) * Real.sin (((N + 1 : ℕ) : ℝ) * Real.pi * t / T)) := by
  simp only [ffsDeriv1, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

@[simp] theorem ffsDeriv1_at_zero (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) :
    ffsDeriv1 N T a b 0 = ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) * Real.pi / T) * b n := by
  simp [ffsDeriv1]

theorem ffsDeriv1_at_half_period (N : ℕ) {T : ℝ} (hT : T ≠ 0) (a b : ℕ → ℝ) :
    ffsDeriv1 N T a b T =
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (((n : ℝ) * Real.pi / T) * b n) := by
  simp only [ffsDeriv1]; refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_div_cancel_right₀ ((n : ℝ) * Real.pi) hT, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

/-- Closed-form second time derivative of `ffsSeries N T a0 a b`. -/
noncomputable def ffsDeriv2 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    -(((n : ℝ) * Real.pi / T) ^ 2) *
      (a n * Real.cos ((n : ℝ) * Real.pi * t / T) +
       b n * Real.sin ((n : ℝ) * Real.pi * t / T))

theorem ffsDeriv2_def (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv2 N T a b t = ∑ n ∈ Finset.Icc 1 N,
      -(((n : ℝ) * Real.pi / T) ^ 2) *
        (a n * Real.cos ((n : ℝ) * Real.pi * t / T) +
         b n * Real.sin ((n : ℝ) * Real.pi * t / T)) := rfl

theorem ffsDeriv2_eq_ffsSeries (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv2 N T a b t =
      ffsSeries N T 0
        (fun n => -(((n : ℝ) * Real.pi / T) ^ 2) * a n)
        (fun n => -(((n : ℝ) * Real.pi / T) ^ 2) * b n) t := by
  simp only [ffsDeriv2, ffsSeries, zero_div, zero_add]
  exact Finset.sum_congr rfl fun n _ => by ring

@[simp] theorem ffsDeriv2_zero_terms (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    ffsDeriv2 0 T a b t = 0 := by simp [ffsDeriv2]

@[simp] theorem ffsDeriv2_at_zero (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) :
    ffsDeriv2 N T a b 0 =
      ∑ n ∈ Finset.Icc 1 N, -(((n : ℝ) * Real.pi / T) ^ 2) * a n := by simp [ffsDeriv2]

theorem ffsDeriv2_at_half_period (N : ℕ) {T : ℝ} (hT : T ≠ 0) (a b : ℕ → ℝ) :
    ffsDeriv2 N T a b T =
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (-(((n : ℝ) * Real.pi / T) ^ 2) * a n) := by
  simp only [ffsDeriv2]; refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_div_cancel_right₀ ((n : ℝ) * Real.pi) hT, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

theorem contDiff_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) :
    ContDiff ℝ ⊤ (ffsSeries N T a0 a b) := by
  unfold ffsSeries; refine contDiff_const.add (ContDiff.sum fun n _ => ?_)
  have harg : ContDiff ℝ ⊤ (fun t : ℝ => (n : ℝ) * Real.pi * t / T) :=
    (contDiff_const.mul contDiff_id).div_const T
  exact (contDiff_const.mul (Real.contDiff_cos.comp harg)).add
    (contDiff_const.mul (Real.contDiff_sin.comp harg))

theorem contDiff_ffsDeriv1 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) : ContDiff ℝ ⊤ (ffsDeriv1 N T a b) := by
  rw [funext (ffsDeriv1_eq_ffsSeries N T a b)]; exact contDiff_ffsSeries N T 0 _ _

theorem contDiff_ffsDeriv2 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) : ContDiff ℝ ⊤ (ffsDeriv2 N T a b) := by
  rw [funext (ffsDeriv2_eq_ffsSeries N T a b)]; exact contDiff_ffsSeries N T 0 _ _

private theorem hasDerivAt_ffsTerm (n : ℕ) (T an bn t : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        an * Real.cos ((n : ℝ) * Real.pi * s / T) +
        bn * Real.sin ((n : ℝ) * Real.pi * s / T))
      (((n : ℝ) * Real.pi / T) *
        (bn * Real.cos ((n : ℝ) * Real.pi * t / T) -
         an * Real.sin ((n : ℝ) * Real.pi * t / T))) t := by
  set ω : ℝ := (n : ℝ) * Real.pi / T
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hfun : (fun s : ℝ =>
      an * Real.cos ((n : ℝ) * Real.pi * s / T) +
      bn * Real.sin ((n : ℝ) * Real.pi * s / T)) =
      fun s : ℝ => an * Real.cos (ω * s) + bn * Real.sin (ω * s) := by
    ext s; have hs : (n : ℝ) * Real.pi * s / T = ω * s := by simp only [ω]; ring
    rw [hs]
  rw [hfun]
  have hc := ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul an
  have hs := ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul bn
  have hsum := hc.fun_add hs
  refine hsum.congr_deriv ?_
  have ht : (n : ℝ) * Real.pi * t / T = ω * t := by simp only [ω]; ring
  rw [ht]; ring

theorem hasDerivAt_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (ffsSeries N T a0 a b) (ffsDeriv1 N T a b t) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ n ∈ Finset.Icc 1 N,
        (a n * Real.cos ((n : ℝ) * Real.pi * s / T) +
         b n * Real.sin ((n : ℝ) * Real.pi * s / T)))
      (ffsDeriv1 N T a b t) t := by
    simpa [ffsDeriv1] using
      HasDerivAt.fun_sum (u := Finset.Icc 1 N)
        fun n _ => hasDerivAt_ffsTerm n T (a n) (b n) t
  have htot : HasDerivAt (ffsSeries N T a0 a b) (0 + ffsDeriv1 N T a b t) t :=
    (hasDerivAt_const t (a0 / 2)).fun_add hsum
  simpa only [zero_add] using htot

theorem deriv_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    deriv (ffsSeries N T a0 a b) t = ffsDeriv1 N T a b t :=
  (hasDerivAt_ffsSeries N T a0 a b t).deriv

theorem hasDerivAt_ffsDeriv1 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (ffsDeriv1 N T a b) (ffsDeriv2 N T a b t) t := by
  have h1 := funext (ffsDeriv1_eq_ffsSeries N T a b)
  have h2 : ffsDeriv2 N T a b t =
      ffsDeriv1 N T
        (fun n => ((n : ℝ) * Real.pi / T) * b n)
        (fun n => -((n : ℝ) * Real.pi / T) * a n) t := by
    simp only [ffsDeriv2, ffsDeriv1]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h1, h2]
  exact hasDerivAt_ffsSeries N T 0 _ _ t

theorem deriv_ffsDeriv1 (N : ℕ) (T : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    deriv (ffsDeriv1 N T a b) t = ffsDeriv2 N T a b t :=
  (hasDerivAt_ffsDeriv1 N T a b t).deriv

theorem deriv_two_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    (deriv^[2] (ffsSeries N T a0 a b)) t = ffsDeriv2 N T a b t := by
  change deriv (deriv (ffsSeries N T a0 a b)) t = ffsDeriv2 N T a b t
  rw [funext (deriv_ffsSeries N T a0 a b), deriv_ffsDeriv1]

theorem iteratedDeriv_two_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    iteratedDeriv 2 (ffsSeries N T a0 a b) t = ffsDeriv2 N T a b t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_ffsSeries N T a0 a b), deriv_ffsDeriv1]

/-! ### Bundled Coefficient and Trajectory Structures -/

/-- Bundled Fourier coefficients `(a0, a_1..a_N, b_1..b_N)` for a finite Fourier series with `N`
harmonics, where `i : Fin N` indexes harmonic `n = i.1 + 1`. -/
@[ext]
structure FFSCoeffs (N : ℕ) where
  /-- Zeroth-order (DC) coefficient `a₀`. -/
  a0 : ℝ
  /-- Cosine coefficients `a_1, ..., a_N` (`i` corresponds to `n = i.1 + 1`). -/
  a : Fin N → ℝ
  /-- Sine coefficients `b_1, ..., b_N` (`i` corresponds to `n = i.1 + 1`). -/
  b : Fin N → ℝ

namespace FFSCoeffs

variable {N : ℕ}

instance : Zero (FFSCoeffs N) := ⟨⟨0, 0, 0⟩⟩
instance : Add (FFSCoeffs N) := ⟨fun x y => ⟨x.a0 + y.a0, x.a + y.a, x.b + y.b⟩⟩
instance : Neg (FFSCoeffs N) := ⟨fun x => ⟨-x.a0, -x.a, -x.b⟩⟩
instance : Sub (FFSCoeffs N) := ⟨fun x y => ⟨x.a0 - y.a0, x.a - y.a, x.b - y.b⟩⟩
instance : SMul ℝ (FFSCoeffs N) :=
  ⟨fun c x => ⟨c * x.a0, fun i => c * x.a i, fun i => c * x.b i⟩⟩

@[simp] theorem zero_a0 : (0 : FFSCoeffs N).a0 = 0 := rfl
@[simp] theorem zero_a (i : Fin N) : (0 : FFSCoeffs N).a i = 0 := rfl
@[simp] theorem zero_b (i : Fin N) : (0 : FFSCoeffs N).b i = 0 := rfl
@[simp] theorem add_a0 (x y : FFSCoeffs N) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] theorem add_a (x y : FFSCoeffs N) (i : Fin N) : (x + y).a i = x.a i + y.a i := rfl
@[simp] theorem add_b (x y : FFSCoeffs N) (i : Fin N) : (x + y).b i = x.b i + y.b i := rfl
@[simp] theorem neg_a0 (x : FFSCoeffs N) : (-x).a0 = -x.a0 := rfl
@[simp] theorem neg_a (x : FFSCoeffs N) (i : Fin N) : (-x).a i = -x.a i := rfl
@[simp] theorem neg_b (x : FFSCoeffs N) (i : Fin N) : (-x).b i = -x.b i := rfl
@[simp] theorem sub_a0 (x y : FFSCoeffs N) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] theorem sub_a (x y : FFSCoeffs N) (i : Fin N) : (x - y).a i = x.a i - y.a i := rfl
@[simp] theorem sub_b (x y : FFSCoeffs N) (i : Fin N) : (x - y).b i = x.b i - y.b i := rfl
@[simp] theorem smul_a0 (c : ℝ) (x : FFSCoeffs N) : (c • x).a0 = c * x.a0 := rfl
@[simp] theorem smul_a (c : ℝ) (x : FFSCoeffs N) (i : Fin N) : (c • x).a i = c * x.a i := rfl
@[simp] theorem smul_b (c : ℝ) (x : FFSCoeffs N) (i : Fin N) : (c • x).b i = c * x.b i := rfl

instance : AddCommGroup (FFSCoeffs N) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ (FFSCoeffs N) where
  one_smul x := by ext <;> simp
  mul_smul c d x := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp [mul_add]
  add_smul c d x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Cosine coefficient sequence `ℕ → ℝ` extending `c.a` (zero outside `1 ≤ n ≤ N`). -/
def aSeq (c : FFSCoeffs N) (n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ N then c.a ⟨n - 1, by omega⟩ else 0

/-- Sine coefficient sequence `ℕ → ℝ` extending `c.b` (zero outside `1 ≤ n ≤ N`). -/
def bSeq (c : FFSCoeffs N) (n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ N then c.b ⟨n - 1, by omega⟩ else 0

@[simp]
theorem aSeq_apply_succ (c : FFSCoeffs N) (i : Fin N) : c.aSeq (i.1 + 1) = c.a i := by
  have h : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, by omega⟩
  simp [aSeq, h]

@[simp]
theorem bSeq_apply_succ (c : FFSCoeffs N) (i : Fin N) : c.bSeq (i.1 + 1) = c.b i := by
  have h : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, by omega⟩
  simp [bSeq, h]

/-- Construct `FFSCoeffs N` from `(a0, a, b)` sequences. -/
def ofSeq (N : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) : FFSCoeffs N where
  a0 := a0
  a i := a (i.1 + 1)
  b i := b (i.1 + 1)

@[simp] theorem ofSeq_a0 (N : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) : (ofSeq N a0 a b).a0 = a0 := rfl
@[simp] theorem ofSeq_a (N : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) (i : Fin N) :
    (ofSeq N a0 a b).a i = a (i.1 + 1) := rfl
@[simp] theorem ofSeq_b (N : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) (i : Fin N) :
    (ofSeq N a0 a b).b i = b (i.1 + 1) := rfl

/-- Evaluate the finite Fourier series represented by `c : FFSCoeffs N` at time `t` on period
scale `T`. -/
noncomputable def eval (c : FFSCoeffs N) (T t : ℝ) : ℝ :=
  c.a0 / 2 + ∑ i : Fin N,
    (c.a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
     c.b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T))

theorem eval_def (c : FFSCoeffs N) (T t : ℝ) :
    c.eval T t = c.a0 / 2 + ∑ i : Fin N,
      (c.a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
       c.b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T)) := rfl

private theorem sum_fin_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin N, f (i.1 + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  refine Finset.sum_bij (fun (i : Fin N) _ => i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; ext; omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hn.1⟩
  · intro _ _; rfl

theorem eval_eq_ffsSeries (c : FFSCoeffs N) (T t : ℝ) :
    c.eval T t = ffsSeries N T c.a0 c.aSeq c.bSeq t := by
  simp only [eval, ffsSeries]; congr 1; rw [← sum_fin_eq_sum_Icc N]
  exact Finset.sum_congr rfl fun i _ => by rw [aSeq_apply_succ, bSeq_apply_succ]

theorem ofSeq_eval_eq_ffsSeries (N : ℕ) (T a0 : ℝ) (a b : ℕ → ℝ) (t : ℝ) :
    (ofSeq N a0 a b).eval T t = ffsSeries N T a0 a b t := by
  simp only [eval, ofSeq, ffsSeries]; congr 1
  exact sum_fin_eq_sum_Icc N fun n =>
    a n * Real.cos ((n : ℝ) * Real.pi * t / T) + b n * Real.sin ((n : ℝ) * Real.pi * t / T)

/-- Closed-form first time derivative of `c.eval T`. -/
noncomputable def evalDeriv1 (c : FFSCoeffs N) (T t : ℝ) : ℝ :=
  ∑ i : Fin N,
    (((i.1 + 1 : ℕ) : ℝ) * Real.pi / T) *
      (c.b i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) -
       c.a i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T))

theorem evalDeriv1_eq_ffsDeriv1 (c : FFSCoeffs N) (T t : ℝ) :
    c.evalDeriv1 T t = ffsDeriv1 N T c.aSeq c.bSeq t := by
  simp only [evalDeriv1, ffsDeriv1]; rw [← sum_fin_eq_sum_Icc N]
  exact Finset.sum_congr rfl fun i _ => by rw [aSeq_apply_succ, bSeq_apply_succ]

/-- Closed-form second time derivative of `c.eval T`. -/
noncomputable def evalDeriv2 (c : FFSCoeffs N) (T t : ℝ) : ℝ :=
  ∑ i : Fin N,
    -((((i.1 + 1 : ℕ) : ℝ) * Real.pi / T) ^ 2) *
      (c.a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
       c.b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T))

theorem evalDeriv2_eq_ffsDeriv2 (c : FFSCoeffs N) (T t : ℝ) :
    c.evalDeriv2 T t = ffsDeriv2 N T c.aSeq c.bSeq t := by
  simp only [evalDeriv2, ffsDeriv2]; rw [← sum_fin_eq_sum_Icc N]
  exact Finset.sum_congr rfl fun i _ => by rw [aSeq_apply_succ, bSeq_apply_succ]

@[simp]
theorem eval_zero_coeff (T t : ℝ) : (0 : FFSCoeffs N).eval T t = 0 := by simp [eval]

theorem eval_add (x y : FFSCoeffs N) (T t : ℝ) :
    (x + y).eval T t = x.eval T t + y.eval T t := by
  simp only [eval, add_a0, add_a, add_b]
  have hs : ∑ i : Fin N,
      ((x.a i + y.a i) * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
       (x.b i + y.b i) * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T)) =
      (∑ i : Fin N, (x.a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
        x.b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T))) +
      (∑ i : Fin N, (y.a i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
        y.b i * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * t / T))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]; ring

theorem eval_smul (r : ℝ) (x : FFSCoeffs N) (T t : ℝ) :
    (r • x).eval T t = r * x.eval T t := by
  simp only [eval, smul_a0, smul_a, smul_b, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem eval_neg (x : FFSCoeffs N) (T t : ℝ) : (-x).eval T t = -x.eval T t := by
  have hneg : -x = (-1 : ℝ) • x := by ext <;> simp
  rw [hneg, eval_smul]; ring

theorem eval_sub (x y : FFSCoeffs N) (T t : ℝ) :
    (x - y).eval T t = x.eval T t - y.eval T t := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

@[simp]
theorem eval_at_zero (c : FFSCoeffs N) (T : ℝ) :
    c.eval T 0 = c.a0 / 2 + ∑ i : Fin N, c.a i := by simp [eval]

theorem eval_at_half_period (c : FFSCoeffs N) {T : ℝ} (hT : T ≠ 0) :
    c.eval T T = c.a0 / 2 + ∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) * c.a i := by
  rw [eval_eq_ffsSeries, ffsSeries_at_half_period N hT, ← sum_fin_eq_sum_Icc N]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [aSeq_apply_succ]

theorem contDiff_eval (c : FFSCoeffs N) (T : ℝ) : ContDiff ℝ ⊤ (c.eval T) := by
  rw [funext (c.eval_eq_ffsSeries T)]
  exact contDiff_ffsSeries N T c.a0 c.aSeq c.bSeq

theorem hasDerivAt_eval (c : FFSCoeffs N) (T t : ℝ) :
    HasDerivAt (c.eval T) (c.evalDeriv1 T t) t := by
  rw [funext (c.eval_eq_ffsSeries T), c.evalDeriv1_eq_ffsDeriv1 T t]
  exact hasDerivAt_ffsSeries N T c.a0 c.aSeq c.bSeq t

theorem deriv_eval (c : FFSCoeffs N) (T t : ℝ) : deriv (c.eval T) t = c.evalDeriv1 T t :=
  (c.hasDerivAt_eval T t).deriv

theorem hasDerivAt_evalDeriv1 (c : FFSCoeffs N) (T t : ℝ) :
    HasDerivAt (c.evalDeriv1 T) (c.evalDeriv2 T t) t := by
  rw [funext (c.evalDeriv1_eq_ffsDeriv1 T), c.evalDeriv2_eq_ffsDeriv2 T t]
  exact hasDerivAt_ffsDeriv1 N T c.aSeq c.bSeq t

theorem deriv_evalDeriv1 (c : FFSCoeffs N) (T t : ℝ) :
    deriv (c.evalDeriv1 T) t = c.evalDeriv2 T t :=
  (c.hasDerivAt_evalDeriv1 T t).deriv

theorem deriv_two_eval (c : FFSCoeffs N) (T t : ℝ) :
    (deriv^[2] (c.eval T)) t = c.evalDeriv2 T t := by
  change deriv (deriv (c.eval T)) t = c.evalDeriv2 T t
  rw [funext (c.deriv_eval T), c.deriv_evalDeriv1]

theorem iteratedDeriv_two_eval (c : FFSCoeffs N) (T t : ℝ) :
    iteratedDeriv 2 (c.eval T) t = c.evalDeriv2 T t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (c.deriv_eval T), c.deriv_evalDeriv1]

end FFSCoeffs

/-- Coupled 2D polar spacecraft trajectory `(r(t), θ(t))` parameterized by finite Fourier series
with `n_r` radial harmonics, `n_θ` angular harmonics, and time scale `T`. -/
@[ext]
structure FFSTrajectory (n_r n_θ : ℕ) where
  /-- Time of flight / half-period scale `T`. -/
  T : ℝ
  /-- Radial Fourier coefficients `(a0, a_1..a_{n_r}, b_1..b_{n_r})`. -/
  radial : FFSCoeffs n_r
  /-- Polar-angle Fourier coefficients `(c0, c_1..c_{n_θ}, d_1..d_{n_θ})`. -/
  angular : FFSCoeffs n_θ

namespace FFSTrajectory

variable {n_r n_θ : ℕ}

/-- Radial state approximation `r(t)` for an FFS trajectory. -/
noncomputable def r (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ := traj.radial.eval traj.T t
/-- Polar-angle state approximation `θ(t)` for an FFS trajectory. -/
noncomputable def θ (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ := traj.angular.eval traj.T t
/-- Closed-form radial velocity `r'(t)` for an FFS trajectory. -/
noncomputable def rDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ :=
  traj.radial.evalDeriv1 traj.T t
/-- Closed-form radial acceleration `r''(t)` for an FFS trajectory. -/
noncomputable def rDDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ :=
  traj.radial.evalDeriv2 traj.T t
/-- Closed-form angular rate `θ'(t)` for an FFS trajectory. -/
noncomputable def θDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ :=
  traj.angular.evalDeriv1 traj.T t
/-- Closed-form angular acceleration `θ''(t)` for an FFS trajectory. -/
noncomputable def θDDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) : ℝ :=
  traj.angular.evalDeriv2 traj.T t

theorem r_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.r t = traj.radial.eval traj.T t := rfl
theorem θ_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.θ t = traj.angular.eval traj.T t := rfl
theorem rDot_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.rDot t = traj.radial.evalDeriv1 traj.T t := rfl
theorem rDDot_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.rDDot t = traj.radial.evalDeriv2 traj.T t := rfl
theorem θDot_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.θDot t = traj.angular.evalDeriv1 traj.T t := rfl
theorem θDDot_def (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    traj.θDDot t = traj.angular.evalDeriv2 traj.T t := rfl

theorem contDiff_r (traj : FFSTrajectory n_r n_θ) : ContDiff ℝ ⊤ traj.r :=
  traj.radial.contDiff_eval traj.T
theorem contDiff_θ (traj : FFSTrajectory n_r n_θ) : ContDiff ℝ ⊤ traj.θ :=
  traj.angular.contDiff_eval traj.T
theorem hasDerivAt_r (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    HasDerivAt traj.r (traj.rDot t) t := traj.radial.hasDerivAt_eval traj.T t
theorem deriv_r (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    deriv traj.r t = traj.rDot t := traj.radial.deriv_eval traj.T t
theorem hasDerivAt_rDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    HasDerivAt traj.rDot (traj.rDDot t) t := traj.radial.hasDerivAt_evalDeriv1 traj.T t
theorem deriv_rDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    deriv traj.rDot t = traj.rDDot t := traj.radial.deriv_evalDeriv1 traj.T t
theorem deriv_two_r (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    (deriv^[2] traj.r) t = traj.rDDot t := traj.radial.deriv_two_eval traj.T t
theorem hasDerivAt_θ (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    HasDerivAt traj.θ (traj.θDot t) t := traj.angular.hasDerivAt_eval traj.T t
theorem deriv_θ (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    deriv traj.θ t = traj.θDot t := traj.angular.deriv_eval traj.T t
theorem hasDerivAt_θDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    HasDerivAt traj.θDot (traj.θDDot t) t := traj.angular.hasDerivAt_evalDeriv1 traj.T t
theorem deriv_θDot (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    deriv traj.θDot t = traj.θDDot t := traj.angular.deriv_evalDeriv1 traj.T t
theorem deriv_two_θ (traj : FFSTrajectory n_r n_θ) (t : ℝ) :
    (deriv^[2] traj.θ) t = traj.θDDot t := traj.angular.deriv_two_eval traj.T t

end FFSTrajectory

/-! ### Uniqueness of Trajectory Shapes and Linear Independence -/

private theorem complex_ffsTerm_eq_fourier {T : ℝ} (hT : 0 < T) (n : ℕ) (an bn t : ℝ) :
    ((an * Real.cos ((n : ℝ) * Real.pi * t / T) +
      bn * Real.sin ((n : ℝ) * Real.pi * t / T) : ℝ) : ℂ) =
      (((an : ℂ) - Complex.I * (bn : ℂ)) / 2) *
        fourier (T := 2 * T) (n : ℤ) (t : AddCircle (2 * T)) +
      (((an : ℂ) + Complex.I * (bn : ℂ)) / 2) *
        fourier (T := 2 * T) (-(n : ℤ)) (t : AddCircle (2 * T)) := by
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  set θ : ℂ := (((n : ℝ) * Real.pi * t / T : ℝ) : ℂ)
  have hpos : fourier (T := 2 * T) (n : ℤ) (t : AddCircle (2 * T)) =
      Complex.exp (θ * Complex.I) := by
    rw [fourier_coe_apply]; congr 1; simp only [θ]; push_cast; field_simp
  have hneg : fourier (T := 2 * T) (-(n : ℤ)) (t : AddCircle (2 * T)) =
      Complex.exp (-(θ * Complex.I)) := by
    rw [fourier_coe_apply]; congr 1; simp only [θ]; push_cast; field_simp
  rw [hpos, hneg]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hneg_mul : -(((n : ℂ) * ↑Real.pi * ↑t / ↑T) * Complex.I) =
      -((n : ℂ) * ↑Real.pi * ↑t / ↑T) * Complex.I := by ring
  rw [← hneg_mul]
  ring

/-- A finite Fourier series with `0 < T` vanishes identically iff `a0 = 0` and `a n = b n = 0`
for all `1 ≤ n ≤ N`. -/
theorem ffsSeries_eq_zero_iff_of_pos {N : ℕ} {T : ℝ} (hT : 0 < T) {a0 : ℝ} {a b : ℕ → ℝ} :
    ffsSeries N T a0 a b = 0 ↔
      a0 = 0 ∧ ∀ n ∈ Finset.Icc 1 N, a n = 0 ∧ b n = 0 := by
  constructor
  · intro hzero
    have : Fact (0 < 2 * T) := ⟨by positivity⟩
    let c0 : AddCircle (2 * T) → ℂ := fun x => ((a0 / 2 : ℝ) : ℂ) • fourier 0 x
    let g1 : ℕ → AddCircle (2 * T) → ℂ := fun n x =>
      (((a n : ℂ) - Complex.I * (b n : ℂ)) / 2) • fourier (T := 2 * T) (n : ℤ) x
    let g2 : ℕ → AddCircle (2 * T) → ℂ := fun n x =>
      (((a n : ℂ) + Complex.I * (b n : ℂ)) / 2) • fourier (T := 2 * T) (-(n : ℤ)) x
    let g : ℕ → AddCircle (2 * T) → ℂ := fun n => g1 n + g2 n
    let f : AddCircle (2 * T) → ℂ := c0 + ∑ n ∈ Finset.Icc 1 N, g n
    have hf_eval : ∀ t : ℝ, f (t : AddCircle (2 * T)) = ((ffsSeries N T a0 a b t : ℝ) : ℂ) := by
      intro t
      rw [ffsSeries, Complex.ofReal_add, Complex.ofReal_sum]
      simp only [f, c0, g, g1, g2, Pi.add_apply, Finset.sum_apply, smul_eq_mul, fourier_zero,
        mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      congr 1
      exact Finset.sum_congr rfl fun n _ => (complex_ffsTerm_eq_fourier hT n (a n) (b n) t).symm
    have hf_zero : f = 0 := by
      ext x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [hf_eval t]
      have ht := congrFun hzero t
      simp only [Pi.zero_apply] at ht
      simp [ht]
    have hcoeff_zero : ∀ m : ℤ, fourierCoeff (T := 2 * T) f m = 0 := fun m => by
      rw [hf_zero]; simp [fourierCoeff]
    have hInt : ∀ (k : ℤ) (w : ℂ),
        MeasureTheory.Integrable (fun x : AddCircle (2 * T) => w • fourier k x)
          (AddCircle.haarAddCircle (T := 2 * T)) := fun k w =>
      ((map_continuous (fourier (T := 2 * T) k)).const_smul
        w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfc : ∀ (k : ℤ) (w : ℂ) (m : ℤ),
        fourierCoeff (T := 2 * T) (fun x => w • fourier k x) m =
          w * (Pi.single k (1 : ℂ) : ℤ → ℂ) m := by
      intro k w m
      change fourierCoeff (T := 2 * T) (w • (fourier k : AddCircle (2 * T) → ℂ)) m = _
      rw [fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul]
    have hg_int : ∀ n ∈ Finset.Icc 1 N,
        MeasureTheory.Integrable (g n) (AddCircle.haarAddCircle (T := 2 * T)) := fun n _ =>
      (hInt (n : ℤ) _).add (hInt (-(n : ℤ)) _)
    have hcoeff_calc : ∀ m : ℤ,
        fourierCoeff (T := 2 * T) f m =
          ((a0 / 2 : ℝ) : ℂ) * (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) m +
          ∑ n ∈ Finset.Icc 1 N,
            ((((a n : ℂ) - Complex.I * (b n : ℂ)) / 2) *
               (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) m +
             (((a n : ℂ) + Complex.I * (b n : ℂ)) / 2) *
               (Pi.single (-(n : ℤ)) (1 : ℂ) : ℤ → ℂ) m) := by
      intro m
      change fourierCoeff (T := 2 * T) (c0 + ∑ n ∈ Finset.Icc 1 N, g n) m = _
      rw [fourierCoeff.add (hInt 0 _) (MeasureTheory.integrable_finsetSum' _ hg_int),
        Pi.add_apply, fourierCoeff.sum (Finset.Icc 1 N) g hg_int, Finset.sum_apply, hfc 0 _ m]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      change fourierCoeff (T := 2 * T) (g1 n + g2 n) m = _
      rw [fourierCoeff.add (hInt (n : ℤ) _) (hInt (-(n : ℤ)) _), Pi.add_apply,
        hfc (n : ℤ) _ m, hfc (-(n : ℤ)) _ m]
    have ha0 : a0 = 0 := by
      have h0 := hcoeff_calc 0
      rw [hcoeff_zero 0] at h0
      have hsum0 : ∑ n ∈ Finset.Icc 1 N,
          ((((a n : ℂ) - Complex.I * (b n : ℂ)) / 2) *
             (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) 0 +
           (((a n : ℂ) + Complex.I * (b n : ℂ)) / 2) *
             (Pi.single (-(n : ℤ)) (1 : ℂ) : ℤ → ℂ) 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          simp only [Finset.mem_Icc] at hn
          rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]; ring
      rw [hsum0, add_zero, Pi.single_eq_same, mul_one] at h0
      have hre := congrArg Complex.re h0
      simp only [Complex.zero_re, Complex.ofReal_re] at hre; linarith
    refine ⟨ha0, fun k hk => ?_⟩
    simp only [Finset.mem_Icc] at hk
    have hk_eq := hcoeff_calc (k : ℤ)
    rw [hcoeff_zero (k : ℤ), Pi.single_eq_of_ne (by omega), mul_zero, zero_add] at hk_eq
    have hsumk : ∑ n ∈ Finset.Icc 1 N,
        ((((a n : ℂ) - Complex.I * (b n : ℂ)) / 2) *
           (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ) +
         (((a n : ℂ) + Complex.I * (b n : ℂ)) / 2) *
           (Pi.single (-(n : ℤ)) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
        ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 := by
      have hsingle : ∀ n ∈ Finset.Icc 1 N,
          (((a n : ℂ) - Complex.I * (b n : ℂ)) / 2) *
            (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ) +
          (((a n : ℂ) + Complex.I * (b n : ℂ)) / 2) *
            (Pi.single (-(n : ℤ)) (1 : ℂ) : ℤ → ℂ) (k : ℤ) =
          if n = k then ((a k : ℂ) - Complex.I * (b k : ℂ)) / 2 else 0 := fun n hn => by
        simp only [Finset.mem_Icc] at hn
        have hne : -(n : ℤ) ≠ (k : ℤ) := by omega
        rw [Pi.single_eq_of_ne hne.symm, mul_zero, add_zero]
        by_cases hnk : n = k
        · subst hnk; simp [Pi.single_eq_same]
        · have hne2 : (n : ℤ) ≠ (k : ℤ) := by omega
          rw [ite_eq_right hnk, Pi.single_eq_of_ne hne2.symm, mul_zero]
      rw [Finset.sum_congr rfl hsingle]; simp [Finset.mem_Icc, hk]
    rw [hsumk] at hk_eq
    have hre := congrArg Complex.re hk_eq; have him := congrArg Complex.im hk_eq
    simp only [Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
    constructor <;> linarith
  · rintro ⟨rfl, hab⟩
    ext t
    rw [Pi.zero_apply, ffsSeries_congr rfl hab t]
    change ffsSeries N T 0 0 0 t = 0
    exact ffsSeries_zero N T t

/-- A finite Fourier series with `T ≠ 0` vanishes identically iff `a0 = 0` and `a n = b n = 0`
for all `1 ≤ n ≤ N`. -/
theorem ffsSeries_eq_zero_iff {N : ℕ} {T : ℝ} (hT : T ≠ 0) {a0 : ℝ} {a b : ℕ → ℝ} :
    ffsSeries N T a0 a b = 0 ↔
      a0 = 0 ∧ ∀ n ∈ Finset.Icc 1 N, a n = 0 ∧ b n = 0 := by
  rcases lt_trichotomy T 0 with hneg | rfl | hpos
  · have hfun : ffsSeries N T a0 a b = ffsSeries N (-T) a0 a (fun n => -b n) :=
      funext fun t => (ffsSeries_neg_period N T a0 a b t).symm
    rw [hfun, ffsSeries_eq_zero_iff_of_pos (neg_pos.2 hneg)]
    exact and_congr_right fun _ => forall₂_congr fun n _ => by simp
  · exact (hT rfl).elim
  · exact ffsSeries_eq_zero_iff_of_pos hpos

namespace FFSCoeffs

variable {N : ℕ}

theorem eval_eq_zero_iff {T : ℝ} (hT : T ≠ 0) (c : FFSCoeffs N) :
    c.eval T = 0 ↔ c = 0 := by
  constructor
  · intro h
    have hf : ffsSeries N T c.a0 c.aSeq c.bSeq = 0 := by
      ext t; rw [← c.eval_eq_ffsSeries T t, h, Pi.zero_apply]
    obtain ⟨h0, hab⟩ := (ffsSeries_eq_zero_iff hT).1 hf
    ext i
    · exact h0
    · simpa [aSeq_apply_succ] using (hab (i.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
    · simpa [bSeq_apply_succ] using (hab (i.1 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2
  · rintro rfl; ext t; exact eval_zero_coeff T t

/-- Different choices of Fourier coefficients produce different trajectories (`c ↦ c.eval T` is
injective for `T ≠ 0`). -/
theorem eval_inj {T : ℝ} (hT : T ≠ 0) :
    Function.Injective (fun c : FFSCoeffs N => c.eval T) := by
  intro c₁ c₂ h
  dsimp only at h
  have hdiff : (c₁ - c₂).eval T = 0 := by
    ext t; rw [eval_sub, congrFun h t, sub_self, Pi.zero_apply]
  exact sub_eq_zero.1 ((eval_eq_zero_iff hT (c₁ - c₂)).1 hdiff)

theorem eval_eq_iff {T : ℝ} (hT : T ≠ 0) (c₁ c₂ : FFSCoeffs N) :
    c₁.eval T = c₂.eval T ↔ c₁ = c₂ :=
  (eval_inj hT).eq_iff

end FFSCoeffs

namespace FFSTrajectory

/-- Two FFS trajectories with the same nonzero time scale `T ≠ 0` have identical `(r, θ)` shapes
only when their coefficient tuples coincide. -/
theorem shape_inj {n_r n_θ : ℕ} {traj₁ traj₂ : FFSTrajectory n_r n_θ}
    (hT : traj₁.T ≠ 0) (hTeq : traj₁.T = traj₂.T)
    (hr : traj₁.r = traj₂.r) (hθ : traj₁.θ = traj₂.θ) : traj₁ = traj₂ := by
  refine FFSTrajectory.ext hTeq ?_ ?_
  · have hrc : traj₁.radial.eval traj₁.T = traj₂.radial.eval traj₁.T := by
      ext t; simpa [r, hTeq] using congrFun hr t
    exact FFSCoeffs.eval_inj hT hrc
  · have hθc : traj₁.angular.eval traj₁.T = traj₂.angular.eval traj₁.T := by
      ext t; simpa [θ, hTeq] using congrFun hθ t
    exact FFSCoeffs.eval_inj hT hθc

theorem shape_eq_iff {n_r n_θ : ℕ} {traj₁ traj₂ : FFSTrajectory n_r n_θ}
    (hT : traj₁.T ≠ 0) (hTeq : traj₁.T = traj₂.T) :
    traj₁ = traj₂ ↔ traj₁.r = traj₂.r ∧ traj₁.θ = traj₂.θ :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hθ⟩ => shape_inj hT hTeq hr hθ⟩

end FFSTrajectory

/-! ### Basis Vector, Matrix-Vector Reduction (Eq. (3)), and Dimensions -/

/-- The `(2 * N + 1)`-dimensional Fourier basis row vector at time `t` on period scale `T`:
`0 ↦ 1 / 2`, `2 * k + 1 ↦ cos ((k + 1) π t / T)`, `2 * k + 2 ↦ sin ((k + 1) π t / T)`. -/
noncomputable def ffsBasisVec (N : ℕ) (T t : ℝ) (j : Fin (2 * N + 1)) : ℝ :=
  if j.1 = 0 then 1 / 2
  else if j.1 % 2 = 1 then
    Real.cos ((((j.1 - 1) / 2 + 1 : ℕ) : ℝ) * Real.pi * t / T)
  else
    Real.sin ((((j.1 - 2) / 2 + 1 : ℕ) : ℝ) * Real.pi * t / T)

@[simp]
theorem ffsBasisVec_zero (N : ℕ) (T t : ℝ) : ffsBasisVec N T t 0 = 1 / 2 := by simp [ffsBasisVec]

@[simp]
theorem ffsBasisVec_odd (N : ℕ) (T t : ℝ) (k : Fin N) :
    ffsBasisVec N T t ⟨2 * k.1 + 1, by omega⟩ =
      Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) := by
  simp only [ffsBasisVec]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have h3 : (2 * k.1 + 1 - 1) / 2 = k.1 := by omega
  rw [h3]

@[simp]
theorem ffsBasisVec_even (N : ℕ) (T t : ℝ) (k : Fin N) :
    ffsBasisVec N T t ⟨2 * k.1 + 2, by omega⟩ =
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) := by
  simp only [ffsBasisVec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h3 : (2 * k.1 + 2 - 2) / 2 = k.1 := by omega
  rw [h3]

private theorem sum_fin_two_mul (N : ℕ) (h : Fin (2 * N) → ℝ) :
    ∑ j : Fin (2 * N), h j =
      ∑ k : Fin N, (h ⟨2 * k.1, by omega⟩ + h ⟨2 * k.1 + 1, by omega⟩) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ j : Fin (2 * N + 2), h j =
        (∑ j : Fin (2 * N), h ⟨j.1, by omega⟩) + h ⟨2 * N, by omega⟩ + h ⟨2 * N + 1, by omega⟩ := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    have hfinN : ∑ k : Fin (N + 1), (h ⟨2 * k.1, by omega⟩ + h ⟨2 * k.1 + 1, by omega⟩) =
        (∑ k : Fin N, (h ⟨2 * k.1, by omega⟩ + h ⟨2 * k.1 + 1, by omega⟩)) +
          (h ⟨2 * N, by omega⟩ + h ⟨2 * N + 1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    change ∑ j : Fin (2 * N + 2), h j = _
    rw [hsplit, ih (fun j => h ⟨j.1, by omega⟩), hfinN]; ring

private theorem sum_fin_two_mul_add_one (N : ℕ) (g : Fin (2 * N + 1) → ℝ) :
    ∑ j : Fin (2 * N + 1), g j =
      g 0 + ∑ k : Fin N, (g ⟨2 * k.1 + 1, by omega⟩ + g ⟨2 * k.1 + 2, by omega⟩) := by
  rw [Fin.sum_univ_succ, sum_fin_two_mul]; rfl

namespace FFSCoeffs

/-- Linear equivalence between `FFSCoeffs N` and coordinate vectors `Fin (2 * N + 1) → ℝ`. -/
def toVec {N : ℕ} : FFSCoeffs N ≃ₗ[ℝ] (Fin (2 * N + 1) → ℝ) where
  toFun c j :=
    if hj0 : j.1 = 0 then c.a0
    else if hjodd : j.1 % 2 = 1 then c.a ⟨(j.1 - 1) / 2, by omega⟩
    else c.b ⟨(j.1 - 2) / 2, by omega⟩
  invFun v := ⟨v 0, fun k => v ⟨2 * k.1 + 1, by omega⟩, fun k => v ⟨2 * k.1 + 2, by omega⟩⟩
  left_inv c := by
    ext k
    · simp
    · dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg c.a (Fin.ext (by dsimp; omega))
    · dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg c.b (Fin.ext (by dsimp; omega))
  right_inv v := by
    ext j; dsimp only
    split_ifs with hj0 hjodd <;> exact congrArg v (Fin.ext (by dsimp; omega))
  map_add' x y := by
    ext j; simp only [Pi.add_apply]
    by_cases hj0 : j.1 = 0
    · simp only [dite_eq_left hj0, add_a0]
    · by_cases hjodd : j.1 % 2 = 1
      · simp only [dite_eq_right hj0, dite_eq_left hjodd, add_a]
      · simp only [dite_eq_right hj0, dite_eq_right hjodd, add_b]
  map_smul' r x := by
    ext j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj0 : j.1 = 0
    · simp only [dite_eq_left hj0, smul_a0]
    · by_cases hjodd : j.1 % 2 = 1
      · simp only [dite_eq_right hj0, dite_eq_left hjodd, smul_a]
      · simp only [dite_eq_right hj0, dite_eq_right hjodd, smul_b]

@[simp]
theorem toVec_zero_idx {N : ℕ} (c : FFSCoeffs N) : toVec c 0 = c.a0 := by simp [toVec]

@[simp]
theorem toVec_odd_idx {N : ℕ} (c : FFSCoeffs N) (k : Fin N) :
    toVec c ⟨2 * k.1 + 1, by omega⟩ = c.a k := by
  have h1 : 2 * k.1 + 1 ≠ 0 := by omega
  have h2 : (2 * k.1 + 1) % 2 = 1 := by omega
  dsimp only [toVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right h1, dite_eq_left h2]
  exact congrArg c.a (Fin.ext (by dsimp; omega))

@[simp]
theorem toVec_even_idx {N : ℕ} (c : FFSCoeffs N) (k : Fin N) :
    toVec c ⟨2 * k.1 + 2, by omega⟩ = c.b k := by
  have h1 : 2 * k.1 + 2 ≠ 0 := by omega
  have h2 : (2 * k.1 + 2) % 2 ≠ 1 := by omega
  dsimp only [toVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right h1, dite_eq_right h2]
  exact congrArg c.b (Fin.ext (by dsimp; omega))

@[simp]
theorem symm_toVec_a0 {N : ℕ} (v : Fin (2 * N + 1) → ℝ) : (toVec.symm v).a0 = v 0 := rfl

@[simp]
theorem symm_toVec_a {N : ℕ} (v : Fin (2 * N + 1) → ℝ) (k : Fin N) :
    (toVec.symm v).a k = v ⟨2 * k.1 + 1, by omega⟩ := rfl

@[simp]
theorem symm_toVec_b {N : ℕ} (v : Fin (2 * N + 1) → ℝ) (k : Fin N) :
    (toVec.symm v).b k = v ⟨2 * k.1 + 2, by omega⟩ := rfl

/-- The Fourier coefficient space `FFSCoeffs N` has exact real dimension `2 * N + 1`. -/
theorem finrank_eq (N : ℕ) : Module.finrank ℝ (FFSCoeffs N) = 2 * N + 1 := by
  rw [(toVec (N := N)).finrank_eq, Module.finrank_fin_fun]

/-- Evaluating an FFS equals the dot product of `ffsBasisVec` with the coefficient vector. -/
theorem eval_eq_dotProduct {N : ℕ} (c : FFSCoeffs N) (T t : ℝ) :
    c.eval T t = dotProduct (ffsBasisVec N T t) (toVec c) := by
  simp only [dotProduct, sum_fin_two_mul_add_one, ffsBasisVec_zero, toVec_zero_idx,
    ffsBasisVec_odd, toVec_odd_idx, ffsBasisVec_even, toVec_even_idx, eval]
  have hs : ∑ k : Fin N,
      (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) * c.a k +
       Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) * c.b k) =
      ∑ k : Fin N,
        (c.a k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T) +
         c.b k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * t / T)) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hs]; ring

end FFSCoeffs

/-- The `2 * N + 1` basis functions `t ↦ ffsBasisVec N T t j` are linearly independent over `ℝ`
whenever `T ≠ 0`. -/
theorem ffsBasisVec_linearIndependent (N : ℕ) {T : ℝ} (hT : T ≠ 0) :
    LinearIndependent ℝ (fun j : Fin (2 * N + 1) => fun t : ℝ => ffsBasisVec N T t j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let c : FFSCoeffs N := FFSCoeffs.toVec.symm g
  have hc_eval : c.eval T = 0 := by
    ext t
    have hdot : c.eval T t = dotProduct (ffsBasisVec N T t) g := by
      simpa [c] using c.eval_eq_dotProduct T t
    have hsum := congrFun hg t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [hdot, dotProduct]
    calc ∑ i : Fin (2 * N + 1), ffsBasisVec N T t i * g i
        = ∑ i : Fin (2 * N + 1), g i * ffsBasisVec N T t i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 0 := hsum
  have hc0 : c = 0 := (FFSCoeffs.eval_eq_zero_iff hT c).1 hc_eval
  have hg0 : g = 0 := by simpa [c] using congrArg FFSCoeffs.toVec hc0
  simp [hg0]

/-- Rectangular `m × (2 * N + 1)` trigonometric design matrix formed by evaluating `ffsBasisVec`
at `m` discrete time nodes `nodes : Fin m → ℝ`. -/
noncomputable def ffsDesignMatrix (N : ℕ) (T : ℝ) {m : ℕ} (nodes : Fin m → ℝ) :
    Matrix (Fin m) (Fin (2 * N + 1)) ℝ :=
  fun i j => ffsBasisVec N T (nodes i) j

theorem ffsDesignMatrix_apply (N : ℕ) (T : ℝ) {m : ℕ} (nodes : Fin m → ℝ)
    (i : Fin m) (j : Fin (2 * N + 1)) :
    ffsDesignMatrix N T nodes i j = ffsBasisVec N T (nodes i) j := rfl

/-- Multiplying the design matrix by `FFSCoeffs.toVec c` gives the vector of FFS evaluations at
the discretization nodes. -/
theorem ffsDesignMatrix_mulVec {N m : ℕ} (c : FFSCoeffs N) (T : ℝ) (nodes : Fin m → ℝ) :
    ffsDesignMatrix N T nodes *ᵥ FFSCoeffs.toVec c = fun i => c.eval T (nodes i) := by
  ext i
  rw [Matrix.mulVec, c.eval_eq_dotProduct T (nodes i)]
  rfl

/-- Unknown/free coefficient vector obtained by zeroing out the boundary-determined slots
`bcIdx`. -/
def freeCoeffVec {N : ℕ} (bcIdx : Finset (Fin (2 * N + 1)))
    (v : Fin (2 * N + 1) → ℝ) : Fin (2 * N + 1) → ℝ :=
  fun j => if j ∈ bcIdx then 0 else v j

/-- Boundary-determined coefficient vector supported on `bcIdx`. -/
def bcCoeffVec {N : ℕ} (bcIdx : Finset (Fin (2 * N + 1)))
    (v : Fin (2 * N + 1) → ℝ) : Fin (2 * N + 1) → ℝ :=
  fun j => if j ∈ bcIdx then v j else 0

theorem freeCoeffVec_mem_eq_zero {N : ℕ} (bcIdx : Finset (Fin (2 * N + 1)))
    (v : Fin (2 * N + 1) → ℝ) {j : Fin (2 * N + 1)} (hj : j ∈ bcIdx) :
    freeCoeffVec bcIdx v j = 0 := by simp [freeCoeffVec, hj]

theorem bcCoeffVec_notMem_eq_zero {N : ℕ} (bcIdx : Finset (Fin (2 * N + 1)))
    (v : Fin (2 * N + 1) → ℝ) {j : Fin (2 * N + 1)} (hj : j ∉ bcIdx) :
    bcCoeffVec bcIdx v j = 0 := by simp [bcCoeffVec, hj]

theorem freeCoeffVec_add_bcCoeffVec {N : ℕ} (bcIdx : Finset (Fin (2 * N + 1)))
    (v : Fin (2 * N + 1) → ℝ) :
    freeCoeffVec bcIdx v + bcCoeffVec bcIdx v = v := by
  ext j; simp only [Pi.add_apply, freeCoeffVec, bcCoeffVec]; split_ifs <;> ring

/-- General `m`-point matrix-vector decomposition `r(nodes) = [A] * X + B` after separating the
unknown coefficients `X` from the boundary-determined coefficients `B_coeff`, where
`B = A *ᵥ B_coeff`. -/
theorem ffsDesignMatrix_split_mulVec {N m : ℕ} (c : FFSCoeffs N) (T : ℝ)
    (nodes : Fin m → ℝ) (bcIdx : Finset (Fin (2 * N + 1))) :
    (fun i => c.eval T (nodes i)) =
      ffsDesignMatrix N T nodes *ᵥ freeCoeffVec bcIdx (FFSCoeffs.toVec c) +
      ffsDesignMatrix N T nodes *ᵥ bcCoeffVec bcIdx (FFSCoeffs.toVec c) := by
  rw [← ffsDesignMatrix_mulVec c T nodes, ← Matrix.mulVec_add, freeCoeffVec_add_bcCoeffVec]

/-- Square `(2 * n_r + 1) × (2 * n_r + 1)` design matrix obtained when `m = 2 * n_r + 1`. -/
noncomputable def ffsSquareMatrix (n_r : ℕ) (T : ℝ) (nodes : Fin (2 * n_r + 1) → ℝ) :
    Matrix (Fin (2 * n_r + 1)) (Fin (2 * n_r + 1)) ℝ :=
  ffsDesignMatrix n_r T nodes

/-- Exact square `(2 * n_r + 1) × (2 * n_r + 1)` reduction `r(nodes) = [A] * X + B` at
`m = 2 * n_r + 1` nodes. -/
theorem ffsSquare_eq_mulVec_add {n_r : ℕ} (c : FFSCoeffs n_r) (T : ℝ)
    (nodes : Fin (2 * n_r + 1) → ℝ) (bcIdx : Finset (Fin (2 * n_r + 1))) :
    let A := ffsSquareMatrix n_r T nodes
    let X := freeCoeffVec bcIdx (FFSCoeffs.toVec c)
    let B := A *ᵥ bcCoeffVec bcIdx (FFSCoeffs.toVec c)
    (fun i => c.eval T (nodes i)) = A *ᵥ X + B :=
  ffsDesignMatrix_split_mulVec c T nodes bcIdx

/-- Dimension compatibility for Eq. (3): `finrank ℝ (Fin m → ℝ) = finrank ℝ (Fin (2*n_r+1) → ℝ)`
iff `m = 2 * n_r + 1`. -/
theorem eq3_dim_iff (m n_r : ℕ) :
    Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin (2 * n_r + 1) → ℝ) ↔
      m = 2 * n_r + 1 := by
  simp only [Module.finrank_fin_fun]

/-- Linear-equivalence form of Eq. (3) dimension compatibility. -/
theorem eq3_linearEquiv_iff (m n_r : ℕ) :
    Nonempty ((Fin m → ℝ) ≃ₗ[ℝ] (Fin (2 * n_r + 1) → ℝ)) ↔ m = 2 * n_r + 1 := by
  constructor
  · rintro ⟨e⟩; simpa only [Module.finrank_fin_fun] using e.finrank_eq
  · rintro rfl; exact ⟨LinearEquiv.refl ℝ _⟩

/-- Discrepancy witness for Table 2 (`DP = 160`, `n_r = 2`): the discretized radial state at
`160` nodes lies in a `160`-dimensional space via the rectangular `160 × 5` matrix
`ffsDesignMatrix 2 T nodes`, whereas a `(2 * 2 + 1) × (2 * 2 + 1)` matrix maps into `Fin 5 → ℝ`
(`160 ≠ 5`). -/
theorem table2_orbit_raising_dim_mismatch (c : FFSCoeffs 2) (T : ℝ)
    (nodes : Fin 160 → ℝ) (bcIdx : Finset (Fin (2 * 2 + 1))) :
    (fun i => c.eval T (nodes i)) =
      ffsDesignMatrix 2 T nodes *ᵥ freeCoeffVec bcIdx (FFSCoeffs.toVec c) +
      ffsDesignMatrix 2 T nodes *ᵥ bcCoeffVec bcIdx (FFSCoeffs.toVec c) ∧
    Module.finrank ℝ (Fin 160 → ℝ) = 160 ∧
    Module.finrank ℝ (Fin (2 * 2 + 1) → ℝ) = 5 ∧
    Module.finrank ℝ (Fin 160 → ℝ) ≠ Module.finrank ℝ (Fin (2 * 2 + 1) → ℝ) ∧
    IsEmpty ((Fin 160 → ℝ) ≃ₗ[ℝ] (Fin (2 * 2 + 1) → ℝ)) := by
  refine ⟨ffsDesignMatrix_split_mulVec c T nodes bcIdx, by simp, by simp, by simp, ?_⟩
  refine ⟨fun e => ?_⟩
  have h := (eq3_linearEquiv_iff 160 2).1 ⟨e⟩
  omega

/-! ### Boundary Condition Elimination (`n_r ≥ 2`, `T ≠ 0`) -/

namespace FFSCoeffs

/-- Construct `FFSCoeffs N` with specified `a0`, first two harmonics `(a1, a2, b1, b2)`, and
higher-harmonic sequences `aRest, bRest : ℕ → ℝ` for `n ≥ 3`. -/
def withLowHarmonics (N : ℕ) (a0 a1 a2 b1 b2 : ℝ) (aRest bRest : ℕ → ℝ) : FFSCoeffs N where
  a0 := a0
  a i := if i.1 = 0 then a1 else if i.1 = 1 then a2 else aRest (i.1 + 1)
  b i := if i.1 = 0 then b1 else if i.1 = 1 then b2 else bRest (i.1 + 1)

@[simp] theorem withLowHarmonics_a0 (N : ℕ) (a0 a1 a2 b1 b2 : ℝ) (aRest bRest : ℕ → ℝ) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).a0 = a0 := rfl

@[simp] theorem withLowHarmonics_a_zero {N : ℕ} (hN : 1 ≤ N) (a0 a1 a2 b1 b2 : ℝ)
    (aRest bRest : ℕ → ℝ) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).a ⟨0, by omega⟩ = a1 := by
  simp [withLowHarmonics]

@[simp] theorem withLowHarmonics_a_one {N : ℕ} (hN : 2 ≤ N) (a0 a1 a2 b1 b2 : ℝ)
    (aRest bRest : ℕ → ℝ) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).a ⟨1, by omega⟩ = a2 := by
  simp [withLowHarmonics]

@[simp] theorem withLowHarmonics_b_zero {N : ℕ} (hN : 1 ≤ N) (a0 a1 a2 b1 b2 : ℝ)
    (aRest bRest : ℕ → ℝ) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).b ⟨0, by omega⟩ = b1 := by
  simp [withLowHarmonics]

@[simp] theorem withLowHarmonics_b_one {N : ℕ} (hN : 2 ≤ N) (a0 a1 a2 b1 b2 : ℝ)
    (aRest bRest : ℕ → ℝ) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).b ⟨1, by omega⟩ = b2 := by
  simp [withLowHarmonics]

theorem withLowHarmonics_a_ge_two {N : ℕ} (a0 a1 a2 b1 b2 : ℝ) (aRest bRest : ℕ → ℝ)
    {i : Fin N} (hi : 2 ≤ i.1) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).a i = aRest (i.1 + 1) := by
  dsimp only [withLowHarmonics]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem withLowHarmonics_b_ge_two {N : ℕ} (a0 a1 a2 b1 b2 : ℝ) (aRest bRest : ℕ → ℝ)
    {i : Fin N} (hi : 2 ≤ i.1) :
    (withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).b i = bRest (i.1 + 1) := by
  dsimp only [withLowHarmonics]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end FFSCoeffs

private theorem sum_Icc_one_split {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, f n = f 1 + f 2 + ∑ n ∈ Finset.Icc 3 N, f n := by
  have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
  ring

private theorem withLowHarmonics_eval_eq (N : ℕ) (a0 a1 a2 b1 b2 : ℝ)
    (aRest bRest : ℕ → ℝ) (T t : ℝ) :
    (FFSCoeffs.withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest).eval T t =
      ffsSeries N T a0
        (fun n => if n = 1 then a1 else if n = 2 then a2 else aRest n)
        (fun n => if n = 1 then b1 else if n = 2 then b2 else bRest n) t := by
  rw [← FFSCoeffs.ofSeq_eval_eq_ffsSeries]
  congr 1
  ext i
  · rfl
  · dsimp only [FFSCoeffs.withLowHarmonics, FFSCoeffs.ofSeq]
    split_ifs <;> first | rfl | exfalso; omega
  · dsimp only [FFSCoeffs.withLowHarmonics, FFSCoeffs.ofSeq]
    split_ifs <;> first | rfl | exfalso; omega

/-- Closed-form cosine coefficient `a₁` determined from boundary conditions `(r_i, r_f)`. -/
noncomputable def bcSolvedA1 (N : ℕ) (r_i r_f : ℝ) (aRest : ℕ → ℝ) : ℝ :=
  (r_i - r_f) / 2 - ∑ n ∈ (Finset.Icc 3 N).filter Odd, aRest n

/-- Closed-form cosine coefficient `a₂` determined from `(r_i, r_f)` and `a0`. -/
noncomputable def bcSolvedA2 (N : ℕ) (r_i r_f a0 : ℝ) (aRest : ℕ → ℝ) : ℝ :=
  (r_i + r_f - a0) / 2 - ∑ n ∈ (Finset.Icc 3 N).filter Even, aRest n

/-- Closed-form sine coefficient `b₁` determined from velocity BCs `(v_i, v_f)` and `T`. -/
noncomputable def bcSolvedB1 (N : ℕ) (T v_i v_f : ℝ) (bRest : ℕ → ℝ) : ℝ :=
  T / (2 * Real.pi) * (v_i - v_f) -
    ∑ n ∈ (Finset.Icc 3 N).filter Odd, (n : ℝ) * bRest n

/-- Closed-form sine coefficient `b₂` determined from velocity BCs `(v_i, v_f)` and `T`. -/
noncomputable def bcSolvedB2 (N : ℕ) (T v_i v_f : ℝ) (bRest : ℕ → ℝ) : ℝ :=
  T / (4 * Real.pi) * (v_i + v_f) -
    ∑ n ∈ (Finset.Icc 3 N).filter Even, ((n : ℝ) / 2) * bRest n

/-- Four-tuple `(a₁, a₂, b₁, b₂)` solved from boundary conditions `(r_i, v_i, r_f, v_f)`. -/
noncomputable def bcSolvedCoeffs (N : ℕ) (T r_i v_i r_f v_f a0 : ℝ)
    (aRest bRest : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (bcSolvedA1 N r_i r_f aRest, bcSolvedA2 N r_i r_f a0 aRest,
   bcSolvedB1 N T v_i v_f bRest, bcSolvedB2 N T v_i v_f bRest)

private theorem sum_sub_neg_one_pow_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 3 N, f n - ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * f n =
      2 * ∑ n ∈ (Finset.Icc 3 N).filter Odd, f n := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr he)]; ring
  · rw [ho.neg_one_pow, ite_eq_left ho]; ring

private theorem sum_add_neg_one_pow_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 3 N, f n + ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * f n =
      2 * ∑ n ∈ (Finset.Icc 3 N).filter Even, f n := by
  rw [← Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, ite_eq_left he]; ring
  · rw [ho.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]; ring

private theorem sum_Icc_three_ite12 (N : ℕ) (x1 x2 : ℝ) (r w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 3 N, w n * (if n = 1 then x1 else if n = 2 then x2 else r n) =
      ∑ n ∈ Finset.Icc 3 N, w n * r n := by
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hn
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Characterization of the boundary conditions `r(0) = r_i, r'(0) = v_i, r(T) = r_f, r'(T) = v_f`
for `n_r ≥ 2` and `T ≠ 0` in terms of `(a₁, a₂, b₁, b₂)`. -/
theorem withLowHarmonics_boundary_iff {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : T ≠ 0)
    (r_i v_i r_f v_f a0 a1 a2 b1 b2 : ℝ) (aRest bRest : ℕ → ℝ) :
    let c := FFSCoeffs.withLowHarmonics N a0 a1 a2 b1 b2 aRest bRest
    (c.eval T 0 = r_i ∧ deriv (c.eval T) 0 = v_i ∧
      c.eval T T = r_f ∧ deriv (c.eval T) T = v_f) ↔
    (a1 = bcSolvedA1 N r_i r_f aRest ∧
      a2 = bcSolvedA2 N r_i r_f a0 aRest ∧
      b1 = bcSolvedB1 N T v_i v_f bRest ∧
      b2 = bcSolvedB2 N T v_i v_f bRest) := by
  intro c
  have hc_fun : c.eval T = ffsSeries N T a0
      (fun n => if n = 1 then a1 else if n = 2 then a2 else aRest n)
      (fun n => if n = 1 then b1 else if n = 2 then b2 else bRest n) :=
    funext (withLowHarmonics_eval_eq N a0 a1 a2 b1 b2 aRest bRest T)
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hr0 : c.eval T 0 = a0 / 2 + a1 + a2 + ∑ n ∈ Finset.Icc 3 N, aRest n := by
    rw [hc_fun, ffsSeries_at_zero, sum_Icc_one_split hN]
    have hrest := sum_Icc_three_ite12 N a1 a2 aRest (fun _ => 1)
    simp only [one_mul] at hrest
    rw [hrest, ite_eq_left rfl, ite_eq_right h2ne1, ite_eq_left rfl]; ring
  have hrT : c.eval T T =
      a0 / 2 - a1 + a2 + ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * aRest n := by
    rw [hc_fun, ffsSeries_at_half_period N hT, sum_Icc_one_split hN]
    rw [sum_Icc_three_ite12 N a1 a2 aRest (fun n => (-1 : ℝ) ^ n),
      ite_eq_left rfl, ite_eq_right h2ne1, ite_eq_left rfl]; ring
  have hv0 : deriv (c.eval T) 0 =
      (Real.pi / T) * (b1 + 2 * b2 + ∑ n ∈ Finset.Icc 3 N, (n : ℝ) * bRest n) := by
    rw [hc_fun, deriv_ffsSeries, ffsDeriv1_at_zero, sum_Icc_one_split hN,
      sum_Icc_three_ite12 N b1 b2 bRest (fun n => (n : ℝ) * Real.pi / T),
      ite_eq_left rfl, ite_eq_right h2ne1, ite_eq_left rfl]
    have hmul : ∑ n ∈ Finset.Icc 3 N, ((n : ℝ) * Real.pi / T) * bRest n =
        (Real.pi / T) * ∑ n ∈ Finset.Icc 3 N, (n : ℝ) * bRest n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [hmul]; push_cast; ring
  have hvT : deriv (c.eval T) T =
      (Real.pi / T) *
        (-b1 + 2 * b2 + ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * ((n : ℝ) * bRest n)) := by
    rw [hc_fun, deriv_ffsSeries, ffsDeriv1_at_half_period N hT, sum_Icc_one_split hN]
    have hrest : ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * (((n : ℝ) * Real.pi / T) *
        (if n = 1 then b1 else if n = 2 then b2 else bRest n)) =
        (Real.pi / T) * ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * ((n : ℝ) * bRest n) := by
      have h1 := sum_Icc_three_ite12 N b1 b2 bRest (fun n => (-1 : ℝ) ^ n * ((n : ℝ) * Real.pi / T))
      have h2 : ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * (((n : ℝ) * Real.pi / T) *
          (if n = 1 then b1 else if n = 2 then b2 else bRest n)) =
          ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * ((n : ℝ) * Real.pi / T) *
            (if n = 1 then b1 else if n = 2 then b2 else bRest n) :=
        Finset.sum_congr rfl fun n _ => by ring
      rw [h2, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hrest, ite_eq_left rfl, ite_eq_right h2ne1, ite_eq_left rfl]
    push_cast; ring
  rw [hr0, hrT, hv0, hvT]
  set Sa := ∑ n ∈ Finset.Icc 3 N, aRest n
  set SaAlt := ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * aRest n
  set Sb := ∑ n ∈ Finset.Icc 3 N, (n : ℝ) * bRest n
  set SbAlt := ∑ n ∈ Finset.Icc 3 N, (-1 : ℝ) ^ n * ((n : ℝ) * bRest n)
  have ha_odd := sum_sub_neg_one_pow_mul N aRest
  have ha_even := sum_add_neg_one_pow_mul N aRest
  have hb_odd := sum_sub_neg_one_pow_mul N (fun n => (n : ℝ) * bRest n)
  have hb_even := sum_add_neg_one_pow_mul N (fun n => (n : ℝ) * bRest n)
  have hb_even_half :
      ∑ n ∈ (Finset.Icc 3 N).filter Even, ((n : ℝ) / 2) * bRest n =
        (∑ n ∈ (Finset.Icc 3 N).filter Even, (n : ℝ) * bRest n) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ => by ring
  set Ci : ℝ := (T / Real.pi) * v_i
  set Cf : ℝ := (T / Real.pi) * v_f
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb1_rw : T / (2 * Real.pi) * (v_i - v_f) = (Ci - Cf) / 2 := by simp only [Ci, Cf]; ring
  have hb2_rw : T / (4 * Real.pi) * (v_i + v_f) = (Ci + Cf) / 4 := by simp only [Ci, Cf]; ring
  simp only [bcSolvedA1, bcSolvedA2, bcSolvedB1, bcSolvedB2, hb_even_half, hb1_rw, hb2_rw]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h2s : b1 + 2 * b2 + Sb = Ci := by
      calc b1 + 2 * b2 + Sb = (T / Real.pi) * ((Real.pi / T) * (b1 + 2 * b2 + Sb)) := by field_simp
        _ = Ci := by rw [h2]
    have h4s : -b1 + 2 * b2 + SbAlt = Cf := by
      calc -b1 + 2 * b2 + SbAlt =
          (T / Real.pi) * ((Real.pi / T) * (-b1 + 2 * b2 + SbAlt)) := by field_simp
        _ = Cf := by rw [h4]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨ha1, ha2, hb1, hb2⟩
    refine ⟨by linarith, ?_, by linarith, ?_⟩
    · have hlin : b1 + 2 * b2 + Sb = Ci := by linarith
      rw [hlin]; simp only [Ci]; field_simp
    · have hlin : -b1 + 2 * b2 + SbAlt = Cf := by linarith
      rw [hlin]; simp only [Cf]; field_simp

/-- Constructive existence and uniqueness of the four boundary-eliminated Fourier coefficients
`(a₁, a₂, b₁, b₂)` for any `n_r ≥ 2`, `T ≠ 0`, boundary values `(r_i, v_i, r_f, v_f)`, and any
choice of `(a0, a_3..a_{n_r}, b_3..b_{n_r})`. -/
theorem exists_ffsCoeffs_satisfying_boundary {n_r : ℕ} (hn : 2 ≤ n_r) {T : ℝ} (hT : T ≠ 0)
    (r_i v_i r_f v_f a0 : ℝ) (aRest bRest : ℕ → ℝ) :
    ∃! q : ℝ × ℝ × ℝ × ℝ,
      let c := FFSCoeffs.withLowHarmonics n_r a0 q.1 q.2.1 q.2.2.1 q.2.2.2 aRest bRest
      c.eval T 0 = r_i ∧ deriv (c.eval T) 0 = v_i ∧
        c.eval T T = r_f ∧ deriv (c.eval T) T = v_f := by
  refine ⟨bcSolvedCoeffs n_r T r_i v_i r_f v_f a0 aRest bRest, ?_, ?_⟩
  · dsimp only [bcSolvedCoeffs]
    exact (withLowHarmonics_boundary_iff hn hT r_i v_i r_f v_f a0 _ _ _ _ aRest bRest).2
      ⟨rfl, rfl, rfl, rfl⟩
  · intro q hq
    obtain ⟨ha1, ha2, hb1, hb2⟩ :=
      (withLowHarmonics_boundary_iff hn hT r_i v_i r_f v_f a0 q.1 q.2.1 q.2.2.1 q.2.2.2
        aRest bRest).1 hq
    rcases q with ⟨a1, a2, b1, b2⟩
    dsimp only at ha1 ha2 hb1 hb2
    simp only [bcSolvedCoeffs]
    rw [ha1, ha2, hb1, hb2]

/-- Bundled `FFSCoeffs` form of boundary-condition elimination: for `n_r ≥ 2` and `T ≠ 0`, there
is a unique coefficient tuple `c : FFSCoeffs n_r` extending `(a0, aRest, bRest)` at harmonic
index `≥ 3` and matching `(r_i, v_i, r_f, v_f)` at `t = 0` and `t = T`. -/
theorem exists_unique_ffsCoeffs_satisfying_boundary {n_r : ℕ} (hn : 2 ≤ n_r) {T : ℝ}
    (hT : T ≠ 0) (r_i v_i r_f v_f a0 : ℝ) (aRest bRest : ℕ → ℝ) :
    ∃! c : FFSCoeffs n_r,
      c.a0 = a0 ∧
      (∀ i : Fin n_r, 2 ≤ i.1 → c.a i = aRest (i.1 + 1) ∧ c.b i = bRest (i.1 + 1)) ∧
      c.eval T 0 = r_i ∧ deriv (c.eval T) 0 = v_i ∧
      c.eval T T = r_f ∧ deriv (c.eval T) T = v_f := by
  let q := bcSolvedCoeffs n_r T r_i v_i r_f v_f a0 aRest bRest
  let c0 := FFSCoeffs.withLowHarmonics n_r a0 q.1 q.2.1 q.2.2.1 q.2.2.2 aRest bRest
  refine ⟨c0, ?_, ?_⟩
  · have hbc : c0.eval T 0 = r_i ∧ deriv (c0.eval T) 0 = v_i ∧
        c0.eval T T = r_f ∧ deriv (c0.eval T) T = v_f := by
      dsimp only [c0, q, bcSolvedCoeffs]
      exact (withLowHarmonics_boundary_iff hn hT r_i v_i r_f v_f a0 _ _ _ _ aRest bRest).2
        ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, fun i hi => ⟨?_, ?_⟩, hbc⟩
    · exact FFSCoeffs.withLowHarmonics_a_ge_two a0 q.1 q.2.1 q.2.2.1 q.2.2.2 aRest bRest hi
    · exact FFSCoeffs.withLowHarmonics_b_ge_two a0 q.1 q.2.1 q.2.2.1 q.2.2.2 aRest bRest hi
  · intro c ⟨hc0, hrest, hbc⟩
    let a1 := c.a ⟨0, by omega⟩
    let a2 := c.a ⟨1, by omega⟩
    let b1 := c.b ⟨0, by omega⟩
    let b2 := c.b ⟨1, by omega⟩
    have hc_eq : c = FFSCoeffs.withLowHarmonics n_r a0 a1 a2 b1 b2 aRest bRest := by
      ext i
      · exact hc0
      · by_cases hi0 : i.1 = 0
        · dsimp only [FFSCoeffs.withLowHarmonics]; rw [ite_eq_left hi0]
          exact congrArg c.a (Fin.ext (by dsimp; omega))
        · by_cases hi1 : i.1 = 1
          · dsimp only [FFSCoeffs.withLowHarmonics]; rw [ite_eq_right hi0, ite_eq_left hi1]
            exact congrArg c.a (Fin.ext (by dsimp; omega))
          · have hi2 : 2 ≤ i.1 := by omega
            rw [FFSCoeffs.withLowHarmonics_a_ge_two _ _ _ _ _ _ _ hi2]; exact (hrest i hi2).1
      · by_cases hi0 : i.1 = 0
        · dsimp only [FFSCoeffs.withLowHarmonics]; rw [ite_eq_left hi0]
          exact congrArg c.b (Fin.ext (by dsimp; omega))
        · by_cases hi1 : i.1 = 1
          · dsimp only [FFSCoeffs.withLowHarmonics]; rw [ite_eq_right hi0, ite_eq_left hi1]
            exact congrArg c.b (Fin.ext (by dsimp; omega))
          · have hi2 : 2 ≤ i.1 := by omega
            rw [FFSCoeffs.withLowHarmonics_b_ge_two _ _ _ _ _ _ _ hi2]; exact (hrest i hi2).2
    rw [hc_eq] at hbc
    obtain ⟨ha1, ha2, hb1, hb2⟩ :=
      (withLowHarmonics_boundary_iff hn hT r_i v_i r_f v_f a0 a1 a2 b1 b2 aRest bRest).1 hbc
    rw [hc_eq]; dsimp only [c0, q, bcSolvedCoeffs]; rw [ha1, ha2, hb1, hb2]

/-- The 4 coordinate indices `{1, 2, 3, 4}` corresponding to `(a₁, b₁, a₂, b₂)` when `2 ≤ N`. -/
def bcHarmonic12Idx (N : ℕ) (hN : 2 ≤ N) : Finset (Fin (2 * N + 1)) :=
  {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}

/-- Boundary-eliminated matrix-vector decomposition specialized to the 4 harmonic-`1,2` indices
`bcHarmonic12Idx N hN` on `m` discretization nodes. -/
theorem ffsDesignMatrix_bc12_mulVec {N m : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : T ≠ 0)
    (r_i v_i r_f v_f a0 : ℝ) (aRest bRest : ℕ → ℝ) (nodes : Fin m → ℝ) :
    let q := bcSolvedCoeffs N T r_i v_i r_f v_f a0 aRest bRest
    let c := FFSCoeffs.withLowHarmonics N a0 q.1 q.2.1 q.2.2.1 q.2.2.2 aRest bRest
    c.eval T 0 = r_i ∧ deriv (c.eval T) 0 = v_i ∧
    c.eval T T = r_f ∧ deriv (c.eval T) T = v_f ∧
    (fun i => c.eval T (nodes i)) =
      ffsDesignMatrix N T nodes *ᵥ freeCoeffVec (bcHarmonic12Idx N hN) (FFSCoeffs.toVec c) +
      ffsDesignMatrix N T nodes *ᵥ bcCoeffVec (bcHarmonic12Idx N hN) (FFSCoeffs.toVec c) := by
  dsimp only
  have hbc :=
    (withLowHarmonics_boundary_iff hN hT r_i v_i r_f v_f a0 _ _ _ _ aRest bRest).2
      ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2,
    ffsDesignMatrix_split_mulVec _ T nodes (bcHarmonic12Idx N hN)⟩

/-- Constructive benchmark trajectory witness for Table 1 and Table 2 of `arXiv:2401.16963`
(LEO-to-GEO orbit raising with `n_r = 2`, `n_θ = 3`, `r_i = 6570`, `r_f = 42160`,
`r'(0) = r'(T) = 0`, `θ(0) = 0`), remaining strictly positive (`r(t) ≥ 6570 > 0`) for all
`t : ℝ`. -/
theorem table1_orbit_raising_witness {T : ℝ} (hT : 0 < T) :
    ∃ traj : FFSTrajectory 2 3,
      traj.T = T ∧
      traj.r 0 = 6570 ∧ deriv traj.r 0 = 0 ∧
      traj.r T = 42160 ∧ deriv traj.r T = 0 ∧
      traj.θ 0 = 0 ∧
      ∀ t : ℝ, 6570 ≤ traj.r t := by
  let rad : FFSCoeffs 2 :=
    FFSCoeffs.withLowHarmonics 2 (6570 + 42160) ((6570 - 42160) / 2) 0 0 0 0 0
  let ang : FFSCoeffs 3 := ⟨0, 0, 0⟩
  have hrad_b : ∀ i : Fin 2, rad.b i = 0 := fun i => by fin_cases i <;> rfl
  refine ⟨⟨T, rad, ang⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FFSTrajectory.r, rad, FFSCoeffs.withLowHarmonics]; norm_num
  · rw [FFSTrajectory.deriv_r, FFSTrajectory.rDot, FFSCoeffs.evalDeriv1]
    simp [hrad_b]
  · rw [FFSTrajectory.r, rad.eval_at_half_period hT.ne']
    simp [rad, FFSCoeffs.withLowHarmonics]; norm_num
  · rw [FFSTrajectory.deriv_r, FFSTrajectory.rDot, FFSCoeffs.evalDeriv1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have harg : ((i.1 + 1 : ℕ) : ℝ) * Real.pi * T / T = ((i.1 + 1 : ℕ) : ℝ) * Real.pi :=
      mul_div_cancel_right₀ (((i.1 + 1 : ℕ) : ℝ) * Real.pi) hT.ne'
    rw [hrad_b i, zero_mul, zero_sub, harg, Real.sin_nat_mul_pi, mul_zero, neg_zero, mul_zero]
  · simp [FFSTrajectory.θ, ang]
  · intro t
    simp only [FFSTrajectory.r, FFSCoeffs.eval, rad, FFSCoeffs.withLowHarmonics, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.cast_one, one_mul, ite_true, ite_false,
      Nat.one_ne_zero, zero_mul, add_zero]
    have hcos : Real.cos (Real.pi * t / T) ≤ 1 := Real.cos_le_one _
    have hmul : (6570 - 42160) / 2 * 1 ≤ (6570 - 42160) / 2 * Real.cos (Real.pi * t / T) :=
      mul_le_mul_of_nonpos_left hcos (by norm_num)
    linarith

end Papers.arxiv_2401_16963
