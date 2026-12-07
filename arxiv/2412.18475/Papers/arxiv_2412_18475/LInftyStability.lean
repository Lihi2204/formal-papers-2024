module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., "A positivity-preserving second-order
scheme for multi-dimensional systems of non-local conservation laws", arXiv:2412.18475v2
(2024-12-24), https://arxiv.org/abs/2412.18475v2. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_18475.Positivity

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# $L^\infty$ Stability of the Second-Order Scheme

Discrete convolution difference estimates `(6.1)`, cell-interface numerical flux difference bounds
`(6.2)`, single-stage forward Euler and two-stage SSP-RK2 $L^\infty$ amplification bounds
`(6.3)`–`(6.6)`, and the uniform-in-mesh exponential $L^\infty$ stability estimate (Section 6,
Theorem 6.1) for `arXiv:2412.18475v2`.

## Main declarations

- `Papers.arxiv_2412_18475.norm_convA_sub_prev_le`,
  `Papers.arxiv_2412_18475.norm_convB_sub_prev_le`: discrete convolution increment bounds `(6.1)`.
- `Papers.arxiv_2412_18475.abs_numFluxX_same_arg_sub_le`,
  `Papers.arxiv_2412_18475.abs_numFluxY_same_arg_sub_le`: numerical flux jump bounds `(6.2)`.
- `Papers.arxiv_2412_18475.abs_xSweep_le_max`, `Papers.arxiv_2412_18475.abs_ySweep_le_max`,
  `Papers.arxiv_2412_18475.abs_eulerStep_le_max`, `Papers.arxiv_2412_18475.abs_soStep_le_max`:
  single-step discrete $L^\infty$ growth bounds `(6.3)`–`(6.5)`.
- `Papers.arxiv_2412_18475.soState_abs_le_pow`, `Papers.arxiv_2412_18475.memLp_top_soApprox`:
  multi-step discrete $L^\infty$ amplification `(6.6)` and $L^\infty$ integrability of `soApprox`.
- `Papers.arxiv_2412_18475.linftyGrowthConst`,
  `Papers.arxiv_2412_18475.linfty_stability_soApprox`,
  `Papers.arxiv_2412_18475.linfty_stability_soApprox_at_grid_time`: Theorem 6.1 (`∃ C ≥ 0`
  quantified strictly before the mesh and scheme parameters `dx`, `dy`, `dt`, `θ`, `α`, `beta`).

## Source correspondence

- `final.tex` (`arXiv:2412.18475v2`):
  - Section 6, Theorem 6.1 (lines 737–801):
    - `(6.1)` (`\label{eq:Adifbd}`, lines 743–745): `norm_convA_sub_prev_le`,
      `norm_convB_sub_prev_le`.
    - `(6.2)` (`\label{bound1}`, lines 747–757): `abs_numFluxX_same_arg_sub_le`,
      `abs_numFluxY_same_arg_sub_le`.
    - `(6.3)`–`(6.5)` (`\label{eq:V_bd_max}`,
      lines 760–779): `abs_xSweep_le_max`, `abs_ySweep_le_max`, `abs_eulerStep_le_max`,
      `abs_soStep_le_max`.
    - `(6.6)` (`\label{eq:L_infbd}`, lines 782–800) and Theorem 6.1 statement (lines 737–740):
      `soState_abs_le_pow`, `linftyGrowthConst`, `linfty_stability_soApprox_at_grid_time`,
      `linfty_stability_soApprox`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_18475

open MeasureTheory Set NumericalAnalysis.FiniteVolume

/-! ### 1. Discrete Convolution Increment Bounds -/

section ConvolutionDiffs

/-- Discrete $x$-convolution difference bound: for nonnegative summable grid profiles,
$\|\boldsymbol{A}_{i+1/2,j} - \boldsymbol{A}_{i-1/2,j}\|_\infty \le
\Delta x \|\partial_x \boldsymbol{\eta}\| \bigl(\Delta x \Delta y \sum_{k,l,p} u_{l,p}^k\bigr)$. -/
theorem norm_convA_sub_prev_le {m N : ℕ} [NeZero m] [NeZero N] {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    (hH2 : KernelReg η ν) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2) (i j : ℤ) :
    ‖convA dx dy η u i j - convA dx dy η u (i - 1) j‖ ≤
      dx * (kernelDxNorm η * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) := by
  have hmass_nn : 0 ≤ (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 :=
    mul_nonneg (mul_pos hdx hdy).le
      (Finset.sum_nonneg fun k _ ↦ tsum_nonneg fun p ↦ hu k p.1 p.2)
  have hRHS_nn : 0 ≤ dx *
      (kernelDxNorm η * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) :=
    mul_nonneg hdx.le (mul_nonneg (kernelDxNorm_nonneg η) hmass_nn)
  rw [pi_norm_le_iff_of_nonneg hRHS_nn]
  intro q
  rw [Pi.sub_apply, Real.norm_eq_abs, convA_def, convA_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hk_sum : ∀ (i0 : ℤ) (k : Fin N),
      Summable (fun p : ℤ × ℤ ↦
        η q k (xHalf dx (i0 - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2) := fun i0 k ↦ by
    refine Summable.of_norm_bounded ((hsum k).mul_left (kernelSupNorm η)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu k p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_le_kernelSupNorm hH2 q k _) (hu k p.1 p.2)
  have hterm_bd : ∀ (k : Fin N) (p : ℤ × ℤ),
      |(η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) -
          η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2))) * u k p.1 p.2| ≤
        (kernelDxNorm η * dx) * u k p.1 p.2 := fun k p ↦ by
    rw [abs_mul, abs_of_nonneg (hu k p.1 p.2)]
    refine mul_le_mul_of_nonneg_right ?_ (hu k p.1 p.2)
    have hidx : i - 1 - p.1 = (i - p.1) - 1 := by omega
    rw [hidx]
    have hker := abs_kernel_x_sub_le hH2 q k (cellCenter dy (j - p.2))
      (xHalf dx ((i - p.1) - 1)) (xHalf dx (i - p.1))
    rwa [xHalf_sub_prev, abs_of_pos hdx] at hker
  have htsum_bd : ∀ k : Fin N,
      |∑' p : ℤ × ℤ, η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2 -
          ∑' p : ℤ × ℤ, η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2| ≤
        (kernelDxNorm η * dx) * ∑' p : ℤ × ℤ, u k p.1 p.2 := fun k ↦ by
    rw [← (hk_sum i k).tsum_sub (hk_sum (i - 1) k)]
    have hdiff_sum : Summable (fun p : ℤ × ℤ ↦
        (η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) -
          η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2))) * u k p.1 p.2) := by
      simpa only [sub_mul] using (hk_sum i k).sub (hk_sum (i - 1) k)
    have heq_sub : (fun p : ℤ × ℤ ↦
          η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2 -
            η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2) =
        fun p : ℤ × ℤ ↦
          (η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) -
            η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2))) * u k p.1 p.2 := by
      funext p; ring
    rw [heq_sub]
    calc |∑' p : ℤ × ℤ,
            (η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) -
              η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2))) * u k p.1 p.2|
        ≤ ∑' p : ℤ × ℤ,
            |(η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) -
              η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2))) * u k p.1 p.2| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.norm
      _ ≤ ∑' p : ℤ × ℤ, (kernelDxNorm η * dx) * u k p.1 p.2 :=
          Summable.tsum_le_tsum (hterm_bd k) hdiff_sum.abs ((hsum k).mul_left _)
      _ = (kernelDxNorm η * dx) * ∑' p : ℤ × ℤ, u k p.1 p.2 := tsum_mul_left
  rw [abs_mul, abs_of_pos (mul_pos hdx hdy)]
  calc (dx * dy) * |∑ k : Fin N,
          (∑' p : ℤ × ℤ, η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2 -
            ∑' p : ℤ × ℤ, η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2)|
      ≤ (dx * dy) * ∑ k : Fin N,
          |∑' p : ℤ × ℤ, η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2 -
            ∑' p : ℤ × ℤ, η q k (xHalf dx (i - 1 - p.1), cellCenter dy (j - p.2)) * u k p.1 p.2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mul_pos hdx hdy).le
    _ ≤ (dx * dy) * ∑ k : Fin N, (kernelDxNorm η * dx) * ∑' p : ℤ × ℤ, u k p.1 p.2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ htsum_bd k) (mul_pos hdx hdy).le
    _ = dx * (kernelDxNorm η * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) := by
        rw [← Finset.mul_sum]; ring

/-- Discrete $y$-convolution difference bound: for nonnegative summable grid profiles,
$\|\boldsymbol{B}_{i,j+1/2} - \boldsymbol{B}_{i,j-1/2}\|_\infty \le
\Delta y \|\partial_y \boldsymbol{\nu}\| \bigl(\Delta x \Delta y \sum_{k,l,p} u_{l,p}^k\bigr)$. -/
theorem norm_convB_sub_prev_le {m N : ℕ} [NeZero m] [NeZero N] {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    (hH2 : KernelReg η ν) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2) (i j : ℤ) :
    ‖convB dx dy ν u i j - convB dx dy ν u i (j - 1)‖ ≤
      dy * (kernelDyNorm ν * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) := by
  have hmass_nn : 0 ≤ (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 :=
    mul_nonneg (mul_pos hdx hdy).le
      (Finset.sum_nonneg fun k _ ↦ tsum_nonneg fun p ↦ hu k p.1 p.2)
  have hRHS_nn : 0 ≤ dy *
      (kernelDyNorm ν * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) :=
    mul_nonneg hdy.le (mul_nonneg (kernelDyNorm_nonneg ν) hmass_nn)
  rw [pi_norm_le_iff_of_nonneg hRHS_nn]
  intro q
  rw [Pi.sub_apply, Real.norm_eq_abs, convB_def, convB_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hk_sum : ∀ (j0 : ℤ) (k : Fin N),
      Summable (fun p : ℤ × ℤ ↦
        ν q k (cellCenter dx (i - p.1), yHalf dy (j0 - p.2)) * u k p.1 p.2) := fun j0 k ↦ by
    refine Summable.of_norm_bounded ((hsum k).mul_left (kernelSupNorm ν)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu k p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_nu_le_kernelSupNorm hH2 q k _) (hu k p.1 p.2)
  have hterm_bd : ∀ (k : Fin N) (p : ℤ × ℤ),
      |(ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) -
          ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2))) * u k p.1 p.2| ≤
        (kernelDyNorm ν * dy) * u k p.1 p.2 := fun k p ↦ by
    rw [abs_mul, abs_of_nonneg (hu k p.1 p.2)]
    refine mul_le_mul_of_nonneg_right ?_ (hu k p.1 p.2)
    have hidx : j - 1 - p.2 = (j - p.2) - 1 := by omega
    rw [hidx]
    have hker := abs_kernel_y_sub_le hH2 q k (cellCenter dx (i - p.1))
      (yHalf dy ((j - p.2) - 1)) (yHalf dy (j - p.2))
    rwa [yHalf_sub_prev, abs_of_pos hdy] at hker
  have htsum_bd : ∀ k : Fin N,
      |∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2 -
          ∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2)) * u k p.1 p.2| ≤
        (kernelDyNorm ν * dy) * ∑' p : ℤ × ℤ, u k p.1 p.2 := fun k ↦ by
    rw [← (hk_sum j k).tsum_sub (hk_sum (j - 1) k)]
    have hdiff_sum : Summable (fun p : ℤ × ℤ ↦
        (ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) -
          ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2))) * u k p.1 p.2) := by
      simpa only [sub_mul] using (hk_sum j k).sub (hk_sum (j - 1) k)
    have heq_sub : (fun p : ℤ × ℤ ↦
          ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2 -
            ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2)) * u k p.1 p.2) =
        fun p : ℤ × ℤ ↦
          (ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) -
            ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2))) * u k p.1 p.2 := by
      funext p; ring
    rw [heq_sub]
    calc |∑' p : ℤ × ℤ,
            (ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) -
              ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2))) * u k p.1 p.2|
        ≤ ∑' p : ℤ × ℤ,
            |(ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) -
              ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2))) * u k p.1 p.2| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.norm
      _ ≤ ∑' p : ℤ × ℤ, (kernelDyNorm ν * dy) * u k p.1 p.2 :=
          Summable.tsum_le_tsum (hterm_bd k) hdiff_sum.abs ((hsum k).mul_left _)
      _ = (kernelDyNorm ν * dy) * ∑' p : ℤ × ℤ, u k p.1 p.2 := tsum_mul_left
  rw [abs_mul, abs_of_pos (mul_pos hdx hdy)]
  calc (dx * dy) * |∑ k : Fin N,
          (∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2 -
            ∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2)) * u k p.1 p.2)|
      ≤ (dx * dy) * ∑ k : Fin N,
          |∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) * u k p.1 p.2 -
            ∑' p : ℤ × ℤ, ν q k (cellCenter dx (i - p.1), yHalf dy (j - 1 - p.2)) * u k p.1 p.2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mul_pos hdx hdy).le
    _ ≤ (dx * dy) * ∑ k : Fin N, (kernelDyNorm ν * dy) * ∑' p : ℤ × ℤ, u k p.1 p.2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ htsum_bd k) (mul_pos hdx hdy).le
    _ = dy * (kernelDyNorm ν * ((dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2)) := by
        rw [← Finset.mul_sum]; ring

end ConvolutionDiffs

/-! ### 2. Numerical Flux Jump Bounds and Single-Step $L^\infty$ Growth -/

section StepGrowth

/-- Cell-interface $x$-flux jump bound for fixed reconstructed states `(u_i^-, u_i^+)` under
`NonlocalFluxReg`, `NonlocalFluxGrowth`, and `KernelReg`. -/
theorem abs_numFluxX_same_arg_sub_le {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α M t L1 : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (i j : ℤ) :
    |numFluxX f η dx dy dt α t u k i j (faceXMinus θ (u k) i j) (faceXPlus θ (u k) i j) -
        numFluxX f η dx dy dt α t u k (i - 1) j (faceXMinus θ (u k) i j) (faceXPlus θ (u k) i j)| ≤
      M * u k i j * dx * (1 + (m : ℝ) * kernelDxNorm η * L1) := by
  have hA_bd : ‖convA dx dy η u i j - convA dx dy η u (i - 1) j‖ ≤
      dx * (kernelDxNorm η * L1) :=
    (norm_convA_sub_prev_le hdx hdy hH2 hu hsum i j).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL1 (kernelDxNorm_nonneg η)) hdx.le)
  have hf_pt : ∀ r : ℝ, 0 ≤ r →
      |f k (t, xHalf dx i, cellCenter dy j, r, convA dx dy η u i j) -
          f k (t, xHalf dx (i - 1), cellCenter dy j, r, convA dx dy η u (i - 1) j)| ≤
        M * r * dx * (1 + (m : ℝ) * kernelDxNorm η * L1) := fun r hr ↦ by
    have hx := abs_flux_x_sub_le (hH0.contDiffOn_f k) (convA dx dy η u i j)
      (fun x ↦ hH1.abs_partialX_le k ht x (cellCenter dy j) r (convA dx dy η u i j))
      ht (xHalf dx (i - 1)) (xHalf dx i)
    rw [xHalf_sub_prev, abs_of_pos hdx, abs_of_nonneg hr] at hx
    have hA := abs_flux_A_sub_le (hH0.contDiffOn_f k) ht hH1.m_pos.le
      (fun A ↦ hH1.norm_gradA_f_le k ht (xHalf dx (i - 1)) (cellCenter dy j) r A)
      (convA dx dy η u (i - 1) j) (convA dx dy η u i j)
    rw [abs_of_nonneg hr] at hA
    have hA' : |f k (t, xHalf dx (i - 1), cellCenter dy j, r, convA dx dy η u i j) -
        f k (t, xHalf dx (i - 1), cellCenter dy j, r, convA dx dy η u (i - 1) j)| ≤
        ((m : ℝ) * (M * r)) * (dx * (kernelDxNorm η * L1)) :=
      hA.trans (mul_le_mul_of_nonneg_left hA_bd
        (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hH1.m_pos.le hr)))
    have htri := abs_sub_le
      (f k (t, xHalf dx i, cellCenter dy j, r, convA dx dy η u i j))
      (f k (t, xHalf dx (i - 1), cellCenter dy j, r, convA dx dy η u i j))
      (f k (t, xHalf dx (i - 1), cellCenter dy j, r, convA dx dy η u (i - 1) j))
    have hring : M * r * dx + ((m : ℝ) * (M * r)) * (dx * (kernelDxNorm η * L1)) =
        M * r * dx * (1 + (m : ℝ) * kernelDxNorm η * L1) := by ring
    linarith
  rw [numFluxX_def, numFluxX_def]
  have hsplit : (f k (t, xHalf dx i, cellCenter dy j, faceXMinus θ (u k) i j,
        convA dx dy η u i j) +
      f k (t, xHalf dx i, cellCenter dy j, faceXPlus θ (u k) i j, convA dx dy η u i j)) / 2 -
      α * (faceXPlus θ (u k) i j - faceXMinus θ (u k) i j) / (2 * (dt / dx)) -
      ((f k (t, xHalf dx (i - 1), cellCenter dy j, faceXMinus θ (u k) i j,
          convA dx dy η u (i - 1) j) +
        f k (t, xHalf dx (i - 1), cellCenter dy j, faceXPlus θ (u k) i j,
          convA dx dy η u (i - 1) j)) / 2 -
        α * (faceXPlus θ (u k) i j - faceXMinus θ (u k) i j) / (2 * (dt / dx))) =
      (f k (t, xHalf dx i, cellCenter dy j, faceXMinus θ (u k) i j, convA dx dy η u i j) -
        f k (t, xHalf dx (i - 1), cellCenter dy j, faceXMinus θ (u k) i j,
          convA dx dy η u (i - 1) j)) / 2 +
      (f k (t, xHalf dx i, cellCenter dy j, faceXPlus θ (u k) i j, convA dx dy η u i j) -
        f k (t, xHalf dx (i - 1), cellCenter dy j, faceXPlus θ (u k) i j,
          convA dx dy η u (i - 1) j)) / 2 := by ring
  rw [hsplit]
  have h1 := hf_pt (faceXMinus θ (u k) i j) (faceXMinus_nonneg hθ0 hθ1 (hu k) i j)
  have h2 := hf_pt (faceXPlus θ (u k) i j) (faceXPlus_nonneg hθ0 hθ1 (hu k) i j)
  have htri := abs_add_le
    ((f k (t, xHalf dx i, cellCenter dy j, faceXMinus θ (u k) i j, convA dx dy η u i j) -
      f k (t, xHalf dx (i - 1), cellCenter dy j, faceXMinus θ (u k) i j,
        convA dx dy η u (i - 1) j)) / 2)
    ((f k (t, xHalf dx i, cellCenter dy j, faceXPlus θ (u k) i j, convA dx dy η u i j) -
      f k (t, xHalf dx (i - 1), cellCenter dy j, faceXPlus θ (u k) i j,
        convA dx dy η u (i - 1) j)) / 2)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [abs_div, h2abs, abs_div, h2abs] at htri
  have hadd := faceXMinus_add_faceXPlus θ (u k) i j
  have hring : (M * faceXMinus θ (u k) i j * dx * (1 + (m : ℝ) * kernelDxNorm η * L1) +
        M * faceXPlus θ (u k) i j * dx * (1 + (m : ℝ) * kernelDxNorm η * L1)) / 2 =
      M * ((faceXMinus θ (u k) i j + faceXPlus θ (u k) i j) / 2) * dx *
        (1 + (m : ℝ) * kernelDxNorm η * L1) := by ring
  have hhalf : (faceXMinus θ (u k) i j + faceXPlus θ (u k) i j) / 2 = u k i j := by linarith
  rw [hhalf] at hring
  linarith

/-- Cell-interface $y$-flux jump bound for fixed reconstructed states `(u_j^-, u_j^+)` under
`NonlocalFluxReg`, `NonlocalFluxGrowth`, and `KernelReg`. -/
theorem abs_numFluxY_same_arg_sub_le {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ β M t L1 : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (i j : ℤ) :
    |numFluxY g ν dx dy dt β t u k i j (faceYMinus θ (u k) i j) (faceYPlus θ (u k) i j) -
        numFluxY g ν dx dy dt β t u k i (j - 1) (faceYMinus θ (u k) i j) (faceYPlus θ (u k) i j)| ≤
      M * u k i j * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1) := by
  have hB_bd : ‖convB dx dy ν u i j - convB dx dy ν u i (j - 1)‖ ≤
      dy * (kernelDyNorm ν * L1) :=
    (norm_convB_sub_prev_le hdx hdy hH2 hu hsum i j).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL1 (kernelDyNorm_nonneg ν)) hdy.le)
  have hg_pt : ∀ r : ℝ, 0 ≤ r →
      |g k (t, cellCenter dx i, yHalf dy j, r, convB dx dy ν u i j) -
          g k (t, cellCenter dx i, yHalf dy (j - 1), r, convB dx dy ν u i (j - 1))| ≤
        M * r * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1) := fun r hr ↦ by
    have hy := abs_flux_y_sub_le (hH0.contDiffOn_g k) (convB dx dy ν u i j)
      (fun y ↦ hH1.abs_partialY_le k ht (cellCenter dx i) y r (convB dx dy ν u i j))
      ht (yHalf dy (j - 1)) (yHalf dy j)
    rw [yHalf_sub_prev, abs_of_pos hdy, abs_of_nonneg hr] at hy
    have hB := abs_flux_A_sub_le (hH0.contDiffOn_g k) ht hH1.m_pos.le
      (fun B ↦ hH1.norm_gradA_g_le k ht (cellCenter dx i) (yHalf dy (j - 1)) r B)
      (convB dx dy ν u i (j - 1)) (convB dx dy ν u i j)
    rw [abs_of_nonneg hr] at hB
    have hB' : |g k (t, cellCenter dx i, yHalf dy (j - 1), r, convB dx dy ν u i j) -
        g k (t, cellCenter dx i, yHalf dy (j - 1), r, convB dx dy ν u i (j - 1))| ≤
        ((m : ℝ) * (M * r)) * (dy * (kernelDyNorm ν * L1)) :=
      hB.trans (mul_le_mul_of_nonneg_left hB_bd
        (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hH1.m_pos.le hr)))
    have htri := abs_sub_le
      (g k (t, cellCenter dx i, yHalf dy j, r, convB dx dy ν u i j))
      (g k (t, cellCenter dx i, yHalf dy (j - 1), r, convB dx dy ν u i j))
      (g k (t, cellCenter dx i, yHalf dy (j - 1), r, convB dx dy ν u i (j - 1)))
    have hring : M * r * dy + ((m : ℝ) * (M * r)) * (dy * (kernelDyNorm ν * L1)) =
        M * r * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1) := by ring
    linarith
  rw [numFluxY_def, numFluxY_def]
  have hsplit : (g k (t, cellCenter dx i, yHalf dy j, faceYMinus θ (u k) i j,
        convB dx dy ν u i j) +
      g k (t, cellCenter dx i, yHalf dy j, faceYPlus θ (u k) i j, convB dx dy ν u i j)) / 2 -
      β * (faceYPlus θ (u k) i j - faceYMinus θ (u k) i j) / (2 * (dt / dy)) -
      ((g k (t, cellCenter dx i, yHalf dy (j - 1), faceYMinus θ (u k) i j,
          convB dx dy ν u i (j - 1)) +
        g k (t, cellCenter dx i, yHalf dy (j - 1), faceYPlus θ (u k) i j,
          convB dx dy ν u i (j - 1))) / 2 -
        β * (faceYPlus θ (u k) i j - faceYMinus θ (u k) i j) / (2 * (dt / dy))) =
      (g k (t, cellCenter dx i, yHalf dy j, faceYMinus θ (u k) i j, convB dx dy ν u i j) -
        g k (t, cellCenter dx i, yHalf dy (j - 1), faceYMinus θ (u k) i j,
          convB dx dy ν u i (j - 1))) / 2 +
      (g k (t, cellCenter dx i, yHalf dy j, faceYPlus θ (u k) i j, convB dx dy ν u i j) -
        g k (t, cellCenter dx i, yHalf dy (j - 1), faceYPlus θ (u k) i j,
          convB dx dy ν u i (j - 1))) / 2 := by ring
  rw [hsplit]
  have h1 := hg_pt (faceYMinus θ (u k) i j) (faceYMinus_nonneg hθ0 hθ1 (hu k) i j)
  have h2 := hg_pt (faceYPlus θ (u k) i j) (faceYPlus_nonneg hθ0 hθ1 (hu k) i j)
  have htri := abs_add_le
    ((g k (t, cellCenter dx i, yHalf dy j, faceYMinus θ (u k) i j, convB dx dy ν u i j) -
      g k (t, cellCenter dx i, yHalf dy (j - 1), faceYMinus θ (u k) i j,
        convB dx dy ν u i (j - 1))) / 2)
    ((g k (t, cellCenter dx i, yHalf dy j, faceYPlus θ (u k) i j, convB dx dy ν u i j) -
      g k (t, cellCenter dx i, yHalf dy (j - 1), faceYPlus θ (u k) i j,
        convB dx dy ν u i (j - 1))) / 2)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [abs_div, h2abs, abs_div, h2abs] at htri
  have hadd := faceYMinus_add_faceYPlus θ (u k) i j
  have hring : (M * faceYMinus θ (u k) i j * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1) +
        M * faceYPlus θ (u k) i j * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1)) / 2 =
      M * ((faceYMinus θ (u k) i j + faceYPlus θ (u k) i j) / 2) * dy *
        (1 + (m : ℝ) * kernelDyNorm ν * L1) := by ring
  have hhalf : (faceYMinus θ (u k) i j + faceYPlus θ (u k) i j) / 2 = u k i j := by linarith
  rw [hhalf] at hring
  linarith

private lemma abs_sweep1D_le_max {φ : ℤ → ℝ → ℝ} {lam θ alpha normRho K B : ℝ}
    (hlam : 0 < lam) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hnorm : 0 ≤ normRho) (hK : 0 ≤ K)
    (hcfl : 2 * lam ≤
      min 1 (min (4 - 6 * (2 * alpha) * (1 + θ)) (6 * (2 * alpha))) /
        (6 * (1 + θ) * normRho + 1))
    (hLip : ∀ i : ℤ, ∀ r₁ r₂ : ℝ, |φ i r₂ - φ i r₁| ≤ normRho * |r₂ - r₁|)
    {u : ℤ → ℝ} (hu_nn : ∀ i : ℤ, 0 ≤ u i) (hu_bd : ∀ i : ℤ, u i ≤ B)
    (i : ℤ)
    (hJump : |numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
        numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)| ≤ K * u i) :
    |sweep1D φ u lam θ alpha i| ≤ B * (1 + 2 * lam * K) := by
  have ⟨ha, hb⟩ := aCoeff1D_bCoeff1D_bounds hlam hθ0 hθ1 hnorm hcfl hLip u i
  have hB : 0 ≤ B := (hu_nn i).trans (hu_bd i)
  rw [sweep1D_eq_decomp]
  have hconv_nn : 0 ≤ 1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i := by
    linarith [ha.2, hb.2]
  have hconv_le : (1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i) * u i +
      aCoeff1D φ u lam θ alpha i * u (i - 1) + bCoeff1D φ u lam θ alpha i * u (i + 1) ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (hu_bd i) hconv_nn
    have h2 := mul_le_mul_of_nonneg_left (hu_bd (i - 1)) ha.1
    have h3 := mul_le_mul_of_nonneg_left (hu_bd (i + 1)) hb.1
    linarith
  have hconv_ge : 0 ≤ (1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i) * u i +
      aCoeff1D φ u lam θ alpha i * u (i - 1) + bCoeff1D φ u lam θ alpha i * u (i + 1) :=
    add_nonneg (add_nonneg (mul_nonneg hconv_nn (hu_nn i)) (mul_nonneg ha.1 (hu_nn (i - 1))))
      (mul_nonneg hb.1 (hu_nn (i + 1)))
  have hrem_abs : |2 * lam *
      (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
        numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i))| ≤
      2 * lam * (K * B) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hJump.trans (mul_le_mul_of_nonneg_left (hu_bd i) hK))
      (by positivity)
  have htri := abs_sub
    ((1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i) * u i +
      aCoeff1D φ u lam θ alpha i * u (i - 1) + bCoeff1D φ u lam θ alpha i * u (i + 1))
    (2 * lam * (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
      numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)))
  rw [abs_of_nonneg hconv_ge] at htri
  linarith

/-- Single-step $L^\infty$ bound on `xSweep`:
$|V_{ij}^k| \le B \bigl(1 + 2 M \Delta t (1 + m \|\partial_x \boldsymbol{\eta}\| L_1)\bigr)$. -/
theorem abs_xSweep_le_max {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M t L1 B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hL1_nn : 0 ≤ L1) (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hH2 : KernelReg η ν) (hCFL : CFL2D f g dt dx dy θ α β)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (hu_bd : ∀ i j : ℤ, u k i j ≤ B) (i j : ℤ) :
    |xSweep f η dx dy dt θ α t u k i j| ≤
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * kernelDxNorm η * L1)) := by
  rw [xSweep_eq_sweep1D]
  have hK_nn : 0 ≤ M * dx * (1 + (m : ℝ) * kernelDxNorm η * L1) :=
    mul_nonneg (mul_nonneg hH1.m_pos.le hdx.le)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
        (kernelDxNorm_nonneg η)) hL1_nn))
  have hjump : |numFlux1D
        (fun i' ρ ↦ f k (t, xHalf dx i', cellCenter dy j, ρ, convA dx dy η u i' j))
        (dt / dx) α i (face1DMinus θ (fun i' ↦ u k i' j) i)
        (face1DPlus θ (fun i' ↦ u k i' j) i) -
      numFlux1D
        (fun i' ρ ↦ f k (t, xHalf dx i', cellCenter dy j, ρ, convA dx dy η u i' j))
        (dt / dx) α (i - 1) (face1DMinus θ (fun i' ↦ u k i' j) i)
        (face1DPlus θ (fun i' ↦ u k i' j) i)| ≤
      (M * dx * (1 + (m : ℝ) * kernelDxNorm η * L1)) * u k i j := by
    have h := abs_numFluxX_same_arg_sub_le (f := f) (g := g) (η := η) (ν := ν) (dt := dt) (α := α)
      hdx hdy hθ0 hθ1 ht hH0 hH1 hH2 hu hsum hL1 k i j
    simp only [faceXMinus_eq_face1DMinus, faceXPlus_eq_face1DPlus, numFluxX_def, numFlux1D_def]
      at h ⊢
    linarith
  have hbd := abs_sweep1D_le_max (div_pos hdt hdx) hθ0 hθ1 (fluxDerivRhoNorm_nonneg (f k)) hK_nn
    (hCFL.x k)
    (fun i' r₁ r₂ ↦ abs_flux_rho_sub_le (hH0.contDiffOn_f k) (hH0.memLp_partialRho_f k) ht
      (x := xHalf dx i') (y := cellCenter dy j) (convA dx dy η u i' j) r₁ r₂)
    (fun i' ↦ hu k i' j) (fun i' ↦ hu_bd i' j) i hjump
  have hring : B * (1 + 2 * (dt / dx) * (M * dx * (1 + (m : ℝ) * kernelDxNorm η * L1))) =
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * kernelDxNorm η * L1)) := by
    field_simp [hdx.ne']
  rwa [hring] at hbd

/-- Single-step $L^\infty$ bound on `ySweep`:
$|W_{ij}^k| \le B \bigl(1 + 2 M \Delta t (1 + m \|\partial_y \boldsymbol{\nu}\| L_1)\bigr)$. -/
theorem abs_ySweep_le_max {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M t L1 B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hL1_nn : 0 ≤ L1) (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hH2 : KernelReg η ν) (hCFL : CFL2D f g dt dx dy θ α β)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (hu_bd : ∀ i j : ℤ, u k i j ≤ B) (i j : ℤ) :
    |ySweep g ν dx dy dt θ β t u k i j| ≤
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * kernelDyNorm ν * L1)) := by
  rw [ySweep_eq_sweep1D]
  have hK_nn : 0 ≤ M * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1) :=
    mul_nonneg (mul_nonneg hH1.m_pos.le hdy.le)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
        (kernelDyNorm_nonneg ν)) hL1_nn))
  have hjump : |numFlux1D
        (fun j' ρ ↦ g k (t, cellCenter dx i, yHalf dy j', ρ, convB dx dy ν u i j'))
        (dt / dy) β j (face1DMinus θ (fun j' ↦ u k i j') j)
        (face1DPlus θ (fun j' ↦ u k i j') j) -
      numFlux1D
        (fun j' ρ ↦ g k (t, cellCenter dx i, yHalf dy j', ρ, convB dx dy ν u i j'))
        (dt / dy) β (j - 1) (face1DMinus θ (fun j' ↦ u k i j') j)
        (face1DPlus θ (fun j' ↦ u k i j') j)| ≤
      (M * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1)) * u k i j := by
    have h := abs_numFluxY_same_arg_sub_le (f := f) (g := g) (η := η) (ν := ν) (dt := dt) (β := β)
      hdx hdy hθ0 hθ1 ht hH0 hH1 hH2 hu hsum hL1 k i j
    simp only [faceYMinus_eq_face1DMinus, faceYPlus_eq_face1DPlus, numFluxY_def, numFlux1D_def]
      at h ⊢
    linarith
  have hbd := abs_sweep1D_le_max (div_pos hdt hdy) hθ0 hθ1 (fluxDerivRhoNorm_nonneg (g k)) hK_nn
    (hCFL.y k)
    (fun j' r₁ r₂ ↦ abs_flux_rho_sub_le (hH0.contDiffOn_g k) (hH0.memLp_partialRho_g k) ht
      (x := cellCenter dx i) (y := yHalf dy j') (convB dx dy ν u i j') r₁ r₂)
    (fun j' ↦ hu k i j') (fun j' ↦ hu_bd i j') j hjump
  have hring : B * (1 + 2 * (dt / dy) * (M * dy * (1 + (m : ℝ) * kernelDyNorm ν * L1))) =
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * kernelDyNorm ν * L1)) := by
    field_simp [hdy.ne']
  rwa [hring] at hbd

/-- Single forward Euler step $L^\infty$ growth bound:
$|\rho_{ij}^{k,(1)}| \le B \bigl(1 + 2 M \Delta t
(1 + m \max\{\|\partial_x \boldsymbol{\eta}\|, \|\partial_y \boldsymbol{\nu}\|\} L_1)\bigr)$. -/
theorem abs_eulerStep_le_max {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M t L1 B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hL1_nn : 0 ≤ L1) (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hH2 : KernelReg η ν) (hCFL : CFL2D f g dt dx dy θ α β)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (hu_bd : ∀ i j : ℤ, u k i j ≤ B) (i j : ℤ) :
    |eulerStep f g η ν dx dy dt θ α β t u k i j| ≤
      B * (1 + 2 * M * dt *
        (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1)) := by
  have hB : 0 ≤ B := (hu k i j).trans (hu_bd i j)
  have hx := abs_xSweep_le_max hdx hdy hdt hθ0 hθ1 ht hL1_nn hH0 hH1 hH2 hCFL hu hsum hL1 k
    hu_bd i j
  have hy := abs_ySweep_le_max hdx hdy hdt hθ0 hθ1 ht hL1_nn hH0 hH1 hH2 hCFL hu hsum hL1 k
    hu_bd i j
  have h2Mdt : 0 ≤ 2 * M * dt := mul_nonneg (mul_nonneg zero_le_two hH1.m_pos.le) hdt.le
  have hx' : |xSweep f η dx dy dt θ α t u k i j| ≤
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1)) := by
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hle : (m : ℝ) * kernelDxNorm η * L1 ≤
        (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg m)) hL1_nn
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hle 1) h2Mdt]
  have hy' : |ySweep g ν dx dy dt θ β t u k i j| ≤
      B * (1 + 2 * M * dt * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1)) := by
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hle : (m : ℝ) * kernelDyNorm ν * L1 ≤
        (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg m)) hL1_nn
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hle 1) h2Mdt]
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [eulerStep_def, abs_div, h2abs]
  have htri := abs_add_le (xSweep f η dx dy dt θ α t u k i j) (ySweep g ν dx dy dt θ β t u k i j)
  linarith

/-- Single two-stage SSP-RK2 step $L^\infty$ growth bound:
$|\rho_{ij}^{k,n+1}| \le B \bigl(1 + 2 M \Delta t
(1 + m \max\{\|\partial_x \boldsymbol{\eta}\|, \|\partial_y \boldsymbol{\nu}\|\} L_1)\bigr)^2$. -/
theorem abs_soStep_le_max {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M t L1 B : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hL1_nn : 0 ≤ L1) (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hH2 : KernelReg η ν) (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β)
    {u : Fin N → ℤ → ℤ → ℝ} (hu : ∀ k i j, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2)
    (hL1 : (dx * dy) * ∑ k : Fin N, ∑' p : ℤ × ℤ, u k p.1 p.2 ≤ L1)
    (k : Fin N) (hu_bd : ∀ i j : ℤ, u k i j ≤ B) (i j : ℤ) :
    |soStep f g η ν dx dy dt θ α β t u k i j| ≤
      B * (1 + 2 * M * dt *
        (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1)) ^ 2 := by
  let G : ℝ := 1 + 2 * M * dt * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1)
  have hKmax_nn : 0 ≤ max (kernelDxNorm η) (kernelDyNorm ν) :=
    (kernelDxNorm_nonneg η).trans (le_max_left _ _)
  have h1_le_G : 1 ≤ G := by
    dsimp only [G]
    have hterm : 0 ≤ 2 * M * dt * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * L1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hH1.m_pos.le) hdt.le)
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hKmax_nn) hL1_nn))
    linarith
  have hB : 0 ≤ B := (hu k i j).trans (hu_bd i j)
  let u1 := eulerStep f g η ν dx dy dt θ α β t u
  have hu1_nn : ∀ k' i' j', 0 ≤ u1 k' i' j' := fun k' i' j' ↦
    eulerStep_nonneg hdx hdy hdt hθ0 hθ1 ht hH0 hH1 hdxM hdyM hCFL hu k' i' j'
  have hu1_sum_tsum := fun k' ↦ summable_eulerStep_and_tsum (η := η) (ν := ν) (α := α) (β := β)
    hdx hdy hdt hθ0 hθ1 ht hH0 hu hsum k'
  have hu1_L1 : (dx * dy) * ∑ k' : Fin N, ∑' p : ℤ × ℤ, u1 k' p.1 p.2 ≤ L1 := by
    have heq : ∑ k' : Fin N, ∑' p : ℤ × ℤ, u1 k' p.1 p.2 =
        ∑ k' : Fin N, ∑' p : ℤ × ℤ, u k' p.1 p.2 :=
      Finset.sum_congr rfl fun k' _ ↦ (hu1_sum_tsum k').2
    rwa [heq]
  have hu1_bd : ∀ i' j' : ℤ, u1 k i' j' ≤ B * G := fun i' j' ↦ by
    have habs := abs_eulerStep_le_max hdx hdy hdt hθ0 hθ1 ht hL1_nn hH0 hH1 hH2 hCFL hu hsum
      hL1 k hu_bd i' j'
    exact (le_abs_self _).trans habs
  have hu2_abs := abs_eulerStep_le_max hdx hdy hdt hθ0 hθ1 (add_nonneg ht hdt.le) hL1_nn
    hH0 hH1 hH2 hCFL hu1_nn (fun k' ↦ (hu1_sum_tsum k').1) hu1_L1 k hu1_bd i j
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [soStep_def, abs_div, h2abs]
  have htri := abs_add_le (u k i j) (eulerStep f g η ν dx dy dt θ α β (t + dt) u1 k i j)
  rw [abs_of_nonneg (hu k i j)] at htri
  have hu_le_BG2 : u k i j ≤ B * G ^ 2 := by
    have h1_le_G2 : 1 ≤ G ^ 2 := by nlinarith
    exact (hu_bd i j).trans (by nlinarith)
  have hBG_eq : B * G * G = B * G ^ 2 := by ring
  rw [hBG_eq] at hu2_abs
  linarith

end StepGrowth

/-! ### 3. Multi-Step Amplification and Uniform $L^\infty$ Stability (Theorem 6.1) -/

section LInftyTheorem

/-- Explicit mesh-independent $L^\infty$ exponential growth rate
$C = 4 M \bigl(1 + m \max\{\|\partial_x \boldsymbol{\eta}\|,
\|\partial_y \boldsymbol{\nu}\|\} \|\boldsymbol{\rho}_0\|_{L^1}\bigr) \ge 0$, depending only on
$M$, $\boldsymbol{\eta}$, $\boldsymbol{\nu}$, and $\boldsymbol{\rho}_0$. -/
def linftyGrowthConst {m N : ℕ} [NeZero m] [NeZero N] (M : ℝ)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) : ℝ :=
  4 * M * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * densityVecL1Norm ρ₀)

theorem linftyGrowthConst_def {m N : ℕ} [NeZero m] [NeZero N] (M : ℝ)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    linftyGrowthConst M η ν ρ₀ =
      4 * M * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * densityVecL1Norm ρ₀) := rfl

theorem linftyGrowthConst_nonneg {m N : ℕ} [NeZero m] [NeZero N] {M : ℝ} (hM : 0 ≤ M)
    (η ν : Fin m → Fin N → ℝ × ℝ → ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    0 ≤ linftyGrowthConst M η ν ρ₀ := by
  rw [linftyGrowthConst_def]
  have hmax : 0 ≤ max (kernelDxNorm η) (kernelDyNorm ν) :=
    (kernelDxNorm_nonneg η).trans (le_max_left _ _)
  exact mul_nonneg (mul_nonneg (by norm_num) hM)
    (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hmax) (densityVecL1Norm_nonneg ρ₀)))

/-- Multi-step discrete $L^\infty$ bound on `soState`: for every $n \in \mathbb{N}$,
$|\rho_{ij}^{k,n}| \le \|\rho_\Delta^k(0)\|_{L^\infty}
\bigl(1 + 2 M \Delta t (1 + m \max\{\|\partial_x \boldsymbol{\eta}\|,
\|\partial_y \boldsymbol{\nu}\|\} \|\boldsymbol{\rho}_0\|_{L^1})\bigr)^{2n}$. -/
theorem soState_abs_le_pow {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) (i j : ℤ) :
    |soState f g η ν dx dy dt θ α β ρ₀ n k i j| ≤
      densityLInftyNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k 0) *
        (1 + 2 * M * dt * (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) *
          densityVecL1Norm ρ₀)) ^ (2 * n) := by
  let B₀ : ℝ := densityLInftyNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k 0)
  let G : ℝ := 1 + 2 * M * dt *
    (1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * densityVecL1Norm ρ₀)
  change |soState f g η ν dx dy dt θ α β ρ₀ n k i j| ≤ B₀ * G ^ (2 * n)
  induction n generalizing i j with
  | zero =>
    rw [mul_zero, pow_zero, mul_one, soState_zero]
    have h0_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k 0 =
        piecewiseConstSlice dx dy (initCellAvg dx dy ρ₀ k) := by
      funext z
      rw [soApprox_def, piecewiseConstApprox_zero_time, soState_zero]
    have hmem0 : MemLp (piecewiseConstSlice dx dy (initCellAvg dx dy ρ₀ k)) ⊤ volume := by
      refine (memLp_top_piecewiseConstSlice_of_bound dx dy
        (densityLInftyNorm_nonneg (ρ₀ k)) fun i' j' ↦ ?_).1
      rw [abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) i' j')]
      exact initCellAvg_le_linfty hdx hdy (hInit.integrable k) (hInit.memLp_top k) i' j'
    dsimp only [B₀]
    rw [h0_eq]
    exact abs_le_densityLInftyNorm_piecewiseConstSlice hdx hdy hmem0 i j
  | succ n ih =>
    have ht : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
    have hnn_n := soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1
      hdxM hdyM hCFL hInit n
    have hst_n := summable_soState_and_tsum (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1
      hdxM hdyM hCFL hInit n
    have hL1_eq : (dx * dy) * ∑ k' : Fin N,
        ∑' p : ℤ × ℤ, soState f g η ν dx dy dt θ α β ρ₀ n k' p.1 p.2 =
        densityVecL1Norm ρ₀ := by
      rw [Finset.mul_sum, densityVecL1Norm_def]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [hst_n.2 k', ← dx_dy_mul_tsum_abs_initCellAvg hdx hdy (hInit.integrable k')
        (hInit.ae_nonneg k')]
      congr 1
      refine tsum_congr fun p ↦ ?_
      exact (abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k') p.1 p.2)).symm
    have hu_bd : ∀ i' j' : ℤ,
        soState f g η ν dx dy dt θ α β ρ₀ n k i' j' ≤ B₀ * G ^ (2 * n) := fun i' j' ↦
      (le_abs_self _).trans (ih i' j')
    have hstep := abs_soStep_le_max hdx hdy hdt hθ0 hθ1 ht (densityVecL1Norm_nonneg ρ₀)
      hH0 hH1 hH2 hdxM hdyM hCFL hnn_n hst_n.1 hL1_eq.le k hu_bd i j
    change |soStep f g η ν dx dy dt θ α β (timePoint dt n)
        (soState f g η ν dx dy dt θ α β ρ₀ n) k i j| ≤ B₀ * G ^ (2 * (n + 1))
    have hpow : B₀ * G ^ (2 * n) * G ^ 2 = B₀ * G ^ (2 * (n + 1)) := by
      rw [mul_assoc, ← pow_add, Nat.mul_add, mul_one]
    exact hstep.trans_eq hpow

/-- Every time slice `soApprox ... k t` ($t \ge 0$) belongs to $L^\infty(\mathbb{R}^2)$ and
satisfies the exponential bound $\|\rho_\Delta^k(t)\|_{L^\infty} \le
\|\rho_\Delta^k(0)\|_{L^\infty} e^{C t}$. -/
theorem memLp_top_soApprox {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (soApprox f g η ν dx dy dt θ α β ρ₀ k t) ⊤ volume ∧
      densityLInftyNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k t) ≤
        densityLInftyNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k 0) *
          Real.exp (linftyGrowthConst M η ν ρ₀ * t) := by
  let n : ℕ := ⌊t / dt⌋₊
  let C : ℝ := linftyGrowthConst M η ν ρ₀
  have hC : 0 ≤ C := linftyGrowthConst_nonneg hH1.m_pos.le η ν ρ₀
  have hndt : (n : ℝ) * dt ≤ t :=
    (timePoint_floor_le_and_lt hdt ht).1
  let K : ℝ := 1 + (m : ℝ) * max (kernelDxNorm η) (kernelDyNorm ν) * densityVecL1Norm ρ₀
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
      ((kernelDxNorm_nonneg η).trans (le_max_left _ _))) (densityVecL1Norm_nonneg ρ₀))
  have h1_add : 0 ≤ 1 + 2 * M * dt * K := by
    have : 0 ≤ 2 * M * dt * K :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hH1.m_pos.le) hdt.le) hK
    linarith
  have hexp_le : 1 + 2 * M * dt * K ≤ Real.exp (2 * M * dt * K) := by
    linarith [Real.add_one_le_exp (2 * M * dt * K)]
  have hexp_step : (1 + 2 * M * dt * K) ^ (2 * n) ≤ Real.exp (C * t) := by
    calc (1 + 2 * M * dt * K) ^ (2 * n)
        ≤ (Real.exp (2 * M * dt * K)) ^ (2 * n) := pow_le_pow_left₀ h1_add hexp_le (2 * n)
      _ = Real.exp (((2 * n : ℕ) : ℝ) * (2 * M * dt * K)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (C * t) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have heq : 2 * (n : ℝ) * (2 * M * dt * K) = C * ((n : ℝ) * dt) := by
            dsimp only [C, K]; rw [linftyGrowthConst_def]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hndt hC
  have hcell_bd : ∀ i j : ℤ,
      |soState f g η ν dx dy dt θ α β ρ₀ n k i j| ≤
        densityLInftyNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k 0) * Real.exp (C * t) :=
    fun i j ↦ (soState_abs_le_pow hdx hdy hdt hθ0 hθ1 hH0 hH1 hH2 hdxM hdyM hCFL hInit n k i j)
      |>.trans (mul_le_mul_of_nonneg_left hexp_step (densityLInftyNorm_nonneg _))
  have hslice_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k t =
      piecewiseConstSlice dx dy (soState f g η ν dx dy dt θ α β ρ₀ n k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_eq_slice _ _ _ _ _ ht]
  rw [hslice_eq]
  exact memLp_top_piecewiseConstSlice_of_bound dx dy
    (mul_nonneg (densityLInftyNorm_nonneg _) (Real.exp_pos _).le) hcell_bd

/-- Discrete time-grid specialization at $t = (n + 1)\Delta t$:
$\|\boldsymbol{\rho}_\Delta((n+1)\Delta t)\| \le
\|\boldsymbol{\rho}_\Delta(0)\| e^{C (n+1)\Delta t}$. -/
theorem linfty_stability_soApprox_at_grid_time {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) :
    densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k (timePoint dt (n + 1))) ≤
      densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k 0) *
        Real.exp (linftyGrowthConst M η ν ρ₀ * timePoint dt (n + 1)) := by
  have ht : 0 ≤ timePoint dt (n + 1) := mul_nonneg (Nat.cast_nonneg (n + 1)) hdt.le
  rw [densityVecLInftyNorm_le_iff]
  intro k
  exact (memLp_top_soApprox hdx hdy hdt hθ0 hθ1 hH0 hH1 hH2 hdxM hdyM hCFL hInit k ht).2.trans
    (mul_le_mul_of_nonneg_right
      (densityLInftyNorm_le_densityVecLInftyNorm
        (fun k' ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k' 0) k)
      (Real.exp_pos _).le)

/-- Uniform-in-mesh $L^\infty$ stability of the second-order scheme: under `InitialDensityReg`,
`NonlocalFluxReg`, `NonlocalFluxGrowth`, and `KernelReg`, there exists a constant $C \ge 0$
depending only on $M$, $\boldsymbol{\eta}$, $\boldsymbol{\nu}$, and $\boldsymbol{\rho}_0$
(independent of $\Delta x$, $\Delta y$, $\Delta t$, $\theta$, $\alpha$, $\beta$) such that for
every mesh satisfying `CFL2D` and $\Delta x, \Delta y \le \frac{1}{3M}$ and every $t \ge 0$,
$\|\boldsymbol{\rho}_\Delta(t)\| \le \|\boldsymbol{\rho}_\Delta(0)\| e^{C t} \le
\|\boldsymbol{\rho}_0\| e^{C t}$. -/
theorem linfty_stability_soApprox {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {M : ℝ} {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (hH0 : NonlocalFluxReg f g)
    (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν) :
    ∃ C ≥ 0, ∀ (dx dy dt θ α β : ℝ),
      0 < dx → 0 < dy → 0 < dt → 0 ≤ θ → θ ≤ 1 →
      dx ≤ 1 / (3 * M) → dy ≤ 1 / (3 * M) →
      CFL2D f g dt dx dy θ α β →
      ∀ t : ℝ, 0 ≤ t →
        densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k t) ≤
          densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k 0) *
            Real.exp (C * t) ∧
        densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k t) ≤
          densityVecLInftyNorm ρ₀ * Real.exp (C * t) := by
  refine ⟨linftyGrowthConst M η ν ρ₀, linftyGrowthConst_nonneg hH1.m_pos.le η ν ρ₀, ?_⟩
  intro dx dy dt θ α β hdx hdy hdt hθ0 hθ1 hdxM hdyM hCFL t ht
  have h1 : densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k t) ≤
      densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k 0) *
        Real.exp (linftyGrowthConst M η ν ρ₀ * t) := by
    rw [densityVecLInftyNorm_le_iff]
    intro k
    exact (memLp_top_soApprox hdx hdy hdt hθ0 hθ1 hH0 hH1 hH2 hdxM hdyM hCFL hInit k ht).2.trans
      (mul_le_mul_of_nonneg_right
        (densityLInftyNorm_le_densityVecLInftyNorm
          (fun k' ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k' 0) k)
        (Real.exp_pos _).le)
  have h0_le : densityVecLInftyNorm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k 0) ≤
      densityVecLInftyNorm ρ₀ := by
    rw [densityVecLInftyNorm_le_iff]
    intro k
    have h0_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k 0 =
        piecewiseConstSlice dx dy (initCellAvg dx dy ρ₀ k) := by
      funext z
      rw [soApprox_def, piecewiseConstApprox_zero_time, soState_zero]
    rw [h0_eq]
    refine (memLp_top_piecewiseConstSlice_of_bound dx dy
      (densityVecLInftyNorm_nonneg ρ₀) fun i j ↦ ?_).2
    rw [abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) i j)]
    exact (initCellAvg_le_linfty hdx hdy (hInit.integrable k) (hInit.memLp_top k) i j).trans
      (densityLInftyNorm_le_densityVecLInftyNorm ρ₀ k)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right h0_le (Real.exp_pos _).le)⟩

end LInftyTheorem

end Papers.arxiv_2412_18475
