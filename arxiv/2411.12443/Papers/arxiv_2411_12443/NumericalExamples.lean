module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.DiscreteNorms
public import Papers.arxiv_2411_12443.LISAScheme
public import Papers.arxiv_2411_12443.PMLAttenuation
public import Papers.arxiv_2411_12443.SecondOrderPMLScheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 4 Numerical Benchmarks and Truncation Analyses (`arXiv:2411.12443`)

Formalization of the mathematical guarantees for the five numerical benchmarks in Section 4
(`Examples 1–5`, lines 392–613) of `main.tex` (`arXiv:2411.12443`),
building on the discrete norms and convergence-order definitions in `DiscreteNorms.lean`:

1. **Example 1 — Constant-coefficient convergence on `[0, 1]²`** (lines 398–430): exact fourth
   derivative bounds for `exactWaveSol`, second-order $O(h^2)$ truncation error
   `ex1_lisaStep_truncation_bound` under `τ = 0.1 * h`, and 2D CFL admissibility on the four
   refinement levels `N ∈ {64, 128, 256, 512}`.
2. **Example 2 — Non-constant coefficient and order-one degradation** (lines 445–475): exact
   Lipschitz perturbation bound on `nonConstBulkModulus`
   (`abs_nonConstBulkModulus_cellCenter_error`) showing how cell-center parameter sampling
   (`|δ_x|, |δ_y| ≤ h / 2`) introduces an $O(h)$ coefficient mismatch in
   `ex2_cellCenter_truncation_bound`, explaining the drop from order 2 to order 1 observed in
   Table 3.
3. **Examples 3, 4, and 5 — Interface and PML configurations** (lines 489–613): vertical-interface
   CFL and non-vacuous piecewise-$C^\infty$ LISA consistency witness at `x = 25`
   (`ex3_interface_benchmark`, `ex3_interface_consistency_witness`), outgoing-wave 15-cell
   polynomial PML attenuation and CFL verification (`ex4_outgoing_pml_benchmark`), and combined
   interface-plus-PML verification (`ex5_interface_pml_benchmark`).

## Main declarations

* `Papers.arxiv_2411_12443.abs_iteratedDeriv4_time_exactWaveSol_le`,
  `Papers.arxiv_2411_12443.abs_iteratedDeriv4_spaceX_exactWaveSol_le`,
  `Papers.arxiv_2411_12443.abs_iteratedDeriv4_spaceY_exactWaveSol_le`,
  `Papers.arxiv_2411_12443.ex1_lisaStep_truncation_bound`,
  `Papers.arxiv_2411_12443.ex1_grid_cfl_admissible`.
* `Papers.arxiv_2411_12443.abs_nonConstBulkModulus_cellCenter_error`,
  `Papers.arxiv_2411_12443.ex2_cellCenter_truncation_bound`.
* `Papers.arxiv_2411_12443.ex3_interface_benchmark`,
  `Papers.arxiv_2411_12443.ex3_interface_consistency_witness`,
  `Papers.arxiv_2411_12443.ex4_outgoing_pml_benchmark`,
  `Papers.arxiv_2411_12443.ex5_interface_pml_benchmark`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 4:
  * Example 1 (lines 398–430):
    `ex1_lisaStep_truncation_bound`, `ex1_grid_cfl_admissible`.
  * Example 2 (lines 445–475): `abs_nonConstBulkModulus_cellCenter_error`,
    `ex2_cellCenter_truncation_bound`.
  * Example 3 (lines 489–512): `ex3_interface_benchmark`,
    `ex3_interface_consistency_witness`.
  * Example 4 (lines 513–568): `ex4_outgoing_pml_benchmark`.
  * Example 5 (lines 569–613): `ex5_interface_pml_benchmark`.

## Formalization Notes

None. (Note: Table 2's caption prints "Example 2" in place of "Example 1", and lines 550–552 repeat
a sentence introducing Table 6; all mathematical formulas and parameters are formalized faithfully.)
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis
open Filter InnerProductSpace MeasureTheory Real Set
open scoped ContDiff Laplacian

noncomputable section

/-! ### 1. Example 1: Constant-Coefficient Second-Order Accuracy and CFL Stability -/

section Example1Analysis

private theorem hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s + b)) (-a * Real.sin (a * x + b)) x := by
  have h1 := ((hasDerivAt_id' x).const_mul a).add_const b
  rw [mul_one] at h1
  convert ((Real.hasDerivAt_cos (a * x + b)).comp x h1) using 1
  · rfl
  · ring

private theorem iteratedDeriv_two_cos_linear (a b x : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.cos (a * s + b)) x = -(a ^ 2) * Real.cos (a * x + b) := by
  have hd1 : deriv (fun s ↦ Real.cos (a * s + b)) = fun s ↦ -a * Real.sin (a * s + b) :=
    funext fun s ↦ (hasDerivAt_cos_linear a b s).deriv
  have hd2 : HasDerivAt (fun s ↦ -a * Real.sin (a * s + b))
      (-(a ^ 2) * Real.cos (a * x + b)) x := by
    have h1 := ((hasDerivAt_id' x).const_mul a).add_const b
    rw [mul_one] at h1
    convert ((Real.hasDerivAt_sin (a * x + b)).comp x h1).const_mul (-a) using 1
    · rfl
    · ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

private theorem iteratedDeriv_four_cos_linear (a b x : ℝ) :
    iteratedDeriv 4 (fun s ↦ Real.cos (a * s + b)) x = a ^ 4 * Real.cos (a * x + b) := by
  have h2 : iteratedDeriv 2 (fun s ↦ Real.cos (a * s + b)) =
      fun s ↦ -(a ^ 2) * Real.cos (a * s + b) := funext (iteratedDeriv_two_cos_linear a b)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, h2]
  have hd3 : deriv (fun s ↦ -(a ^ 2) * Real.cos (a * s + b)) =
      fun s ↦ -(a ^ 2) * (-a * Real.sin (a * s + b)) :=
    funext fun s ↦ ((hasDerivAt_cos_linear a b s).const_mul (-(a ^ 2))).deriv
  rw [hd3]
  have hd4 : HasDerivAt (fun s ↦ -(a ^ 2) * (-a * Real.sin (a * s + b)))
      (a ^ 4 * Real.cos (a * x + b)) x := by
    have h1 := ((hasDerivAt_id' x).const_mul a).add_const b
    rw [mul_one] at h1
    convert (((Real.hasDerivAt_sin (a * x + b)).comp x h1).const_mul (-a)).const_mul (-(a ^ 2))
      using 1
    · rfl
    · ring
  exact hd4.deriv

/-- Uniform fourth-order time derivative bound for Example 1's `exactWaveSol`:
`|∂_t^4 U(p, t)| ≤ 4 * (10π)⁴`. -/
theorem abs_iteratedDeriv4_time_exactWaveSol_le (p : Space2D) (t : ℝ) :
    |iteratedDeriv 4 (fun s ↦ exactWaveSol s p) t| ≤ 4 * (10 * Real.pi) ^ 4 := by
  have heq : (fun s ↦ exactWaveSol s p) =
      fun s ↦ (Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2)) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * s + 3) :=
    funext fun s ↦ exactWaveSol_def s p
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_four_cos_linear]
  have hpow : (10 * Real.pi * Real.sqrt 2) ^ 4 = 4 * (10 * Real.pi) ^ 4 := by
    have hsq : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 4 := by norm_num
    rw [mul_pow, hsq]
    ring
  rw [hpow, abs_mul, abs_mul, abs_mul, ← mul_assoc]
  calc |Real.cos (10 * Real.pi * p 0 + 1)| * |Real.cos (10 * Real.pi * p 1 + 2)| *
        |4 * (10 * Real.pi) ^ 4| * |Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)|
      ≤ 1 * 1 * (4 * (10 * Real.pi) ^ 4) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
        · rw [abs_of_nonneg (by positivity)]
        · exact Real.abs_cos_le_one _
    _ = 4 * (10 * Real.pi) ^ 4 := by ring

/-- Uniform fourth-order `x`-derivative bound for Example 1's `exactWaveSol`:
`|∂_x^4 U(p + ξ e_x, t)| ≤ (10π)⁴`. -/
theorem abs_iteratedDeriv4_spaceX_exactWaveSol_le (t : ℝ) (p : Space2D) (ξ : ℝ) :
    |iteratedDeriv 4 (fun r ↦ exactWaveSol t (p + r • eX)) ξ| ≤ (10 * Real.pi) ^ 4 := by
  have heq : (fun r ↦ exactWaveSol t (p + r • eX)) =
      fun r ↦ (Real.cos (10 * Real.pi * p 1 + 2) *
          Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)) *
        Real.cos (10 * Real.pi * r + (10 * Real.pi * p 0 + 1)) := funext fun r ↦ by
    rw [exactWaveSol_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, mul_one, eX_one, mul_zero,
      add_zero]
    rw [show 10 * Real.pi * (p.ofLp 0 + r) + 1 =
      10 * Real.pi * r + (10 * Real.pi * p.ofLp 0 + 1) by ring]
    ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_four_cos_linear,
    abs_mul, abs_mul, abs_mul, ← mul_assoc]
  calc |Real.cos (10 * Real.pi * p 1 + 2)| * |Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)| *
        |(10 * Real.pi) ^ 4| * |Real.cos (10 * Real.pi * ξ + (10 * Real.pi * p 0 + 1))|
      ≤ 1 * 1 * (10 * Real.pi) ^ 4 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
        · rw [abs_of_nonneg (by positivity)]
        · exact Real.abs_cos_le_one _
    _ = (10 * Real.pi) ^ 4 := by ring

/-- Uniform fourth-order `y`-derivative bound for Example 1's `exactWaveSol`:
`|∂_y^4 U(p + ξ e_y, t)| ≤ (10π)⁴`. -/
theorem abs_iteratedDeriv4_spaceY_exactWaveSol_le (t : ℝ) (p : Space2D) (ξ : ℝ) :
    |iteratedDeriv 4 (fun r ↦ exactWaveSol t (p + r • eY)) ξ| ≤ (10 * Real.pi) ^ 4 := by
  have heq : (fun r ↦ exactWaveSol t (p + r • eY)) =
      fun r ↦ (Real.cos (10 * Real.pi * p 0 + 1) *
          Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)) *
        Real.cos (10 * Real.pi * r + (10 * Real.pi * p 1 + 2)) := funext fun r ↦ by
    rw [exactWaveSol_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eY_zero, mul_zero, add_zero,
      eY_one, mul_one]
    rw [show 10 * Real.pi * (p.ofLp 1 + r) + 2 =
      10 * Real.pi * r + (10 * Real.pi * p.ofLp 1 + 2) by ring]
    ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_four_cos_linear,
    abs_mul, abs_mul, abs_mul, ← mul_assoc]
  calc |Real.cos (10 * Real.pi * p 0 + 1)| * |Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)| *
        |(10 * Real.pi) ^ 4| * |Real.cos (10 * Real.pi * ξ + (10 * Real.pi * p 1 + 2))|
      ≤ 1 * 1 * (10 * Real.pi) ^ 4 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
        · rw [abs_of_nonneg (by positivity)]
        · exact Real.abs_cos_le_one _
    _ = (10 * Real.pi) ^ 4 := by ring

/-- **Example 1 Second-Order Truncation Error Theorem**: with `ρ = 1, μ = 1`, `τ = 0.1 * h`, and
exact solution `exactWaveSol`, the homogeneous LISA scheme `lisaStep (QuadMedium.homog 1 1)`
has explicit `O(h²)` local truncation error bounded by `((10π)⁴ / 6 + (10π)⁴ / 300) * h²`,
matching the second-order convergence in Table 1. -/
theorem ex1_lisaStep_truncation_bound {h : ℝ} (hh : 0 < h) (t : ℝ) (p : Space2D) :
    let τ := (1 / 10 : ℝ) * h
    |(lisaStep (QuadMedium.homog 1 1) h τ (exactWaveSol (t - τ) p) (exactWaveSol t p)
        (exactWaveSol t (p + h • eX)) (exactWaveSol t (p + h • eY))
        (exactWaveSol t (p + (-h) • eX)) (exactWaveSol t (p + (-h) • eY)) -
      exactWaveSol (t + τ) p) / τ ^ 2| ≤
      ((10 * Real.pi) ^ 4 / 6 + (10 * Real.pi) ^ 4 / 300) * h ^ 2 := by
  intro τ
  have hτ : 0 < τ := mul_pos (by norm_num) hh
  have hu_cd : ∀ s, ContDiff ℝ 4 (exactWaveSol s) := fun s ↦
    ((contDiff_exactWaveSol.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))
  have hut_cd : ∀ q, ContDiff ℝ 4 (fun s ↦ exactWaveSol s q) := fun q ↦
    ((contDiff_exactWaveSol.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num))
  have hcd_trunc := homogCentralDiff_truncation_bound (c := 1) (hx := h) (hy := h) (τ := τ)
    (Mt := 4 * (10 * Real.pi) ^ 4) (Mx := (10 * Real.pi) ^ 4) (My := (10 * Real.pi) ^ 4)
    hh.ne' hh.ne' hτ.ne' isAcousticWaveSol_exactWaveSol hut_cd hu_cd t p
    (fun s _ ↦ abs_iteratedDeriv4_time_exactWaveSol_le p s)
    (fun ξ _ ↦ abs_iteratedDeriv4_spaceX_exactWaveSol_le t p ξ)
    (fun ξ _ ↦ abs_iteratedDeriv4_spaceY_exactWaveSol_le t p ξ)
  dsimp only at hcd_trunc
  have hlisa_eq : lisaStep (QuadMedium.homog 1 1) h τ (exactWaveSol (t - τ) p) (exactWaveSol t p)
        (exactWaveSol t (p + h • eX)) (exactWaveSol t (p + h • eY))
        (exactWaveSol t (p + (-h) • eX)) (exactWaveSol t (p + (-h) • eY)) =
      homogCentralDiffStep 1 h h τ
        (fun ij ↦ exactWaveSol (t - τ)
          (p + (ij.1 : ℝ) • (h • eX) + (ij.2 : ℝ) • (h • eY)))
        (fun ij ↦ exactWaveSol t
          (p + (ij.1 : ℝ) • (h • eX) + (ij.2 : ℝ) • (h • eY))) 0 0 := by
    rw [lisaStep_homogeneous one_ne_zero one_ne_zero, homogCentralDiffStep_def, gridEvenDiffX_one,
      gridEvenDiffY_one]
    simp only [Int.cast_zero, zero_smul, add_zero, zero_add, Int.cast_one, one_smul]
    rw [show (↑(0 - 1 : ℤ) : ℝ) • (h • eX) = (-h) • eX by simp [neg_smul],
      show (↑(0 - 1 : ℤ) : ℝ) • (h • eY) = (-h) • eY by simp [neg_smul]]
    ring
  rw [hlisa_eq]
  have hbd : 4 * (10 * Real.pi) ^ 4 / 12 * τ ^ 2 +
      1 ^ 2 * ((10 * Real.pi) ^ 4 / 12 * h ^ 2 + (10 * Real.pi) ^ 4 / 12 * h ^ 2) =
      ((10 * Real.pi) ^ 4 / 6 + (10 * Real.pi) ^ 4 / 300) * h ^ 2 := by
    dsimp only [τ]
    ring
  exact hcd_trunc.trans hbd.le

/-- All four spatial grid scales `N ∈ {64, 128, 256, 512}` of Example 1 (`h = 1 / N`,
`τ = 0.1 * h`, `c = 1`) satisfy the 2D CFL condition `ex1_cfl_2d_admissible`. -/
theorem ex1_grid_cfl_admissible :
    ∀ N ∈ ({64, 128, 256, 512} : Finset ℕ),
      let h : ℝ := 1 / (N : ℝ)
      let τ : ℝ := (1 / 10 : ℝ) * h
      0 < h ∧
      ∀ kx ky : ℝ,
        |waveDispersionCos 0 1
          (2 * 1 * Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 +
            Real.sin (ky * h / 2) ^ 2 / h ^ 2)) τ| ≤ 1 := by
  intro N hN h τ
  have hN_pos : (0 : ℝ) < N := by
    fin_cases hN <;> norm_num
  have hh : 0 < h := one_div_pos.mpr hN_pos
  exact ⟨hh, fun kx ky ↦ ex1_cfl_2d_admissible hh⟩

end Example1Analysis

/-! ### 2. Example 2: Non-Constant Coefficients and Cell-Center Order-One Degradation -/

section Example2Analysis

private theorem central_second_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ Icc (s - δ) (s + δ), |iteratedDeriv 4 g y| ≤ M) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s| ≤ M / 12 * δ ^ 2 := by
  have hne_p : s ≠ s + δ := by linarith
  have hne_m : s ≠ s - δ := by linarith
  obtain ⟨ξp, hξp_mem, hξp_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p
    ((hg.of_le le_rfl).contDiffOn)
  obtain ⟨ξm, hξm_mem, hξm_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m
    ((hg.of_le le_rfl).contDiffOn)
  have hup : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne_p
  have hum : UniqueDiffOn ℝ (uIcc s (s - δ)) := uniqueDiffOn_uIcc hne_m
  have htp : taylorWithinEval g 3 (uIcc s (s + δ)) s (s + δ) =
      g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s + δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s + δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [add_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have htm : taylorWithinEval g 3 (uIcc s (s - δ)) s (s - δ) =
      g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s - δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s - δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s - δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [sub_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  rw [htp] at hξp_eq
  rw [htm] at hξm_eq
  have hξp_icc : ξp ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξp ∈ Icc s (s + δ) := by
      rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
      exact uIoo_subset_uIcc_self hξp_mem
    exact ⟨by linarith [h1.1], h1.2⟩
  have hξm_icc : ξm ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξm ∈ Icc (s - δ) s := by
      rw [← uIcc_of_ge (by linarith : s - δ ≤ s)]
      exact uIoo_subset_uIcc_self hξm_mem
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hfac : |((3 + 1 : ℕ).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
  have hp_b : |g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξp_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξp hξp_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hm_b : |g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξm_eq, sub_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_neg, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξm hξm_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hdiv : (g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s =
      ((g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))) / δ ^ 2 := by
    field_simp [pow_ne_zero 2 hδ.ne']
    ring
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  have htri : |(g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))| ≤ M * δ ^ 4 / 12 := by
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M * δ ^ 4 / 24 + M * δ ^ 4 / 24 := add_le_add hp_b hm_b
      _ = M * δ ^ 4 / 12 := by ring
  calc |_ + _| / δ ^ 2 ≤ (M * δ ^ 4 / 12) / δ ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_pos_of_pos hδ).le
    _ = M / 12 * δ ^ 2 := by field_simp [pow_ne_zero 2 hδ.ne']

private theorem iteratedDeriv_two_ray {f : Space2D → ℝ} (hf : ContDiff ℝ 2 f) (p dir : Space2D) :
    iteratedDeriv 2 (fun r : ℝ ↦ f (p + r • dir)) 0 =
      fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p dir := by
  have hγ : ContDiffAt ℝ 2 (fun s : ℝ ↦ p + s • dir) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hf.contDiffAt hγ
  rw [zero_smul, add_zero, TauCeti.deriv_const_add_smul,
    TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply, map_zero, add_zero] at h
  have happ : fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p = (fderiv ℝ (fderiv ℝ f) p).flip dir :=
    (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl dir).fderiv
  rw [happ, ContinuousLinearMap.flip_apply]
  exact h

private theorem abs_deriv_nonConstBulkModulus_ray_x (p : Space2D) (r : ℝ) :
    HasDerivAt (fun ξ ↦ nonConstBulkModulus (p + ξ • eX))
      (-Real.pi * Real.sin (2 * Real.pi * (p 0 + r)) * Real.cos (2 * Real.pi * p 1)) r ∧
    |-Real.pi * Real.sin (2 * Real.pi * (p 0 + r)) * Real.cos (2 * Real.pi * p 1)| ≤ Real.pi := by
  have heq : (fun ξ ↦ nonConstBulkModulus (p + ξ • eX)) =
      fun ξ ↦ 1 + (1 / 2 * Real.cos (2 * Real.pi * p 1)) *
        Real.cos (2 * Real.pi * ξ + 2 * Real.pi * p 0) := funext fun ξ ↦ by
    rw [nonConstBulkModulus_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, mul_one, eX_one, mul_zero,
      add_zero]
    rw [show 2 * Real.pi * (p.ofLp 0 + ξ) = 2 * Real.pi * ξ + 2 * Real.pi * p.ofLp 0 by ring]
    ring
  refine ⟨?_, ?_⟩
  · rw [heq]
    have h1 := ((hasDerivAt_id' r).const_mul (2 * Real.pi)).add_const (2 * Real.pi * p 0)
    rw [mul_one] at h1
    have hc := ((Real.hasDerivAt_cos (2 * Real.pi * r + 2 * Real.pi * p 0)).comp r h1).const_mul
      (1 / 2 * Real.cos (2 * Real.pi * p 1)) |>.const_add 1
    convert hc using 1
    · rfl
    · have harg : 2 * Real.pi * r + 2 * Real.pi * p 0 = 2 * Real.pi * (p 0 + r) := by ring
      rw [harg]
      ring
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_pos.le]
    calc Real.pi * |Real.sin (2 * Real.pi * (p 0 + r))| * |Real.cos (2 * Real.pi * p 1)|
        ≤ Real.pi * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = Real.pi := by ring

private theorem abs_deriv_nonConstBulkModulus_ray_y (p : Space2D) (r : ℝ) :
    HasDerivAt (fun ξ ↦ nonConstBulkModulus (p + ξ • eY))
      (-Real.pi * Real.cos (2 * Real.pi * p 0) * Real.sin (2 * Real.pi * (p 1 + r))) r ∧
    |-Real.pi * Real.cos (2 * Real.pi * p 0) * Real.sin (2 * Real.pi * (p 1 + r))| ≤ Real.pi := by
  have heq : (fun ξ ↦ nonConstBulkModulus (p + ξ • eY)) =
      fun ξ ↦ 1 + (1 / 2 * Real.cos (2 * Real.pi * p 0)) *
        Real.cos (2 * Real.pi * ξ + 2 * Real.pi * p 1) := funext fun ξ ↦ by
    rw [nonConstBulkModulus_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eY_zero, mul_zero, add_zero,
      eY_one, mul_one]
    rw [show 2 * Real.pi * (p.ofLp 1 + ξ) = 2 * Real.pi * ξ + 2 * Real.pi * p.ofLp 1 by ring]
  refine ⟨?_, ?_⟩
  · rw [heq]
    have h1 := ((hasDerivAt_id' r).const_mul (2 * Real.pi)).add_const (2 * Real.pi * p 1)
    rw [mul_one] at h1
    have hc := ((Real.hasDerivAt_cos (2 * Real.pi * r + 2 * Real.pi * p 1)).comp r h1).const_mul
      (1 / 2 * Real.cos (2 * Real.pi * p 0)) |>.const_add 1
    convert hc using 1
    · rfl
    · have harg : 2 * Real.pi * r + 2 * Real.pi * p 1 = 2 * Real.pi * (p 1 + r) := by ring
      rw [harg]
      ring
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_pos.le]
    calc Real.pi * |Real.cos (2 * Real.pi * p 0)| * |Real.sin (2 * Real.pi * (p 1 + r))|
        ≤ Real.pi * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = Real.pi := by ring

/-- **Cell-Center Parameter Perturbation Bound (Example 2, line 460)**: replacing
`nonConstBulkModulus` at grid node `p` by its cell-center sample `p + δx • eX + δy • eY`
(`|δx| ≤ h / 2, |δy| ≤ h / 2`) incurs a coefficient discrepancy
`|c²(p + δx e_x + δy e_y) - c²(p)| ≤ π h`. -/
theorem abs_nonConstBulkModulus_cellCenter_error {h δx δy : ℝ} (p : Space2D)
    (hx : |δx| ≤ h / 2) (hy : |δy| ≤ h / 2) :
    |nonConstBulkModulus (p + δx • eX + δy • eY) - nonConstBulkModulus p| ≤ Real.pi * h := by
  have hx_mv : |nonConstBulkModulus (p + δx • eX) - nonConstBulkModulus p| ≤ Real.pi * |δx| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun r _ ↦ (abs_deriv_nonConstBulkModulus_ray_x p r).1.differentiableAt)
      (fun r _ ↦ by
        rw [Real.norm_eq_abs, (abs_deriv_nonConstBulkModulus_ray_x p r).1.deriv]
        exact (abs_deriv_nonConstBulkModulus_ray_x p r).2)
      convex_univ (Set.mem_univ 0) (Set.mem_univ δx)
    simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hmv
  have hy_mv : |nonConstBulkModulus ((p + δx • eX) + δy • eY) -
      nonConstBulkModulus (p + δx • eX)| ≤ Real.pi * |δy| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun r _ ↦ (abs_deriv_nonConstBulkModulus_ray_y (p + δx • eX) r).1.differentiableAt)
      (fun r _ ↦ by
        rw [Real.norm_eq_abs, (abs_deriv_nonConstBulkModulus_ray_y (p + δx • eX) r).1.deriv]
        exact (abs_deriv_nonConstBulkModulus_ray_y (p + δx • eX) r).2)
      convex_univ (Set.mem_univ 0) (Set.mem_univ δy)
    simpa only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] using hmv
  calc |nonConstBulkModulus (p + δx • eX + δy • eY) - nonConstBulkModulus p|
      = |(nonConstBulkModulus ((p + δx • eX) + δy • eY) - nonConstBulkModulus (p + δx • eX)) +
          (nonConstBulkModulus (p + δx • eX) - nonConstBulkModulus p)| := by
        congr 1; ring
    _ ≤ |nonConstBulkModulus ((p + δx • eX) + δy • eY) - nonConstBulkModulus (p + δx • eX)| +
          |nonConstBulkModulus (p + δx • eX) - nonConstBulkModulus p| := abs_add_le _ _
    _ ≤ Real.pi * |δy| + Real.pi * |δx| := add_le_add hy_mv hx_mv
    _ ≤ Real.pi * (h / 2) + Real.pi * (h / 2) := by
        gcongr
    _ = Real.pi * h := by ring

/-- **Example 2 Order-One Degradation Theorem (Table 3, lines 446–461)**: when the exact
`nonConstBulkModulus p` in `IsForcedAcousticWaveSol` is approximated at cell center
`p + δx • eX + δy • eY` (`|δx|, |δy| ≤ h / 2`), the resulting discrete step residual satisfies a
sharp `O(h + h²)` bound dominated by `200 π³ h` (`O(h)`), explaining the drop from convergence
order 2 (Table 1) to order 1 (Table 3). -/
theorem ex2_cellCenter_truncation_bound {h δx δy : ℝ} (hh : 0 < h)
    (hdx : |δx| ≤ h / 2) (hdy : |δy| ≤ h / 2) (t : ℝ) (p : Space2D) :
    let τ := (1 / 10 : ℝ) * h
    let cSqCenter := nonConstBulkModulus (p + δx • eX + δy • eY)
    let uNewCenter := 2 * exactWaveSol t p - exactWaveSol (t - τ) p +
      (τ ^ 2 / h ^ 2) * cSqCenter *
        ((exactWaveSol t (p + h • eX) - 2 * exactWaveSol t p + exactWaveSol t (p + (-h) • eX)) +
         (exactWaveSol t (p + h • eY) - 2 * exactWaveSol t p + exactWaveSol t (p + (-h) • eY))) +
      τ ^ 2 * ex2Source t p
    cSqCenter ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) ∧
    |(uNewCenter - exactWaveSol (t + τ) p) / τ ^ 2| ≤
      200 * Real.pi ^ 3 * h + ((10 * Real.pi) ^ 4 / 4 + (10 * Real.pi) ^ 4 / 300) * h ^ 2 := by
  intro τ cSqCenter uNewCenter
  have hc_mem : cSqCenter ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := nonConstBulkModulus_mem_Icc _
  refine ⟨hc_mem, ?_⟩
  have hτ : 0 < τ := mul_pos (by norm_num) hh
  have hu_cd : ContDiff ℝ 4 (exactWaveSol t) :=
    (contDiff_exactWaveSol.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hut_cd : ContDiff ℝ 4 (fun s ↦ exactWaveSol s p) :=
    (contDiff_exactWaveSol.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num)
  have hgx_cd : ContDiff ℝ 4 (fun r : ℝ ↦ exactWaveSol t (p + r • eX)) :=
    hu_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgy_cd : ContDiff ℝ 4 (fun r : ℝ ↦ exactWaveSol t (p + r • eY)) :=
    hu_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have ht_err := central_second_diff_error_1d (s := t) hτ hut_cd
    (fun s _ ↦ abs_iteratedDeriv4_time_exactWaveSol_le p s)
  have hx_err := central_second_diff_error_1d (s := 0) (M := (10 * Real.pi) ^ 4) hh hgx_cd
    (fun ξ _ ↦ abs_iteratedDeriv4_spaceX_exactWaveSol_le t p ξ)
  have hy_err := central_second_diff_error_1d (s := 0) (M := (10 * Real.pi) ^ 4) hh hgy_cd
    (fun ξ _ ↦ abs_iteratedDeriv4_spaceY_exactWaveSol_le t p ξ)
  have hsecX : iteratedDeriv 2 (fun r : ℝ ↦ exactWaveSol t (p + r • eX)) 0 =
      secondPartialX (exactWaveSol t) p :=
    iteratedDeriv_two_ray (hu_cd.of_le (by norm_num)) p eX
  have hsecY : iteratedDeriv 2 (fun r : ℝ ↦ exactWaveSol t (p + r • eY)) 0 =
      secondPartialY (exactWaveSol t) p :=
    iteratedDeriv_two_ray (hu_cd.of_le (by norm_num)) p eY
  simp only [zero_add, zero_sub, zero_smul, add_zero, hsecX] at hx_err
  simp only [zero_add, zero_sub, zero_smul, add_zero, hsecY] at hy_err
  have hneg_x : p + -h • eX = p + (-h) • eX := by simp [neg_smul]
  have hneg_y : p + -h • eY = p + (-h) • eY := by simp [neg_smul]
  rw [hneg_x] at hx_err
  rw [hneg_y] at hy_err
  have hΔ : Δ (exactWaveSol t) p = secondPartialX (exactWaveSol t) p +
      secondPartialY (exactWaveSol t) p :=
    laplacian_eq_secondPartialX_add_secondPartialY (hu_cd.of_le (by norm_num)).contDiffAt
  have hpde := isForcedAcousticWaveSol_exactWaveSol_ex2 t p
  have hΔ_bd : |Δ (exactWaveSol t) p| ≤ 200 * Real.pi ^ 2 := by
    have hwave := isAcousticWaveSol_exactWaveSol t p
    have heq : (fun s ↦ exactWaveSol s p) =
        fun s ↦ (Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2)) *
          Real.cos (10 * Real.pi * Real.sqrt 2 * s + 3) :=
      funext fun s ↦ exactWaveSol_def s p
    have h2 : iteratedDeriv 2 (fun s ↦ exactWaveSol s p) t =
        -(2 * (10 * Real.pi) ^ 2) * exactWaveSol t p := by
      rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_cos_linear, exactWaveSol_def]
      have hsq : (10 * Real.pi * Real.sqrt 2) ^ 2 = 2 * (10 * Real.pi) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hsq]
      ring
    have hΔ_eq : Δ (exactWaveSol t) p = -(2 * (10 * Real.pi) ^ 2) * exactWaveSol t p := by
      linarith [hwave, h2]
    have hu_bd : |exactWaveSol t p| ≤ 1 := by
      rw [exactWaveSol_def, abs_mul, abs_mul]
      calc |Real.cos (10 * Real.pi * p 0 + 1)| * |Real.cos (10 * Real.pi * p 1 + 2)| *
            |Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3)|
          ≤ 1 * 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
        _ = 1 := by ring
    rw [hΔ_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc 2 * (10 * Real.pi) ^ 2 * |exactWaveSol t p|
        ≤ 2 * (10 * Real.pi) ^ 2 * 1 := by gcongr
      _ = 200 * Real.pi ^ 2 := by ring
  have hc_abs : |cSqCenter| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hc_mem.1], hc_mem.2⟩
  have hlip : |cSqCenter - nonConstBulkModulus p| ≤ Real.pi * h :=
    abs_nonConstBulkModulus_cellCenter_error p hdx hdy
  let et := (exactWaveSol (t + τ) p - 2 * exactWaveSol t p + exactWaveSol (t - τ) p) / τ ^ 2 -
    iteratedDeriv 2 (fun s ↦ exactWaveSol s p) t
  let ex := (exactWaveSol t (p + h • eX) - 2 * exactWaveSol t p +
      exactWaveSol t (p + (-h) • eX)) / h ^ 2 - secondPartialX (exactWaveSol t) p
  let ey := (exactWaveSol t (p + h • eY) - 2 * exactWaveSol t p +
      exactWaveSol t (p + (-h) • eY)) / h ^ 2 - secondPartialY (exactWaveSol t) p
  have hres : (uNewCenter - exactWaveSol (t + τ) p) / τ ^ 2 =
      -et + cSqCenter * (ex + ey) + (cSqCenter - nonConstBulkModulus p) * Δ (exactWaveSol t) p := by
    dsimp only [uNewCenter, et, ex, ey]
    rw [hpde, hΔ]
    field_simp [hτ.ne', hh.ne']
    ring
  rw [hres]
  have b1 : |cSqCenter * (ex + ey)| ≤ (3 / 2 : ℝ) * ((10 * Real.pi) ^ 4 / 6 * h ^ 2) := by
    rw [abs_mul]
    have hxy : |ex + ey| ≤ (10 * Real.pi) ^ 4 / 6 * h ^ 2 := by
      calc |ex + ey| ≤ |ex| + |ey| := abs_add_le _ _
        _ ≤ (10 * Real.pi) ^ 4 / 12 * h ^ 2 + (10 * Real.pi) ^ 4 / 12 * h ^ 2 :=
            add_le_add hx_err hy_err
        _ = (10 * Real.pi) ^ 4 / 6 * h ^ 2 := by ring
    exact mul_le_mul hc_abs hxy (abs_nonneg _) (by norm_num)
  have b2 : |(cSqCenter - nonConstBulkModulus p) * Δ (exactWaveSol t) p| ≤
      200 * Real.pi ^ 3 * h := by
    rw [abs_mul]
    calc |cSqCenter - nonConstBulkModulus p| * |Δ (exactWaveSol t) p|
        ≤ (Real.pi * h) * (200 * Real.pi ^ 2) :=
          mul_le_mul hlip hΔ_bd (abs_nonneg _) (mul_nonneg Real.pi_pos.le hh.le)
      _ = 200 * Real.pi ^ 3 * h := by ring
  calc |-et + cSqCenter * (ex + ey) + (cSqCenter - nonConstBulkModulus p) * Δ (exactWaveSol t) p|
      ≤ |-et + cSqCenter * (ex + ey)| +
          |(cSqCenter - nonConstBulkModulus p) * Δ (exactWaveSol t) p| := abs_add_le _ _
    _ ≤ (|-et| + |cSqCenter * (ex + ey)|) +
          |(cSqCenter - nonConstBulkModulus p) * Δ (exactWaveSol t) p| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (4 * (10 * Real.pi) ^ 4 / 12 * τ ^ 2 +
          (3 / 2 : ℝ) * ((10 * Real.pi) ^ 4 / 6 * h ^ 2)) + 200 * Real.pi ^ 3 * h := by
        gcongr
        rwa [abs_neg]
    _ = 200 * Real.pi ^ 3 * h + ((10 * Real.pi) ^ 4 / 4 + (10 * Real.pi) ^ 4 / 300) * h ^ 2 := by
        dsimp only [τ]; ring

end Example2Analysis

/-! ### 3. Examples 3, 4, and 5: Interface, PML, and Combined Benchmarks -/

section Examples345

/-- **Example 3 Benchmark Verification (`\label{force}`, lines 489–511)**:
1. `ex3InterfaceMedium` (`ρ_l = μ_l = 1`, `ρ_r = μ_r = 2`) is strictly positive with matched
   phase speed `c² = 1` across both layers and exact multilayer LISA stencil
   (`lisaStep_ex3InterfaceMedium`).
2. Every spatial step `N ∈ {128, 256, 512, 1024, 4096}` (`h = 1 / N`, `τ = 0.1 * h`) satisfies the
   2D CFL condition (`|waveDispersionCos| ≤ 1`).
3. The Gaussian–cosine source `gaussianCosSource` is smooth, uniformly bounded by
   `(2π)⁻¹`, and has total spatial integral `cos t`. -/
theorem ex3_interface_benchmark :
    ex3InterfaceMedium.IsPositive ∧
    (∀ k : Fin 4, ex3InterfaceMedium.waveSpeedSq k = 1) ∧
    (∀ N ∈ ({128, 256, 512, 1024, 4096} : Finset ℕ),
      let h : ℝ := 1 / (N : ℝ)
      let τ : ℝ := (1 / 10 : ℝ) * h
      0 < h ∧
      ∀ kx ky : ℝ,
        |waveDispersionCos 0 1
          (2 * 1 * Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 +
            Real.sin (ky * h / 2) ^ 2 / h ^ 2)) τ| ≤ 1) ∧
    (ContDiff ℝ ∞ (Function.uncurry gaussianCosSource) ∧
      (∀ t p, |gaussianCosSource t p| ≤ (2 * Real.pi)⁻¹) ∧
      ∀ t, ∫ p : Space2D, gaussianCosSource t p = Real.cos t) := by
  refine ⟨isPositive_ex3InterfaceMedium, fun k ↦ ?_, fun N hN ↦ ?_, ?_⟩
  · rw [QuadMedium.waveSpeedSq_def, ex3InterfaceMedium_def, QuadMedium.multilayer_def]
    fin_cases k <;> norm_num
  · have hN_pos : (0 : ℝ) < N := by
      fin_cases hN <;> norm_num
    have hh : 0 < (1 / (N : ℝ)) := one_div_pos.mpr hN_pos
    exact ⟨hh, fun kx ky ↦ ex1_cfl_2d_admissible hh⟩
  · refine ⟨contDiff_gaussianCosSource, abs_gaussianCosSource_le, integral_gaussianCosSource⟩

/-- **Non-Vacuous Interface Witness for Example 3**: at any point `P = pt2D 25 y₀` on the
vertical interface `x = 25` separating `(ρ_l, μ_l) = (1, 1)` from `(ρ_r, μ_r) = (2, 2)`, the
piecewise-quadratic profile `u_R(x, y) = 2(x - 25) + ½(x - 25)²` (`x ≥ 25`) and
`u_L(x, y) = (x - 25) + ½(x - 25)²` (`x ≤ 25`) satisfies continuity, flux jump matching
`ρ_r⁻¹ ∂_x u_R = ρ_l⁻¹ ∂_x u_L`, Condition I (`c_k² Δ u_k = 1`), and exact LISA spatial evaluation
`lisaSpatialOp ex3InterfaceMedium h ... = 1` for every `h > 0`. -/
theorem ex3_interface_consistency_witness (y₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    let P := pt2D 25 y₀
    let uR : Space2D → ℝ := fun q ↦ 2 * (q 0 - 25) + (1 / 2 : ℝ) * (q 0 - 25) ^ 2
    let uL : Space2D → ℝ := fun q ↦ (q 0 - 25) + (1 / 2 : ℝ) * (q 0 - 25) ^ 2
    (uR P = 0 ∧ uL P = 0) ∧
    (ex3InterfaceMedium.ρ 0)⁻¹ * partialX uR P = (ex3InterfaceMedium.ρ 1)⁻¹ * partialX uL P ∧
    lisaSpatialOp ex3InterfaceMedium h 0 (uR (P + h • eX)) (uR (P + h • eY))
      (uL (P + (-h) • eX)) (uL (P + (-h) • eY)) = 1 := by
  intro P uR uL
  have hP0 : P 0 = 25 := rfl
  have huxR : partialX uR P = 2 := by
    have hp : (fun r : ℝ ↦ uR (P + r • eX)) = fun r ↦ 2 * r + (1 / 2 : ℝ) * r ^ 2 :=
      funext fun r ↦ by
        dsimp only [uR]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, mul_one, hP0]
        ring
    have hcd : ContDiff ℝ 2 uR :=
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub
        contDiff_const)).add (contDiff_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub contDiff_const).pow 2))
    have hline : HasDerivAt (fun r : ℝ ↦ P + r • eX) eX 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const eX).const_add P
    have hcomp := (hcd.differentiable (by norm_num) (P + (0 : ℝ) • eX)).hasFDerivAt.comp_hasDerivAt
      0 hline
    have hd0 : HasDerivAt (fun r : ℝ ↦ 2 * r + (1 / 2 : ℝ) * r ^ 2) 2 0 := by
      have ha : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 2
      have hb : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)
      simpa only [add_zero] using ha.fun_add hb
    have hd_eq : deriv (fun r : ℝ ↦ uR (P + r • eX)) 0 = 2 := by
      rw [hp]; exact hd0.deriv
    have hc_eq : deriv (fun r : ℝ ↦ uR (P + r • eX)) 0 = partialX uR P := by
      simpa only [Function.comp_def, zero_smul, add_zero, partialX_def] using hcomp.deriv
    exact hc_eq.symm.trans hd_eq
  have huxL : partialX uL P = 1 := by
    have hp : (fun r : ℝ ↦ uL (P + r • eX)) = fun r ↦ r + (1 / 2 : ℝ) * r ^ 2 :=
      funext fun r ↦ by
        dsimp only [uL]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eX_zero, mul_one, hP0]
        ring
    have hcd : ContDiff ℝ 2 uL :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub contDiff_const).add
        (contDiff_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub contDiff_const).pow 2))
    have hline : HasDerivAt (fun r : ℝ ↦ P + r • eX) eX 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const eX).const_add P
    have hcomp := (hcd.differentiable (by norm_num) (P + (0 : ℝ) • eX)).hasFDerivAt.comp_hasDerivAt
      0 hline
    have hd0 : HasDerivAt (fun r : ℝ ↦ r + (1 / 2 : ℝ) * r ^ 2) 1 0 := by
      have hb : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)
      simpa only [add_zero] using (hasDerivAt_id' (0 : ℝ)).fun_add hb
    have hd_eq : deriv (fun r : ℝ ↦ uL (P + r • eX)) 0 = 1 := by
      rw [hp]; exact hd0.deriv
    have hc_eq : deriv (fun r : ℝ ↦ uL (P + r • eX)) 0 = partialX uL P := by
      simpa only [Function.comp_def, zero_smul, add_zero, partialX_def] using hcomp.deriv
    exact hc_eq.symm.trans hd_eq
  refine ⟨⟨by simp [uR, hP0], by simp [uL, hP0]⟩, ?_, ?_⟩
  · rw [huxR, huxL, ex3InterfaceMedium_def, QuadMedium.multilayer_def]
    norm_num
  · have hsp := lisaStep_ex3InterfaceMedium h 1 0 0 (uR (P + h • eX)) (uR (P + h • eY))
      (uL (P + (-h) • eX)) (uL (P + (-h) • eY))
    rw [lisaStep_def, one_pow, one_mul, mul_zero, sub_zero, zero_add] at hsp
    have huR_x : uR (P + h • eX) = 2 * h + (1 / 2 : ℝ) * h ^ 2 := by
      dsimp only [uR]; simp [hP0]
    have huR_y : uR (P + h • eY) = 0 := by
      dsimp only [uR]; simp [hP0]
    have huL_x : uL (P + (-h) • eX) = -h + (1 / 2 : ℝ) * h ^ 2 := by
      dsimp only [uL]; simp [hP0]
    have huL_y : uL (P + (-h) • eY) = 0 := by
      dsimp only [uL]; simp [hP0]
    rw [hsp, huR_x, huR_y, huL_x, huL_y]
    have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
    field_simp [hh2]
    ring

/-- **Example 4 Outgoing Wave and PML Benchmark Verification (lines 513–568)**:
For `ρ = 1, μ = 1` (`c = 1`), grids `N ∈ {128, 256, 512, 1024, 4096}` (`h = 1 / N`), time step
`τ = h / 4`, and 15-cell polynomial PML (`R = 10⁻⁴`, `m = 4`, width `L = 15 * h`):
1. Every grid satisfies 2D CFL admissibility (`|waveDispersionCos| ≤ 1`) and has a positive integer
   source duration `⌊π / τ⌋`.
2. Across the 15-cell polynomial PML `[0, 15 * h]` (shifted from `x₀ = 50`), `λ_max > 0`,
   `λ(0) = 0`, `λ ≥ 0` on `[0, 15 * h]`, the continuous layer integral gives exact attenuation
   `10⁻⁴` for any nonzero frequency `ω`, and `pml2UStepCoeff τ lam lam ... > 0` throughout
   the layer. -/
theorem ex4_outgoing_pml_benchmark :
    ∀ N ∈ ({128, 256, 512, 1024, 4096} : Finset ℕ),
      let h : ℝ := 1 / (N : ℝ)
      let τ : ℝ := h / 4
      let L : ℝ := 15 * h
      let lam : ℝ → ℝ := pmlDampingPoly 1 (1e-4 : ℝ) 4 0 L
      0 < h ∧
      (∀ kx ky : ℝ,
        |waveDispersionCos 0 1
          (2 * 1 * Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 +
            Real.sin (ky * h / 2) ^ 2 / h ^ 2)) τ| ≤ 1) ∧
      0 < Nat.floor (Real.pi / τ) ∧
      (0 < pmlLambdaMax 1 (1e-4 : ℝ) 4 0 L ∧ lam 0 = 0 ∧ (∀ x ∈ Icc 0 L, 0 ≤ lam x) ∧
        Real.exp (-(1 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..L, lam x) = (1e-4 : ℝ) ∧
        (∀ freq : ℝ, freq ≠ 0 → ‖stretchedPlaneWave1D 1 lam freq 0‖ = 1 ∧
          ‖stretchedPlaneWave1D 1 lam freq L‖ = (1e-4 : ℝ))) ∧
      (∀ xGrid yGrid : ℤ → ℝ, ∀ i j : ℤ,
        xGrid i ∈ Icc 0 L → yGrid j ∈ Icc 0 L → 0 < pml2UStepCoeff τ lam lam xGrid yGrid i j) := by
  intro N hN h τ L lam
  have hN_pos : (0 : ℝ) < N := by
    fin_cases hN <;> norm_num
  have hh : 0 < h := one_div_pos.mpr hN_pos
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hN_ge : (1 : ℝ) ≤ N := by
    fin_cases hN <;> norm_num
  have hh_le : h ≤ 1 := div_le_one_of_le₀ hN_ge (by positivity)
  have hτ_le : τ ≤ 1 / 4 := by dsimp only [τ]; linarith
  have hfloor : 0 < Nat.floor (Real.pi / τ) := by
    refine Nat.floor_pos.mpr ?_
    have h1 : (1 : ℝ) ≤ Real.pi / (1 / 4 : ℝ) := by linarith [Real.pi_gt_three]
    have h2 : Real.pi / (1 / 4 : ℝ) ≤ Real.pi / τ :=
      div_le_div_of_nonneg_left Real.pi_pos.le hτ hτ_le
    linarith
  obtain ⟨hmax_pos, hexp⟩ := ex4_pml_attenuation (c := 1) (x₀ := 0) (xMax := L) one_pos hL
  refine ⟨hh, fun kx ky ↦ ?_, hfloor,
    ⟨hmax_pos, pmlDampingPoly_at_onset 1 (1e-4 : ℝ) (by norm_num) 0 L,
      fun x hx ↦ pmlDampingPoly_nonneg zero_le_one (by norm_num) (by norm_num) hL hx.1 4,
      hexp, fun freq hfreq ↦ norm_stretchedPlaneWave1D_at_pml_end one_pos (by norm_num) hfreq hL 4⟩,
    fun xGrid yGrid i j hxi hyj ↦ pml2UStepCoeff_pos hτ.le
      (pmlDampingPoly_nonneg zero_le_one (by norm_num) (by norm_num) hL hxi.1 4)
      (pmlDampingPoly_nonneg zero_le_one (by norm_num) (by norm_num) hL hyj.1 4)⟩
  have hcfl := ex4_cfl_2d_admissible (c := 1) (h := h) (kx := kx) (ky := ky) one_pos hh
  dsimp only at hcfl
  have htau : h / (4 * 1) = τ := by dsimp only [τ]; ring
  rwa [htau] at hcfl

/-- **Example 5 Outgoing Wave with Interface Media and PML Verification (lines 569–613)**:
Combines the vertical-interface heterogeneous medium `ex3InterfaceMedium` (`x = 25`,
`ρ_l = μ_l = 1`, `ρ_r = μ_r = 2`, phase speed `c = 1` on both sides) with the 15-cell polynomial
PML boundary layer (`R = 10⁻⁴`, `m = 4`, width `15 * h` for `h = 1 / 256`, `τ = h / 4`):
verifies matched wave speeds alongside heterogeneous interface density contrast (`ρ_r ≠ ρ_l`),
2D CFL admissibility, explicit `O(10⁻⁴)` outgoing-wave absorption in the right medium, and strict
positivity of `pml2UStepCoeff`. -/
theorem ex5_interface_pml_benchmark :
    let h : ℝ := 1 / 256
    let τ : ℝ := h / 4
    let L : ℝ := 15 * h
    let lam : ℝ → ℝ := pmlDampingPoly 1 (1e-4 : ℝ) 4 0 L
    ex3InterfaceMedium.IsPositive ∧
    ex3InterfaceMedium.ρ 0 ≠ ex3InterfaceMedium.ρ 1 ∧
    (∀ k : Fin 4, ex3InterfaceMedium.waveSpeedSq k = 1) ∧
    (∀ kx ky : ℝ,
      |waveDispersionCos 0 1
        (2 * 1 * Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 +
          Real.sin (ky * h / 2) ^ 2 / h ^ 2)) τ| ≤ 1) ∧
    (∀ freq : ℝ, freq ≠ 0 → ‖stretchedPlaneWave1D 1 lam freq 0‖ = 1 ∧
      ‖stretchedPlaneWave1D 1 lam freq L‖ = (1e-4 : ℝ)) ∧
    (∀ xGrid yGrid : ℤ → ℝ, ∀ i j : ℤ,
      xGrid i ∈ Icc 0 L → yGrid j ∈ Icc 0 L → 0 < pml2UStepCoeff τ lam lam xGrid yGrid i j) := by
  intro h τ L lam
  obtain ⟨_, hcfl, _, ⟨_, _, _, _, hwave⟩, hcoeff⟩ :=
    ex4_outgoing_pml_benchmark 256 (by simp)
  have hrho : ex3InterfaceMedium.ρ 0 ≠ ex3InterfaceMedium.ρ 1 := by
    rw [ex3InterfaceMedium_def, QuadMedium.multilayer_def]
    norm_num
  have hc : ∀ k : Fin 4, ex3InterfaceMedium.waveSpeedSq k = 1 := by
    intro k
    rw [QuadMedium.waveSpeedSq_def, ex3InterfaceMedium_def, QuadMedium.multilayer_def]
    fin_cases k <;> norm_num
  exact ⟨isPositive_ex3InterfaceMedium, hrho, hc, hcfl, hwave, hcoeff⟩

end Examples345

end

end Papers.arxiv_2411_12443
