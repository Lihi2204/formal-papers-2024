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

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion
public import Papers.arxiv_2411_12443.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Homogeneous Explicit Central-Difference Scheme and 2D CFL Stability (`arXiv:2411.12443`)

Formalization of the classical second-order explicit central-difference scheme for the homogeneous
2D acoustic wave equation from Section 2 (lines 65–70) of `main.tex`
(`arXiv:2411.12443`), together with its discrete wave-dispersion bridge and 2D
Courant–Friedrichs–Lewy (CFL) stability bounds for Examples 1 and 4:

1. `homogCentralDiffStep` and `homogCentralDiffEqualStep`, bridged to
   `NumericalAnalysis.gridEvenDiffX`, `NumericalAnalysis.gridEvenDiffY`,
   `NumericalAnalysis.gridAxisEvenDiff`, and `NumericalAnalysis.IsSymmetricWaveStep` via
   `discreteWaveOp2D`.
2. Sharp $O(\tau^2 + h_x^2 + h_y^2)$ local truncation error bound
   `homogCentralDiff_truncation_bound` on $C^4$ solutions of $\partial_t^2 u = c^2 \Delta u$.
3. Discrete 2D CFL dispersion admissibility `cfl_2d_admissible_waveDispersionCos` using
   `NumericalAnalysis.waveDispersionCos`, specialized to Example 1 ($\tau = 0.1 h$, $c = 1$) and
   Example 4 ($\tau = h / (4 c)$).

## Main declarations

* `Papers.arxiv_2411_12443.homogCentralDiffStep`,
  `Papers.arxiv_2411_12443.homogCentralDiffEqualStep`,
  `Papers.arxiv_2411_12443.homogCentralDiffStep_eq_equalStep`,
  `Papers.arxiv_2411_12443.discreteWaveOp2D`,
  `Papers.arxiv_2411_12443.isSymmetricWaveStep_of_homogCentralDiffEqualStep`,
  `Papers.arxiv_2411_12443.homogCentralDiff_truncation_bound`,
  `Papers.arxiv_2411_12443.cfl_2d_admissible_waveDispersionCos`,
  `Papers.arxiv_2411_12443.ex1_cfl_2d_admissible`,
  `Papers.arxiv_2411_12443.ex4_cfl_2d_admissible`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`):
  * Section 2 (lines 65–70): `homogCentralDiffStep`, `homogCentralDiffEqualStep`,
    `homogCentralDiff_truncation_bound`.
  * Section 4 (Example 1 line 398, Example 4 line 514): `cfl_2d_admissible_waveDispersionCos`,
    `ex1_cfl_2d_admissible`, `ex4_cfl_2d_admissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis
open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

noncomputable section

section HomogeneousScheme

/-- Second-order explicit central-difference update for the homogeneous acoustic wave equation on
a rectangular grid `(hx, hy)` with time step `τ` (Section 2, lines 66–68). -/
def homogCentralDiffStep (c hx hy τ : ℝ) (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  2 * uCurr (i, j) - uPrev (i, j) +
    τ ^ 2 * c ^ 2 *
      (gridEvenDiffX 1 uCurr (i, j) / hx ^ 2 + gridEvenDiffY 1 uCurr (i, j) / hy ^ 2)

/-- Equal-grid (`hx = hy = h`) explicit central-difference update for the homogeneous acoustic wave
equation. -/
def homogCentralDiffEqualStep (c h τ : ℝ) (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  2 * uCurr (i, j) - uPrev (i, j) + (τ ^ 2 * c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 uCurr (i, j)

/-- Definitional unfolding of `homogCentralDiffStep`. -/
theorem homogCentralDiffStep_def (c hx hy τ : ℝ) (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) :
    homogCentralDiffStep c hx hy τ uPrev uCurr i j =
      2 * uCurr (i, j) - uPrev (i, j) +
        τ ^ 2 * c ^ 2 *
          (gridEvenDiffX 1 uCurr (i, j) / hx ^ 2 + gridEvenDiffY 1 uCurr (i, j) / hy ^ 2) := rfl

/-- Definitional unfolding of `homogCentralDiffEqualStep`. -/
theorem homogCentralDiffEqualStep_def (c h τ : ℝ) (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) :
    homogCentralDiffEqualStep c h τ uPrev uCurr i j =
      2 * uCurr (i, j) - uPrev (i, j) +
        (τ ^ 2 * c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 uCurr (i, j) := rfl

/-- When `hx = hy = h`, `homogCentralDiffStep` reduces to `homogCentralDiffEqualStep`. -/
@[simp, grind =]
theorem homogCentralDiffStep_eq_equalStep (c h τ : ℝ) (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) :
    homogCentralDiffStep c h h τ uPrev uCurr i j =
      homogCentralDiffEqualStep c h τ uPrev uCurr i j := by
  rw [homogCentralDiffStep_def, homogCentralDiffEqualStep_def, gridAxisEvenDiff_def]
  ring

/-- Spatial discrete Laplacian linear operator `(c² / h²) • gridAxisEvenDiff 1` on `ℤ × ℤ → ℝ`. -/
def discreteWaveOp2D (c h : ℝ) : (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun u := fun ij ↦ (c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 u ij
  map_add' u v := by
    ext ij
    change (c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 (fun k ↦ u k + v k) ij = _
    rw [gridAxisEvenDiff_add, Pi.add_apply]
    ring
  map_smul' a u := by
    ext ij
    change (c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 (fun k ↦ a * u k) ij = _
    rw [gridAxisEvenDiff_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Evaluation of `discreteWaveOp2D`. -/
@[simp, grind =]
theorem discreteWaveOp2D_apply (c h : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteWaveOp2D c h u ij = (c ^ 2 / h ^ 2) * gridAxisEvenDiff 1 u ij := rfl

/-- Bridge to `PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion`: any grid trajectory
evolving by `homogCentralDiffEqualStep` satisfies the explicit symmetric three-level wave
recurrence `IsSymmetricWaveStep (discreteWaveOp2D c h) 0 1 τ 0 U n`. -/
theorem isSymmetricWaveStep_of_homogCentralDiffEqualStep {c h : ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    {U : ℤ → ℤ × ℤ → ℝ}
    (hstep : ∀ n i j, U (n + 1) (i, j) = homogCentralDiffEqualStep c h τ (U (n - 1)) (U n) i j)
    (n : ℤ) :
    IsSymmetricWaveStep (discreteWaveOp2D c h) 0 1 τ 0 U n := by
  rw [isSymmetricWaveStep_iff, centralSecondDiff_def]
  ext ⟨i, j⟩
  simp only [zero_smul, zero_add, one_smul, add_zero, Pi.sub_apply, Pi.zero_apply, sub_zero,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, discreteWaveOp2D_apply, hstep n i j,
    homogCentralDiffEqualStep_def]
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  field_simp [hτ2]
  ring

private theorem taylor_lagrange_degree3 {g : ℝ → ℝ} {a x M : ℝ} (hax : a ≠ x)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ uIcc a x, |iteratedDeriv 4 g y| ≤ M) :
    |g x - taylorWithinEval g 3 (uIcc a x) a x| ≤ M * |x - a| ^ 4 / 24 := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hax
    ((hg.of_le (by norm_num)).contDiffOn)
  rw [hξ_eq, abs_div, abs_mul, abs_pow]
  have hξ_u : ξ ∈ uIcc a x := uIoo_subset_uIcc_self hξ_mem
  have hfac : |((3 + 1 : ℕ).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
  rw [hfac]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM ξ hξ_u) (pow_nonneg (abs_nonneg _) 4)) (by norm_num)

private theorem central_second_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : δ ≠ 0)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ Icc (s - |δ|) (s + |δ|), |iteratedDeriv 4 g y| ≤ M) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s| ≤ M / 12 * δ ^ 2 := by
  have hsub_pos : s ≠ s + δ := fun h ↦ hδ (by linarith)
  have hsub_neg : s ≠ s - δ := fun h ↦ hδ (by linarith)
  have hIcc_pos : uIcc s (s + δ) ⊆ Icc (s - |δ|) (s + |δ|) := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [neg_abs_le δ, le_abs_self δ]
    · constructor <;> linarith [neg_abs_le δ, le_abs_self δ]
  have hIcc_neg : uIcc s (s - δ) ⊆ Icc (s - |δ|) (s + |δ|) := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> linarith [neg_abs_le δ, le_abs_self δ]
    · constructor <;> linarith [neg_abs_le δ, le_abs_self δ]
  have hp := taylor_lagrange_degree3 hsub_pos hg (fun y hy ↦ hM y (hIcc_pos hy))
  have hm := taylor_lagrange_degree3 hsub_neg hg (fun y hy ↦ hM y (hIcc_neg hy))
  have htp : taylorWithinEval g 3 (uIcc s (s + δ)) s (s + δ) =
      g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylor_within_apply]
    have hu : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hsub_pos
    have hm_s : s ∈ uIcc s (s + δ) := left_mem_uIcc
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left]
    have h0 : iteratedDerivWithin 0 g (uIcc s (s + δ)) s = g s := by simp
    have h1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    have h2 : iteratedDerivWithin 2 g (uIcc s (s + δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    have h3 : iteratedDerivWithin 3 g (uIcc s (s + δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    rw [h0, h1, h2, h3]
    norm_num [Nat.factorial]
    ring
  have htm : taylorWithinEval g 3 (uIcc s (s - δ)) s (s - δ) =
      g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylor_within_apply]
    have hu : UniqueDiffOn ℝ (uIcc s (s - δ)) := uniqueDiffOn_uIcc hsub_neg
    have hm_s : s ∈ uIcc s (s - δ) := left_mem_uIcc
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_sub_cancel_left]
    have h0 : iteratedDerivWithin 0 g (uIcc s (s - δ)) s = g s := by simp
    have h1 : iteratedDerivWithin 1 g (uIcc s (s - δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    have h2 : iteratedDerivWithin 2 g (uIcc s (s - δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    have h3 : iteratedDerivWithin 3 g (uIcc s (s - δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    rw [h0, h1, h2, h3]
    norm_num [Nat.factorial]
    ring
  rw [htp, add_sub_cancel_left] at hp
  rw [htm, sub_sub_cancel_left, abs_neg] at hm
  have hcomb : (g (s + δ) - 2 * g s + g (s - δ)) - δ ^ 2 * iteratedDeriv 2 g s =
      (g (s + δ) - (g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s)) +
      (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s)) := by ring
  have hdiv : (g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s =
      ((g (s + δ) - 2 * g s + g (s - δ)) - δ ^ 2 * iteratedDeriv 2 g s) / δ ^ 2 := by
    field_simp [pow_ne_zero 2 hδ]
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_ne_zero hδ), hcomb]
  have htri : |(g (s + δ) - (g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s)) +
      (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s))| ≤ M * |δ| ^ 4 / 12 := by
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M * |δ| ^ 4 / 24 + M * |δ| ^ 4 / 24 := add_le_add hp hm
      _ = M * |δ| ^ 4 / 12 := by ring
  calc |(_ + _)| / δ ^ 2 ≤ (M * |δ| ^ 4 / 12) / δ ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_nonneg δ)
    _ = M / 12 * δ ^ 2 := by
        rw [show |δ| ^ 4 = (δ ^ 2) ^ 2 by rw [show |δ| ^ 4 = (|δ| ^ 2) ^ 2 by ring, sq_abs]]
        field_simp [pow_ne_zero 2 hδ]

private theorem iteratedDeriv_two_line {f : Space2D → ℝ} (hf : ContDiff ℝ 2 f) (p v : Space2D) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (p + s • v)) 0 = fderiv ℝ (fun q ↦ fderiv ℝ f q v) p v := by
  have hγ : ContDiffAt ℝ 2 (fun s : ℝ ↦ p + s • v) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hf.contDiffAt hγ
  rw [zero_smul, add_zero, TauCeti.deriv_const_add_smul,
    TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply, map_zero, add_zero] at h
  have happ : fderiv ℝ (fun q ↦ fderiv ℝ f q v) p = (fderiv ℝ (fderiv ℝ f) p).flip v :=
    (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl v).fderiv
  rw [happ, ContinuousLinearMap.flip_apply]
  exact h

/-- Sharp `O(τ² + h_x² + h_y²)` local truncation error bound for `homogCentralDiffStep` on any
`C⁴` solution `u` of `∂_t^2 u = c^2 Δ u`. -/
theorem homogCentralDiff_truncation_bound {c hx hy τ Mt Mx My : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hτ : τ ≠ 0)
    {u : ℝ → Space2D → ℝ} (hu_pde : ∀ t p, iteratedDeriv 2 (fun s ↦ u s p) t = c ^ 2 * Δ (u t) p)
    (hu_t : ∀ p, ContDiff ℝ 4 (fun s ↦ u s p))
    (hu_x : ∀ t, ContDiff ℝ 4 (u t))
    (t : ℝ) (p : Space2D)
    (hMt : ∀ s ∈ Icc (t - |τ|) (t + |τ|), |iteratedDeriv 4 (fun r ↦ u r p) s| ≤ Mt)
    (hMx : ∀ s ∈ Icc (-|hx|) |hx|, |iteratedDeriv 4 (fun r ↦ u t (p + r • eX)) s| ≤ Mx)
    (hMy : ∀ s ∈ Icc (-|hy|) |hy|, |iteratedDeriv 4 (fun r ↦ u t (p + r • eY)) s| ≤ My) :
    let uGrid : ℤ × ℤ → ℝ := fun ij ↦ u t (p + (ij.1 : ℝ) • (hx • eX) + (ij.2 : ℝ) • (hy • eY))
    |(homogCentralDiffStep c hx hy τ (fun ij ↦ u (t - τ)
        (p + (ij.1 : ℝ) • (hx • eX) + (ij.2 : ℝ) • (hy • eY))) uGrid 0 0 -
        u (t + τ) p) / τ ^ 2| ≤
      Mt / 12 * τ ^ 2 + c ^ 2 * (Mx / 12 * hx ^ 2 + My / 12 * hy ^ 2) := by
  intro uGrid
  have ht := central_second_diff_error_1d hτ (hu_t p) hMt
  have hux_cd : ContDiff ℝ 4 (fun r : ℝ ↦ u t (p + r • eX)) :=
    (hu_x t).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have huy_cd : ContDiff ℝ 4 (fun r : ℝ ↦ u t (p + r • eY)) :=
    (hu_x t).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hx_err := central_second_diff_error_1d (s := 0) hhx hux_cd
    (by simpa only [zero_sub, zero_add] using hMx)
  have hy_err := central_second_diff_error_1d (s := 0) hhy huy_cd
    (by simpa only [zero_sub, zero_add] using hMy)
  rw [zero_add, zero_sub, zero_smul, add_zero] at hx_err hy_err
  rw [iteratedDeriv_two_line ((hu_x t).of_le (by norm_num)) p eX] at hx_err
  rw [iteratedDeriv_two_line ((hu_x t).of_le (by norm_num)) p eY] at hy_err
  change |(u t (p + hx • eX) - 2 * u t p + u t (p + -hx • eX)) / hx ^ 2 -
      secondPartialX (u t) p| ≤ Mx / 12 * hx ^ 2 at hx_err
  change |(u t (p + hy • eY) - 2 * u t p + u t (p + -hy • eY)) / hy ^ 2 -
      secondPartialY (u t) p| ≤ My / 12 * hy ^ 2 at hy_err
  have hΔ := laplacian_eq_secondPartialX_add_secondPartialY (p := p)
    ((hu_x t).of_le (by norm_num)).contDiffAt
  have hpde := hu_pde t p
  rw [hΔ] at hpde
  have hstep_eq : (homogCentralDiffStep c hx hy τ (fun ij ↦ u (t - τ)
        (p + (ij.1 : ℝ) • (hx • eX) + (ij.2 : ℝ) • (hy • eY))) uGrid 0 0 - u (t + τ) p) / τ ^ 2 =
      -((u (t + τ) p - 2 * u t p + u (t - τ) p) / τ ^ 2 - iteratedDeriv 2 (fun s ↦ u s p) t) +
        c ^ 2 * ((((u t (p + hx • eX) - 2 * u t p + u t (p + (-hx) • eX)) / hx ^ 2 -
          secondPartialX (u t) p)) +
        (((u t (p + hy • eY) - 2 * u t p + u t (p + (-hy) • eY)) / hy ^ 2 -
          secondPartialY (u t) p))) := by
    rw [homogCentralDiffStep_def, gridEvenDiffX_one, gridEvenDiffY_one]
    simp only [uGrid, Int.cast_zero, zero_smul, add_zero, zero_add, Int.cast_one, one_smul]
    rw [show (↑(0 - 1 : ℤ) : ℝ) • (hx • eX) = (-hx) • eX by simp [neg_smul],
      show (↑(0 - 1 : ℤ) : ℝ) • (hy • eY) = (-hy) • eY by simp [neg_smul], hpde]
    field_simp [pow_ne_zero 2 hτ]
    ring
  rw [hstep_eq]
  calc |-(_ - _) + c ^ 2 * (_ + _)|
      ≤ |-(_ - _)| + |c ^ 2 * (_ + _)| := abs_add_le _ _
    _ = |(_ - _)| + c ^ 2 * |(_ + _)| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg c)]
    _ ≤ Mt / 12 * τ ^ 2 + c ^ 2 * (|_| + |_|) := by
        gcongr
        exact abs_add_le _ _
    _ ≤ Mt / 12 * τ ^ 2 + c ^ 2 * (Mx / 12 * hx ^ 2 + My / 12 * hy ^ 2) := by
        gcongr

/-- Discrete 2D CFL dispersion admissibility: under `c² τ² (hx⁻² + hy⁻²) ≤ 1`, every spatial mode
symbol `ω_sym = 2 c √(sin²(k_x h_x / 2)/h_x² + sin²(k_y h_y / 2)/h_y²)` satisfies the exact
explicit stability criterion `|waveDispersionCos 0 1 ω_sym τ| ≤ 1`. -/
theorem cfl_2d_admissible_waveDispersionCos {c hx hy τ kx ky : ℝ}
    (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hcfl : c ^ 2 * τ ^ 2 * (1 / hx ^ 2 + 1 / hy ^ 2) ≤ 1) :
    let ωSym : ℝ := 2 * c *
      Real.sqrt (Real.sin (kx * hx / 2) ^ 2 / hx ^ 2 + Real.sin (ky * hy / 2) ^ 2 / hy ^ 2)
    |waveDispersionCos 0 1 ωSym τ| ≤ 1 := by
  intro ωSym
  rw [abs_waveDispersionCos_explicit_le_one_iff]
  have hsq_le : (ωSym * τ) ^ 2 ≤ 4 := by
    have hnn : 0 ≤ Real.sin (kx * hx / 2) ^ 2 / hx ^ 2 + Real.sin (ky * hy / 2) ^ 2 / hy ^ 2 := by
      positivity
    have hsinx : Real.sin (kx * hx / 2) ^ 2 / hx ^ 2 ≤ 1 / hx ^ 2 :=
      div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg hx)
    have hsiny : Real.sin (ky * hy / 2) ^ 2 / hy ^ 2 ≤ 1 / hy ^ 2 :=
      div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg hy)
    calc (ωSym * τ) ^ 2
        = 4 * (c ^ 2 * τ ^ 2) * (Real.sqrt (Real.sin (kx * hx / 2) ^ 2 / hx ^ 2 +
            Real.sin (ky * hy / 2) ^ 2 / hy ^ 2)) ^ 2 := by
          dsimp only [ωSym]; ring
      _ = 4 * (c ^ 2 * τ ^ 2 * (Real.sin (kx * hx / 2) ^ 2 / hx ^ 2 +
            Real.sin (ky * hy / 2) ^ 2 / hy ^ 2)) := by
          rw [Real.sq_sqrt hnn]; ring
      _ ≤ 4 * (c ^ 2 * τ ^ 2 * (1 / hx ^ 2 + 1 / hy ^ 2)) := by
          gcongr
      _ ≤ 4 * 1 := by gcongr
      _ = 4 := by ring
  have hωnn : 0 ≤ ωSym * τ := by
    dsimp only [ωSym]
    positivity
  rw [abs_of_nonneg hωnn]
  nlinarith

/-- Example 1 CFL verification: `c = 1`, `τ = 0.1 * h`, `hx = hy = h > 0` satisfies CFL. -/
theorem ex1_cfl_2d_admissible {h kx ky : ℝ} (hh : 0 < h) :
    let τ : ℝ := (1 / 10 : ℝ) * h
    let ωSym : ℝ := 2 * 1 *
      Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 + Real.sin (ky * h / 2) ^ 2 / h ^ 2)
    |waveDispersionCos 0 1 ωSym τ| ≤ 1 := by
  refine cfl_2d_admissible_waveDispersionCos (by norm_num) (by positivity) ?_
  have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  calc (1 : ℝ) ^ 2 * ((1 / 10 : ℝ) * h) ^ 2 * (1 / h ^ 2 + 1 / h ^ 2)
      = 1 / 50 := by field_simp [hh2]; ring
    _ ≤ 1 := by norm_num

/-- Example 4 CFL verification: `τ = h / (4 * c)`, `0 < c`, `0 < h` satisfies CFL. -/
theorem ex4_cfl_2d_admissible {c h kx ky : ℝ} (hc : 0 < c) (hh : 0 < h) :
    let τ : ℝ := h / (4 * c)
    let ωSym : ℝ := 2 * c *
      Real.sqrt (Real.sin (kx * h / 2) ^ 2 / h ^ 2 + Real.sin (ky * h / 2) ^ 2 / h ^ 2)
    |waveDispersionCos 0 1 ωSym τ| ≤ 1 := by
  refine cfl_2d_admissible_waveDispersionCos hc.le (by positivity) ?_
  have hh2 : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  calc c ^ 2 * (h / (4 * c)) ^ 2 * (1 / h ^ 2 + 1 / h ^ 2)
      = 1 / 8 := by field_simp [hh2, hc2]; ring
    _ ≤ 1 := by norm_num

end HomogeneousScheme

end

end Papers.arxiv_2411_12443
