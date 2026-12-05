module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., "A positivity-preserving second-order
scheme for multi-dimensional systems of non-local conservation laws", arXiv:2412.18475v1
(2024-12-24), https://arxiv.org/abs/2412.18475v1. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_18475.Defs

/-!
# Positivity Preservation and $L^1$ Stability of the Second-Order Scheme

Proof of the MUSCL reconstruction slope/face bounds (Remark 5.1), dimensional 1D sweep
decomposition `(5.5)`, single forward Euler and two-stage SSP-RK2 positivity under the CFL
condition and mesh restriction $\Delta x, \Delta y \le \frac{1}{3M}$ (Theorem 5.1), first-order
reduction and parameter range consequences (Remarks 5.2–5.3), and exact $\ell^1(\mathbb{Z}^2)$ /
$L^1(\mathbb{R}^2)$ mass conservation (Corollary 5.1) for `arXiv:2412.18475v1`.

## Main declarations

- `Papers.arxiv_2412_18475.abs_faceXMinus_sub_faceXPlus_le`,
  `abs_faceYMinus_sub_faceYPlus_le`, `faceXMinus_nonneg`, `faceXPlus_nonneg`, `faceXMinus_le`,
  `faceXPlus_le`, `faceYMinus_nonneg`, `faceYPlus_nonneg`, `faceYMinus_le`, `faceYPlus_le`:
  MUSCL slope and interface-value estimates (Remark 5.1 and `(5.10)`).
- `Papers.arxiv_2412_18475.face1DMinus`, `face1DPlus`, `ratio1DMinus`,
  `ratio1DPlus`, `numFlux1D`, `sweep1D`, `aCoeff1D`, `bCoeff1D`, `sweep1D_eq_decomp`,
  `aCoeff1D_bCoeff1D_bounds`, `xSweep_eq_sweep1D`, `ySweep_eq_sweep1D`:
  1D ratio-limited sweep decomposition `(5.5)` and `[0, 1/3]` coefficient bounds `(5.7)`–`(5.8)`.
- `Papers.arxiv_2412_18475.eulerStep_nonneg`, `soStep_nonneg`,
  `soState_nonneg`, `rk2Stage1_nonneg`, `rk2Stage2_nonneg`, `positivity_soApprox`:
  positivity preservation for the second-order scheme (Theorem 5.1).
- `Papers.arxiv_2412_18475.foStep_nonneg`, `foState_nonneg`,
  `positivity_foApprox`, `alpha_beta_mem_Ioo_of_cfl2D`, `alpha_beta_mem_Ioo_two_ninths_of_cfl2D`,
  `alpha_beta_mem_Ioo_one_third_of_cflFO`: first-order reduction and parameter ranges
  (Remarks 5.2–5.3).
- `Papers.arxiv_2412_18475.summable_eulerStep_and_tsum`,
  `summable_soState_and_tsum`, `summable_rk2Stage1_and_tsum`,
  `summable_conv_soState_and_rk2Stage1`, `integrable_soApprox`,
  `l1_stability_soApprox_component`, `l1_stability_soApprox_eLpNorm`,
  `l1_stability_soApprox_vec`: discrete convolution summability, $L^1(\mathbb{R}^2)$
  integrability, and exact $L^1$ mass conservation (Corollary 5.1).

## Source correspondence

- `final.tex` (`arXiv:2412.18475v1`):
  - Section 5, Remark 5.1 (`\label{remark:2}`, lines 516–531):
    `abs_faceXMinus_sub_faceXPlus_le`, `abs_faceYMinus_sub_faceYPlus_le`.
  - Section 5, Theorem 5.1 (`\label{thm:positivity}`, lines 533–664): `sweep1D_eq_decomp`,
    `aCoeff1D_bCoeff1D_bounds`, `eulerStep_nonneg`, `soStep_nonneg`, `positivity_soApprox`.
  - Section 5, Remarks 5.2–5.3 (`\label{rem:alphabeta}`, lines 666–676): `positivity_foApprox`,
    `alpha_beta_mem_Ioo_of_cfl2D`, `alpha_beta_mem_Ioo_two_ninths_of_cfl2D`,
    `alpha_beta_mem_Ioo_one_third_of_cflFO`.
  - Section 5, Corollary 5.1 (`\label{corollary:L1stable}`, lines 679–699):
    `summable_conv_soState_and_rk2Stage1`, `integrable_soApprox`,
    `l1_stability_soApprox_component`, `l1_stability_soApprox_eLpNorm`,
    `l1_stability_soApprox_vec`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_18475

open MeasureTheory Set NumericalAnalysis.FiniteVolume

/-! ### 1. MUSCL Slope and Face-Value Bounds (Remark 5.1 & `(5.10)`) -/

section MUSCLBounds

private lemma abs_minmod_adj_le {u : ℤ → ℝ} (hu : ∀ m : ℤ, 0 ≤ u m) (i : ℤ) :
    |minmod (u i - u (i - 1)) (u (i + 1) - u i)| ≤ u i := by
  rw [minmod_def]
  split_ifs with hp hn
  · have hpos : 0 < min (u i - u (i - 1)) (u (i + 1) - u i) := lt_min hp.1 hp.2
    rw [abs_of_pos hpos]
    exact (min_le_left _ _).trans (sub_le_self (u i) (hu (i - 1)))
  · have hneg : max (u i - u (i - 1)) (u (i + 1) - u i) < 0 := max_lt hn.1 hn.2
    rw [abs_of_neg hneg]
    have hle : -(u i) ≤ u (i + 1) - u i := by linarith [hu (i + 1)]
    linarith [hle.trans (le_max_right (u i - u (i - 1)) (u (i + 1) - u i))]
  · rw [abs_zero]
    exact hu i

/-- If $\rho_{i,j} \ge 0$ for all $i,j \in \mathbb{Z}$ and $\theta \ge 0$, then
$|\sigma_{i,j}^x| \le 2\theta \rho_{i,j}$. -/
theorem abs_slopeX_le {θ : ℝ} (hθ : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    |slopeX θ u i j| ≤ 2 * θ * u i j := by
  rw [slopeX_eq_minmod, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (abs_minmod_adj_le (fun m ↦ hu m j) i) (by linarith)

/-- If $\rho_{i,j} \ge 0$ for all $i,j \in \mathbb{Z}$ and $\theta \ge 0$, then
$|\sigma_{i,j}^y| \le 2\theta \rho_{i,j}$. -/
theorem abs_slopeY_le {θ : ℝ} (hθ : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    |slopeY θ u i j| ≤ 2 * θ * u i j := by
  rw [slopeY_eq_minmod, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (abs_minmod_adj_le (fun m ↦ hu i m) j) (by linarith)

/-- MUSCL $x$-face jump bound for nonnegative cell averages and $\theta \ge 0$:
$|\rho_{i+1/2,j}^- - \rho_{i-1/2,j}^+| \le 2\theta \rho_{i,j}$. -/
theorem abs_faceXMinus_sub_faceXPlus_le {θ : ℝ} (hθ : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    |faceXMinus θ u i j - faceXPlus θ u i j| ≤ 2 * θ * u i j := by
  rw [faceXMinus_sub_faceXPlus]
  exact abs_slopeX_le hθ hu i j

/-- MUSCL $y$-face jump bound for nonnegative cell averages and $\theta \ge 0$:
$|\rho_{i,j+1/2}^- - \rho_{i,j-1/2}^+| \le 2\theta \rho_{i,j}$. -/
theorem abs_faceYMinus_sub_faceYPlus_le {θ : ℝ} (hθ : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    |faceYMinus θ u i j - faceYPlus θ u i j| ≤ 2 * θ * u i j := by
  rw [faceYMinus_sub_faceYPlus]
  exact abs_slopeY_le hθ hu i j

/-- Nonnegativity of `faceXMinus` for $\theta \in [0, 1]$ and nonnegative cell averages. -/
theorem faceXMinus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) : 0 ≤ faceXMinus θ u i j := by
  rw [faceXMinus_def]
  have h1 : -(2 * θ * u i j) ≤ slopeX θ u i j := (abs_le.mp (abs_slopeX_le hθ0 hu i j)).1
  nlinarith [hu i j]

/-- Nonnegativity of `faceXPlus` for $\theta \in [0, 1]$ and nonnegative cell averages. -/
theorem faceXPlus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) : 0 ≤ faceXPlus θ u i j := by
  rw [faceXPlus_def]
  have h2 : slopeX θ u i j ≤ 2 * θ * u i j := (abs_le.mp (abs_slopeX_le hθ0 hu i j)).2
  nlinarith [hu i j]

/-- Upper bound $\rho_{i+1/2,j}^- \le (1 + \theta)\rho_{i,j}$ for $\theta \ge 0$ and nonnegative
cell averages. -/
theorem faceXMinus_le {θ : ℝ} (hθ0 : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    faceXMinus θ u i j ≤ (1 + θ) * u i j := by
  rw [faceXMinus_def]
  linarith [(abs_le.mp (abs_slopeX_le hθ0 hu i j)).2]

/-- Upper bound $\rho_{i-1/2,j}^+ \le (1 + \theta)\rho_{i,j}$ for $\theta \ge 0$ and nonnegative
cell averages. -/
theorem faceXPlus_le {θ : ℝ} (hθ0 : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    faceXPlus θ u i j ≤ (1 + θ) * u i j := by
  rw [faceXPlus_def]
  linarith [(abs_le.mp (abs_slopeX_le hθ0 hu i j)).1]

/-- Nonnegativity of `faceYMinus` for $\theta \in [0, 1]$ and nonnegative cell averages. -/
theorem faceYMinus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) : 0 ≤ faceYMinus θ u i j := by
  rw [faceYMinus_def]
  have h1 : -(2 * θ * u i j) ≤ slopeY θ u i j := (abs_le.mp (abs_slopeY_le hθ0 hu i j)).1
  nlinarith [hu i j]

/-- Nonnegativity of `faceYPlus` for $\theta \in [0, 1]$ and nonnegative cell averages. -/
theorem faceYPlus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) : 0 ≤ faceYPlus θ u i j := by
  rw [faceYPlus_def]
  have h2 : slopeY θ u i j ≤ 2 * θ * u i j := (abs_le.mp (abs_slopeY_le hθ0 hu i j)).2
  nlinarith [hu i j]

/-- Upper bound $\rho_{i,j+1/2}^- \le (1 + \theta)\rho_{i,j}$ for $\theta \ge 0$ and nonnegative
cell averages. -/
theorem faceYMinus_le {θ : ℝ} (hθ0 : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    faceYMinus θ u i j ≤ (1 + θ) * u i j := by
  rw [faceYMinus_def]
  linarith [(abs_le.mp (abs_slopeY_le hθ0 hu i j)).2]

/-- Upper bound $\rho_{i,j-1/2}^+ \le (1 + \theta)\rho_{i,j}$ for $\theta \ge 0$ and nonnegative
cell averages. -/
theorem faceYPlus_le {θ : ℝ} (hθ0 : 0 ≤ θ) {u : ℤ → ℤ → ℝ}
    (hu : ∀ i j : ℤ, 0 ≤ u i j) (i j : ℤ) :
    faceYPlus θ u i j ≤ (1 + θ) * u i j := by
  rw [faceYPlus_def]
  linarith [(abs_le.mp (abs_slopeY_le hθ0 hu i j)).1]

end MUSCLBounds

/-! ### 2. Unified 1D MUSCL Sweep Decomposition and CFL Bounds `(5.5)`–`(5.8)` -/

section Sweep1D

/-- 1D MUSCL right-interface value $u_{i+1/2}^-$. -/
def face1DMinus (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i + θ * minmod (u i - u (i - 1)) (u (i + 1) - u i)

/-- 1D MUSCL left-interface value $u_{i-1/2}^+$. -/
def face1DPlus (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i - θ * minmod (u i - u (i - 1)) (u (i + 1) - u i)

theorem face1DMinus_def (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    face1DMinus θ u i = u i + θ * minmod (u i - u (i - 1)) (u (i + 1) - u i) := rfl

theorem face1DPlus_def (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    face1DPlus θ u i = u i - θ * minmod (u i - u (i - 1)) (u (i + 1) - u i) := rfl

theorem face1DMinus_add_face1DPlus (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    face1DMinus θ u i + face1DPlus θ u i = 2 * u i := by
  rw [face1DMinus_def, face1DPlus_def]; ring

theorem faceXMinus_eq_face1DMinus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXMinus θ u i j = face1DMinus θ (fun i' ↦ u i' j) i := by
  rw [faceXMinus_def, slopeX_eq_minmod, face1DMinus_def]; ring

theorem faceXPlus_eq_face1DPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceXPlus θ u i j = face1DPlus θ (fun i' ↦ u i' j) i := by
  rw [faceXPlus_def, slopeX_eq_minmod, face1DPlus_def]; ring

theorem faceYMinus_eq_face1DMinus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYMinus θ u i j = face1DMinus θ (fun j' ↦ u i j') j := by
  rw [faceYMinus_def, slopeY_eq_minmod, face1DMinus_def]; ring

theorem faceYPlus_eq_face1DPlus (θ : ℝ) (u : ℤ → ℤ → ℝ) (i j : ℤ) :
    faceYPlus θ u i j = face1DPlus θ (fun j' ↦ u i j') j := by
  rw [faceYPlus_def, slopeY_eq_minmod, face1DPlus_def]; ring

/-- Guarded 1D MUSCL difference ratio $(u_{i+1/2}^- - u_{i-1/2}^-) / (u_i - u_{i-1})$. -/
def ratio1DMinus (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  if u i = u (i - 1) then 1
  else (face1DMinus θ u i - face1DMinus θ u (i - 1)) / (u i - u (i - 1))

/-- Guarded 1D MUSCL difference ratio $(u_{i+1/2}^+ - u_{i-1/2}^+) / (u_{i+1} - u_i)$. -/
def ratio1DPlus (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  if u (i + 1) = u i then 1
  else (face1DPlus θ u (i + 1) - face1DPlus θ u i) / (u (i + 1) - u i)

private lemma minmod_left_interval (d b : ℝ) :
    (0 ≤ d → 0 ≤ minmod d b ∧ minmod d b ≤ d) ∧
      (d ≤ 0 → d ≤ minmod d b ∧ minmod d b ≤ 0) :=
  ⟨fun hd ↦ ⟨minmod_nonneg_of_nonneg hd, minmod_le_left_of_nonneg hd⟩,
    fun hd ↦ ⟨minmod_ge_left_of_nonpos hd, minmod_nonpos_of_nonpos hd⟩⟩

private lemma minmod_right_interval (a d : ℝ) :
    (0 ≤ d → 0 ≤ minmod a d ∧ minmod a d ≤ d) ∧
      (d ≤ 0 → d ≤ minmod a d ∧ minmod a d ≤ 0) := by
  simpa only [minmod_comm] using minmod_left_interval d a

private lemma muscl_ratio_bounds {d m₁ m₂ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : d ≠ 0)
    (hm₁ : (0 ≤ d → 0 ≤ m₁ ∧ m₁ ≤ d) ∧ (d ≤ 0 → d ≤ m₁ ∧ m₁ ≤ 0))
    (hm₂ : (0 ≤ d → 0 ≤ m₂ ∧ m₂ ≤ d) ∧ (d ≤ 0 → d ≤ m₂ ∧ m₂ ≤ 0)) :
    0 ≤ (d + θ * (m₁ - m₂)) / d ∧ (d + θ * (m₁ - m₂)) / d ≤ 1 + θ := by
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · obtain ⟨hm1_lo, hm1_hi⟩ := hm₁.2 hd_neg.le
    obtain ⟨hm2_lo, hm2_hi⟩ := hm₂.2 hd_neg.le
    have hnum_hi : d + θ * (m₁ - m₂) ≤ 0 := by nlinarith
    have hnum_lo : (1 + θ) * d ≤ d + θ * (m₁ - m₂) := by nlinarith
    exact ⟨div_nonneg_of_nonpos hnum_hi hd_neg.le, (div_le_iff_of_neg hd_neg).mpr hnum_lo⟩
  · obtain ⟨hm1_lo, hm1_hi⟩ := hm₁.1 hd_pos.le
    obtain ⟨hm2_lo, hm2_hi⟩ := hm₂.1 hd_pos.le
    have hnum_lo : 0 ≤ d + θ * (m₁ - m₂) := by nlinarith
    have hnum_hi : d + θ * (m₁ - m₂) ≤ (1 + θ) * d := by nlinarith
    exact ⟨div_nonneg hnum_lo hd_pos.le, (div_le_iff₀ hd_pos).mpr hnum_hi⟩

theorem face1DMinus_sub_prev_eq (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    face1DMinus θ u i - face1DMinus θ u (i - 1) = ratio1DMinus θ u i * (u i - u (i - 1)) := by
  rw [ratio1DMinus]
  split_ifs with heq
  · rw [face1DMinus_def, face1DMinus_def, sub_add_cancel, heq, sub_self, minmod_zero_left,
      minmod_zero_right]
    ring
  · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm

theorem face1DPlus_succ_sub_eq (θ : ℝ) (u : ℤ → ℝ) (i : ℤ) :
    face1DPlus θ u (i + 1) - face1DPlus θ u i = ratio1DPlus θ u i * (u (i + 1) - u i) := by
  rw [ratio1DPlus]
  split_ifs with heq
  · rw [face1DPlus_def, face1DPlus_def, add_sub_cancel_right, heq, sub_self, minmod_zero_left,
      minmod_zero_right]
    ring
  · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm

/-- Interval bound $0 \le \mathrm{ratio1DMinus} \le 1 + \theta$ for $\theta \in [0, 1]$. -/
theorem ratio1DMinus_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u : ℤ → ℝ) (i : ℤ) :
    0 ≤ ratio1DMinus θ u i ∧ ratio1DMinus θ u i ≤ 1 + θ := by
  rw [ratio1DMinus]
  split_ifs with heq
  · exact ⟨zero_le_one, by linarith⟩
  · have hnum : face1DMinus θ u i - face1DMinus θ u (i - 1) =
        (u i - u (i - 1)) + θ *
          (minmod (u i - u (i - 1)) (u (i + 1) - u i) -
            minmod (u (i - 1) - u (i - 2)) (u i - u (i - 1))) := by
      have hsub2 : (i - 1 : ℤ) - 1 = i - 2 := by omega
      rw [face1DMinus_def, face1DMinus_def, sub_add_cancel, hsub2]; ring
    rw [hnum]
    exact muscl_ratio_bounds hθ0 hθ1 (sub_ne_zero.mpr heq)
      (minmod_left_interval _ _) (minmod_right_interval _ _)

/-- Interval bound $0 \le \mathrm{ratio1DPlus} \le 1 + \theta$ for $\theta \in [0, 1]$. -/
theorem ratio1DPlus_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u : ℤ → ℝ) (i : ℤ) :
    0 ≤ ratio1DPlus θ u i ∧ ratio1DPlus θ u i ≤ 1 + θ := by
  rw [ratio1DPlus]
  split_ifs with heq
  · exact ⟨zero_le_one, by linarith⟩
  · have hnum : face1DPlus θ u (i + 1) - face1DPlus θ u i =
        (u (i + 1) - u i) + θ *
          (minmod (u i - u (i - 1)) (u (i + 1) - u i) -
            minmod (u (i + 1) - u i) (u (i + 2) - u (i + 1))) := by
      have hadd2 : (i + 1 : ℤ) + 1 = i + 2 := by omega
      rw [face1DPlus_def, face1DPlus_def, add_sub_cancel_right, hadd2]; ring
    rw [hnum]
    exact muscl_ratio_bounds hθ0 hθ1 (sub_ne_zero.mpr heq)
      (minmod_right_interval _ _) (minmod_left_interval _ _)

/-- 1D Lax–Friedrichs interface flux $F_{i+1/2}(u_L, u_R)$. -/
def numFlux1D (φ : ℤ → ℝ → ℝ) (lam alpha : ℝ) (i : ℤ) (uL uR : ℝ) : ℝ :=
  laxFriedrichsFlux (φ i) (alpha / lam) uL uR

theorem numFlux1D_def (φ : ℤ → ℝ → ℝ) (lam alpha : ℝ) (i : ℤ) (uL uR : ℝ) :
    numFlux1D φ lam alpha i uL uR =
      (φ i uL + φ i uR) / 2 - alpha * (uR - uL) / (2 * lam) := by
  rw [numFlux1D, laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]; ring

/-- 1D MUSCL dimensional sweep operator matching `xSweep` and `ySweep`. -/
def sweep1D (φ : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (lam θ alpha : ℝ) (i : ℤ) : ℝ :=
  u i - 2 * lam *
    (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u (i + 1)) -
      numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i))

theorem sweep1D_def (φ : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (lam θ alpha : ℝ) (i : ℤ) :
    sweep1D φ u lam θ alpha i =
      u i - 2 * lam *
        (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u (i + 1)) -
          numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i)) := rfl

/-- Reduction of `xSweep` to `sweep1D` along rows. -/
theorem xSweep_eq_sweep1D {m N : ℕ} (f : Fin N → FluxInput m → ℝ)
    (η : Fin m → Fin N → ℝ × ℝ → ℝ) (dx dy dt θ α t : ℝ) (u : Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) (i j : ℤ) :
    xSweep f η dx dy dt θ α t u k i j =
      sweep1D (fun i' ρ ↦ f k (t, xHalf dx i', cellCenter dy j, ρ, convA dx dy η u i' j))
        (fun i' ↦ u k i' j) (dt / dx) θ α i := by
  rw [xSweep_def, sweep1D_def]
  simp only [faceXMinus_eq_face1DMinus, faceXPlus_eq_face1DPlus, numFluxX_def, numFlux1D_def]

/-- Reduction of `ySweep` to `sweep1D` along columns. -/
theorem ySweep_eq_sweep1D {m N : ℕ} (g : Fin N → FluxInput m → ℝ)
    (ν : Fin m → Fin N → ℝ × ℝ → ℝ) (dx dy dt θ β t : ℝ) (u : Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) (i j : ℤ) :
    ySweep g ν dx dy dt θ β t u k i j =
      sweep1D (fun j' ρ ↦ g k (t, cellCenter dx i, yHalf dy j', ρ, convB dx dy ν u i j'))
        (fun j' ↦ u k i j') (dt / dy) θ β j := by
  rw [ySweep_def, sweep1D_def]
  simp only [faceYMinus_eq_face1DMinus, faceYPlus_eq_face1DPlus, numFluxY_def, numFlux1D_def]

/-- Left 1D sweep convex-combination coefficient $a_{i-1/2}$. -/
def aCoeff1D (φ : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (lam θ alpha : ℝ) (i : ℤ) : ℝ :=
  let uL := face1DMinus θ u (i - 1)
  let uR := face1DMinus θ u i
  let uP := face1DPlus θ u i
  let aTilde :=
    if uR = uL then alpha / (2 * lam)
    else (numFlux1D φ lam alpha (i - 1) uR uP - numFlux1D φ lam alpha (i - 1) uL uP) / (uR - uL)
  2 * lam * aTilde * ratio1DMinus θ u i

/-- Right 1D sweep convex-combination coefficient $b_{i+1/2}$. -/
def bCoeff1D (φ : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (lam θ alpha : ℝ) (i : ℤ) : ℝ :=
  let uL := face1DPlus θ u i
  let uR := face1DPlus θ u (i + 1)
  let uM := face1DMinus θ u i
  let bTilde :=
    if uR = uL then -(alpha / (2 * lam))
    else (numFlux1D φ lam alpha i uM uR - numFlux1D φ lam alpha i uM uL) / (uR - uL)
  (-2) * lam * bTilde * ratio1DPlus θ u i

/-- Exact `sweep1D` convex-combination decomposition:
$V_i = (1 - a - b) u_i + a u_{i-1} + b u_{i+1} - 2\lambda (F_i(u_i^-, u_i^+) -
F_{i-1}(u_i^-, u_i^+))$. -/
theorem sweep1D_eq_decomp (φ : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (lam θ alpha : ℝ) (i : ℤ) :
    sweep1D φ u lam θ alpha i =
      (1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i) * u i +
        aCoeff1D φ u lam θ alpha i * u (i - 1) +
        bCoeff1D φ u lam θ alpha i * u (i + 1) -
        2 * lam *
          (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
            numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)) := by
  have ha_term : aCoeff1D φ u lam θ alpha i * (u i - u (i - 1)) =
      2 * lam *
        (numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i) -
          numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i)) := by
    rw [aCoeff1D, mul_assoc, ← face1DMinus_sub_prev_eq]
    split_ifs with heq
    · rw [heq, sub_self, mul_zero, sub_self, mul_zero]
    · rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr heq)]
  have hb_term : bCoeff1D φ u lam θ alpha i * (u (i + 1) - u i) =
      -2 * lam *
        (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u (i + 1)) -
          numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i)) := by
    rw [bCoeff1D, mul_assoc, ← face1DPlus_succ_sub_eq]
    split_ifs with heq
    · rw [heq, sub_self, mul_zero, sub_self, mul_zero]
    · rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr heq)]
  rw [sweep1D_def]
  linarith

private lemma cfl_core_bounds {lam normRho θ alpha : ℝ} (hlam : 0 < lam) (hnorm : 0 ≤ normRho)
    (hθ : 0 ≤ θ)
    (hcfl : 2 * lam ≤
      min 1 (min (4 - 6 * (2 * alpha) * (1 + θ)) (6 * (2 * alpha))) /
        (6 * (1 + θ) * normRho + 1)) :
    2 * lam * (6 * (1 + θ) * normRho + 1) ≤ 1 ∧
      0 < alpha ∧ alpha < 1 / (3 * (1 + θ)) ∧
      lam * normRho ≤ alpha ∧ (lam * normRho + alpha) * (1 + θ) ≤ 1 / 3 := by
  have hD : 0 < 6 * (1 + θ) * normRho + 1 := by positivity
  have hmul : 2 * lam * (6 * (1 + θ) * normRho + 1) ≤
      min 1 (min (4 - 6 * (2 * alpha) * (1 + θ)) (6 * (2 * alpha))) :=
    (le_div_iff₀ hD).mp hcfl
  have h1 : 2 * lam * (6 * (1 + θ) * normRho + 1) ≤ 1 := hmul.trans (min_le_left _ _)
  have h2 : 2 * lam * (6 * (1 + θ) * normRho + 1) ≤ 4 - 6 * (2 * alpha) * (1 + θ) :=
    hmul.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : 2 * lam * (6 * (1 + θ) * normRho + 1) ≤ 6 * (2 * alpha) :=
    hmul.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpos_lhs : 0 < 2 * lam * (6 * (1 + θ) * normRho + 1) := mul_pos (by linarith) hD
  have hα_pos : 0 < alpha := by linarith
  have hα_lt : alpha < 1 / (3 * (1 + θ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hlam_norm : lam * normRho ≤ alpha := by
    have h12 : 12 * (lam * normRho) ≤ 2 * lam * (6 * (1 + θ) * normRho + 1) := by nlinarith
    linarith
  have hup : (lam * normRho + alpha) * (1 + θ) ≤ 1 / 3 := by
    have h12 : 12 * ((lam * normRho + alpha) * (1 + θ)) ≤
        2 * lam * (6 * (1 + θ) * normRho + 1) + 6 * (2 * alpha) * (1 + θ) := by nlinarith
    linarith
  exact ⟨h1, hα_pos, hα_lt, hlam_norm, hup⟩

/-- Unified 1D sweep coefficient bounds $0 \le a_{i-1/2} \le \frac{1}{3}$ and
$0 \le b_{i+1/2} \le \frac{1}{3}$. -/
theorem aCoeff1D_bCoeff1D_bounds {φ : ℤ → ℝ → ℝ} {lam θ alpha normRho : ℝ}
    (hlam : 0 < lam) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hnorm : 0 ≤ normRho)
    (hcfl : 2 * lam ≤
      min 1 (min (4 - 6 * (2 * alpha) * (1 + θ)) (6 * (2 * alpha))) /
        (6 * (1 + θ) * normRho + 1))
    (hLip : ∀ i : ℤ, ∀ r₁ r₂ : ℝ, |φ i r₂ - φ i r₁| ≤ normRho * |r₂ - r₁|)
    (u : ℤ → ℝ) (i : ℤ) :
    (0 ≤ aCoeff1D φ u lam θ alpha i ∧ aCoeff1D φ u lam θ alpha i ≤ 1 / 3) ∧
      (0 ≤ bCoeff1D φ u lam θ alpha i ∧ bCoeff1D φ u lam θ alpha i ≤ 1 / 3) := by
  obtain ⟨_, hα_pos, _, hlam_norm, hup⟩ := cfl_core_bounds hlam hnorm hθ0 hcfl
  constructor
  · have hrm := ratio1DMinus_bounds hθ0 hθ1 u i
    rw [aCoeff1D]
    split_ifs with heq
    · have hval : 2 * lam * (alpha / (2 * lam)) = alpha := mul_div_cancel₀ alpha (by positivity)
      rw [hval]
      refine ⟨mul_nonneg hα_pos.le hrm.1, ?_⟩
      exact (mul_le_mul_of_nonneg_left hrm.2 hα_pos.le).trans
        (by nlinarith [mul_nonneg hlam.le hnorm])
    · have hne : face1DMinus θ u i - face1DMinus θ u (i - 1) ≠ 0 := sub_ne_zero.mpr heq
      have hnum : numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i) -
          numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i) =
          (φ (i - 1) (face1DMinus θ u i) - φ (i - 1) (face1DMinus θ u (i - 1))) / 2 +
            alpha / (2 * lam) * (face1DMinus θ u i - face1DMinus θ u (i - 1)) := by
        rw [numFlux1D_def, numFlux1D_def]; ring
      have ha_eq : 2 * lam * ((numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i)
              (face1DPlus θ u i) -
            numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i)) /
          (face1DMinus θ u i - face1DMinus θ u (i - 1))) =
          lam * ((φ (i - 1) (face1DMinus θ u i) - φ (i - 1) (face1DMinus θ u (i - 1))) /
            (face1DMinus θ u i - face1DMinus θ u (i - 1))) + alpha := by
        rw [hnum, add_div, mul_div_cancel_right₀ _ hne]
        field_simp [hlam.ne']
      have hdiv_abs : |(φ (i - 1) (face1DMinus θ u i) - φ (i - 1) (face1DMinus θ u (i - 1))) /
          (face1DMinus θ u i - face1DMinus θ u (i - 1))| ≤ normRho := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
        exact hLip (i - 1) _ _
      have ha_lo : 0 ≤ 2 * lam * ((numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i)
              (face1DPlus θ u i) -
            numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i)) /
          (face1DMinus θ u i - face1DMinus θ u (i - 1))) := by
        rw [ha_eq]; nlinarith [(abs_le.mp hdiv_abs).1]
      have ha_hi : 2 * lam * ((numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i)
              (face1DPlus θ u i) -
            numFlux1D φ lam alpha (i - 1) (face1DMinus θ u (i - 1)) (face1DPlus θ u i)) /
          (face1DMinus θ u i - face1DMinus θ u (i - 1))) ≤ lam * normRho + alpha := by
        rw [ha_eq]; nlinarith [(abs_le.mp hdiv_abs).2]
      exact ⟨mul_nonneg ha_lo hrm.1,
        (mul_le_mul_of_nonneg_left hrm.2 ha_lo).trans
          ((mul_le_mul_of_nonneg_right ha_hi (by linarith)).trans hup)⟩
  · have hrp := ratio1DPlus_bounds hθ0 hθ1 u i
    rw [bCoeff1D]
    split_ifs with heq
    · have hval : (-2) * lam * -(alpha / (2 * lam)) = alpha := by field_simp [hlam.ne']
      rw [hval]
      refine ⟨mul_nonneg hα_pos.le hrp.1, ?_⟩
      exact (mul_le_mul_of_nonneg_left hrp.2 hα_pos.le).trans
        (by nlinarith [mul_nonneg hlam.le hnorm])
    · have hne : face1DPlus θ u (i + 1) - face1DPlus θ u i ≠ 0 := sub_ne_zero.mpr heq
      have hnum : numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u (i + 1)) -
          numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) =
          (φ i (face1DPlus θ u (i + 1)) - φ i (face1DPlus θ u i)) / 2 -
            alpha / (2 * lam) * (face1DPlus θ u (i + 1) - face1DPlus θ u i) := by
        rw [numFlux1D_def, numFlux1D_def]; ring
      have hb_eq : (-2) * lam * ((numFlux1D φ lam alpha i (face1DMinus θ u i)
              (face1DPlus θ u (i + 1)) -
            numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i)) /
          (face1DPlus θ u (i + 1) - face1DPlus θ u i)) =
          -lam * ((φ i (face1DPlus θ u (i + 1)) - φ i (face1DPlus θ u i)) /
            (face1DPlus θ u (i + 1) - face1DPlus θ u i)) + alpha := by
        rw [hnum, sub_div, mul_div_cancel_right₀ _ hne]
        field_simp [hlam.ne']
        ring
      have hdiv_abs : |(φ i (face1DPlus θ u (i + 1)) - φ i (face1DPlus θ u i)) /
          (face1DPlus θ u (i + 1) - face1DPlus θ u i)| ≤ normRho := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
        exact hLip i _ _
      have hb_lo : 0 ≤ (-2) * lam * ((numFlux1D φ lam alpha i (face1DMinus θ u i)
              (face1DPlus θ u (i + 1)) -
            numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i)) /
          (face1DPlus θ u (i + 1) - face1DPlus θ u i)) := by
        rw [hb_eq]; nlinarith [(abs_le.mp hdiv_abs).2]
      have hb_hi : (-2) * lam * ((numFlux1D φ lam alpha i (face1DMinus θ u i)
              (face1DPlus θ u (i + 1)) -
            numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i)) /
          (face1DPlus θ u (i + 1) - face1DPlus θ u i)) ≤ lam * normRho + alpha := by
        rw [hb_eq]; nlinarith [(abs_le.mp hdiv_abs).1]
      exact ⟨mul_nonneg hb_lo hrp.1,
        (mul_le_mul_of_nonneg_left hrp.2 hb_lo).trans
          ((mul_le_mul_of_nonneg_right hb_hi (by linarith)).trans hup)⟩

private lemma sweep1D_nonneg {φ : ℤ → ℝ → ℝ} {lam θ alpha normRho hM : ℝ}
    (hlam : 0 < lam) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hnorm : 0 ≤ normRho) (hhM : hM ≤ 1 / 3)
    (hcfl : 2 * lam ≤
      min 1 (min (4 - 6 * (2 * alpha) * (1 + θ)) (6 * (2 * alpha))) /
        (6 * (1 + θ) * normRho + 1))
    (hLip : ∀ i : ℤ, ∀ r₁ r₂ : ℝ, |φ i r₂ - φ i r₁| ≤ normRho * |r₂ - r₁|)
    (hDiff : ∀ i : ℤ, ∀ r : ℝ, 0 ≤ r → |φ i r - φ (i - 1) r| ≤ (2 * normRho + hM) * r)
    {u : ℤ → ℝ} (hu : ∀ i : ℤ, 0 ≤ u i) (i : ℤ) :
    0 ≤ sweep1D φ u lam θ alpha i := by
  have ⟨ha, hb⟩ := aCoeff1D_bCoeff1D_bounds hlam hθ0 hθ1 hnorm hcfl hLip u i
  obtain ⟨hcfl1, _⟩ := cfl_core_bounds hlam hnorm hθ0 hcfl
  have hsl : |θ * minmod (u i - u (i - 1)) (u (i + 1) - u i)| ≤ θ * u i := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_mul_of_nonneg_left (abs_minmod_adj_le hu i) hθ0
  have huM : 0 ≤ face1DMinus θ u i := by
    rw [face1DMinus_def]; nlinarith [(abs_le.mp hsl).1, hu i]
  have huP : 0 ≤ face1DPlus θ u i := by
    rw [face1DPlus_def]; nlinarith [(abs_le.mp hsl).2, hu i]
  have hflux_diff :
      |numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
          numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)| ≤
        (2 * normRho + hM) * u i := by
    rw [numFlux1D_def, numFlux1D_def]
    have hsplit : (φ i (face1DMinus θ u i) + φ i (face1DPlus θ u i)) / 2 -
          alpha * (face1DPlus θ u i - face1DMinus θ u i) / (2 * lam) -
          ((φ (i - 1) (face1DMinus θ u i) + φ (i - 1) (face1DPlus θ u i)) / 2 -
            alpha * (face1DPlus θ u i - face1DMinus θ u i) / (2 * lam)) =
          (φ i (face1DMinus θ u i) - φ (i - 1) (face1DMinus θ u i)) / 2 +
            (φ i (face1DPlus θ u i) - φ (i - 1) (face1DPlus θ u i)) / 2 := by ring
    rw [hsplit]
    have htri := abs_add_le
      ((φ i (face1DMinus θ u i) - φ (i - 1) (face1DMinus θ u i)) / 2)
      ((φ i (face1DPlus θ u i) - φ (i - 1) (face1DPlus θ u i)) / 2)
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [abs_div, h2, abs_div, h2] at htri
    have hd1 := hDiff i (face1DMinus θ u i) huM
    have hd2 := hDiff i (face1DPlus θ u i) huP
    have hadd := face1DMinus_add_face1DPlus θ u i
    nlinarith
  have hrem_bd : 2 * lam *
      |numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
        numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)| ≤ 1 / 3 * u i := by
    have h1 : 2 * normRho + hM ≤ (6 * (1 + θ) * normRho + 1) / 3 := by nlinarith
    have h2 : 2 * lam * (2 * normRho + hM) ≤ 1 / 3 := by
      calc 2 * lam * (2 * normRho + hM)
          ≤ 2 * lam * ((6 * (1 + θ) * normRho + 1) / 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * lam * (6 * (1 + θ) * normRho + 1)) / 3 := by ring
        _ ≤ 1 / 3 := div_le_div_of_nonneg_right hcfl1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hflux_diff (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (hu i))
  rw [sweep1D_eq_decomp]
  have hrem_le : 2 * lam *
      (numFlux1D φ lam alpha i (face1DMinus θ u i) (face1DPlus θ u i) -
        numFlux1D φ lam alpha (i - 1) (face1DMinus θ u i) (face1DPlus θ u i)) ≤ 1 / 3 * u i :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hrem_bd
  have h1 : 0 ≤ (1 - aCoeff1D φ u lam θ alpha i - bCoeff1D φ u lam θ alpha i - 1 / 3) * u i :=
    mul_nonneg (by linarith [ha.2, hb.2]) (hu i)
  have h2 : 0 ≤ aCoeff1D φ u lam θ alpha i * u (i - 1) := mul_nonneg ha.1 (hu (i - 1))
  have h3 : 0 ≤ bCoeff1D φ u lam θ alpha i * u (i + 1) := mul_nonneg hb.1 (hu (i + 1))
  linarith

end Sweep1D

/-! ### 3. Positivity Preservation (`Theorem 5.1` and `Remarks 5.2–5.3`) -/

section Positivity

/-- Nonnegativity of `xSweep` for nonnegative cell values under `NonlocalFluxReg`,
`NonlocalFluxGrowth`, $\Delta x \le \frac{1}{3M}$, and `CFL2D`. -/
theorem xSweep_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M t : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hdxM : dx ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j) (k : Fin N) (i j : ℤ) :
    0 ≤ xSweep f η dx dy dt θ α t u k i j := by
  rw [xSweep_eq_sweep1D]
  have hMdx : M * dx ≤ 1 / 3 := by
    have h3M : 0 < 3 * M := mul_pos (by norm_num) hH1.m_pos
    linarith [(le_div_iff₀' h3M).mp hdxM]
  refine sweep1D_nonneg (div_pos hdt hdx) hθ0 hθ1 (fluxDerivRhoNorm_nonneg (f k)) hMdx (hCFL.x k)
    (fun i' r₁ r₂ ↦ abs_flux_rho_sub_le (hH0.contDiffOn_f k) (hH0.memLp_partialRho_f k) ht
      (x := xHalf dx i') (y := cellCenter dy j) (convA dx dy η u i' j) r₁ r₂)
    (fun i' r hr ↦ ?_) (fun i' ↦ hu k i' j) i
  have h1 := abs_flux_x_sub_le (hH0.contDiffOn_f k) (convA dx dy η u i' j)
    (fun x ↦ hH1.abs_partialX_le k ht x (cellCenter dy j) r (convA dx dy η u i' j))
    ht (xHalf dx (i' - 1)) (xHalf dx i')
  rw [xHalf_sub_prev, abs_of_pos hdx, abs_of_nonneg hr] at h1
  have h2 : |f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u i' j)| ≤
      fluxDerivRhoNorm (f k) * |r| :=
    abs_flux_eval_le (hH0.contDiffOn_f k) (hH0.memLp_partialRho_f k) ht
      (convA dx dy η u i' j) (hH0.f_zero k ht _) r
  have h3 : |f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u (i' - 1) j)| ≤
      fluxDerivRhoNorm (f k) * |r| :=
    abs_flux_eval_le (hH0.contDiffOn_f k) (hH0.memLp_partialRho_f k) ht
      (convA dx dy η u (i' - 1) j) (hH0.f_zero k ht _) r
  rw [abs_of_nonneg hr] at h2 h3
  have t1 := abs_sub_le (f k (t, xHalf dx i', cellCenter dy j, r, convA dx dy η u i' j))
    (f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u i' j))
    (f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u (i' - 1) j))
  have t2 := abs_sub (f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u i' j))
    (f k (t, xHalf dx (i' - 1), cellCenter dy j, r, convA dx dy η u (i' - 1) j))
  linarith

/-- Nonnegativity of `ySweep` for nonnegative cell values under `NonlocalFluxReg`,
`NonlocalFluxGrowth`, $\Delta y \le \frac{1}{3M}$, and `CFL2D`. -/
theorem ySweep_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M t : ℝ}
    (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j) (k : Fin N) (i j : ℤ) :
    0 ≤ ySweep g ν dx dy dt θ β t u k i j := by
  rw [ySweep_eq_sweep1D]
  have hMdy : M * dy ≤ 1 / 3 := by
    have h3M : 0 < 3 * M := mul_pos (by norm_num) hH1.m_pos
    linarith [(le_div_iff₀' h3M).mp hdyM]
  refine sweep1D_nonneg (div_pos hdt hdy) hθ0 hθ1 (fluxDerivRhoNorm_nonneg (g k)) hMdy (hCFL.y k)
    (fun j' r₁ r₂ ↦ abs_flux_rho_sub_le (hH0.contDiffOn_g k) (hH0.memLp_partialRho_g k) ht
      (x := cellCenter dx i) (y := yHalf dy j') (convB dx dy ν u i j') r₁ r₂)
    (fun j' r hr ↦ ?_) (fun j' ↦ hu k i j') j
  have h1 := abs_flux_y_sub_le (hH0.contDiffOn_g k) (convB dx dy ν u i j')
    (fun y ↦ hH1.abs_partialY_le k ht (cellCenter dx i) y r (convB dx dy ν u i j'))
    ht (yHalf dy (j' - 1)) (yHalf dy j')
  rw [yHalf_sub_prev, abs_of_pos hdy, abs_of_nonneg hr] at h1
  have h2 : |g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i j')| ≤
      fluxDerivRhoNorm (g k) * |r| :=
    abs_flux_eval_le (hH0.contDiffOn_g k) (hH0.memLp_partialRho_g k) ht
      (convB dx dy ν u i j') (hH0.g_zero k ht _) r
  have h3 : |g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i (j' - 1))| ≤
      fluxDerivRhoNorm (g k) * |r| :=
    abs_flux_eval_le (hH0.contDiffOn_g k) (hH0.memLp_partialRho_g k) ht
      (convB dx dy ν u i (j' - 1)) (hH0.g_zero k ht _) r
  rw [abs_of_nonneg hr] at h2 h3
  have t1 := abs_sub_le (g k (t, cellCenter dx i, yHalf dy j', r, convB dx dy ν u i j'))
    (g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i j'))
    (g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i (j' - 1)))
  have t2 := abs_sub (g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i j'))
    (g k (t, cellCenter dx i, yHalf dy (j' - 1), r, convB dx dy ν u i (j' - 1)))
  linarith

/-- Single forward Euler MUSCL step positivity: if $\rho_{ij}^k \ge 0$ for all $k, i, j$, then
`eulerStep ... u k i j ≥ 0`. -/
theorem eulerStep_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M t : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j) (k : Fin N) (i j : ℤ) :
    0 ≤ eulerStep f g η ν dx dy dt θ α β t u k i j := by
  rw [eulerStep_def]
  exact div_nonneg (add_nonneg
    (xSweep_nonneg hdx hdt hθ0 hθ1 ht hH0 hH1 hdxM hCFL hu k i j)
    (ySweep_nonneg hdy hdt hθ0 hθ1 ht hH0 hH1 hdyM hCFL hu k i j)) zero_le_two

/-- Single two-stage SSP-RK2 step positivity: if $\rho_{ij}^k \ge 0$ for all $k, i, j$, then
`soStep ... u k i j ≥ 0`. -/
theorem soStep_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M t : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j) (k : Fin N) (i j : ℤ) :
    0 ≤ soStep f g η ν dx dy dt θ α β t u k i j := by
  have h1 : ∀ k' i' j', 0 ≤ eulerStep f g η ν dx dy dt θ α β t u k' i' j' :=
    fun k' i' j' ↦ eulerStep_nonneg hdx hdy hdt hθ0 hθ1 ht hH0 hH1 hdxM hdyM hCFL hu k' i' j'
  have h2 : 0 ≤ eulerStep f g η ν dx dy dt θ α β (t + dt)
      (eulerStep f g η ν dx dy dt θ α β t u) k i j :=
    eulerStep_nonneg hdx hdy hdt hθ0 hθ1 (add_nonneg ht hdt.le) hH0 hH1 hdxM hdyM hCFL h1 k i j
  rw [soStep_def]
  exact div_nonneg (add_nonneg (hu k i j) h2) zero_le_two

/-- Positivity of all discrete states `soState ... n k i j ≥ 0` under `NonlocalFluxReg`,
`NonlocalFluxGrowth`, $\Delta x, \Delta y \le \frac{1}{3M}$, `CFL2D`, and nonnegative initial data.
-/
theorem soState_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) (i j : ℤ) :
    0 ≤ soState f g η ν dx dy dt θ α β ρ₀ n k i j := by
  induction n generalizing k i j with
  | zero =>
    rw [soState_zero]
    exact initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) i j
  | succ n ih =>
    have ht : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
    exact soStep_nonneg hdx hdy hdt hθ0 hθ1 ht hH0 hH1 hdxM hdyM hCFL ih k i j

/-- Nonnegativity of the first Runge–Kutta stage `rk2Stage1`. -/
theorem rk2Stage1_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) (i j : ℤ) :
    0 ≤ rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n k i j := by
  have ht : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
  rw [rk2Stage1_def]
  exact eulerStep_nonneg hdx hdy hdt hθ0 hθ1 ht hH0 hH1 hdxM hdyM hCFL
    (soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n) k i j

/-- Nonnegativity of the second Runge–Kutta stage `rk2Stage2`. -/
theorem rk2Stage2_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) (i j : ℤ) :
    0 ≤ rk2Stage2 f g η ν dx dy dt θ α β ρ₀ n k i j := by
  have ht : 0 ≤ timePoint dt (n + 1) := mul_nonneg (Nat.cast_nonneg (n + 1)) hdt.le
  rw [rk2Stage2_def]
  exact eulerStep_nonneg hdx hdy hdt hθ0 hθ1 ht hH0 hH1 hdxM hdyM hCFL
    (rk2Stage1_nonneg hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n) k i j

/-- Positivity of `soApprox`: under `NonlocalFluxReg`, `NonlocalFluxGrowth`, `CFL2D`,
$\Delta x, \Delta y \le \frac{1}{3M}$, and $\boldsymbol{\rho}_0 \in L^1 \cap
L^\infty(\mathbb{R}^2; \mathbb{R}_+^N)$, the second-order piecewise-constant approximation
satisfies $\rho_\Delta^k(t, x, y) \ge 0$ for all $k$, $t \ge 0$, and $(x, y) \in \mathbb{R}^2$
(without requiring kernel regularity `KernelReg`). -/
theorem positivity_soApprox {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    0 ≤ soApprox f g η ν dx dy dt θ α β ρ₀ k t z := by
  rw [soApprox_def]
  exact (piecewiseConstApprox_nonneg_iff hdx hdy hdt _).mpr
    (soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit) k t ht z

/-- The first-order scheme `foStep` preserves nonnegativity under `CFLFO`. -/
theorem foStep_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt α β M t : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFLFO f g dt dx dy α β) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j) (k : Fin N) (i j : ℤ) :
    0 ≤ foStep f g η ν dx dy dt α β t u k i j := by
  rw [← eulerStep_zero_theta_eq_foStep]
  exact eulerStep_nonneg hdx hdy hdt le_rfl zero_le_one ht hH0 hH1 hdxM hdyM hCFL hu k i j

/-- Nonnegativity of the discrete first-order state `foState` under `CFLFO`. -/
theorem foState_nonneg {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFLFO f g dt dx dy α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) (i j : ℤ) :
    0 ≤ foState f g η ν dx dy dt α β ρ₀ n k i j := by
  induction n generalizing k i j with
  | zero =>
    rw [foState_zero]
    exact initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) i j
  | succ n ih =>
    have ht : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
    rw [foState_succ]
    exact foStep_nonneg hdx hdy hdt ht hH0 hH1 hdxM hdyM hCFL ih k i j

/-- Nonnegativity of the first-order piecewise-constant approximation `foApprox` under `CFLFO`. -/
theorem positivity_foApprox {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFLFO f g dt dx dy α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    0 ≤ foApprox f g η ν dx dy dt α β ρ₀ k t z := by
  rw [foApprox_def]
  exact (piecewiseConstApprox_nonneg_iff hdx hdy hdt _).mpr
    (foState_nonneg (η := η) (ν := ν) hdx hdy hdt hH0 hH1 hdxM hdyM hCFL hInit) k t ht z

/-- For $\theta \ge 0$, $N \ge 1$, and $\Delta x, \Delta y, \Delta t > 0$, `CFL2D` implies
$\alpha, \beta \in \bigl(0, \frac{1}{3(1 + \theta)}\bigr)$. -/
theorem alpha_beta_mem_Ioo_of_cfl2D {m N : ℕ} [NeZero N] {f g : Fin N → FluxInput m → ℝ}
    {dt dx dy θ α β : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hCFL : CFL2D f g dt dx dy θ α β) :
    (0 < α ∧ α < 1 / (3 * (1 + θ))) ∧ (0 < β ∧ β < 1 / (3 * (1 + θ))) := by
  have hx := cfl_core_bounds (div_pos hdt hdx) (fluxDerivRhoNorm_nonneg (f 0)) hθ (hCFL.x 0)
  have hy := cfl_core_bounds (div_pos hdt hdy) (fluxDerivRhoNorm_nonneg (g 0)) hθ (hCFL.y 0)
  exact ⟨⟨hx.2.1, hx.2.2.1⟩, ⟨hy.2.1, hy.2.2.1⟩⟩

/-- For $\theta \ge 1/2$ (including the standard minmod value $\theta = 1/2$), `CFL2D` with
$N \ge 1$ and $\Delta x, \Delta y, \Delta t > 0$ implies $\alpha, \beta \in (0, 2/9)$. -/
theorem alpha_beta_mem_Ioo_two_ninths_of_cfl2D {m N : ℕ} [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {dt dx dy θ α β : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ : 1 / 2 ≤ θ)
    (hCFL : CFL2D f g dt dx dy θ α β) :
    (0 < α ∧ α < 2 / 9) ∧ (0 < β ∧ β < 2 / 9) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩⟩ :=
    alpha_beta_mem_Ioo_of_cfl2D hdx hdy hdt (by linarith) hCFL
  have hbd : 1 / (3 * (1 + θ)) ≤ 2 / 9 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨⟨hα0, hα1.trans_le hbd⟩, ⟨hβ0, hβ1.trans_le hbd⟩⟩

/-- For the first-order scheme ($\theta = 0$), `CFLFO` with $N \ge 1$ and
$\Delta x, \Delta y, \Delta t > 0$ implies $\alpha, \beta \in (0, 1/3)$. -/
theorem alpha_beta_mem_Ioo_one_third_of_cflFO {m N : ℕ} [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {dt dx dy α β : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt)
    (hCFL : CFLFO f g dt dx dy α β) :
    (0 < α ∧ α < 1 / 3) ∧ (0 < β ∧ β < 1 / 3) := by
  simpa using alpha_beta_mem_Ioo_of_cfl2D hdx hdy hdt le_rfl hCFL

end Positivity

/-! ### 4. $\ell^1(\mathbb{Z}^2)$ Conservation and $L^1(\mathbb{R}^2)$ Stability (`Corollary 5.1`)
-/

section L1Stability

private lemma summable_shift_x {E : Type*} [NormedAddCommGroup E] (h : ℤ) (s : ℤ × ℤ → E)
    (hs : Summable s) : Summable (fun p : ℤ × ℤ ↦ s (p.1 + h, p.2)) :=
  (Equiv.prodCongr (Equiv.addRight h) (Equiv.refl ℤ)).summable_iff.mpr hs

private lemma summable_shift_y {E : Type*} [NormedAddCommGroup E] (h : ℤ) (s : ℤ × ℤ → E)
    (hs : Summable s) : Summable (fun p : ℤ × ℤ ↦ s (p.1, p.2 + h)) :=
  (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight h)).summable_iff.mpr hs

private lemma tsum_diff_shift_x {s : ℤ × ℤ → ℝ} (hs : Summable s) :
    ∑' p : ℤ × ℤ, (s p - s (p.1 - 1, p.2)) = 0 := by
  have hs' : Summable (fun p : ℤ × ℤ ↦ s (p.1 - 1, p.2)) := by
    simpa only [sub_eq_add_neg] using summable_shift_x (-1) s hs
  rw [hs.tsum_sub hs']
  have heq : ∑' p : ℤ × ℤ, s (p.1 - 1, p.2) = ∑' p : ℤ × ℤ, s p :=
    (Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl ℤ)).tsum_eq s
  rw [heq, sub_self]

private lemma tsum_diff_shift_y {s : ℤ × ℤ → ℝ} (hs : Summable s) :
    ∑' p : ℤ × ℤ, (s p - s (p.1, p.2 - 1)) = 0 := by
  have hs' : Summable (fun p : ℤ × ℤ ↦ s (p.1, p.2 - 1)) := by
    simpa only [sub_eq_add_neg] using summable_shift_y (-1) s hs
  rw [hs.tsum_sub hs']
  have heq : ∑' p : ℤ × ℤ, s (p.1, p.2 - 1) = ∑' p : ℤ × ℤ, s p :=
    (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.subRight 1)).tsum_eq s
  rw [heq, sub_self]

private lemma summable_lf_flux_2d {Φ : ℤ × ℤ → ℝ → ℝ} {uM uP : ℤ × ℤ → ℝ}
    {maj : ℤ × ℤ → ℝ} {L lam mu θ : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hθ0 : 0 ≤ θ)
    (hmaj : Summable maj)
    (hM_nn : ∀ p, 0 ≤ uM p) (hP_nn : ∀ p, 0 ≤ uP p)
    (hadd : ∀ p, uM p + uP p ≤ (1 + θ) * maj p)
    (hPhi : ∀ p r, 0 ≤ r → |Φ p r| ≤ L * r) :
    Summable (fun p : ℤ × ℤ ↦ laxFriedrichsFlux (Φ p) (mu / lam) (uM p) (uP p)) := by
  let C : ℝ := (L + |mu| / lam) * (1 + θ)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hL (div_nonneg (abs_nonneg mu) hlam.le)) (by linarith)
  refine Summable.of_norm_bounded (hmaj.mul_left C) fun p ↦ ?_
  rw [Real.norm_eq_abs, laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]
  have hf1 := hPhi p (uM p) (hM_nn p)
  have hf2 := hPhi p (uP p) (hP_nn p)
  have hdiff : |uP p - uM p| ≤ uP p + uM p := by
    simpa [abs_of_nonneg (hP_nn p), abs_of_nonneg (hM_nn p)] using abs_sub (uP p) (uM p)
  have h2abs : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  have hsub : |(1 / 2 : ℝ) * (Φ p (uM p) + Φ p (uP p) - (mu / lam) * (uP p - uM p))| ≤
      (L / 2 + |mu| / (2 * lam)) * (uM p + uP p) := by
    have t1 : |(1 / 2 : ℝ) * (Φ p (uM p) + Φ p (uP p) - (mu / lam) * (uP p - uM p))| =
        |(Φ p (uM p) + Φ p (uP p)) - (mu / lam) * (uP p - uM p)| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [t1]
    have t2 : |(Φ p (uM p) + Φ p (uP p)) - (mu / lam) * (uP p - uM p)| ≤
        |Φ p (uM p)| + |Φ p (uP p)| + (|mu| / lam) * |uP p - uM p| := by
      have s1 := abs_sub (Φ p (uM p) + Φ p (uP p)) ((mu / lam) * (uP p - uM p))
      have s2 := abs_add_le (Φ p (uM p)) (Φ p (uP p))
      rw [abs_mul, abs_div, abs_of_pos hlam] at s1
      linarith
    have t3 : (|Φ p (uM p)| + |Φ p (uP p)| + (|mu| / lam) * |uP p - uM p|) / 2 ≤
        (L * (uM p + uP p) + (|mu| / lam) * (uP p + uM p)) / 2 := by
      have s3 := mul_le_mul_of_nonneg_left hdiff (div_nonneg (abs_nonneg mu) hlam.le)
      linarith
    have hring : (L * (uM p + uP p) + (|mu| / lam) * (uP p + uM p)) / 2 =
        (L / 2 + |mu| / (2 * lam)) * (uM p + uP p) := by ring
    linarith
  refine hsub.trans ?_
  have hc_le : L / 2 + |mu| / (2 * lam) ≤ L + |mu| / lam := by
    have s1 : |mu| / (2 * lam) ≤ |mu| / lam := by
      rw [div_le_div_iff₀ (by positivity) hlam]; nlinarith [abs_nonneg mu]
    linarith
  have hsum_nn : 0 ≤ uM p + uP p := add_nonneg (hM_nn p) (hP_nn p)
  have hmaj_nn : 0 ≤ maj p := by
    have : 0 ≤ (1 + θ) * maj p := hsum_nn.trans (hadd p)
    nlinarith
  calc (L / 2 + |mu| / (2 * lam)) * (uM p + uP p)
      ≤ (L / 2 + |mu| / (2 * lam)) * ((1 + θ) * maj p) :=
        mul_le_mul_of_nonneg_left (hadd p)
          (add_nonneg (div_nonneg hL zero_le_two) (div_nonneg (abs_nonneg mu) (by positivity)))
    _ ≤ (L + |mu| / lam) * ((1 + θ) * maj p) :=
        mul_le_mul_of_nonneg_right hc_le (mul_nonneg (by linarith) hmaj_nn)
    _ = C * maj p := by ring

/-- Conservation and summability across one `eulerStep`: for nonnegative $\ell^1(\mathbb{Z}^2)$
profiles under `NonlocalFluxReg`, the forward Euler step remains $\ell^1(\mathbb{Z}^2)$-summable
with identical total mass. -/
theorem summable_eulerStep_and_tsum {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β t : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hH0 : NonlocalFluxReg f g) {u : Fin N → ℤ → ℤ → ℝ}
    (hu : ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u k i j)
    (hsum : ∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ u k p.1 p.2) (k : Fin N) :
    Summable (fun p : ℤ × ℤ ↦ eulerStep f g η ν dx dy dt θ α β t u k p.1 p.2) ∧
      ∑' p : ℤ × ℤ, eulerStep f g η ν dx dy dt θ α β t u k p.1 p.2 =
        ∑' p : ℤ × ℤ, u k p.1 p.2 := by
  let Fx : ℤ × ℤ → ℝ := fun p ↦ numFluxX f η dx dy dt α t u k p.1 p.2
    (faceXMinus θ (u k) p.1 p.2) (faceXPlus θ (u k) (p.1 + 1) p.2)
  let Gy : ℤ × ℤ → ℝ := fun p ↦ numFluxY g ν dx dy dt β t u k p.1 p.2
    (faceYMinus θ (u k) p.1 p.2) (faceYPlus θ (u k) p.1 (p.2 + 1))
  have hFx_sum : Summable Fx := by
    refine summable_lf_flux_2d (L := fluxDerivRhoNorm (f k)) (lam := dt / dx) (mu := α)
      (θ := θ) (fluxDerivRhoNorm_nonneg (f k)) (div_pos hdt hdx) hθ0
      ((hsum k).add (summable_shift_x 1 (fun p ↦ u k p.1 p.2) (hsum k)))
      (fun p ↦ faceXMinus_nonneg hθ0 hθ1 (hu k) p.1 p.2)
      (fun p ↦ faceXPlus_nonneg hθ0 hθ1 (hu k) (p.1 + 1) p.2)
      (fun p ↦ by
        have h1 := faceXMinus_le hθ0 (hu k) p.1 p.2
        have h2 := faceXPlus_le hθ0 (hu k) (p.1 + 1) p.2
        linarith)
      (fun p r hr ↦ by
        have hbd := abs_flux_eval_le (hH0.contDiffOn_f k) (hH0.memLp_partialRho_f k) ht
          (x := xHalf dx p.1) (y := cellCenter dy p.2) (convA dx dy η u p.1 p.2)
          (hH0.f_zero k ht _) r
        rwa [abs_of_nonneg hr] at hbd)
  have hGy_sum : Summable Gy := by
    refine summable_lf_flux_2d (L := fluxDerivRhoNorm (g k)) (lam := dt / dy) (mu := β)
      (θ := θ) (fluxDerivRhoNorm_nonneg (g k)) (div_pos hdt hdy) hθ0
      ((hsum k).add (summable_shift_y 1 (fun p ↦ u k p.1 p.2) (hsum k)))
      (fun p ↦ faceYMinus_nonneg hθ0 hθ1 (hu k) p.1 p.2)
      (fun p ↦ faceYPlus_nonneg hθ0 hθ1 (hu k) p.1 (p.2 + 1))
      (fun p ↦ by
        have h1 := faceYMinus_le hθ0 (hu k) p.1 p.2
        have h2 := faceYPlus_le hθ0 (hu k) p.1 (p.2 + 1)
        linarith)
      (fun p r hr ↦ by
        have hbd := abs_flux_eval_le (hH0.contDiffOn_g k) (hH0.memLp_partialRho_g k) ht
          (x := cellCenter dx p.1) (y := yHalf dy p.2) (convB dx dy ν u p.1 p.2)
          (hH0.g_zero k ht _) r
        rwa [abs_of_nonneg hr] at hbd)
  have hFx_diff_sum : Summable (fun p : ℤ × ℤ ↦ Fx p - Fx (p.1 - 1, p.2)) :=
    hFx_sum.sub (by simpa only [sub_eq_add_neg] using summable_shift_x (-1) Fx hFx_sum)
  have hGy_diff_sum : Summable (fun p : ℤ × ℤ ↦ Gy p - Gy (p.1, p.2 - 1)) :=
    hGy_sum.sub (by simpa only [sub_eq_add_neg] using summable_shift_y (-1) Gy hGy_sum)
  have heq : (fun p : ℤ × ℤ ↦ eulerStep f g η ν dx dy dt θ α β t u k p.1 p.2) =
      fun p : ℤ × ℤ ↦
        u k p.1 p.2 - (dt / dx) * (Fx p - Fx (p.1 - 1, p.2)) -
          (dt / dy) * (Gy p - Gy (p.1, p.2 - 1)) := by
    funext p
    rw [eulerStep_eq_explicit]
    simp only [Fx, Gy, sub_add_cancel]
  rw [heq]
  have hsub1 := (hsum k).sub (hFx_diff_sum.mul_left (dt / dx))
  have hsub2 := hsub1.sub (hGy_diff_sum.mul_left (dt / dy))
  refine ⟨hsub2, ?_⟩
  rw [hsub1.tsum_sub (hGy_diff_sum.mul_left (dt / dy)),
    (hsum k).tsum_sub (hFx_diff_sum.mul_left (dt / dx)),
    tsum_mul_left, tsum_mul_left, tsum_diff_shift_x hFx_sum, tsum_diff_shift_y hGy_sum]
  ring

/-- Summability and exact discrete $\ell^1(\mathbb{Z}^2)$ mass conservation across every time step
`soState ... n`. -/
theorem summable_soState_and_tsum {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) :
    (∀ k : Fin N, Summable fun p : ℤ × ℤ ↦ soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) ∧
      (∀ k : Fin N, ∑' p : ℤ × ℤ, soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2 =
        ∑' p : ℤ × ℤ, initCellAvg dx dy ρ₀ k p.1 p.2) := by
  induction n with
  | zero =>
    refine ⟨fun k ↦ summable_initCellAvg hdx hdy (hInit.integrable k), fun _ ↦ rfl⟩
  | succ n ih =>
    have ht0 : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
    have ht1 : 0 ≤ timePoint dt n + dt := add_nonneg ht0 hdt.le
    have hnn_n := soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1
      hdxM hdyM hCFL hInit n
    have hnn_1 : ∀ k i j, 0 ≤ eulerStep f g η ν dx dy dt θ α β (timePoint dt n)
        (soState f g η ν dx dy dt θ α β ρ₀ n) k i j :=
      fun k i j ↦ eulerStep_nonneg hdx hdy hdt hθ0 hθ1 ht0 hH0 hH1 hdxM hdyM hCFL hnn_n k i j
    have hst1 := fun k ↦ summable_eulerStep_and_tsum (η := η) (ν := ν) (α := α) (β := β)
      hdx hdy hdt hθ0 hθ1 ht0 hH0 hnn_n ih.1 k
    have hst2 := fun k ↦ summable_eulerStep_and_tsum (η := η) (ν := ν) (α := α) (β := β)
      hdx hdy hdt hθ0 hθ1 ht1 hH0 hnn_1 (fun k' ↦ (hst1 k').1) k
    have heq_succ : ∀ k (p : ℤ × ℤ),
        soState f g η ν dx dy dt θ α β ρ₀ (n + 1) k p.1 p.2 =
          (soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2 +
            eulerStep f g η ν dx dy dt θ α β (timePoint dt n + dt)
              (eulerStep f g η ν dx dy dt θ α β (timePoint dt n)
                (soState f g η ν dx dy dt θ α β ρ₀ n)) k p.1 p.2) / 2 := fun k p ↦ by
      rw [soState_succ_eq_avg, rk2Stage2_def, rk2Stage1_def, timePoint_succ]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simp_rw [heq_succ k]
      exact ((ih.1 k).add (hst2 k).1).div_const 2
    · simp_rw [heq_succ k]
      rw [tsum_div_const, (ih.1 k).tsum_add (hst2 k).1, (hst2 k).2, (hst1 k).2, ih.2 k]
      ring

/-- Summability and exact discrete $\ell^1(\mathbb{Z}^2)$ mass identity for the first RK2 stage
`rk2Stage1`. -/
theorem summable_rk2Stage1_and_tsum {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (k : Fin N) :
    Summable (fun p : ℤ × ℤ ↦ rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) ∧
      ∑' p : ℤ × ℤ, rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2 =
        ∑' p : ℤ × ℤ, initCellAvg dx dy ρ₀ k p.1 p.2 := by
  have ht0 : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
  have hst_n := summable_soState_and_tsum (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM
    hCFL hInit n
  have hnn_n := soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n
  have h1 := summable_eulerStep_and_tsum (η := η) (ν := ν) (α := α) (β := β)
    hdx hdy hdt hθ0 hθ1 ht0 hH0 hnn_n hst_n.1 k
  rw [rk2Stage1_def]
  exact ⟨h1.1, h1.2.trans (hst_n.2 k)⟩

/-- Summability of all four midpoint convolution series entering `convA` and `convB` on
`soState` and `rk2Stage1` at every time step and grid index, ensuring that discrete convolutions
never evaluate to totalized zero along any step of the second-order scheme. -/
theorem summable_conv_soState_and_rk2Stage1 {m N : ℕ} [NeZero m] [NeZero N]
    {f g : Fin N → FluxInput m → ℝ} {η ν : Fin m → Fin N → ℝ × ℝ → ℝ}
    {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M) (hH2 : KernelReg η ν)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (n : ℕ) (q : Fin m) (k : Fin N) (i j : ℤ) :
    Summable (fun p : ℤ × ℤ ↦
        η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) *
          soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) ∧
      Summable (fun p : ℤ × ℤ ↦
        ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) *
          soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) ∧
      Summable (fun p : ℤ × ℤ ↦
        η q k (xHalf dx (i - p.1), cellCenter dy (j - p.2)) *
          rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) ∧
      Summable (fun p : ℤ × ℤ ↦
        ν q k (cellCenter dx (i - p.1), yHalf dy (j - p.2)) *
          rk2Stage1 f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2) := by
  have hsum_so := (summable_soState_and_tsum (η := η) (ν := ν)
    hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n).1 k
  have hsum_s1 := (summable_rk2Stage1_and_tsum (η := η) (ν := ν)
    hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n k).1
  have hnn_so := soState_nonneg (η := η) (ν := ν)
    hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n k
  have hnn_s1 := rk2Stage1_nonneg (η := η) (ν := ν)
    hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n k
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded (hsum_so.mul_left (kernelSupNorm η)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_so p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_le_kernelSupNorm hH2 q k _) (hnn_so p.1 p.2)
  · refine Summable.of_norm_bounded (hsum_so.mul_left (kernelSupNorm ν)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_so p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_nu_le_kernelSupNorm hH2 q k _) (hnn_so p.1 p.2)
  · refine Summable.of_norm_bounded (hsum_s1.mul_left (kernelSupNorm η)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_s1 p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_le_kernelSupNorm hH2 q k _) (hnn_s1 p.1 p.2)
  · refine Summable.of_norm_bounded (hsum_s1.mul_left (kernelSupNorm ν)) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_s1 p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (abs_kernel_nu_le_kernelSupNorm hH2 q k _) (hnn_s1 p.1 p.2)

/-- Integrability on $\mathbb{R}^2$ of each component `soApprox ... k t` for $t \ge 0$, ensuring
that the $L^1$ Bochner integrals of `soApprox` are genuine Lebesgue integrals. -/
theorem integrable_soApprox {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (soApprox f g η ν dx dy dt θ α β ρ₀ k t) volume := by
  let n : ℕ := ⌊t / dt⌋₊
  have hst := summable_soState_and_tsum (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM
    hCFL hInit n
  have ht_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k t =
      piecewiseConstSlice dx dy (soState f g η ν dx dy dt θ α β ρ₀ n k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_eq_slice _ _ _ _ _ ht]
  rw [ht_eq]
  exact integrable_piecewiseConstSlice hdx hdy (hst.1 k).abs

/-- Componentwise $L^1$ mass conservation for `soApprox`:
$\|\rho_\Delta^k(t)\|_{L^1} = \|\rho_\Delta^k(0)\|_{L^1} = \|\rho_0^k\|_{L^1}$ for all $k$ and
$t \ge 0$. -/
theorem l1_stability_soApprox_component {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k t z|) =
        (∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k 0 z|) ∧
      (∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k t z|) =
        ∫ z : ℝ × ℝ, |ρ₀ k z| := by
  let n : ℕ := ⌊t / dt⌋₊
  have hst := summable_soState_and_tsum (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM
    hCFL hInit n
  have hnn_n := soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n
  have habs_n : (fun p : ℤ × ℤ ↦ |soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2|) =
      fun p : ℤ × ℤ ↦ soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2 :=
    funext fun p ↦ abs_of_nonneg (hnn_n k p.1 p.2)
  have hsum_abs_n : Summable fun p : ℤ × ℤ ↦ |soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2| := by
    simpa only [habs_n] using hst.1 k
  have hsum_abs_0 : Summable fun p : ℤ × ℤ ↦ |initCellAvg dx dy ρ₀ k p.1 p.2| :=
    (summable_initCellAvg hdx hdy (hInit.integrable k)).congr fun p ↦
      (abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) p.1 p.2)).symm
  have ht_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k t =
      piecewiseConstSlice dx dy (soState f g η ν dx dy dt θ α β ρ₀ n k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_eq_slice _ _ _ _ _ ht]
  have h0_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k 0 =
      piecewiseConstSlice dx dy (initCellAvg dx dy ρ₀ k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_zero_time, soState_zero]
  have int_t : ∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k t z| =
      (dx * dy) * ∑' p : ℤ × ℤ, |soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2| := by
    rw [ht_eq, integral_abs_piecewiseConstSlice hdx hdy hsum_abs_n]
  have int_0 : ∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k 0 z| =
      (dx * dy) * ∑' p : ℤ × ℤ, |initCellAvg dx dy ρ₀ k p.1 p.2| := by
    rw [h0_eq, integral_abs_piecewiseConstSlice hdx hdy hsum_abs_0]
  have hinit_eq : ∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k 0 z| =
      ∫ z : ℝ × ℝ, |ρ₀ k z| := by
    rw [int_0, dx_dy_mul_tsum_abs_initCellAvg hdx hdy (hInit.integrable k) (hInit.ae_nonneg k)]
  have ht_eq_0 : ∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k t z| =
      ∫ z : ℝ × ℝ, |soApprox f g η ν dx dy dt θ α β ρ₀ k 0 z| := by
    rw [int_t, int_0, habs_n, hst.2 k]
    have habs0 : (fun p : ℤ × ℤ ↦ |initCellAvg dx dy ρ₀ k p.1 p.2|) =
        fun p : ℤ × ℤ ↦ initCellAvg dx dy ρ₀ k p.1 p.2 :=
      funext fun p ↦ abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) p.1 p.2)
    rw [habs0]
  exact ⟨ht_eq_0, ht_eq_0.trans hinit_eq⟩

/-- Componentwise `eLpNorm ... 1` conservation for `soApprox` for all $t \ge 0$. -/
theorem l1_stability_soApprox_eLpNorm {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) (k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k t) 1 volume).toReal =
      (eLpNorm (soApprox f g η ν dx dy dt θ α β ρ₀ k 0) 1 volume).toReal := by
  let n : ℕ := ⌊t / dt⌋₊
  have hst := summable_soState_and_tsum (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM
    hCFL hInit n
  have hnn_n := soState_nonneg (η := η) (ν := ν) hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit n
  have hsum_abs_n : Summable fun p : ℤ × ℤ ↦ |soState f g η ν dx dy dt θ α β ρ₀ n k p.1 p.2| :=
    (hst.1 k).congr fun p ↦ (abs_of_nonneg (hnn_n k p.1 p.2)).symm
  have hsum_abs_0 : Summable fun p : ℤ × ℤ ↦ |initCellAvg dx dy ρ₀ k p.1 p.2| :=
    (summable_initCellAvg hdx hdy (hInit.integrable k)).congr fun p ↦
      (abs_of_nonneg (initCellAvg_nonneg hdx hdy (hInit.ae_nonneg k) p.1 p.2)).symm
  have ht_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k t =
      piecewiseConstSlice dx dy (soState f g η ν dx dy dt θ α β ρ₀ n k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_eq_slice _ _ _ _ _ ht]
  have h0_eq : soApprox f g η ν dx dy dt θ α β ρ₀ k 0 =
      piecewiseConstSlice dx dy (initCellAvg dx dy ρ₀ k) := by
    funext z
    rw [soApprox_def, piecewiseConstApprox_zero_time, soState_zero]
  rw [ht_eq, h0_eq, eLpNorm_one_piecewiseConstSlice hdx hdy hsum_abs_n,
    eLpNorm_one_piecewiseConstSlice hdx hdy hsum_abs_0,
    ← integral_abs_piecewiseConstSlice hdx hdy hsum_abs_n,
    ← integral_abs_piecewiseConstSlice hdx hdy hsum_abs_0, ← ht_eq, ← h0_eq]
  exact (l1_stability_soApprox_component hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit k ht).1

/-- Total vector $L^1$ norm conservation for `soApprox`:
$\|\boldsymbol{\rho}_\Delta(t)\|_{L^1} = \|\boldsymbol{\rho}_\Delta(0)\|_{L^1} =
\|\boldsymbol{\rho}_0\|_{L^1}$. -/
theorem l1_stability_soApprox_vec {m N : ℕ} {f g : Fin N → FluxInput m → ℝ}
    {η ν : Fin m → Fin N → ℝ × ℝ → ℝ} {dx dy dt θ α β M : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH0 : NonlocalFluxReg f g) (hH1 : NonlocalFluxGrowth f g M)
    (hdxM : dx ≤ 1 / (3 * M)) (hdyM : dy ≤ 1 / (3 * M))
    (hCFL : CFL2D f g dt dx dy θ α β) {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (hInit : InitialDensityReg ρ₀) {t : ℝ} (ht : 0 ≤ t) :
    densityVecL1Norm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k t) =
        densityVecL1Norm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k 0) ∧
      densityVecL1Norm (fun k ↦ soApprox f g η ν dx dy dt θ α β ρ₀ k t) =
        densityVecL1Norm ρ₀ := by
  simp only [densityVecL1Norm_def]
  constructor
  · exact Finset.sum_congr rfl fun k _ ↦
      (l1_stability_soApprox_component hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit k ht).1
  · exact Finset.sum_congr rfl fun k _ ↦
      (l1_stability_soApprox_component hdx hdy hdt hθ0 hθ1 hH0 hH1 hdxM hdyM hCFL hInit k ht).2

end L1Stability

end Papers.arxiv_2412_18475
