module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stjepan Salatovic, Sebastian Krumscheid,
   Florian Wittemann, Luise Kärger, "Reliable Uncertainty Quantification for Fiber Orientation
   in Composite Molding Processes using Multilevel Polynomial Surrogates", arXiv:2412.08459
   (v1), https://arxiv.org/abs/2412.08459. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_08459.Defs

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Sequences

/-!
# Fiber Orientation Models, Fractional Anisotropy, and Analytical Solutions

Fluid-mechanical channel flow properties, Cross-WLF viscosity monotonicity and shear-thinning
bounds, orientation tensor state-space convexity and closure identities, spectral bounds and
extremal characterizations for fractional anisotropy, and closed-form matrix-exponential
solutions to the Folgar-Tucker and anisotropic rotary diffusion equations formalized from
`arXiv:2412.08459v1` under standard Lean axioms.

## Main declarations

* `summable_hagenPoiseuilleTerm`, `tendsto_hagenPoiseuilleTrunc`,
  `hagenPoiseuilleVelocity_zero_left`, `hagenPoiseuilleVelocity_width_left`,
  `hagenPoiseuilleVelocity_zero_right`, `hagenPoiseuilleVelocity_height_right`,
  `hagenPoiseuilleVelocity_sub_width`, `hagenPoiseuilleVelocity_sub_height`,
  `trace_channelVelocityGradient`, `trace_rateOfDeformation_channelVelocityGradient`,
  `shearRate_rateOfDeformation_channelVelocityGradient`: convergence, Dirichlet boundary
  vanishing, mirror symmetries, incompressibility, and shear rate of rectangular-channel flow.
* `zeroShearViscosity_pos`, `zeroShearViscosity_strictAntiOn`, `crossWlfViscosity_pos`,
  `crossWlfViscosity_le_zeroShearViscosity`, `particleShapeFactor_mem_Ioo`,
  `particleShapeFactor_mem_Ioo_zero_one`: positivity, thermal monotonicity, and range bounds for
  viscosity and Jeffery shape factor.
* `isOrientationTensor_isotropicTensor`, `isOrientationTensor_vecMulVec`,
  `IsOrientationTensor.convex_combo`, `doubleContract_hybridClosure_one`,
  `isSymm_doubleContract_hybridClosure`, `trace_doubleContract_hybridClosure`,
  `trace_jefferyRHS`, `trace_fteRHS`, `trace_ardRHS`, `ardRHS_smul_one`: orientation tensor
  convex geometry, fourth-order closure contractions, symmetry/trace invariants, and isotropic
  reduction from ARD to FTE.
* `sum_eigenvalues_eq_trace`, `sum_sq_eigenvalues_eq_trace_mul_self`,
  `fractionalAnisotropy_sq`, `fractionalAnisotropy_mem_Icc`,
  `fractionalAnisotropy_isotropicTensor`, `fractionalAnisotropy_eq_zero_iff`,
  `fractionalAnisotropy_vecMulVec`: spectral identities, unit-interval range, and isotropic vs.
  unidirectional characterizations of fractional anisotropy.
* `matCol_closureLinearOp9_mulVec_vecCol`, `hasDerivAt_fteAnalyticalSol`,
  `hasDerivAt_ardAnalyticalSol`, `trace_matCol_exp_fteGeneratorM_quadratic_pos`,
  `isOrientationTensor_fteAnalyticalSol_quadratic`: exact differential-equation verification of
  the closed-form FTE and ARD solutions and global state-space invariance under quadratic
  closure.

## Source correspondence

* `sec:fluid_dynamics`, `eq:hp`, `eq:visc`, `eq:zero_visc`, `eq:velocity_grad`
  (`arXiv:2412.08459v1` Sec. 2.1-2.2, 4): channel flow series convergence, viscosity properties,
  velocity gradient kinematics, and particle shape factor bounds.
* `sec:fiber_orientation`, `eq:S_+`, `eq:jeffery`, `eq:fte`, `eq:ard`, `eq:iard_diff_tensor`
  (`arXiv:2412.08459v1` Sec. 2.3): admissible orientation tensor space, hybrid closure
  identities, and Jeffery/FTE/ARD/iARD evolution properties.
* `sec:experiments`, `eq:fa` (`arXiv:2412.08459v1` Sec. 4): spectral norm properties and
  extremal characterization of fractional anisotropy.
* `apx:analytical_sols` (`arXiv:2412.08459v1` App. A): Kronecker/vectorization identities and
  analytical matrix-exponential trajectories for FTE and ARD.
-/

public section

namespace Papers.arxiv_2412_08459

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Rectangular-Channel Hagen-Poiseuille Flow and Velocity Gradient -/

/-- Every odd Fourier mode index `2 i + 1` is at least `1`. -/
theorem one_le_oddModeIndex (i : ℕ) : 1 ≤ oddModeIndex i := by
  rw [oddModeIndex_apply]; linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Every odd Fourier mode index `2 i + 1` is strictly positive. -/
theorem oddModeIndex_pos (i : ℕ) : 0 < oddModeIndex i :=
  lt_of_lt_of_le zero_lt_one (one_le_oddModeIndex i)

/-- In a channel of positive height `h`, every vertical wave number is strictly positive. -/
theorem channelWaveNumber_pos {h : ℝ} (hh : 0 < h) (i : ℕ) : 0 < channelWaveNumber h i := by
  rw [channelWaveNumber_apply]; exact mul_pos (div_pos Real.pi_pos hh) (oddModeIndex_pos i)

private lemma abs_one_sub_cosh_div_cosh_le_one (β w x : ℝ) (hx : x ∈ Set.Icc 0 w) :
    |1 - Real.cosh (β * (x - w / 2)) / Real.cosh (β * (w / 2))| ≤ 1 := by
  have hpos : 0 < Real.cosh (β * (w / 2)) := Real.cosh_pos _
  have hle : Real.cosh (β * (x - w / 2)) ≤ Real.cosh (β * (w / 2)) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have hw : 0 ≤ w / 2 := by linarith [hx.1, hx.2]
    rw [abs_le, abs_of_nonneg hw]; constructor <;> linarith [hx.1, hx.2]
  have h0 : 0 ≤ Real.cosh (β * (x - w / 2)) / Real.cosh (β * (w / 2)) :=
    div_nonneg (Real.cosh_pos _).le hpos.le
  have h1 : Real.cosh (β * (x - w / 2)) / Real.cosh (β * (w / 2)) ≤ 1 := (div_le_one hpos).mpr hle
  rw [abs_le]; constructor <;> linarith

/-- Absolute convergence of the Hagen-Poiseuille Fourier series across `x ∈ [0, w]`. -/
theorem summable_hagenPoiseuilleTerm (P h w η : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 w) (y : ℝ) :
    Summable fun i : ℕ ↦ hagenPoiseuilleTerm P h w η i x y := by
  let C : ℝ := |4 * P * h ^ 2 / (η * Real.pi ^ 3)|
  have hp3 : Summable fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ C * (((i + 1 : ℕ) : ℝ) ^ 3)⁻¹)
    (hp3.mul_left C) fun i ↦ ?_
  rw [Real.norm_eq_abs, hagenPoiseuilleTerm_apply, abs_mul, abs_mul, abs_mul]
  have hmode : ((i + 1 : ℕ) : ℝ) ≤ oddModeIndex i := by
    rw [oddModeIndex_apply]; push_cast; linarith
  have hinv : |1 / oddModeIndex i ^ 3| ≤ (((i + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [one_div, abs_of_pos (inv_pos.mpr (pow_pos (oddModeIndex_pos i) 3))]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hmode 3)
  have hprod :
      |1 / oddModeIndex i ^ 3| *
        |1 - Real.cosh (channelWaveNumber h i * (x - w / 2)) /
          Real.cosh (channelWaveNumber h i * (w / 2))| *
        |Real.sin (channelWaveNumber h i * y)| ≤ (((i + 1 : ℕ) : ℝ) ^ 3)⁻¹ * 1 * 1 :=
    mul_le_mul
      (mul_le_mul hinv (abs_one_sub_cosh_div_cosh_le_one _ w x hx) (abs_nonneg _) (by positivity))
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
  simpa [C, mul_one] using mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

/-- Convergence of `N`-mode Hagen-Poiseuille partial sums to the infinite series on `[0, w]`. -/
theorem tendsto_hagenPoiseuilleTrunc (P h w η : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 w) (y : ℝ) :
    Tendsto (fun N ↦ hagenPoiseuilleTrunc N P h w η x y) atTop
      (𝓝 (hagenPoiseuilleVelocity P h w η x y)) := by
  simp_rw [hagenPoiseuilleTrunc_apply, hagenPoiseuilleVelocity_apply]
  exact (summable_hagenPoiseuilleTerm P h w η hx y).hasSum.tendsto_sum_nat

/-- No-slip boundary condition along the left vertical wall `x = 0`. -/
theorem hagenPoiseuilleVelocity_zero_left (P h w η y : ℝ) :
    hagenPoiseuilleVelocity P h w η 0 y = 0 := by
  rw [hagenPoiseuilleVelocity_apply]; convert tsum_zero with i
  rw [hagenPoiseuilleTerm_apply]
  have harg : channelWaveNumber h i * (0 - w / 2) = -(channelWaveNumber h i * (w / 2)) := by ring
  rw [harg, Real.cosh_neg, div_self (Real.cosh_pos _).ne', sub_self]; ring

/-- No-slip boundary condition along the right vertical wall `x = w`. -/
theorem hagenPoiseuilleVelocity_width_left (P h w η y : ℝ) :
    hagenPoiseuilleVelocity P h w η w y = 0 := by
  rw [hagenPoiseuilleVelocity_apply]; convert tsum_zero with i
  rw [hagenPoiseuilleTerm_apply]
  have harg : w - w / 2 = w / 2 := by ring
  rw [harg, div_self (Real.cosh_pos _).ne', sub_self]; ring

/-- No-slip boundary condition along the bottom horizontal wall `y = 0`. -/
theorem hagenPoiseuilleVelocity_zero_right (P h w η x : ℝ) :
    hagenPoiseuilleVelocity P h w η x 0 = 0 := by
  simp [hagenPoiseuilleVelocity_apply, hagenPoiseuilleTerm_apply]

/-- No-slip boundary condition along the top horizontal wall `y = h` for `h ≠ 0`. -/
theorem hagenPoiseuilleVelocity_height_right (P : ℝ) {h : ℝ} (hh : h ≠ 0) (w η x : ℝ) :
    hagenPoiseuilleVelocity P h w η x h = 0 := by
  rw [hagenPoiseuilleVelocity_apply]; convert tsum_zero with i
  rw [hagenPoiseuilleTerm_apply]
  have hsin : Real.sin (channelWaveNumber h i * h) = 0 := by
    rw [channelWaveNumber_apply, oddModeIndex_apply]
    have hmul : Real.pi / h * (2 * (i : ℝ) + 1) * h = ((2 * i + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hh]
    rw [hmul, Real.sin_nat_mul_pi]
  rw [hsin]; ring

/-- Horizontal mirror symmetry of the Hagen-Poiseuille velocity across `x = w / 2`. -/
theorem hagenPoiseuilleVelocity_sub_width (P h w η x y : ℝ) :
    hagenPoiseuilleVelocity P h w η (w - x) y = hagenPoiseuilleVelocity P h w η x y := by
  simp only [hagenPoiseuilleVelocity_apply]; refine tsum_congr fun i ↦ ?_
  simp only [hagenPoiseuilleTerm_apply]
  have harg : channelWaveNumber h i * (w - x - w / 2) =
      -(channelWaveNumber h i * (x - w / 2)) := by ring
  rw [harg, Real.cosh_neg]

/-- Vertical mirror symmetry of the Hagen-Poiseuille velocity across `y = h / 2` for `h ≠ 0`. -/
theorem hagenPoiseuilleVelocity_sub_height (P : ℝ) {h : ℝ} (hh : h ≠ 0) (w η x y : ℝ) :
    hagenPoiseuilleVelocity P h w η x (h - y) = hagenPoiseuilleVelocity P h w η x y := by
  simp only [hagenPoiseuilleVelocity_apply]; refine tsum_congr fun i ↦ ?_
  simp only [hagenPoiseuilleTerm_apply]
  have hmul : channelWaveNumber h i * (h - y) =
      Real.pi - channelWaveNumber h i * y + (i : ℝ) * (2 * Real.pi) := by
    rw [channelWaveNumber_apply, oddModeIndex_apply]; field_simp [hh]; ring
  rw [hmul, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]

/-- Unidirectional channel velocity gradient `channelVelocityGradient vx vy` is trace-free. -/
theorem trace_channelVelocityGradient (vx vy : ℝ) :
    (channelVelocityGradient vx vy).trace = 0 := by simp [Matrix.trace]

/-- Trace of the rate-of-deformation tensor equals the trace of the velocity gradient. -/
theorem trace_rateOfDeformation (L : Matrix (Fin 3) (Fin 3) ℝ) :
    (rateOfDeformation L).trace = L.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, rateOfDeformation_apply, Fin.sum_univ_three]; ring

/-- Incompressibility of the rate-of-deformation tensor for unidirectional channel flow. -/
theorem trace_rateOfDeformation_channelVelocityGradient (vx vy : ℝ) :
    (rateOfDeformation (channelVelocityGradient vx vy)).trace = 0 := by
  rw [trace_rateOfDeformation, trace_channelVelocityGradient]

/-- Explicit scalar shear rate `√(vx² + vy²)` for unidirectional channel velocity gradients. -/
theorem shearRate_rateOfDeformation_channelVelocityGradient (vx vy : ℝ) :
    shearRate (rateOfDeformation (channelVelocityGradient vx vy)) =
      Real.sqrt (vx ^ 2 + vy ^ 2) := by
  rw [shearRate_apply]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rateOfDeformation_apply,
    channelVelocityGradient_apply, Fin.sum_univ_three, Fin.isValue]
  norm_num; ring

/-! ### Cross-WLF Viscosity and Jeffery Particle Shape Factor -/

/-- Positivity of the Williams-Landel-Ferry zero-shear viscosity for `D > 0`. -/
theorem zeroShearViscosity_pos {D : ℝ} (hD : 0 < D) (A₁ A₂ Tstar T : ℝ) :
    0 < zeroShearViscosity D A₁ A₂ Tstar T := by
  rw [zeroShearViscosity_apply]; exact mul_pos hD (Real.exp_pos _)

/-- Strict thermal decrease of zero-shear viscosity above the WLF pole `T^* - A_2`. -/
theorem zeroShearViscosity_strictAntiOn_Ioi {D A₁ A₂ : ℝ} (hD : 0 < D) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (Tstar : ℝ) :
    StrictAntiOn (zeroShearViscosity D A₁ A₂ Tstar) (Set.Ioi (Tstar - A₂)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  simp only [Set.mem_Ioi] at hT₁ hT₂
  rw [zeroShearViscosity_apply, zeroShearViscosity_apply]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hD
  have hd₁ : 0 < A₂ + (T₁ - Tstar) := by linarith
  have hd₂ : 0 < A₂ + (T₂ - Tstar) := by linarith
  have hrew₁ : -(A₁ * (T₁ - Tstar)) / (A₂ + (T₁ - Tstar)) =
      -A₁ + A₁ * A₂ / (A₂ + (T₁ - Tstar)) := by field_simp [hd₁.ne']; ring
  have hrew₂ : -(A₁ * (T₂ - Tstar)) / (A₂ + (T₂ - Tstar)) =
      -A₁ + A₁ * A₂ / (A₂ + (T₂ - Tstar)) := by field_simp [hd₂.ne']; ring
  rw [hrew₁, hrew₂]
  linarith [div_lt_div_of_pos_left (mul_pos hA₁ hA₂) hd₁ (by linarith : A₂ + (T₁ - Tstar) <
    A₂ + (T₂ - Tstar))]

/-- Strict thermal decrease of zero-shear viscosity on `[T^*, ∞)` for positive WLF parameters. -/
theorem zeroShearViscosity_strictAntiOn {D A₁ A₂ : ℝ} (hD : 0 < D) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (Tstar : ℝ) :
    StrictAntiOn (zeroShearViscosity D A₁ A₂ Tstar) (Set.Ici Tstar) :=
  (zeroShearViscosity_strictAntiOn_Ioi hD hA₁ hA₂ Tstar).mono fun _ hT ↦
    by simp only [Set.mem_Ici, Set.mem_Ioi] at hT ⊢; linarith

/-- Positivity of the Cross-WLF shear-rate-dependent viscosity. -/
theorem crossWlfViscosity_pos {D tauStar gammaDot : ℝ} (hD : 0 < D) (hgamma : 0 ≤ gammaDot)
    (htau : 0 < tauStar) (A₁ A₂ Tstar n T : ℝ) :
    0 < crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T := by
  rw [crossWlfViscosity_apply]
  have hη₀ := zeroShearViscosity_pos hD A₁ A₂ Tstar T
  have hrpow := Real.rpow_nonneg (div_nonneg (mul_nonneg hη₀.le hgamma) htau.le) (1 - n)
  exact div_pos hη₀ (by linarith)

/-- Shear-thinning upper bound `η(T) ≤ η_0(T)` for the Cross-WLF viscosity model. -/
theorem crossWlfViscosity_le_zeroShearViscosity {D tauStar gammaDot : ℝ} (hD : 0 < D)
    (hgamma : 0 ≤ gammaDot) (htau : 0 < tauStar) (A₁ A₂ Tstar n T : ℝ) :
    crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T ≤
      zeroShearViscosity D A₁ A₂ Tstar T := by
  rw [crossWlfViscosity_apply]
  have hη₀ := zeroShearViscosity_pos hD A₁ A₂ Tstar T
  have hrpow := Real.rpow_nonneg (div_nonneg (mul_nonneg hη₀.le hgamma) htau.le) (1 - n)
  exact div_le_self hη₀.le (by linarith)

/-- For any positive aspect ratio `rf > 0`, Jeffery's shape factor lies strictly in `(-1, 1)`. -/
theorem particleShapeFactor_mem_Ioo {rf : ℝ} (hrf : 0 < rf) :
    particleShapeFactor rf ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [particleShapeFactor_apply, Set.mem_Ioo]
  have hsq : 0 < rf ^ 2 := sq_pos_of_pos hrf
  have hden : 0 < rf ^ 2 + 1 := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]; constructor <;> linarith

/-- For slender fibers with aspect ratio `rf > 1`, Jeffery's shape factor lies in `(0, 1)`. -/
theorem particleShapeFactor_mem_Ioo_zero_one {rf : ℝ} (hrf : 1 < rf) :
    particleShapeFactor rf ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [particleShapeFactor_apply, Set.mem_Ioo]
  have hsq : 1 < rf ^ 2 := by nlinarith
  have hden : 0 < rf ^ 2 + 1 := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-! ### Orientation Tensor Space, Fourth-Order Closures, and Evolution Laws -/

/-- The three-dimensional isotropic tensor `(1 / 3) I` belongs to the orientation tensor space. -/
theorem isOrientationTensor_isotropicTensor : IsOrientationTensor isotropicTensor := by
  rw [isOrientationTensor_iff, isotropicTensor_def]
  exact ⟨Matrix.isSymm_one.smul (1 / 3 : ℝ),
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 3), by simp [Matrix.trace]⟩

/-- Any unit vector `u` in `ℝ³` generates a rank-one unidirectional orientation tensor `u uᵀ`. -/
theorem isOrientationTensor_vecMulVec {u : Fin 3 → ℝ} (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    IsOrientationTensor (Matrix.vecMulVec u u) := by
  rw [isOrientationTensor_iff]
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm],
    by simpa using Matrix.posSemidef_vecMulVec_self_star u, ?_⟩
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, ← sq] using hu

/-- Convexity of the admissible orientation tensor space under convex combinations. -/
theorem IsOrientationTensor.convex_combo {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsOrientationTensor A) (hB : IsOrientationTensor B) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    IsOrientationTensor (α • A + β • B) := by
  rw [isOrientationTensor_iff] at hA hB ⊢
  refine ⟨(hA.1.smul α).add (hB.1.smul β), (hA.2.1.smul hα).add (hB.2.1.smul hβ), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.2.2, hB.2.2]; simp [hαβ]

/-- Symmetry of the rate-of-deformation tensor `D = (1 / 2) (L + Lᵀ)`. -/
theorem isSymm_rateOfDeformation (L : Matrix (Fin 3) (Fin 3) ℝ) :
    (rateOfDeformation L).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, rateOfDeformation_apply]; ring

/-- Skew-symmetry of the vorticity tensor `W = (1 / 2) (L - Lᵀ)`. -/
theorem transpose_vorticityTensor (L : Matrix (Fin 3) (Fin 3) ℝ) :
    (vorticityTensor L).transpose = -vorticityTensor L := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, vorticityTensor_apply]; ring

/-- Additive kinematic decomposition `D + W = L` of any velocity gradient matrix `L`. -/
theorem rateOfDeformation_add_vorticityTensor (L : Matrix (Fin 3) (Fin 3) ℝ) :
    rateOfDeformation L + vorticityTensor L = L := by
  ext i j; simp only [Matrix.add_apply, rateOfDeformation_apply, vorticityTensor_apply]; ring

/-- Symmetry of the iARD rotary diffusion tensor when `D` is symmetric. -/
theorem isSymm_iardDiffusionTensor {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    (CI CM : ℝ) : (iardDiffusionTensor D CI CM).IsSymm := by
  rw [iardDiffusionTensor_def, sq]
  have hDs : ((shearRate D)⁻¹ • D).IsSymm := hD.smul _
  have hD2 : (((shearRate D)⁻¹ • D) * ((shearRate D)⁻¹ • D)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hDs.eq]
  exact (Matrix.isSymm_one.sub (hD2.smul _)).smul _

/-- At zero anisotropy coefficient `CM = 0`, the iARD diffusion tensor reduces to `CI • 1`. -/
theorem iardDiffusionTensor_zero_right (D : Matrix (Fin 3) (Fin 3) ℝ) (CI : ℝ) :
    iardDiffusionTensor D CI 0 = CI • 1 := by rw [iardDiffusionTensor_def]; simp

private lemma doubleContract_smul_right (𝔸 : FourthOrderTensor) (c : ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : doubleContract 𝔸 (c • X) = c • doubleContract 𝔸 X := by
  ext i j; simp only [doubleContract_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma doubleContract_sub_right (𝔸 : FourthOrderTensor)
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleContract 𝔸 (X - Y) = doubleContract 𝔸 X - doubleContract 𝔸 Y := by
  ext i j; simp only [doubleContract_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma doubleContract_hybridClosure_eq (f : ℝ) (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleContract (hybridClosure f A) X =
      (1 - f) • doubleContract (linearClosure A) X +
        f • doubleContract (quadraticClosure A) X := by
  ext i j
  simp only [doubleContract_apply, hybridClosure_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma doubleContract_quadraticClosure_symm (A : Matrix (Fin 3) (Fin 3) ℝ)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsSymm) :
    doubleContract (quadraticClosure A) X = (X * A).trace • A := by
  ext i j
  rw [doubleContract_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_mul_comm X A]
  simp only [quadraticClosure_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [← hX.apply l k]; ring

/-- Double contraction of `𝔸^Q` with the identity matrix recovers `A` when `tr(A) = 1`. -/
theorem doubleContract_quadraticClosure_one {A : Matrix (Fin 3) (Fin 3) ℝ} (htr : A.trace = 1) :
    doubleContract (quadraticClosure A) 1 = A := by
  rw [doubleContract_quadraticClosure_symm A Matrix.isSymm_one, Matrix.one_mul, htr, one_smul]

/-- Double contraction of Hand's linear closure `𝔸^L` with `1` recovers `A` for symmetric
unit-trace `A`. -/
theorem doubleContract_linearClosure_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 1) : doubleContract (linearClosure A) 1 = A := by
  have h01 : A 1 0 = A 0 1 := hA.apply 0 1
  have h02 : A 2 0 = A 0 2 := hA.apply 0 2
  have h12 : A 2 1 = A 1 2 := hA.apply 1 2
  have htr' : A 0 0 + A 1 1 + A 2 2 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleContract_apply, linearClosure_apply, kroneckerDelta_apply,
      Matrix.one_apply, Fin.sum_univ_three, Fin.isValue] <;>
    norm_num <;> linarith

/-- Double contraction of Advani-Tucker's hybrid closure `𝔸^H` with `1` recovers `A`. -/
theorem doubleContract_hybridClosure_one (f : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (htr : A.trace = 1) :
    doubleContract (hybridClosure f A) 1 = A := by
  rw [doubleContract_hybridClosure_eq, doubleContract_linearClosure_one hA htr,
    doubleContract_quadraticClosure_one htr, ← add_smul]
  simp

private lemma linearClosure_swap_left {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (i j k l : Fin 3) : linearClosure A j i k l = linearClosure A i j k l := by
  simp only [linearClosure_apply, kroneckerDelta_apply, hA.apply i j]
  have hδ : (if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by simp [eq_comm]
  rw [hδ]; ring

private lemma linearClosure_major_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (i j k l : Fin 3) : linearClosure A i j k l = linearClosure A k l i j := by
  simp only [linearClosure_apply, kroneckerDelta_apply, hA.apply i k, hA.apply i l,
    hA.apply j k, hA.apply j l]
  have h1 : (if k = i then (1 : ℝ) else 0) = if i = k then 1 else 0 := by simp [eq_comm]
  have h2 : (if l = i then (1 : ℝ) else 0) = if i = l then 1 else 0 := by simp [eq_comm]
  have h3 : (if k = j then (1 : ℝ) else 0) = if j = k then 1 else 0 := by simp [eq_comm]
  have h4 : (if l = j then (1 : ℝ) else 0) = if j = l then 1 else 0 := by simp [eq_comm]
  rw [h1, h2, h3, h4]; ring

/-- Double contraction of `hybridClosure f A` with any matrix `X` is symmetric when `A` is. -/
theorem isSymm_doubleContract_hybridClosure (f : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (doubleContract (hybridClosure f A) X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, doubleContract_apply, hybridClosure_apply,
    quadraticClosure_apply, linearClosure_swap_left hA i j, hA.apply i j]

/-- Trace of `(𝔸^H : X)` equals `tr(A X)` for every `3 × 3` matrix `X` when `A` is symmetric and
unit-trace. -/
theorem trace_doubleContract_hybridClosure (f : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (htr : A.trace = 1) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (doubleContract (hybridClosure f A) X).trace = (A * X).trace := by
  have hmaj : ∀ i k l : Fin 3, hybridClosure f A i i k l = hybridClosure f A k l i i :=
    fun i k l ↦ by simp only [hybridClosure_apply, quadraticClosure_apply,
      linearClosure_major_symm hA i i k l]; ring
  have h1 : ∀ k l : Fin 3, ∑ i : Fin 3, hybridClosure f A k l i i = A k l := by
    intro k l
    have h := congr_fun (congr_fun (doubleContract_hybridClosure_one f hA htr) k) l
    rw [doubleContract_apply] at h; rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [hmi.symm]
    · simp
  calc
    (doubleContract (hybridClosure f A) X).trace
        = ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, hybridClosure f A i i k l * X k l := by
          simp [Matrix.trace, doubleContract_apply]
    _ = ∑ k : Fin 3, ∑ l : Fin 3, (∑ i : Fin 3, hybridClosure f A k l i i) * X k l := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hmaj]
    _ = ∑ k : Fin 3, ∑ l : Fin 3, A l k * X k l :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            by rw [h1, ← hA.apply k l]
    _ = (A * X).trace := by rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply]

/-- Symmetry of Jeffery's right-hand side under hybrid closure for symmetric `A`. -/
theorem isSymm_jefferyRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (jefferyRHS L xi (hybridClosure f A) A).IsSymm := by
  rw [jefferyRHS_def]
  have hW : (vorticityTensor L * A - A * vorticityTensor L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hA.eq, transpose_vorticityTensor]; simp [sub_eq_add_neg, add_comm]
  have hD : (rateOfDeformation L * A + A * rateOfDeformation L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hA.eq, (isSymm_rateOfDeformation L).eq, add_comm]
  exact hW.add ((hD.sub ((isSymm_doubleContract_hybridClosure f hA _).smul 2)).smul xi)

/-- Symmetry of the Folgar-Tucker right-hand side under hybrid closure for symmetric `A`. -/
theorem isSymm_fteRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (fteRHS L xi CI (hybridClosure f A) A).IsSymm := by
  rw [fteRHS_def]
  exact (isSymm_jefferyRHS L xi f hA).add ((Matrix.isSymm_one.sub (hA.smul 3)).smul _)

/-- Symmetry of the Phelps-Tucker ARD right-hand side for symmetric `C` and `A`. -/
theorem isSymm_ardRHS (L : Matrix (Fin 3) (Fin 3) ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : C.IsSymm) (xi f : ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (ardRHS L C xi (hybridClosure f A) A).IsSymm := by
  rw [ardRHS_def]
  have hCA : (C * A + A * C).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hA.eq, hC.eq, add_comm]
  exact (isSymm_jefferyRHS L xi f hA).add
    ((((hC.smul 2).sub (hA.smul _)).sub (hCA.smul 5)).add
      ((isSymm_doubleContract_hybridClosure f hA C).smul 10) |>.smul _)

/-- Trace preservation `tr(jefferyRHS) = 0` for symmetric unit-trace `A` and arbitrary `L`. -/
theorem trace_jefferyRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (htr : A.trace = 1) :
    (jefferyRHS L xi (hybridClosure f A) A).trace = 0 := by
  rw [jefferyRHS_def, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    trace_doubleContract_hybridClosure f hA htr,
    Matrix.trace_mul_comm (vorticityTensor L) A,
    Matrix.trace_mul_comm (rateOfDeformation L) A]
  simp only [smul_eq_mul]; ring

/-- Trace preservation `tr(fteRHS) = 0` for symmetric unit-trace `A` and arbitrary `L`. -/
theorem trace_fteRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (htr : A.trace = 1) :
    (fteRHS L xi CI (hybridClosure f A) A).trace = 0 := by
  rw [fteRHS_def, Matrix.trace_add, trace_jefferyRHS L xi f hA htr, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, htr]; simp

/-- Trace preservation `tr(ardRHS) = 0` for symmetric unit-trace `A` and arbitrary `L, C`. -/
theorem trace_ardRHS (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (htr : A.trace = 1) :
    (ardRHS L C xi (hybridClosure f A) A).trace = 0 := by
  rw [ardRHS_def, Matrix.trace_add, trace_jefferyRHS L xi f hA htr, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_doubleContract_hybridClosure f hA htr, Matrix.trace_mul_comm C A, htr]
  simp only [smul_eq_mul]; ring

/-- Isotropic rotary diffusion `C = CI • 1` reduces the ARD evolution operator to FTE. -/
theorem ardRHS_smul_one (L : Matrix (Fin 3) (Fin 3) ℝ) (CI xi f : ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (htr : A.trace = 1) :
    ardRHS L (CI • 1) xi (hybridClosure f A) A = fteRHS L xi CI (hybridClosure f A) A := by
  rw [ardRHS_def, fteRHS_def]; congr 1
  rw [doubleContract_smul_right, doubleContract_hybridClosure_one f hA htr]
  have htr1 : (CI • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * CI := by
    simp [Matrix.trace, mul_comm]
  rw [htr1]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]; ring

/-! ### Spectral Properties and Extremal Bounds of Fractional Anisotropy -/

/-- Sum of the eigenvalues of a symmetric `3 × 3` real matrix equals its trace. -/
theorem sum_eigenvalues_eq_trace {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin 3, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = A.trace := by
  simpa using (Matrix.isHermitian_iff_isSymm.mpr hA).trace_eq_sum_eigenvalues.symm

/-- Sum of squared eigenvalues of a symmetric `3 × 3` real matrix equals `tr(A²)`. -/
theorem sum_sq_eigenvalues_eq_trace_mul_self {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin 3, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) ^ 2 = (A * A).trace := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hAA : A * A = U * (D * D) * star U := by
    calc
      A * A = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by simp [hU, Matrix.mul_assoc]
  rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

private lemma sum_sub_one_third_sq_eigenvalues {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (htr : A.trace = 1) :
    ∑ i : Fin 3, ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - 1 / 3) ^ 2 =
      (A * A).trace - 1 / 3 := by
  let lam := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
  have hsum : lam 0 + lam 1 + lam 2 = 1 := by
    simpa [lam, Fin.sum_univ_three, add_assoc] using (sum_eigenvalues_eq_trace hA).trans htr
  have hsq : lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 = (A * A).trace := by
    simpa [lam, Fin.sum_univ_three, add_assoc] using sum_sq_eigenvalues_eq_trace_mul_self hA
  simp only [Fin.sum_univ_three]
  change (lam 0 - 1 / 3) ^ 2 + (lam 1 - 1 / 3) ^ 2 + (lam 2 - 1 / 3) ^ 2 = (A * A).trace - 1 / 3
  linarith

/-- Lower bound `1 / 3 ≤ tr(A²)` for every symmetric `3 × 3` matrix with unit trace. -/
theorem one_third_le_trace_mul_self {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 1) : (1 / 3 : ℝ) ≤ (A * A).trace := by
  have hnn : 0 ≤ ∑ i : Fin 3,
      ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - 1 / 3) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sum_sub_one_third_sq_eigenvalues hA htr]

/-- Upper bound `tr(A²) ≤ 1` for every admissible orientation tensor `A ∈ S_+`. -/
theorem trace_mul_self_le_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsOrientationTensor A) :
    (A * A).trace ≤ 1 := by
  rw [isOrientationTensor_iff] at hA; rcases hA with ⟨hsym, hpsd, htr⟩
  let lam := (Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues
  have h0 : 0 ≤ lam 0 := hpsd.eigenvalues_nonneg 0
  have h1 : 0 ≤ lam 1 := hpsd.eigenvalues_nonneg 1
  have h2 : 0 ≤ lam 2 := hpsd.eigenvalues_nonneg 2
  have hsum : lam 0 + lam 1 + lam 2 = 1 := by
    simpa [lam, Fin.sum_univ_three, add_assoc] using (sum_eigenvalues_eq_trace hsym).trans htr
  have hsq : lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 = (A * A).trace := by
    simpa [lam, Fin.sum_univ_three, add_assoc] using sum_sq_eigenvalues_eq_trace_mul_self hsym
  nlinarith

private lemma euclidean_norm_sq_toLp (v : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp

/-- Rational trace identity `(F(A))² = (3 / 2) (tr(A²) - 1 / 3) / tr(A²)` for symmetric
unit-trace `3 × 3` matrices. -/
theorem fractionalAnisotropy_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 1) :
    (fractionalAnisotropy A) ^ 2 = (3 / 2 : ℝ) * ((A * A).trace - 1 / 3) / (A * A).trace := by
  rw [fractionalAnisotropy_of_isSymm hA, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), euclidean_norm_sq_toLp,
    euclidean_norm_sq_toLp, sum_sub_one_third_sq_eigenvalues hA htr,
    sum_sq_eigenvalues_eq_trace_mul_self hA]

/-- Fractional anisotropy maps the admissible orientation tensor space `S_+` into `[0, 1]`. -/
theorem fractionalAnisotropy_mem_Icc {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsOrientationTensor A) : fractionalAnisotropy A ∈ Set.Icc (0 : ℝ) 1 := by
  have hsym : A.IsSymm := (isOrientationTensor_iff A |>.mp hA).1
  have htr : A.trace = 1 := (isOrientationTensor_iff A |>.mp hA).2.2
  have hnn : 0 ≤ fractionalAnisotropy A := by
    rw [fractionalAnisotropy_of_isSymm hsym]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨hnn, ?_⟩
  have hpos : 0 < (A * A).trace :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (one_third_le_trace_mul_self hsym htr)
  have hsq_le : (fractionalAnisotropy A) ^ 2 ≤ 1 ^ 2 := by
    rw [fractionalAnisotropy_sq hsym htr, one_pow, div_le_one hpos]
    linarith [trace_mul_self_le_one hA]
  exact (sq_le_sq₀ hnn zero_le_one).mp hsq_le

/-- Fractional anisotropy of the three-dimensional isotropic orientation tensor vanishes. -/
theorem fractionalAnisotropy_isotropicTensor : fractionalAnisotropy isotropicTensor = 0 := by
  have hiso := isOrientationTensor_isotropicTensor; rw [isOrientationTensor_iff] at hiso
  have hsq := fractionalAnisotropy_sq hiso.1 hiso.2.2
  have htr2 : (isotropicTensor * isotropicTensor).trace = 1 / 3 := by
    rw [isotropicTensor_def]; simp [Matrix.trace]
  rw [htr2, sub_self, mul_zero, zero_div] at hsq
  exact sq_eq_zero_iff.mp hsq

/-- An admissible orientation tensor has zero fractional anisotropy if and only if it is the
isotropic tensor `(1 / 3) I`. -/
theorem fractionalAnisotropy_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsOrientationTensor A) : fractionalAnisotropy A = 0 ↔ A = isotropicTensor := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ fractionalAnisotropy_isotropicTensor⟩
  rw [isOrientationTensor_iff] at hA; rcases hA with ⟨hsym, -, htr⟩
  let hH := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hsum0 : ∑ i : Fin 3, (hH.eigenvalues i - 1 / 3) ^ 2 = 0 := by
    have hsq := fractionalAnisotropy_sq hsym htr
    rw [h0, zero_pow two_ne_zero] at hsq
    have hpos : 0 < (A * A).trace :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (one_third_le_trace_mul_self hsym htr)
    have hnum : (3 / 2 : ℝ) * ((A * A).trace - 1 / 3) = 0 :=
      (div_eq_zero_iff.mp hsq.symm).resolve_right hpos.ne'
    rw [sum_sub_one_third_sq_eigenvalues hsym htr]; linarith
  have heig : ∀ i : Fin 3, hH.eigenvalues i = 1 / 3 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  have hdiag : Matrix.diagonal hH.eigenvalues = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig]
  let U : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  rw [hspec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, isotropicTensor_def]

/-- Unidirectional rank-one orientation tensors `u uᵀ` (`‖u‖_2 = 1`) achieve maximal fractional
anisotropy `1`. -/
theorem fractionalAnisotropy_vecMulVec {u : Fin 3 → ℝ} (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    fractionalAnisotropy (Matrix.vecMulVec u u) = 1 := by
  have horient := isOrientationTensor_vecMulVec hu
  have hnn : 0 ≤ fractionalAnisotropy (Matrix.vecMulVec u u) :=
    (fractionalAnisotropy_mem_Icc horient).1
  rw [isOrientationTensor_iff] at horient
  have hidemp : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc
      ∑ k : Fin 3, u i * u k * (u k * u j) = u i * u j * ∑ k : Fin 3, (u k) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = u i * u j := by rw [hu, mul_one]
  have hsq := fractionalAnisotropy_sq horient.1 horient.2.2
  rw [hidemp, horient.2.2] at hsq
  exact (sq_eq_sq₀ hnn zero_le_one).mp (by linarith : (fractionalAnisotropy _) ^ 2 = 1 ^ 2)

/-! ### Closed-Form Matrix-Exponential Solutions for FTE and ARD -/

private lemma vecCol_add (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    vecCol (X + Y) = vecCol X + vecCol Y := by ext; simp

private lemma vecCol_smul (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    vecCol (c • X) = c • vecCol X := by ext; simp

private lemma matCol_add (u v : Fin 9 → ℝ) : matCol (u + v) = matCol u + matCol v := by ext; simp
private lemma matCol_sub (u v : Fin 9 → ℝ) : matCol (u - v) = matCol u - matCol v := by ext; simp
private lemma matCol_smul (c : ℝ) (u : Fin 9 → ℝ) : matCol (c • u) = c • matCol u := by ext; simp

private lemma outer9_mulVec (u v w : Fin 9 → ℝ) : (outer9 u v).mulVec w = (v ⬝ᵥ w) • u := by
  ext p
  simp only [Matrix.mulVec, dotProduct, outer9_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma dotProduct_vecCol (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    vecCol X ⬝ᵥ vecCol Y = ∑ i : Fin 3, ∑ j : Fin 3, X i j * Y i j := by
  rw [dotProduct, ← fin3ProdEquivFin9.sum_comp]
  simp [Fintype.sum_prod_type]

private lemma traceVec9_dotProduct_vecCol (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    traceVec9 ⬝ᵥ vecCol Y = Y.trace := by
  rw [traceVec9_def, dotProduct_vecCol]
  simp [Matrix.trace, Matrix.one_apply, Fin.sum_univ_three]

private lemma vecCol_dotProduct_vecCol_of_isSymm {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsSymm)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) : vecCol X ⬝ᵥ vecCol Y = (X * Y).trace := by
  rw [dotProduct_vecCol, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hX.apply i j]

private lemma matCol_traceVec9 : matCol traceVec9 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [traceVec9_def, matCol_vecCol]

private lemma matCol_closureLinearOp9_eq {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsSymm)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    matCol ((closureLinearOp9 X).mulVec (vecCol Y)) =
      ((1 / 7 : ℝ) * X.trace) • Y + (2 / 7 : ℝ) • (X * Y + Y * X) +
      ((1 / 7 : ℝ) * (X * Y).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      ((2 / 35 : ℝ) * Y.trace) • X -
      ((1 / 35 : ℝ) * X.trace * Y.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [closureLinearOp9_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    kron9_one_left_mulVec_vecCol, kron9_one_right_mulVec_vecCol, hX.eq, outer9_mulVec,
    vecCol_dotProduct_vecCol_of_isSymm hX, traceVec9_dotProduct_vecCol, matCol_sub, matCol_add,
    matCol_smul, matCol_vecCol, matCol_traceVec9, smul_smul, mul_assoc]

/-- Action of the nine-dimensional linear-closure operator `closureLinearOp9 X` recovers the
double contraction `doubleContract (linearClosure Y) X` for symmetric `X, Y` with `tr(Y) = 1`. -/
theorem matCol_closureLinearOp9_mulVec_vecCol {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (htr : Y.trace = 1) :
    matCol ((closureLinearOp9 X).mulVec (vecCol Y)) = doubleContract (linearClosure Y) X := by
  rw [matCol_closureLinearOp9_eq hX Y, htr]
  have hx01 : X 1 0 = X 0 1 := hX.apply 0 1
  have hx02 : X 2 0 = X 0 2 := hX.apply 0 2
  have hx12 : X 2 1 = X 1 2 := hX.apply 1 2
  have hy01 : Y 1 0 = Y 0 1 := hY.apply 0 1
  have hy02 : Y 2 0 = Y 0 2 := hY.apply 0 2
  have hy12 : Y 2 1 = Y 1 2 := hY.apply 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleContract_apply, linearClosure_apply, kroneckerDelta_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue] <;>
    norm_num <;>
    simp only [hx01, hx02, hx12, hy01, hy02, hy12] <;>
    ring

private lemma mixedFlow_mul_add_mul_transpose (L Y : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) :
    mixedFlowTensor L xi * Y + Y * (mixedFlowTensor L xi).transpose =
      vorticityTensor L * Y - Y * vorticityTensor L +
        xi • (rateOfDeformation L * Y + Y * rateOfDeformation L) := by
  rw [mixedFlowTensor_def, Matrix.transpose_add, Matrix.transpose_smul,
    transpose_vorticityTensor, (isSymm_rateOfDeformation L).eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_neg, Matrix.neg_apply, Matrix.smul_mul, Matrix.mul_smul,
    smul_eq_mul]
  ring

private lemma matCol_fteGeneratorM_eq (L Y : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ) :
    matCol ((fteGeneratorM L xi CI f).mulVec (vecCol Y)) =
      vorticityTensor L * Y - Y * vorticityTensor L +
        xi • (rateOfDeformation L * Y + Y * rateOfDeformation L) +
        (2 * CI * shearRate (rateOfDeformation L)) •
          (Y.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Y) -
        (2 * xi * (1 - f)) •
          matCol ((closureLinearOp9 (rateOfDeformation L)).mulVec (vecCol Y)) := by
  rw [fteGeneratorM_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    kron9_one_left_mulVec_vecCol, kron9_one_right_mulVec_vecCol, matCol_sub, matCol_add,
    matCol_smul, matCol_vecCol, mixedFlow_mul_add_mul_transpose, outer9_mulVec,
    traceVec9_dotProduct_vecCol, matCol_traceVec9]

/-- Symmetry preservation of the nine-dimensional FTE generator `fteGeneratorM`. -/
theorem isSymm_matCol_fteGeneratorM_mulVec (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ)
    {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) :
    (matCol ((fteGeneratorM L xi CI f).mulVec (vecCol Y))).IsSymm := by
  rw [matCol_fteGeneratorM_eq, matCol_closureLinearOp9_eq (isSymm_rateOfDeformation L) Y]
  have hD := isSymm_rateOfDeformation L
  have hW : (vorticityTensor L * Y - Y * vorticityTensor L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, transpose_vorticityTensor]; simp [sub_eq_add_neg, add_comm]
  have hDY : (rateOfDeformation L * Y + Y * rateOfDeformation L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, hD.eq, add_comm]
  have hcl : (((1 / 7 : ℝ) * (rateOfDeformation L).trace) • Y +
      (2 / 7 : ℝ) • (rateOfDeformation L * Y + Y * rateOfDeformation L) +
      ((1 / 7 : ℝ) * (rateOfDeformation L * Y).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      ((2 / 35 : ℝ) * Y.trace) • rateOfDeformation L -
      ((1 / 35 : ℝ) * (rateOfDeformation L).trace * Y.trace) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm :=
    ((((hY.smul _).add (hDY.smul _)).add (Matrix.isSymm_one.smul _)).sub (hD.smul _)).sub
      (Matrix.isSymm_one.smul _)
  exact ((hW.add (hDY.smul xi)).add
    (((Matrix.isSymm_one.smul _).sub (hY.smul 3)).smul _)).sub (hcl.smul _)

/-- Trace identity `tr(mat(M vec(Y))) = 2 ξ f tr(D Y)` for the FTE generator. -/
theorem trace_matCol_fteGeneratorM_mulVec (L Y : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ) :
    (matCol ((fteGeneratorM L xi CI f).mulVec (vecCol Y))).trace =
      2 * xi * f * (rateOfDeformation L * Y).trace := by
  rw [matCol_fteGeneratorM_eq, matCol_closureLinearOp9_eq (isSymm_rateOfDeformation L) Y]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_mul_comm (vorticityTensor L) Y,
    Matrix.trace_mul_comm Y (rateOfDeformation L), smul_eq_mul]
  ring

private lemma matCol_ardGeneratorM_eq (L C Y : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ) :
    matCol ((ardGeneratorM L C xi f).mulVec (vecCol Y)) =
      vorticityTensor L * Y - Y * vorticityTensor L +
        xi • (rateOfDeformation L * Y + Y * rateOfDeformation L) +
        (2 * shearRate (rateOfDeformation L)) •
          (Y.trace • C - C.trace • Y) -
        (5 * shearRate (rateOfDeformation L)) • (C * Y + Y * C.transpose) -
        (2 * (1 - f)) •
          matCol ((closureLinearOp9 (ardEffectiveTensor L C xi)).mulVec (vecCol Y)) := by
  rw [ardGeneratorM_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    kron9_one_left_mulVec_vecCol, kron9_one_right_mulVec_vecCol, matCol_sub, matCol_add,
    matCol_smul, matCol_vecCol, mixedFlow_mul_add_mul_transpose, outer9_mulVec,
    traceVec9_dotProduct_vecCol]

private lemma isSymm_ardEffectiveTensor (L : Matrix (Fin 3) (Fin 3) ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (xi : ℝ) :
    (ardEffectiveTensor L C xi).IsSymm := by
  rw [ardEffectiveTensor_def]
  exact ((isSymm_rateOfDeformation L).smul xi).sub (hC.smul _)

/-- Symmetry preservation of the nine-dimensional ARD generator `ardGeneratorM`. -/
theorem isSymm_matCol_ardGeneratorM_mulVec (L : Matrix (Fin 3) (Fin 3) ℝ)
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (xi f : ℝ)
    {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) :
    (matCol ((ardGeneratorM L C xi f).mulVec (vecCol Y))).IsSymm := by
  have hE := isSymm_ardEffectiveTensor L hC xi
  rw [matCol_ardGeneratorM_eq, hC.eq, matCol_closureLinearOp9_eq hE Y]
  have hW : (vorticityTensor L * Y - Y * vorticityTensor L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, transpose_vorticityTensor]; simp [sub_eq_add_neg, add_comm]
  have hDY : (rateOfDeformation L * Y + Y * rateOfDeformation L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, (isSymm_rateOfDeformation L).eq, add_comm]
  have hCY : (C * Y + Y * C).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, hC.eq, add_comm]
  have hEY : (ardEffectiveTensor L C xi * Y + Y * ardEffectiveTensor L C xi).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hY.eq, hE.eq, add_comm]
  have hcl := ((((hY.smul ((1 / 7 : ℝ) * (ardEffectiveTensor L C xi).trace)).add
    (hEY.smul (2 / 7 : ℝ))).add
    (Matrix.isSymm_one.smul ((1 / 7 : ℝ) * (ardEffectiveTensor L C xi * Y).trace))).sub
    (hE.smul ((2 / 35 : ℝ) * Y.trace))).sub
    (Matrix.isSymm_one.smul ((1 / 35 : ℝ) * (ardEffectiveTensor L C xi).trace * Y.trace))
  exact (((hW.add (hDY.smul xi)).add (((hC.smul _).sub (hY.smul _)).smul _)).sub
    (hCY.smul _)).sub (hcl.smul _)

private lemma isSymm_matCol_exp_of_generator {M : Matrix (Fin 9) (Fin 9) ℝ}
    (hM : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, Z.IsSymm → (matCol (M.mulVec (vecCol Z))).IsSymm)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : A₀.IsSymm) (t : ℝ) :
    (matCol ((NormedSpace.exp (t • M)).mulVec (vecCol A₀))).IsSymm := by
  let : NormedAlgebra ℚ (Matrix (Fin 9) (Fin 9) ℝ) := .restrictScalars ℚ ℝ _
  let S : Subalgebra ℝ (Matrix (Fin 9) (Fin 9) ℝ) :=
    { carrier := {B | ∀ Z : Matrix (Fin 3) (Fin 3) ℝ,
        Z.IsSymm → (matCol (B.mulVec (vecCol Z))).IsSymm}
      mul_mem' := fun {B₁ B₂} h₁ h₂ Z hZ ↦ by
        rw [← Matrix.mulVec_mulVec, ← vecCol_matCol (B₂.mulVec (vecCol Z))]
        exact h₁ _ (h₂ Z hZ)
      one_mem' := fun Z hZ ↦ by simpa using hZ
      add_mem' := fun {B₁ B₂} h₁ h₂ Z hZ ↦ by
        rw [Matrix.add_mulVec, matCol_add]; exact (h₁ Z hZ).add (h₂ Z hZ)
      zero_mem' := fun Z _ ↦ by
        have h0 : matCol ((0 : Matrix (Fin 9) (Fin 9) ℝ).mulVec (vecCol Z)) = 0 := by ext; simp
        rw [h0]; exact Matrix.isSymm_zero
      algebraMap_mem' := fun r Z hZ ↦ by
        have hr : (algebraMap ℝ (Matrix (Fin 9) (Fin 9) ℝ) r).mulVec (vecCol Z) =
            r • vecCol Z := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hr, matCol_smul, matCol_vecCol]; exact hZ.smul r }
  have hclosed : IsClosed (S : Set (Matrix (Fin 9) (Fin 9) ℝ)) := by
    have hS : (S : Set (Matrix (Fin 9) (Fin 9) ℝ)) =
        ⋂ (Z : Matrix (Fin 3) (Fin 3) ℝ) (_ : Z.IsSymm) (i : Fin 3) (j : Fin 3),
          {B | matCol (B.mulVec (vecCol Z)) j i = matCol (B.mulVec (vecCol Z)) i j} := by
      ext B; simp [S, Matrix.IsSymm, ← Matrix.ext_iff]
    rw [hS]
    refine isClosed_iInter fun Z ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · simp only [matCol_apply, Matrix.mulVec, dotProduct]; fun_prop
    · simp only [matCol_apply, Matrix.mulVec, dotProduct]; fun_prop
  have hmem : t • M ∈ S := S.smul_mem hM t
  exact NormedSpace.exp_mem hclosed hmem A₀ hA₀

/-- Matrix-exponential evolution under `fteGeneratorM` preserves `3 × 3` matrix symmetry. -/
theorem isSymm_matCol_exp_fteGeneratorM (L : Matrix (Fin 3) (Fin 3) ℝ)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : A₀.IsSymm) (xi CI f t : ℝ) :
    (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀))).IsSymm :=
  isSymm_matCol_exp_of_generator (fun _ hZ ↦ isSymm_matCol_fteGeneratorM_mulVec L xi CI f hZ)
    hA₀ t

/-- Matrix-exponential evolution under `ardGeneratorM` preserves `3 × 3` matrix symmetry. -/
theorem isSymm_matCol_exp_ardGeneratorM (L : Matrix (Fin 3) (Fin 3) ℝ)
    {C A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (hA₀ : A₀.IsSymm) (xi f t : ℝ) :
    (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀))).IsSymm :=
  isSymm_matCol_exp_of_generator (fun _ hZ ↦ isSymm_matCol_ardGeneratorM_mulVec L hC xi f hZ)
    hA₀ t

/-- At `t = 0`, the closed-form FTE solution evaluates to the unit-trace initial state `A₀`. -/
theorem fteAnalyticalSol_zero (L : Matrix (Fin 3) (Fin 3) ℝ) {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A₀.trace = 1) (xi CI f : ℝ) : fteAnalyticalSol L A₀ xi CI f 0 = A₀ := by
  rw [fteAnalyticalSol_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, matCol_vecCol,
    traceNormalize_def, htr, inv_one, one_smul]

/-- At `t = 0`, the closed-form ARD solution evaluates to the unit-trace initial state `A₀`. -/
theorem ardAnalyticalSol_zero (L C : Matrix (Fin 3) (Fin 3) ℝ) {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (htr : A₀.trace = 1) (xi f : ℝ) : ardAnalyticalSol L C A₀ xi f 0 = A₀ := by
  rw [ardAnalyticalSol_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, matCol_vecCol,
    traceNormalize_def, htr, inv_one, one_smul]

/-- Symmetry of the closed-form FTE trajectory `fteAnalyticalSol` at any time `t`. -/
theorem fteAnalyticalSol_isSymm (L : Matrix (Fin 3) (Fin 3) ℝ) {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA₀ : A₀.IsSymm) (xi CI f t : ℝ) : (fteAnalyticalSol L A₀ xi CI f t).IsSymm := by
  rw [fteAnalyticalSol_def, traceNormalize_def]
  exact (isSymm_matCol_exp_fteGeneratorM L hA₀ xi CI f t).smul _

/-- Unit trace of `fteAnalyticalSol` whenever the unnormalized exponential state has nonzero
trace. -/
theorem fteAnalyticalSol_trace (L A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f t : ℝ)
    (htr : (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀))).trace ≠
      0) : (fteAnalyticalSol L A₀ xi CI f t).trace = 1 := by
  rw [fteAnalyticalSol_def, traceNormalize_def, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ htr]

/-- Symmetry of the closed-form ARD trajectory `ardAnalyticalSol` at any time `t`. -/
theorem ardAnalyticalSol_isSymm (L : Matrix (Fin 3) (Fin 3) ℝ)
    {C A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (hA₀ : A₀.IsSymm) (xi f t : ℝ) :
    (ardAnalyticalSol L C A₀ xi f t).IsSymm := by
  rw [ardAnalyticalSol_def, traceNormalize_def]
  exact (isSymm_matCol_exp_ardGeneratorM L hC hA₀ xi f t).smul _

/-- Unit trace of `ardAnalyticalSol` whenever the unnormalized exponential state has nonzero
trace. -/
theorem ardAnalyticalSol_trace (L C A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi f t : ℝ)
    (htr : (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀))).trace ≠
      0) : (ardAnalyticalSol L C A₀ xi f t).trace = 1 := by
  rw [ardAnalyticalSol_def, traceNormalize_def, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ htr]

private lemma hasDerivAt_exp_smul_left_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (t : ℝ) (p q : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) p q)
      ((M * NormedSpace.exp (t • M)) p q) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hcomm : NormedSpace.exp (t • M) * M = M * NormedSpace.exp (t • M) :=
    ((Commute.refl M).smul_left t).exp_left
  simpa [hcomm] using Matrix.hasDerivAt_exp_smul_const_apply M t p q

private lemma hasDerivAt_matCol_exp_mulVec_apply (M : Matrix (Fin 9) (Fin 9) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ matCol ((NormedSpace.exp (s • M)).mulVec (vecCol A₀)) i j)
      (matCol (M.mulVec (vecCol (matCol ((NormedSpace.exp (t • M)).mulVec (vecCol A₀))))) i j)
      t := by
  rw [vecCol_matCol, Matrix.mulVec_mulVec]
  simp only [matCol_apply, Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun q _ ↦ (hasDerivAt_exp_smul_left_apply M t _ q).mul_const _

private lemma hasDerivAt_matrix_of_apply {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun s ↦ F s i j) (F' i j) t) : HasDerivAt F F' t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, F s i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin 3, ∑ j : Fin 3, F' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _
  have hF : (fun s ↦ ∑ i : Fin 3, ∑ j : Fin 3, F s i j • Matrix.single i j (1 : ℝ)) = F := by
    ext s r c; fin_cases r <;> fin_cases c <;> simp [Matrix.sum_apply, Matrix.single,
      Fin.sum_univ_three]
  have hF' : (∑ i : Fin 3, ∑ j : Fin 3, F' i j • Matrix.single i j (1 : ℝ)) = F' := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.sum_apply, Matrix.single,
      Fin.sum_univ_three]
  rwa [hF, hF'] at hsum

private lemma hasDerivAt_traceNormalize_exp_mulVec (M : Matrix (Fin 9) (Fin 9) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (htr : (matCol ((NormedSpace.exp (t • M)).mulVec (vecCol A₀))).trace ≠ 0) :
    let A := traceNormalize (matCol ((NormedSpace.exp (t • M)).mulVec (vecCol A₀)))
    HasDerivAt (fun s ↦ traceNormalize (matCol ((NormedSpace.exp (s • M)).mulVec (vecCol A₀))))
      (matCol (M.mulVec (vecCol A)) - (matCol (M.mulVec (vecCol A))).trace • A) t := by
  intro A
  let Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ matCol ((NormedSpace.exp (s • M)).mulVec (vecCol A₀))
  let ΦY : Matrix (Fin 3) (Fin 3) ℝ := matCol (M.mulVec (vecCol (Y t)))
  have hY : ∀ i j : Fin 3, HasDerivAt (fun s ↦ Y s i j) (ΦY i j) t :=
    hasDerivAt_matCol_exp_mulVec_apply M A₀ t
  have htrY : HasDerivAt (fun s ↦ (Y s).trace) ΦY.trace t := by
    simpa [Matrix.trace, Matrix.diag_apply] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hY i i
  refine hasDerivAt_matrix_of_apply fun i j ↦ ?_
  have hquot := (htrY.inv htr).mul (hY i j)
  have hA : A = ((Y t).trace)⁻¹ • Y t := traceNormalize_def (Y t)
  have hΦA : matCol (M.mulVec (vecCol A)) = ((Y t).trace)⁻¹ • ΦY := by
    rw [hA, vecCol_smul, Matrix.mulVec_smul, matCol_smul]
  refine hquot.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [Y, traceNormalize_apply]) |>.congr_deriv ?_
  rw [hΦA, Matrix.trace_smul, hA]
  simp only [Pi.inv_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [htr]; ring

/-- Closed-form matrix-exponential trajectory `fteAnalyticalSol` satisfies the Folgar-Tucker
ordinary differential equation with hybrid closure. -/
theorem hasDerivAt_fteAnalyticalSol (L : Matrix (Fin 3) (Fin 3) ℝ)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : A₀.IsSymm) (xi CI f t : ℝ)
    (htr : (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀))).trace ≠
      0) :
    HasDerivAt (fteAnalyticalSol L A₀ xi CI f)
      (fteRHS L xi CI (hybridClosure f (fteAnalyticalSol L A₀ xi CI f t))
        (fteAnalyticalSol L A₀ xi CI f t)) t := by
  have hbase := hasDerivAt_traceNormalize_exp_mulVec (fteGeneratorM L xi CI f) A₀ t htr
  have hfun : (fun s ↦ traceNormalize
      (matCol ((NormedSpace.exp (s • fteGeneratorM L xi CI f)).mulVec (vecCol A₀)))) =
      fteAnalyticalSol L A₀ xi CI f := by ext s i j; rw [fteAnalyticalSol_apply]
  rw [hfun] at hbase
  refine hbase.congr_deriv ?_
  rw [← fteAnalyticalSol_def]
  set A := fteAnalyticalSol L A₀ xi CI f t
  have hAsym : A.IsSymm := fteAnalyticalSol_isSymm L hA₀ xi CI f t
  have hAtr : A.trace = 1 := fteAnalyticalSol_trace L A₀ xi CI f t htr
  have hD := isSymm_rateOfDeformation L
  rw [trace_matCol_fteGeneratorM_mulVec L A xi CI f, matCol_fteGeneratorM_eq, hAtr, one_smul,
    matCol_closureLinearOp9_mulVec_vecCol hD hAsym hAtr, fteRHS_def, jefferyRHS_def,
    doubleContract_hybridClosure_eq, doubleContract_quadraticClosure_symm A hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Closed-form matrix-exponential trajectory `ardAnalyticalSol` satisfies the Phelps-Tucker ARD
ordinary differential equation with hybrid closure. -/
theorem hasDerivAt_ardAnalyticalSol (L : Matrix (Fin 3) (Fin 3) ℝ)
    {C A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) (hA₀ : A₀.IsSymm) (xi f t : ℝ)
    (htr : (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀))).trace ≠
      0) :
    HasDerivAt (ardAnalyticalSol L C A₀ xi f)
      (ardRHS L C xi (hybridClosure f (ardAnalyticalSol L C A₀ xi f t))
        (ardAnalyticalSol L C A₀ xi f t)) t := by
  have hbase := hasDerivAt_traceNormalize_exp_mulVec (ardGeneratorM L C xi f) A₀ t htr
  have hfun : (fun s ↦ traceNormalize
      (matCol ((NormedSpace.exp (s • ardGeneratorM L C xi f)).mulVec (vecCol A₀)))) =
      ardAnalyticalSol L C A₀ xi f := by ext s i j; rw [ardAnalyticalSol_apply]
  rw [hfun] at hbase
  refine hbase.congr_deriv ?_
  rw [← ardAnalyticalSol_def]
  set A := ardAnalyticalSol L C A₀ xi f t
  have hAsym : A.IsSymm := ardAnalyticalSol_isSymm L hC hA₀ xi f t
  have hAtr : A.trace = 1 := ardAnalyticalSol_trace L C A₀ xi f t htr
  have hE := isSymm_ardEffectiveTensor L hC xi
  have hD := isSymm_rateOfDeformation L
  have htrM : (matCol ((ardGeneratorM L C xi f).mulVec (vecCol A))).trace =
      2 * f * (ardEffectiveTensor L C xi * A).trace := by
    rw [matCol_ardGeneratorM_eq, hC.eq, matCol_closureLinearOp9_eq hE A]
    simp only [ardEffectiveTensor_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_mul_comm (vorticityTensor L) A,
      Matrix.trace_mul_comm A (rateOfDeformation L), Matrix.trace_mul_comm A C, smul_eq_mul]
    ring
  rw [htrM, matCol_ardGeneratorM_eq, hC.eq, hAtr, one_smul,
    matCol_closureLinearOp9_mulVec_vecCol hE hAsym hAtr, ardRHS_def, jefferyRHS_def,
    ardEffectiveTensor_def, doubleContract_sub_right, doubleContract_smul_right,
    doubleContract_smul_right, doubleContract_hybridClosure_eq, doubleContract_hybridClosure_eq,
    doubleContract_quadraticClosure_symm A hD, doubleContract_quadraticClosure_symm A hC]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma exp_smul_mul_neg {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    (s : ℝ) : NormedSpace.exp (s • B) * NormedSpace.exp ((-s) • B) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl B).smul_left s |>.smul_right (-s)),
    ← add_smul]
  simp [NormedSpace.exp_zero]

private lemma matCol_exp_eq_zero_iff (M : Matrix (Fin 9) (Fin 9) ℝ)
    (Z₀ : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    matCol ((NormedSpace.exp (s • M)).mulVec (vecCol Z₀)) = 0 ↔ Z₀ = 0 := by
  have hv0 : vecCol (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by ext; simp
  have hm0 : matCol (0 : Fin 9 → ℝ) = 0 := by ext; simp
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hv0, Matrix.mulVec_zero, hm0]⟩
  have hv : (NormedSpace.exp (s • M)).mulVec (vecCol Z₀) = 0 := by
    rw [← vecCol_matCol ((NormedSpace.exp (s • M)).mulVec (vecCol Z₀)), h, hv0]
  have hinv : NormedSpace.exp ((-s) • M) * NormedSpace.exp (s • M) = 1 := by
    simpa using exp_smul_mul_neg M (-s)
  have h0 : vecCol Z₀ = 0 := by
    calc vecCol Z₀ = (1 : Matrix (Fin 9) (Fin 9) ℝ).mulVec (vecCol Z₀) := by simp
      _ = (NormedSpace.exp ((-s) • M) * NormedSpace.exp (s • M)).mulVec (vecCol Z₀) := by
            rw [hinv]
      _ = (NormedSpace.exp ((-s) • M)).mulVec ((NormedSpace.exp (s • M)).mulVec (vecCol Z₀)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  rw [← matCol_vecCol Z₀, h0, hm0]

private lemma posDef_exp_fte_quadratic_of_posDef (L : Matrix (Fin 3) (Fin 3) ℝ)
    {P₀ : Matrix (Fin 3) (Fin 3) ℝ} (hP₀ : P₀.PosDef) (xi : ℝ) {CI t : ℝ}
    (hCI : 0 ≤ CI) (ht : 0 ≤ t) :
    (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI 1)).mulVec (vecCol P₀))).PosDef := by
  set M := fteGeneratorM L xi CI 1
  set Lξ := mixedFlowTensor L xi
  set c := 2 * CI * shearRate (rateOfDeformation L)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two hCI) (by rw [shearRate_apply]; positivity)
  let Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ matCol ((NormedSpace.exp (s • M)).mulVec (vecCol P₀))
  have hP₀_symm : P₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP₀.isHermitian
  have hP₀_ne : P₀ ≠ 0 := fun h0 ↦ by have hp := hP₀.trace_pos; simp [h0] at hp
  have hY_symm : ∀ s : ℝ, (Y s).IsSymm :=
    fun s ↦ isSymm_matCol_exp_fteGeneratorM L hP₀_symm xi CI 1 s
  have hMY : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ,
      matCol (M.mulVec (vecCol Z)) =
        Lξ * Z + Z * Lξ.transpose +
          c • (Z.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Z) := by
    intro Z
    rw [mixedFlow_mul_add_mul_transpose]
    simpa [M, c] using matCol_fteGeneratorM_eq L Z xi CI 1
  have hY_deriv : ∀ s : ℝ, ∀ i j : Fin 3, HasDerivAt (fun u ↦ Y u i j)
      ((Lξ * Y s + Y s * Lξ.transpose +
        c • ((Y s).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Y s)) i j) s := by
    intro s i j
    have hd := hasDerivAt_matCol_exp_mulVec_apply M P₀ s i j
    rwa [hMY] at hd
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [Y, NormedSpace.exp_zero] using hP₀
  rcases hc.eq_or_lt with hc0 | hc_pos
  · let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ NormedSpace.exp ((-s) • Lξ)
    have hE_deriv : ∀ s : ℝ, ∀ i j : Fin 3,
        HasDerivAt (fun u ↦ E u i j) (-(E s * Lξ) i j) s := by
      intro s i j
      let : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := .restrictScalars ℚ ℝ _
      have h1 := (Matrix.hasDerivAt_exp_smul_const_apply Lξ (-s) i j).comp s (hasDerivAt_neg s)
      exact h1.congr_deriv (by simp [E])
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ E s * Y s * (E s).transpose
    have hF_const : ∀ i j : Fin 3, F t i j = F 0 i j := by
      intro i j
      have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ F u i j) 0 s := by
        intro s
        have hF_eq : (fun u ↦ F u i j) =
            fun u ↦ ∑ k : Fin 3, ∑ l : Fin 3, E u i k * Y u k l * E u j l := by
          ext u; simp [F, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
        rw [hF_eq]
        refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
          ((hE_deriv s i k).mul (hY_deriv s k l)).mul (hE_deriv s j l)).congr_deriv ?_
        simp only [← hc0, zero_smul, Pi.mul_apply, Matrix.zero_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        ring
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have hFt : F t = P₀ := by
      ext i j; rw [hF_const i j]
      simp [F, E, Y, NormedSpace.exp_zero]
    have hYt : Y t = NormedSpace.exp (t • Lξ) * P₀ * (NormedSpace.exp (t • Lξ)).transpose := by
      have hinv : NormedSpace.exp (t • Lξ) * E t = 1 := exp_smul_mul_neg Lξ t
      have hinvT : (E t).transpose * (NormedSpace.exp (t • Lξ)).transpose = 1 := by
        rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
      calc Y t = 1 * Y t * 1 := by simp
        _ = (NormedSpace.exp (t • Lξ) * E t) * Y t *
              ((E t).transpose * (NormedSpace.exp (t • Lξ)).transpose) := by rw [hinv, hinvT]
        _ = NormedSpace.exp (t • Lξ) * F t * (NormedSpace.exp (t • Lξ)).transpose := by
              simp only [F, Matrix.mul_assoc]
        _ = NormedSpace.exp (t • Lξ) * P₀ * (NormedSpace.exp (t • Lξ)).transpose := by rw [hFt]
    change (Y t).PosDef
    rw [hYt]
    have hinj : Function.Injective (NormedSpace.exp (t • Lξ)).vecMul := fun u v huv ↦ by
      have h := congr_arg (fun w ↦ w ᵥ* E t) huv
      rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, exp_smul_mul_neg Lξ t,
        Matrix.vecMul_one, Matrix.vecMul_one] at h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP₀.mul_mul_conjTranspose_same hinj
  · let Z : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Real.exp (3 * c * s) • Y s
    have hZ_symm : ∀ s : ℝ, (Z s).IsSymm := fun s ↦ (hY_symm s).smul _
    have hZ_herm : ∀ s : ℝ, (Z s).IsHermitian :=
      fun s ↦ Matrix.isHermitian_iff_isSymm.mpr (hZ_symm s)
    have hZ_posDef_iff : ∀ s : ℝ, (Z s).PosDef ↔ (Y s).PosDef := fun s ↦
      ⟨fun h ↦ by
        simpa [Z, smul_smul, ← Real.exp_add] using h.smul (Real.exp_pos (-(3 * c * s))),
       fun h ↦ h.smul (Real.exp_pos _)⟩
    rw [← hZ_posDef_iff t]
    by_contra hnot
    let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
    let Bad : Set ℝ := {s ∈ Set.Icc 0 t | ¬ (Z s).PosDef}
    have hBad_ne : Bad.Nonempty := ⟨t, ⟨ht_pos.le, le_rfl⟩, hnot⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₀ : ℝ := sInf Bad
    have ht₀_Icc : t₀ ∈ Set.Icc 0 t :=
      ⟨le_csInf hBad_ne fun _ hs ↦ hs.1.1, csInf_le hBad_bdd ⟨⟨ht_pos.le, le_rfl⟩, hnot⟩⟩
    have hex_seq : ∀ n : ℕ, ∃ s ∈ Bad, t₀ ≤ s ∧ s ≤ t₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      by_contra! hall
      have hle : t₀ + 1 / ((n : ℝ) + 1) ≤ t₀ :=
        le_csInf hBad_ne fun s hs ↦ (hall s hs (csInf_le hBad_bdd hs)).le
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    choose sseq hsBad hs_ge hs_le using hex_seq
    have hex_vec : ∀ n : ℕ, ∃ u ∈ S, u.ofLp ⬝ᵥ ((Z (sseq n)).mulVec u.ofLp) ≤ 0 := by
      intro n
      have hn : ¬ (Z (sseq n)).PosDef := (hsBad n).2
      rw [Matrix.posDef_iff_dotProduct_mulVec] at hn
      push Not at hn
      obtain ⟨v, hv_ne, hv_le⟩ := hn (hZ_herm (sseq n))
      let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
      have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun hw0 ↦ hv_ne (by simpa [w] using hw0)
      refine ⟨‖w‖⁻¹ • w, by simp [S, norm_smul, inv_mul_cancel₀ hw_ne], ?_⟩
      have hq : (‖w‖⁻¹ • w).ofLp ⬝ᵥ ((Z (sseq n)).mulVec (‖w‖⁻¹ • w).ofLp) =
          (‖w‖⁻¹) ^ 2 * (v ⬝ᵥ ((Z (sseq n)).mulVec v)) := by
        simp [w, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]
      rw [hq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv_le
    choose useq huS hu_le using hex_vec
    obtain ⟨ustar, hustarS, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).tendsto_subseq huS
    have hs_lim : Tendsto (fun n ↦ sseq (φ n)) atTop (𝓝 t₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ hs_ge (φ n)) (fun n ↦ hs_le (φ n))
      have hinv : Tendsto (fun n : ℕ ↦ 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add hinv
    have hZ_deriv : ∀ s : ℝ, ∀ i j : Fin 3, HasDerivAt (fun r ↦ Z r i j)
        ((Lξ * Z s + Z s * Lξ.transpose +
          (c * (Z s).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) s := by
      intro s i j
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (3 * c * r))
          (3 * c * Real.exp (3 * c * s)) s :=
        (((hasDerivAt_id s).const_mul (3 * c)).exp).congr_deriv (by simp only [id_eq]; ring)
      refine (hexp.mul (hY_deriv s i j)).congr_deriv ?_
      simp only [Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    have hZ_cont (i j : Fin 3) : Continuous fun s : ℝ ↦ Z s i j :=
      Differentiable.continuous fun s ↦ (hZ_deriv s i j).differentiableAt
    have hq_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        p.2.ofLp ⬝ᵥ ((Z p.1).mulVec p.2.ofLp) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    have hq_lim : Tendsto
        (fun n ↦ (useq (φ n)).ofLp ⬝ᵥ ((Z (sseq (φ n))).mulVec (useq (φ n)).ofLp))
        atTop (𝓝 (ustar.ofLp ⬝ᵥ ((Z t₀).mulVec ustar.ofLp))) :=
      (hq_cont.tendsto (t₀, ustar)).comp (hs_lim.prodMk_nhds hu_lim)
    have hq_le0 : ustar.ofLp ⬝ᵥ ((Z t₀).mulVec ustar.ofLp) ≤ 0 :=
      le_of_tendsto hq_lim (Eventually.of_forall fun n ↦ hu_le (φ n))
    have hustar_norm : ‖ustar‖ = 1 := by simpa [S] using hustarS
    have hustar_ne : ustar.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : ustar = 0 := by ext i; exact congr_fun h0 i
      simp [hu0] at hustar_norm
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ ?_
      have hZ0 : Z 0 = P₀ := by simp [Z, Y, NormedSpace.exp_zero]
      have hp : 0 < ustar.ofLp ⬝ᵥ (P₀.mulVec ustar.ofLp) := hP₀.dotProduct_mulVec_pos hustar_ne
      rw [← h0, hZ0] at hq_le0
      linarith
    have hIco_posDef : ∀ s ∈ Set.Ico 0 t₀, (Z s).PosDef := by
      intro s hs
      by_contra hs_not
      exact notMem_of_lt_csInf hs.2 hBad_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩, hs_not⟩
    have hZt₀_psd : (Z t₀).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hZ_herm t₀) fun x ↦ ?_
      let lseq : ℕ → ℝ := fun k ↦ t₀ - t₀ / ((k : ℝ) + 2)
      have hl_mem : ∀ k : ℕ, lseq k ∈ Set.Ico 0 t₀ := fun k ↦ by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv_pos : 0 < t₀ / ((k : ℝ) + 2) := div_pos ht₀_pos (by positivity)
        have hdiv_lt : t₀ / ((k : ℝ) + 2) < t₀ := div_lt_self ht₀_pos (by linarith)
        exact ⟨by linarith, by dsimp [lseq]; linarith⟩
      have hl_lim : Tendsto lseq atTop (𝓝 t₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ t₀ * (1 / (((k + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 (t₀ * 0)) :=
          tendsto_const_nhds.mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa [lseq, div_eq_mul_inv, add_assoc, one_add_one_eq_two] using
          tendsto_const_nhds.sub h0
      have hx_cont : Continuous fun s : ℝ ↦ star x ⬝ᵥ ((Z s).mulVec x) := by
        simp only [dotProduct, Matrix.mulVec]; fun_prop
      have hx_lim : Tendsto (fun k ↦ star x ⬝ᵥ ((Z (lseq k)).mulVec x)) atTop
          (𝓝 (star x ⬝ᵥ ((Z t₀).mulVec x))) := (hx_cont.tendsto t₀).comp hl_lim
      exact ge_of_tendsto hx_lim (Eventually.of_forall fun k ↦
        (hIco_posDef _ (hl_mem k)).posSemidef.dotProduct_mulVec_nonneg x)
    have hq_eq0 : ustar.ofLp ⬝ᵥ ((Z t₀).mulVec ustar.ofLp) = 0 :=
      le_antisymm hq_le0 (by simpa using hZt₀_psd.dotProduct_mulVec_nonneg ustar.ofLp)
    have hZu0 : (Z t₀).mulVec ustar.ofLp = 0 :=
      (hZt₀_psd.dotProduct_mulVec_zero_iff).mp (by simpa using hq_eq0)
    have hZt₀_ne : Z t₀ ≠ 0 := by
      intro h0
      have hY0 : Y t₀ = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
      exact hP₀_ne ((matCol_exp_eq_zero_iff M P₀ t₀).mp hY0)
    have htr_pos : 0 < (Z t₀).trace :=
      lt_of_le_of_ne hZt₀_psd.trace_nonneg fun htr0 ↦
        hZt₀_ne (hZt₀_psd.trace_eq_zero_iff.mp htr0.symm)
    have hu_dot : ustar.ofLp ⬝ᵥ ustar.ofLp = 1 := by
      have h1 := euclidean_norm_sq_toLp ustar.ofLp
      simp only [WithLp.toLp_ofLp, hustar_norm, one_pow] at h1
      simpa [dotProduct, sq] using h1.symm
    let g : ℝ → ℝ := fun s ↦ ustar.ofLp ⬝ᵥ ((Z s).mulVec ustar.ofLp)
    have hg_deriv : HasDerivAt g (c * (Z t₀).trace) t₀ := by
      have hg_raw : HasDerivAt g
          (ustar.ofLp ⬝ᵥ ((Lξ * Z t₀ + Z t₀ * Lξ.transpose +
            (c * (Z t₀).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec ustar.ofLp)) t₀ := by
        simp only [g, dotProduct, Matrix.mulVec]
        exact HasDerivAt.fun_sum fun i _ ↦ (HasDerivAt.fun_sum fun j _ ↦
          (hZ_deriv t₀ i j).mul_const _).const_mul _
      refine hg_raw.congr_deriv ?_
      have ht1 : ustar.ofLp ⬝ᵥ ((Lξ * Z t₀).mulVec ustar.ofLp) = 0 := by
        rw [← Matrix.mulVec_mulVec, hZu0, Matrix.mulVec_zero, dotProduct_zero]
      have ht2 : ustar.ofLp ⬝ᵥ ((Z t₀ * Lξ.transpose).mulVec ustar.ofLp) = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          (hZ_symm t₀).eq, hZu0, zero_dotProduct]
      simp [Matrix.add_mulVec, dotProduct_add, ht1, ht2, Matrix.smul_mulVec, dotProduct_smul,
        hu_dot]
    have hslope_le : c * (Z t₀).trace ≤ 0 := by
      refine le_of_tendsto hg_deriv.tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht₀_pos)] with h hh
      have hmem : t₀ + h ∈ Set.Ico 0 t₀ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hg_nn : 0 ≤ g (t₀ + h) :=
        by simpa [g] using (hIco_posDef _ hmem).posSemidef.dotProduct_mulVec_nonneg ustar.ofLp
      simpa [g, hq_eq0, smul_eq_mul] using
        mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) hg_nn
    linarith [mul_pos hc_pos htr_pos]

private lemma posSemidef_exp_fte_quadratic (L : Matrix (Fin 3) (Fin 3) ℝ)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : A₀.PosSemidef) (xi : ℝ) {CI t : ℝ}
    (hCI : 0 ≤ CI) (ht : 0 ≤ t) :
    (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI 1)).mulVec (vecCol A₀))).PosSemidef := by
  set M := fteGeneratorM L xi CI 1
  set Y := matCol ((NormedSpace.exp (t • M)).mulVec (vecCol A₀))
  have hA₀_symm : A₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian
  have hY_herm : Y.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_matCol_exp_fteGeneratorM L hA₀_symm xi CI 1 t)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hY_herm fun x ↦ ?_
  let Z1 : Matrix (Fin 3) (Fin 3) ℝ := matCol ((NormedSpace.exp (t • M)).mulVec (vecCol 1))
  have hpd : ∀ n : ℕ, 0 ≤ star x ⬝ᵥ ((Y + ((n : ℝ) + 1)⁻¹ • Z1).mulVec x) := fun n ↦ by
    have hPn : (A₀ + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
      Matrix.PosDef.posSemidef_add hA₀
        (Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
    have hexp := posDef_exp_fte_quadratic_of_posDef L hPn xi hCI ht
    rw [vecCol_add, vecCol_smul, Matrix.mulVec_add, Matrix.mulVec_smul, matCol_add,
      matCol_smul] at hexp
    exact hexp.posSemidef.dotProduct_mulVec_nonneg x
  have hlim : Tendsto (fun n : ℕ ↦ star x ⬝ᵥ ((Y + ((n : ℝ) + 1)⁻¹ • Z1).mulVec x))
      atTop (𝓝 (star x ⬝ᵥ (Y.mulVec x))) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (star x ⬝ᵥ (Z1.mulVec x)))
        atTop (𝓝 (0 * (star x ⬝ᵥ (Z1.mulVec x)))) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul tendsto_const_nhds
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul] using
      tendsto_const_nhds.add h0
  exact ge_of_tendsto hlim (Eventually.of_forall hpd)

/-- Positive trace of the unnormalized matrix-exponential FTE state under quadratic closure
(`f = 1`) for all `t ≥ 0` and `CI ≥ 0`. -/
theorem trace_matCol_exp_fteGeneratorM_quadratic_pos (L : Matrix (Fin 3) (Fin 3) ℝ)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : IsOrientationTensor A₀) (xi : ℝ) {CI t : ℝ}
    (hCI : 0 ≤ CI) (ht : 0 ≤ t) :
    0 < (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI 1)).mulVec (vecCol A₀))).trace := by
  rw [isOrientationTensor_iff] at hA₀
  rcases hA₀ with ⟨-, hA₀_psd, hA₀_tr⟩
  have hY_psd := posSemidef_exp_fte_quadratic L hA₀_psd xi hCI ht
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by simp [h0] at hA₀_tr
  have hY_ne : matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI 1)).mulVec (vecCol A₀)) ≠ 0 :=
    fun h0 ↦ hA₀_ne ((matCol_exp_eq_zero_iff _ A₀ t).mp h0)
  exact lt_of_le_of_ne hY_psd.trace_nonneg fun htr0 ↦
    hY_ne (hY_psd.trace_eq_zero_iff.mp htr0.symm)

/-- Global invariance of the admissible orientation tensor space `S_+` under the closed-form FTE
solution with quadratic closure (`f = 1`) for `CI ≥ 0` and `t ≥ 0`. -/
theorem isOrientationTensor_fteAnalyticalSol_quadratic (L : Matrix (Fin 3) (Fin 3) ℝ)
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA₀ : IsOrientationTensor A₀) (xi : ℝ) {CI t : ℝ}
    (hCI : 0 ≤ CI) (ht : 0 ≤ t) :
    IsOrientationTensor (fteAnalyticalSol L A₀ xi CI 1 t) := by
  have htr_pos := trace_matCol_exp_fteGeneratorM_quadratic_pos L hA₀ xi hCI ht
  rw [isOrientationTensor_iff] at hA₀ ⊢
  rcases hA₀ with ⟨hA₀_symm, hA₀_psd, -⟩
  refine ⟨fteAnalyticalSol_isSymm L hA₀_symm xi CI 1 t, ?_,
    fteAnalyticalSol_trace L A₀ xi CI 1 t htr_pos.ne'⟩
  rw [fteAnalyticalSol_def, traceNormalize_def]
  exact (posSemidef_exp_fte_quadratic L hA₀_psd xi hCI ht).smul (inv_nonneg.mpr htr_pos.le)

end Papers.arxiv_2412_08459
