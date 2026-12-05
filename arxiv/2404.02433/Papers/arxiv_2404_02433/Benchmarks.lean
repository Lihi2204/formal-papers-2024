module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02433.ConditionBounds
public import Papers.arxiv_2404_02433.Discretization
public import Papers.arxiv_2404_02433.FastCosine

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical RVE Benchmarks and Joint Heterogeneous Solver Non-Vacuity

Analytical representative volume element (RVE) benchmark configurations, uniform ellipticity and
manufactured PDE identities, mesh-independent contrast-ratio condition bounds, anisotropic 3D
periodic channel benchmarks comparing unit and LP-optimized reference preconditioners, and a joint
heterogeneous 3D RVE non-vacuity witness across the discrete TPFA-FCT-PCG solver pipeline.

## Main declarations

* `pcgExitCriterion`, `smoothConductivityX`, `smoothConductivityY`, `smoothConductivityZ`,
  `smoothExactPressure`, `smoothManufacturedSource`, `neg_divergence_smoothFlux_eq_source`:
  relative residual stopping rule, smooth orthotropic benchmark, uniform positive bounds on
  `[0, 1]`, and exact manufactured divergence identity.
* `voxelCenter`, `inCenterBall`, `centerBallConductivity`, `centerBallGrid`, `contrastRatio`,
  `precondCondNumber_centerBallGrid_le_contrastRatio`,
  `precondCondNumber_optimalReference_centerBallGrid_le_contrastRatio`: center-ball heterogeneous
  RVE model and mesh-independent preconditioned condition number bounds.
* `inChannelCell`, `channelCellConductivityX`, `channelPeriodicConductivityX`, `channelGridX`,
  `channelGrid8_extremal_conductivities`, `anisotropic_channel_opt_lt_one_bound`,
  `exists_anisotropic_strict_precondCondNumber_lt`: periodic 3D channel RVE, exact face extrema on
  `8 × 8 × 8`, strict improvement of LP-optimal bounds over unit reference parameters for all
  `Ψ > 0` (with exact evaluations at `Ψ = 2, 3`), and strict reduction of `precondCondNumber` on an
  anisotropic heterogeneous grid.
* `joint_heterogeneous_rve_witness`: joint `8 × 8 × 8` heterogeneous anisotropic RVE witness
  simultaneously instantiating `posDef_tpfaMatrix`, `prop_cond_l2CondNumber`,
  `isRefLPOptimal_optimalRefLP`, `isIneqPrimalOptimal_optimalRefLP`,
  `precondCondNumber_optimalReference_le_maxRatio`, `energyNorm_pcgIterate_sub_le`,
  `solveRefPreconditioner_spec`, and `solveRefPreconditionerFCT_spec`.

## Source correspondence & errata

* `main-text.tex` (`arXiv:2404.02433`): Section 4 (`\label{eq:exit}`,
  lines 658–661; Section 4.1, lines 667–739; Section 4.4, lines 821–829).
* None in this module; see `README.md#formalization-notes` and `Counterexamples.lean` for
  source statement notes.
-/

public section

namespace Papers.arxiv_2404_02433

open Matrix NumericalAnalysis.DiscontinuousGalerkin
open scoped MatrixOrder

/-! ### 1. Smooth Benchmark Model, Manufactured PDE Solution, and PCG Exit Criterion -/

/-- Relative Euclidean residual stopping criterion `‖r‖₂ / ‖b‖₂ ≤ rtol` for PCG iterations. -/
def pcgExitCriterion {I : Type*} [Fintype I] (r b : I → ℝ) (rtol : ℝ) : Prop :=
  ‖WithLp.toLp 2 r‖ / ‖WithLp.toLp 2 b‖ ≤ rtol
theorem pcgExitCriterion_def {I : Type*} [Fintype I] (r b : I → ℝ) (rtol : ℝ) :
    pcgExitCriterion r b rtol = (‖WithLp.toLp 2 r‖ / ‖WithLp.toLp 2 b‖ ≤ rtol) := by rfl
@[simp, grind =] theorem pcgExitCriterion_iff {I : Type*} [Fintype I] (r b : I → ℝ) (rtol : ℝ) :
    pcgExitCriterion r b rtol ↔ ‖WithLp.toLp 2 r‖ / ‖WithLp.toLp 2 b‖ ≤ rtol := by rfl

/-- For nonzero `b`, `pcgExitCriterion r b rtol` is equivalent to `‖r‖₂ ≤ rtol * ‖b‖₂`. -/
theorem pcgExitCriterion_iff_norm_le {I : Type*} [Fintype I] {r b : I → ℝ} (hb : b ≠ 0)
    (rtol : ℝ) : pcgExitCriterion r b rtol ↔ ‖WithLp.toLp 2 r‖ ≤ rtol * ‖WithLp.toLp 2 b‖ := by
  have hb_lp : (WithLp.toLp 2 b : EuclideanSpace ℝ I) ≠ 0 := fun h0 ↦
    hb (WithLp.toLp_injective 2 h0)
  rw [pcgExitCriterion_iff, div_le_iff₀ (norm_pos_iff.mpr hb_lp)]

/-- An exact solution `A *ᵥ p = b` satisfies `pcgExitCriterion` at `pcgInit` for `0 ≤ rtol`. -/
theorem pcgExitCriterion_pcgInit_of_mulVec_eq {I : Type*} [Fintype I] (A : Matrix I I ℝ)
    (MInv : (I → ℝ) → (I → ℝ)) {b p : I → ℝ} (hp : A *ᵥ p = b) {rtol : ℝ} (hrtol : 0 ≤ rtol) :
    pcgExitCriterion (pcgInit A MInv b p).r b rtol := by
  rw [pcgExitCriterion_iff, pcgInit_def]; dsimp only
  rw [hp, sub_self, WithLp.toLp_zero, norm_zero, zero_div]; exact hrtol

/-- Smooth benchmark `x`-directional thermal conductivity `\kappa^x(y) = \cos(\pi y) + 2`. -/
noncomputable def smoothConductivityX (y : ℝ) : ℝ := Real.cos (Real.pi * y) + 2
theorem smoothConductivityX_def : smoothConductivityX = fun y ↦ Real.cos (Real.pi * y) + 2 := by
  rfl
@[simp, grind =] theorem smoothConductivityX_apply (y : ℝ) :
    smoothConductivityX y = Real.cos (Real.pi * y) + 2 := by rfl

/-- Smooth benchmark `y`-directional thermal conductivity `\kappa^y(z) = 2 \exp(z)`. -/
noncomputable def smoothConductivityY (z : ℝ) : ℝ := 2 * Real.exp z
theorem smoothConductivityY_def : smoothConductivityY = fun z ↦ 2 * Real.exp z := by rfl
@[simp, grind =] theorem smoothConductivityY_apply (z : ℝ) :
    smoothConductivityY z = 2 * Real.exp z := by rfl

/-- Smooth benchmark `z`-directional thermal conductivity `\kappa^z(x) = 3 \cos(\pi x) + 4`. -/
noncomputable def smoothConductivityZ (x : ℝ) : ℝ := 3 * Real.cos (Real.pi * x) + 4
theorem smoothConductivityZ_def :
    smoothConductivityZ = fun x ↦ 3 * Real.cos (Real.pi * x) + 4 := by rfl
@[simp, grind =] theorem smoothConductivityZ_apply (x : ℝ) :
    smoothConductivityZ x = 3 * Real.cos (Real.pi * x) + 4 := by rfl

/-- Exact smooth benchmark pressure field `p(x, y, z) = \cos(\pi x) \cos(\pi y) \exp(z)`. -/
noncomputable def smoothExactPressure (x y z : ℝ) : ℝ :=
  Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z
theorem smoothExactPressure_def : smoothExactPressure =
    fun x y z ↦ Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z := by rfl
@[simp, grind =] theorem smoothExactPressure_apply (x y z : ℝ) : smoothExactPressure x y z =
    Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z := by rfl

/-- Uniform positive ellipticity bounds `1 ≤ smoothConductivityX y ≤ 3` for all `y : ℝ`. -/
theorem smoothConductivityX_mem_Icc (y : ℝ) : smoothConductivityX y ∈ Set.Icc 1 3 := by
  rw [smoothConductivityX_apply]
  exact ⟨by linarith [Real.neg_one_le_cos (Real.pi * y)],
    by linarith [Real.cos_le_one (Real.pi * y)]⟩

/-- Uniform positive ellipticity bounds `2 ≤ smoothConductivityY z ≤ 2 * exp 1` on `[0, 1]`. -/
theorem smoothConductivityY_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    smoothConductivityY z ∈ Set.Icc 2 (2 * Real.exp 1) := by
  rcases hz with ⟨hz0, hz1⟩; rw [smoothConductivityY_apply]
  have hlo : (1 : ℝ) ≤ Real.exp z := by simpa using Real.exp_le_exp.mpr hz0
  exact ⟨by linarith, by linarith [Real.exp_le_exp.mpr hz1]⟩

/-- Uniform positive ellipticity bounds `1 ≤ smoothConductivityZ x ≤ 7` for all `x : ℝ`. -/
theorem smoothConductivityZ_mem_Icc (x : ℝ) : smoothConductivityZ x ∈ Set.Icc 1 7 := by
  rw [smoothConductivityZ_apply]
  exact ⟨by linarith [Real.neg_one_le_cos (Real.pi * x)],
    by linarith [Real.cos_le_one (Real.pi * x)]⟩

/-- Exact manufactured source term `f(x, y, z)` for `-∇ · (𝕂 ∇ p) = f` in the smooth model. -/
noncomputable def smoothManufacturedSource (x y z : ℝ) : ℝ :=
  (Real.pi ^ 2 * (Real.cos (Real.pi * y) + 2) + 2 * Real.pi ^ 2 * Real.exp z -
    (3 * Real.cos (Real.pi * x) + 4)) *
    (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z)
theorem smoothManufacturedSource_def : smoothManufacturedSource = fun x y z ↦
    (Real.pi ^ 2 * (Real.cos (Real.pi * y) + 2) + 2 * Real.pi ^ 2 * Real.exp z -
      (3 * Real.cos (Real.pi * x) + 4)) *
      (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z) := by rfl
@[simp, grind =] theorem smoothManufacturedSource_apply (x y z : ℝ) :
    smoothManufacturedSource x y z =
      (Real.pi ^ 2 * (Real.cos (Real.pi * y) + 2) + 2 * Real.pi ^ 2 * Real.exp z -
        (3 * Real.cos (Real.pi * x) + 4)) *
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z) := by rfl

private lemma hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.pi * Real.sin (Real.pi * t)) t := by
  have h : HasDerivAt (fun s ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  exact (show -Real.sin (Real.pi * t) * (Real.pi * 1) = -Real.pi * Real.sin (Real.pi * t)
    by ring) ▸ h

private lemma hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * t)) t := by
  have h : HasDerivAt (fun s ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  exact (show Real.cos (Real.pi * t) * (Real.pi * 1) = Real.pi * Real.cos (Real.pi * t)
    by ring) ▸ h

private lemma partialX_smoothExactPressure (x y z : ℝ) :
    partialX smoothExactPressure x y z =
      -Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z := by
  have h : HasDerivAt (fun x' ↦ smoothExactPressure x' y z)
      (-Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) * Real.exp z) x := by
    simpa only [smoothExactPressure_apply] using
      ((hasDerivAt_cos_pi_mul x).mul_const (Real.cos (Real.pi * y))).mul_const (Real.exp z)
  exact h.deriv

private lemma partialY_smoothExactPressure (x y z : ℝ) :
    partialY smoothExactPressure x y z =
      -Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) * Real.exp z := by
  have h : HasDerivAt (fun y' ↦ smoothExactPressure x y' z)
      (Real.cos (Real.pi * x) * (-Real.pi * Real.sin (Real.pi * y)) * Real.exp z) y := by
    simpa only [smoothExactPressure_apply] using
      ((hasDerivAt_cos_pi_mul y).const_mul (Real.cos (Real.pi * x))).mul_const (Real.exp z)
  exact h.deriv.trans (by ring)

private lemma partialZ_smoothExactPressure (x y z : ℝ) :
    partialZ smoothExactPressure x y z = smoothExactPressure x y z := by
  have h : HasDerivAt (fun z' ↦ smoothExactPressure x y z') (smoothExactPressure x y z) z := by
    simpa only [smoothExactPressure_apply, mul_assoc] using
      (Real.hasDerivAt_exp z).const_mul (Real.cos (Real.pi * x) * Real.cos (Real.pi * y))
  exact h.deriv

/-- Exact pointwise PDE identity `-∇ · (𝕂 ∇ p) = smoothManufacturedSource` for the smooth
orthotropic benchmark model on `ℝ³`. -/
theorem neg_divergence_smoothFlux_eq_source (x y z : ℝ) :
    -divergence3D (fun a b c ↦ smoothConductivityX b * partialX smoothExactPressure a b c)
        (fun a b c ↦ smoothConductivityY c * partialY smoothExactPressure a b c)
        (fun a b c ↦ smoothConductivityZ a * partialZ smoothExactPressure a b c) x y z =
      smoothManufacturedSource x y z := by
  have hx : partialX (fun a b c ↦ smoothConductivityX b * partialX smoothExactPressure a b c)
      x y z = -Real.pi ^ 2 * smoothConductivityX y * smoothExactPressure x y z := by
    have hfun : (fun a ↦ smoothConductivityX y * partialX smoothExactPressure a y z) =
        fun a ↦ (-Real.pi * smoothConductivityX y * Real.cos (Real.pi * y) * Real.exp z) *
          Real.sin (Real.pi * a) := by ext a; rw [partialX_smoothExactPressure]; ring
    have hd := (hasDerivAt_sin_pi_mul x).const_mul
      (-Real.pi * smoothConductivityX y * Real.cos (Real.pi * y) * Real.exp z)
    change deriv (fun a ↦ smoothConductivityX y * partialX smoothExactPressure a y z) x = _
    rw [hfun, hd.deriv, smoothExactPressure_apply]; ring
  have hy : partialY (fun a b c ↦ smoothConductivityY c * partialY smoothExactPressure a b c)
      x y z = -Real.pi ^ 2 * smoothConductivityY z * smoothExactPressure x y z := by
    have hfun : (fun b ↦ smoothConductivityY z * partialY smoothExactPressure x b z) =
        fun b ↦ (-Real.pi * smoothConductivityY z * Real.cos (Real.pi * x) * Real.exp z) *
          Real.sin (Real.pi * b) := by ext b; rw [partialY_smoothExactPressure]; ring
    have hd := (hasDerivAt_sin_pi_mul y).const_mul
      (-Real.pi * smoothConductivityY z * Real.cos (Real.pi * x) * Real.exp z)
    change deriv (fun b ↦ smoothConductivityY z * partialY smoothExactPressure x b z) y = _
    rw [hfun, hd.deriv, smoothExactPressure_apply]; ring
  have hz : partialZ (fun a b c ↦ smoothConductivityZ a * partialZ smoothExactPressure a b c)
      x y z = smoothConductivityZ x * smoothExactPressure x y z := by
    have hfun : (fun c ↦ smoothConductivityZ x * partialZ smoothExactPressure x y c) =
        fun c ↦ (smoothConductivityZ x * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) *
          Real.exp c := by ext c; rw [partialZ_smoothExactPressure, smoothExactPressure_apply]; ring
    have hd := (Real.hasDerivAt_exp z).const_mul
      (smoothConductivityZ x * Real.cos (Real.pi * x) * Real.cos (Real.pi * y))
    change deriv (fun c ↦ smoothConductivityZ x * partialZ smoothExactPressure x y c) z = _
    rw [hfun, hd.deriv, smoothExactPressure_apply]; ring
  change -(partialX _ x y z + partialY _ x y z + partialZ _ x y z) = _
  rw [hx, hy, hz, smoothConductivityX_apply, smoothConductivityY_apply, smoothConductivityZ_apply,
    smoothExactPressure_apply, smoothManufacturedSource_apply]
  ring

/-! ### 2. Center-Ball Heterogeneous RVE and Mesh-Independent Contrast Bounds -/

/-- Midpoint coordinate `(i + 1/2) * meshStep L N` of the `i`-th voxel along `[0, L]`. -/
noncomputable def voxelCenter (L : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ((i.1 : ℝ) + 1 / 2) * meshStep L N
theorem voxelCenter_def (L : ℝ) (N : ℕ) (i : Fin N) :
    voxelCenter L N i = ((i.1 : ℝ) + 1 / 2) * meshStep L N := by rfl
@[simp, grind =] theorem voxelCenter_apply (L : ℝ) (N : ℕ) (i : Fin N) :
    voxelCenter L N i = ((i.1 : ℝ) + 1 / 2) * meshStep L N := by rfl

/-- Every voxel center along `[0, L]` with `0 < L` lies strictly inside `(0, L)`. -/
theorem voxelCenter_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (i : Fin N) :
    voxelCenter L N i ∈ Set.Ioo 0 L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi_lt : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hi_nonneg : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  rw [voxelCenter_apply, meshStep_apply, ← mul_div_assoc]
  exact ⟨div_pos (by nlinarith) hN_pos, (div_lt_iff₀ hN_pos).mpr (by nlinarith)⟩

/-- Closed ball of radius `1 / 4` centered at `(1 / 2, 1 / 2, 1 / 2)` inside the unit cube. -/
def inCenterBall (x y z : ℝ) : Prop :=
  Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2) ≤ 1 / 4
theorem inCenterBall_def (x y z : ℝ) : inCenterBall x y z =
    (Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2) ≤ 1 / 4) := by rfl
@[simp, grind =] theorem inCenterBall_iff (x y z : ℝ) : inCenterBall x y z ↔
    Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2) ≤ 1 / 4 := by rfl

/-- Classical decidability of membership in the centered inclusion ball. -/
noncomputable instance instDecidableInCenterBall (x y z : ℝ) : Decidable (inCenterBall x y z) :=
  inferInstanceAs
    (Decidable (Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 + (z - 1 / 2) ^ 2) ≤ 1 / 4))

/-- Isotropic scalar conductivity field of the center-ball heterogeneous RVE (`κInc` inside the
ball of radius `1 / 4`, and `1` in the surrounding matrix). -/
noncomputable def centerBallConductivity (κInc x y z : ℝ) : ℝ :=
  if inCenterBall x y z then κInc else 1
theorem centerBallConductivity_def (κInc : ℝ) :
    centerBallConductivity κInc = fun x y z ↦ if inCenterBall x y z then κInc else 1 := by rfl
@[simp, grind =] theorem centerBallConductivity_apply (κInc x y z : ℝ) :
    centerBallConductivity κInc x y z = if inCenterBall x y z then κInc else 1 := by rfl

/-- Voxel-center discretization of `centerBallConductivity` on the unit cube `(0, 1)³`. -/
noncomputable def centerBallGrid (Nx Ny Nz : ℕ) (κInc : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  centerBallConductivity κInc (voxelCenter 1 Nx idx.1) (voxelCenter 1 Ny idx.2.1)
    (voxelCenter 1 Nz idx.2.2)
theorem centerBallGrid_def (Nx Ny Nz : ℕ) (κInc : ℝ) : centerBallGrid Nx Ny Nz κInc = fun idx ↦
    centerBallConductivity κInc (voxelCenter 1 Nx idx.1) (voxelCenter 1 Ny idx.2.1)
      (voxelCenter 1 Nz idx.2.2) := by rfl
@[simp, grind =] theorem centerBallGrid_apply (Nx Ny Nz : ℕ) (κInc : ℝ)
    (idx : GridIndex Nx Ny Nz) : centerBallGrid Nx Ny Nz κInc idx =
      centerBallConductivity κInc (voxelCenter 1 Nx idx.1) (voxelCenter 1 Ny idx.2.1)
        (voxelCenter 1 Nz idx.2.2) := by rfl

/-- Strict positivity of `centerBallGrid` whenever `0 < κInc`. -/
theorem centerBallGrid_pos {Nx Ny Nz : ℕ} {κInc : ℝ} (hκ : 0 < κInc)
    (idx : GridIndex Nx Ny Nz) : 0 < centerBallGrid Nx Ny Nz κInc idx := by
  rw [centerBallGrid_apply, centerBallConductivity_apply]
  split_ifs; · exact hκ
  exact zero_lt_one

/-- Pointwise two-sided bounds `min κInc 1 ≤ centerBallGrid ... idx ≤ max κInc 1`. -/
theorem centerBallGrid_mem_Icc (Nx Ny Nz : ℕ) (κInc : ℝ) (idx : GridIndex Nx Ny Nz) :
    centerBallGrid Nx Ny Nz κInc idx ∈ Set.Icc (min κInc 1) (max κInc 1) := by
  rw [centerBallGrid_apply, centerBallConductivity_apply]
  split_ifs
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Contrast ratio `\max\{\kappa^{\mathrm{inc}}, 1 / \kappa^{\mathrm{inc}}\}` of the center-ball
two-phase RVE. -/
noncomputable def contrastRatio (κInc : ℝ) : ℝ := max κInc (1 / κInc)
theorem contrastRatio_def : contrastRatio = fun κInc ↦ max κInc (1 / κInc) := by rfl
@[simp, grind =] theorem contrastRatio_apply (κInc : ℝ) :
    contrastRatio κInc = max κInc (1 / κInc) := by rfl

/-- For every positive inclusion conductivity `0 < κInc`, `1 ≤ contrastRatio κInc`. -/
theorem one_le_contrastRatio {κInc : ℝ} (hκ : 0 < κInc) : 1 ≤ contrastRatio κInc := by
  rw [contrastRatio_apply]
  rcases le_total 1 κInc with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact ((one_le_div hκ).mpr h1).trans (le_max_right _ _)

/-- Reciprocal symmetry `contrastRatio (1 / κInc) = contrastRatio κInc`. -/
theorem contrastRatio_inv (κInc : ℝ) : contrastRatio (1 / κInc) = contrastRatio κInc := by
  rw [contrastRatio_apply, contrastRatio_apply, one_div_one_div, max_comm]

/-- For every `0 < κInc`, `(max κInc 1) / (min κInc 1) = contrastRatio κInc`. -/
theorem max_div_min_eq_contrastRatio {κInc : ℝ} (hκ : 0 < κInc) :
    max κInc 1 / min κInc 1 = contrastRatio κInc := by
  rw [contrastRatio_apply]
  rcases le_total 1 κInc with h1 | h1
  · have hinv : 1 / κInc ≤ κInc := (div_le_iff₀ hκ).mpr (by nlinarith)
    rw [max_eq_left h1, min_eq_right h1, max_eq_left hinv, div_one]
  · have hinv : κInc ≤ 1 / κInc := (le_div_iff₀ hκ).mpr (by nlinarith)
    rw [max_eq_right h1, min_eq_left h1, max_eq_right hinv]

private lemma scaled_centerBall_mem_Icc {Nx Ny Nz : ℕ} {κInc h : ℝ} (hh : h ≠ 0)
    (idx : GridIndex Nx Ny Nz) :
    scaledConductivity (centerBallGrid Nx Ny Nz κInc) h idx ∈
      Set.Icc (min κInc 1 / h ^ 2) (max κInc 1 / h ^ 2) := by
  rcases centerBallGrid_mem_Icc Nx Ny Nz κInc idx with ⟨hlo, hhi⟩
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [scaledConductivity_apply]
  exact ⟨div_le_div_of_nonneg_right hlo hsq.le, div_le_div_of_nonneg_right hhi hsq.le⟩

/-- Mesh-independent condition number bound for the center-ball RVE preconditioned by
`unitReference`: for all `2 ≤ Nx, Ny, Nz`, `0 < κInc`, and `h ≠ 0`,
`precondCondNumber ≤ contrastRatio κInc`. -/
theorem precondCondNumber_centerBallGrid_le_contrastRatio {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) {κInc h : ℝ} (hκ : 0 < κInc) (hh : h ≠ 0) :
    let κScaled := scaledConductivity (centerBallGrid Nx Ny Nz κInc) h
    precondCondNumber (refMatrix Nx Ny Nz unitReference)
      (tpfaMatrix κScaled κScaled κScaled) ≤ contrastRatio κInc := by
  intro κScaled
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hmin_pos : 0 < min κInc 1 / h ^ 2 := div_pos (lt_min hκ zero_lt_one) hsq
  have hpos : ∀ idx, 0 < κScaled idx := fun idx ↦
    scaledConductivity_pos (centerBallGrid_pos hκ idx) hh
  have hface_mem : ∀ idx₁ idx₂, harmonicMean (κScaled idx₁) (κScaled idx₂) ∈
      Set.Icc (min κInc 1 / h ^ 2) (max κInc 1 / h ^ 2) := fun idx₁ idx₂ ↦
    harmonicMean_mem_Icc hmin_pos (scaled_centerBall_mem_Icc hh idx₁)
      (scaled_centerBall_mem_Icc hh idx₂)
  have hlo : min κInc 1 / h ^ 2 ≤
      lambdaLower hNx hNy hNz κScaled κScaled κScaled unitReference := by
    rw [lambdaLower_def]
    simp only [unitReference_κx, unitReference_κy, unitReference_κz, unitReference_κIn,
      unitReference_κOut, div_one, le_min_iff, le_kappaXMin_iff, le_kappaYMin_iff,
      le_kappaZMin_iff, le_kappaInMin_iff, le_kappaOutMin_iff, harmonicFaceX_apply,
      harmonicFaceY_apply, harmonicFaceZ_apply]
    exact ⟨⟨⟨⟨fun _ _ _ ↦ (hface_mem _ _).1, fun _ _ _ ↦ (hface_mem _ _).1⟩,
      fun _ _ _ ↦ (hface_mem _ _).1⟩, fun _ _ ↦ (scaled_centerBall_mem_Icc hh _).1⟩,
      fun _ _ ↦ (scaled_centerBall_mem_Icc hh _).1⟩
  have hhi : lambdaUpper hNx hNy hNz κScaled κScaled κScaled unitReference ≤
      max κInc 1 / h ^ 2 := by
    rw [lambdaUpper_def]
    simp only [unitReference_κx, unitReference_κy, unitReference_κz, unitReference_κIn,
      unitReference_κOut, div_one, max_le_iff, kappaXMax_le_iff, kappaYMax_le_iff,
      kappaZMax_le_iff, kappaInMax_le_iff, kappaOutMax_le_iff, harmonicFaceX_apply,
      harmonicFaceY_apply, harmonicFaceZ_apply]
    exact ⟨⟨⟨⟨fun _ _ _ ↦ (hface_mem _ _).2, fun _ _ _ ↦ (hface_mem _ _).2⟩,
      fun _ _ _ ↦ (hface_mem _ _).2⟩, fun _ _ ↦ (scaled_centerBall_mem_Icc hh _).2⟩,
      fun _ _ ↦ (scaled_centerBall_mem_Icc hh _).2⟩
  have hratio : (max κInc 1 / h ^ 2) / (min κInc 1 / h ^ 2) = contrastRatio κInc := by
    rw [div_div_div_cancel_right₀ hsq.ne', max_div_min_eq_contrastRatio hκ]
  exact (precondCondNumber_le_lambdaUpper_div_lambdaLower hNx hNy hNz hpos hpos hpos
    isPositive_unitReference).trans ((div_le_div₀
      (div_nonneg (zero_le_one.trans (le_max_right _ _)) hsq.le) hhi hmin_pos hlo).trans_eq hratio)

/-- Mesh-independent condition number bound for the center-ball RVE preconditioned by
`optimalReference`: for all `2 ≤ Nx, Ny, Nz`, `0 < κInc`, and `h ≠ 0`,
`precondCondNumber ≤ contrastRatio κInc`. -/
theorem precondCondNumber_optimalReference_centerBallGrid_le_contrastRatio {Nx Ny Nz : ℕ}
    (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny) (hNz : 2 ≤ Nz) {κInc h : ℝ} (hκ : 0 < κInc) (hh : h ≠ 0) :
    let κScaled := scaledConductivity (centerBallGrid Nx Ny Nz κInc) h
    precondCondNumber (refMatrix Nx Ny Nz (optimalReference hNx hNy hNz κScaled κScaled κScaled))
      (tpfaMatrix κScaled κScaled κScaled) ≤ contrastRatio κInc := by
  intro κScaled
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hmin_pos : 0 < min κInc 1 / h ^ 2 := div_pos (lt_min hκ zero_lt_one) hsq
  have hmax_nn : 0 ≤ max κInc 1 / h ^ 2 :=
    div_nonneg (zero_le_one.trans (le_max_right _ _)) hsq.le
  have hpos : ∀ idx, 0 < κScaled idx := fun idx ↦
    scaledConductivity_pos (centerBallGrid_pos hκ idx) hh
  have hface_mem : ∀ idx₁ idx₂, harmonicMean (κScaled idx₁) (κScaled idx₂) ∈
      Set.Icc (min κInc 1 / h ^ 2) (max κInc 1 / h ^ 2) := fun idx₁ idx₂ ↦
    harmonicMean_mem_Icc hmin_pos (scaled_centerBall_mem_Icc hh idx₁)
      (scaled_centerBall_mem_Icc hh idx₂)
  have hratio : (max κInc 1 / h ^ 2) / (min κInc 1 / h ^ 2) = contrastRatio κInc := by
    rw [div_div_div_cancel_right₀ hsq.ne', max_div_min_eq_contrastRatio hκ]
  have hbnd : maxRatio hNx hNy hNz κScaled κScaled κScaled ≤ contrastRatio κInc := by
    rw [maxRatio_def, ← hratio]
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · exact div_le_div₀ hmax_nn ((kappaXMax_le_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
        by rw [harmonicFaceX_apply]; exact (hface_mem _ _).2) hmin_pos
        ((le_kappaXMin_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
          by rw [harmonicFaceX_apply]; exact (hface_mem _ _).1)
    · exact div_le_div₀ hmax_nn ((kappaYMax_le_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
        by rw [harmonicFaceY_apply]; exact (hface_mem _ _).2) hmin_pos
        ((le_kappaYMin_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
          by rw [harmonicFaceY_apply]; exact (hface_mem _ _).1)
    · exact div_le_div₀ hmax_nn ((kappaZMax_le_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
        by rw [harmonicFaceZ_apply]; exact (hface_mem _ _).2) hmin_pos
        ((le_kappaZMin_iff hNx hNy hNz κScaled _).mpr fun _ _ _ ↦
          by rw [harmonicFaceZ_apply]; exact (hface_mem _ _).1)
    · exact div_le_div₀ hmax_nn ((kappaInMax_le_iff hNx hNy hNz κScaled _).mpr fun _ _ ↦
        (scaled_centerBall_mem_Icc hh _).2) hmin_pos
        ((le_kappaInMin_iff hNx hNy hNz κScaled _).mpr fun _ _ ↦
          (scaled_centerBall_mem_Icc hh _).1)
    · exact div_le_div₀ hmax_nn ((kappaOutMax_le_iff hNx hNy hNz κScaled _).mpr fun _ _ ↦
        (scaled_centerBall_mem_Icc hh _).2) hmin_pos
        ((le_kappaOutMin_iff hNx hNy hNz κScaled _).mpr fun _ _ ↦
          (scaled_centerBall_mem_Icc hh _).1)
  exact (precondCondNumber_optimalReference_le_maxRatio hNx hNy hNz hpos hpos hpos).trans hbnd

/-! ### 3. Anisotropic Periodic 3D Channel RVE and Strict `"opt"` vs `"one"` Improvement -/

/-- Union of three orthogonal intersecting square channels of width `1 / 4` inside `(0, 1)³`. -/
def inChannelCell (x y z : ℝ) : Prop :=
  (0 < x ∧ x < 1 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
  (3 / 8 < x ∧ x < 5 / 8 ∧ 0 < y ∧ y < 1 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
  (3 / 8 < x ∧ x < 5 / 8 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 0 < z ∧ z < 1)
theorem inChannelCell_def (x y z : ℝ) : inChannelCell x y z =
    ((0 < x ∧ x < 1 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 0 < y ∧ y < 1 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 0 < z ∧ z < 1)) := by rfl
@[simp, grind =] theorem inChannelCell_iff (x y z : ℝ) : inChannelCell x y z ↔
    (0 < x ∧ x < 1 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 0 < y ∧ y < 1 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 0 < z ∧ z < 1) := by rfl

/-- Classical decidability of membership in the 3D intersecting-channel union. -/
noncomputable instance instDecidableInChannelCell (x y z : ℝ) : Decidable (inChannelCell x y z) :=
  inferInstanceAs (Decidable
    ((0 < x ∧ x < 1 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 0 < y ∧ y < 1 ∧ 3 / 8 < z ∧ z < 5 / 8) ∨
      (3 / 8 < x ∧ x < 5 / 8 ∧ 3 / 8 < y ∧ y < 5 / 8 ∧ 0 < z ∧ z < 1)))

/-- Dilated unit-cell `x`-conductivity `\hat{\kappa}^x` (`2^Ψ` in channels, `1 / 100` outside). -/
noncomputable def channelCellConductivityX (Ψ x y z : ℝ) : ℝ :=
  if inChannelCell x y z then (2 : ℝ) ^ Ψ else 1 / 100
theorem channelCellConductivityX_def (Ψ : ℝ) : channelCellConductivityX Ψ =
    fun x y z ↦ if inChannelCell x y z then (2 : ℝ) ^ Ψ else 1 / 100 := by rfl
@[simp, grind =] theorem channelCellConductivityX_apply (Ψ x y z : ℝ) :
    channelCellConductivityX Ψ x y z = if inChannelCell x y z then (2 : ℝ) ^ Ψ else 1 / 100 := by
  rfl

/-- Dilated unit-cell `y`-conductivity `\hat{\kappa}^y` (`5^Ψ` in channels, `1 / 10` outside). -/
noncomputable def channelCellConductivityY (Ψ x y z : ℝ) : ℝ :=
  if inChannelCell x y z then (5 : ℝ) ^ Ψ else 1 / 10
theorem channelCellConductivityY_def (Ψ : ℝ) : channelCellConductivityY Ψ =
    fun x y z ↦ if inChannelCell x y z then (5 : ℝ) ^ Ψ else 1 / 10 := by rfl
@[simp, grind =] theorem channelCellConductivityY_apply (Ψ x y z : ℝ) :
    channelCellConductivityY Ψ x y z = if inChannelCell x y z then (5 : ℝ) ^ Ψ else 1 / 10 := by
  rfl

/-- Dilated unit-cell `z`-conductivity `\hat{\kappa}^z` (`10^Ψ` in channels, `1` outside). -/
noncomputable def channelCellConductivityZ (Ψ x y z : ℝ) : ℝ :=
  if inChannelCell x y z then (10 : ℝ) ^ Ψ else 1
theorem channelCellConductivityZ_def (Ψ : ℝ) : channelCellConductivityZ Ψ =
    fun x y z ↦ if inChannelCell x y z then (10 : ℝ) ^ Ψ else 1 := by rfl
@[simp, grind =] theorem channelCellConductivityZ_apply (Ψ x y z : ℝ) :
    channelCellConductivityZ Ψ x y z = if inChannelCell x y z then (10 : ℝ) ^ Ψ else 1 := by rfl

/-- Periodically duplicated `x`-conductivity `\hat{\kappa}^x(\{N x\}, \{N y\}, \{N z\})`. -/
noncomputable def channelPeriodicConductivityX (NPeriod : ℕ) (Ψ x y z : ℝ) : ℝ :=
  channelCellConductivityX Ψ (Int.fract ((NPeriod : ℝ) * x))
    (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z))
theorem channelPeriodicConductivityX_def (NPeriod : ℕ) (Ψ : ℝ) :
    channelPeriodicConductivityX NPeriod Ψ = fun x y z ↦
      channelCellConductivityX Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl
@[simp, grind =] theorem channelPeriodicConductivityX_apply (NPeriod : ℕ) (Ψ x y z : ℝ) :
    channelPeriodicConductivityX NPeriod Ψ x y z =
      channelCellConductivityX Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl

/-- Periodically duplicated `y`-conductivity `\hat{\kappa}^y(\{N x\}, \{N y\}, \{N z\})`. -/
noncomputable def channelPeriodicConductivityY (NPeriod : ℕ) (Ψ x y z : ℝ) : ℝ :=
  channelCellConductivityY Ψ (Int.fract ((NPeriod : ℝ) * x))
    (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z))
theorem channelPeriodicConductivityY_def (NPeriod : ℕ) (Ψ : ℝ) :
    channelPeriodicConductivityY NPeriod Ψ = fun x y z ↦
      channelCellConductivityY Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl
@[simp, grind =] theorem channelPeriodicConductivityY_apply (NPeriod : ℕ) (Ψ x y z : ℝ) :
    channelPeriodicConductivityY NPeriod Ψ x y z =
      channelCellConductivityY Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl

/-- Periodically duplicated `z`-conductivity `\hat{\kappa}^z(\{N x\}, \{N y\}, \{N z\})`. -/
noncomputable def channelPeriodicConductivityZ (NPeriod : ℕ) (Ψ x y z : ℝ) : ℝ :=
  channelCellConductivityZ Ψ (Int.fract ((NPeriod : ℝ) * x))
    (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z))
theorem channelPeriodicConductivityZ_def (NPeriod : ℕ) (Ψ : ℝ) :
    channelPeriodicConductivityZ NPeriod Ψ = fun x y z ↦
      channelCellConductivityZ Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl
@[simp, grind =] theorem channelPeriodicConductivityZ_apply (NPeriod : ℕ) (Ψ x y z : ℝ) :
    channelPeriodicConductivityZ NPeriod Ψ x y z =
      channelCellConductivityZ Ψ (Int.fract ((NPeriod : ℝ) * x))
        (Int.fract ((NPeriod : ℝ) * y)) (Int.fract ((NPeriod : ℝ) * z)) := by rfl

/-- Voxelized `x`-conductivity profile of the periodic 3D channel RVE on `(0, 1)³`. -/
noncomputable def channelGridX (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  channelPeriodicConductivityX NPeriod Ψ (voxelCenter 1 Nx idx.1)
    (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2)
theorem channelGridX_def (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) :
    channelGridX Nx Ny Nz NPeriod Ψ = fun idx ↦
      channelPeriodicConductivityX NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl
@[simp, grind =] theorem channelGridX_apply (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ)
    (idx : GridIndex Nx Ny Nz) : channelGridX Nx Ny Nz NPeriod Ψ idx =
      channelPeriodicConductivityX NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl

/-- Voxelized `y`-conductivity profile of the periodic 3D channel RVE on `(0, 1)³`. -/
noncomputable def channelGridY (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  channelPeriodicConductivityY NPeriod Ψ (voxelCenter 1 Nx idx.1)
    (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2)
theorem channelGridY_def (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) :
    channelGridY Nx Ny Nz NPeriod Ψ = fun idx ↦
      channelPeriodicConductivityY NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl
@[simp, grind =] theorem channelGridY_apply (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ)
    (idx : GridIndex Nx Ny Nz) : channelGridY Nx Ny Nz NPeriod Ψ idx =
      channelPeriodicConductivityY NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl

/-- Voxelized `z`-conductivity profile of the periodic 3D channel RVE on `(0, 1)³`. -/
noncomputable def channelGridZ (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) : ℝ :=
  channelPeriodicConductivityZ NPeriod Ψ (voxelCenter 1 Nx idx.1)
    (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2)
theorem channelGridZ_def (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) :
    channelGridZ Nx Ny Nz NPeriod Ψ = fun idx ↦
      channelPeriodicConductivityZ NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl
@[simp, grind =] theorem channelGridZ_apply (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ)
    (idx : GridIndex Nx Ny Nz) : channelGridZ Nx Ny Nz NPeriod Ψ idx =
      channelPeriodicConductivityZ NPeriod Ψ (voxelCenter 1 Nx idx.1)
        (voxelCenter 1 Ny idx.2.1) (voxelCenter 1 Nz idx.2.2) := by rfl

/-- Strict positivity of `channelGridX` for every anisotropy parameter `Ψ : ℝ`. -/
theorem channelGridX_pos (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) :
    0 < channelGridX Nx Ny Nz NPeriod Ψ idx := by
  rw [channelGridX_apply, channelPeriodicConductivityX_apply, channelCellConductivityX_apply]
  split_ifs
  · exact Real.rpow_pos_of_pos two_pos Ψ
  · norm_num

/-- Strict positivity of `channelGridY` for every anisotropy parameter `Ψ : ℝ`. -/
theorem channelGridY_pos (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) :
    0 < channelGridY Nx Ny Nz NPeriod Ψ idx := by
  rw [channelGridY_apply, channelPeriodicConductivityY_apply, channelCellConductivityY_apply]
  split_ifs
  · exact Real.rpow_pos_of_pos (by norm_num) Ψ
  · norm_num

/-- Strict positivity of `channelGridZ` for every anisotropy parameter `Ψ : ℝ`. -/
theorem channelGridZ_pos (Nx Ny Nz NPeriod : ℕ) (Ψ : ℝ) (idx : GridIndex Nx Ny Nz) :
    0 < channelGridZ Nx Ny Nz NPeriod Ψ idx := by
  rw [channelGridZ_apply, channelPeriodicConductivityZ_apply, channelCellConductivityZ_apply]
  split_ifs
  · exact Real.rpow_pos_of_pos (by norm_num) Ψ
  · norm_num

private lemma fract_one_mul_voxelCenter8 (m : Fin 8) :
    Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 m) = ((m.1 : ℝ) + 1 / 2) / 8 := by
  have hm := voxelCenter_mem_Ioo zero_lt_one m
  rw [Nat.cast_one, one_mul, Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩, voxelCenter_apply,
    meshStep_apply]
  norm_num; ring

private lemma channelGrid8_eval_out {a b : Fin 8} (ha : a.1 ≤ 1) (hb : b.1 ≤ 1) (c : Fin 8)
    (Ψ : ℝ) : channelGridX 8 8 8 1 Ψ (a, b, c) = 1 / 100 ∧
      channelGridY 8 8 8 1 Ψ (a, b, c) = 1 / 10 ∧
      channelGridZ 8 8 8 1 Ψ (a, b, c) = 1 := by
  have ha' : (a.1 : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b.1 : ℝ) ≤ 1 := by exact_mod_cast hb
  have hf : ¬ inChannelCell (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 a))
      (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 b))
      (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 c)) := by
    rw [fract_one_mul_voxelCenter8 a, fract_one_mul_voxelCenter8 b, fract_one_mul_voxelCenter8 c,
      inChannelCell_iff]
    rintro (⟨_, _, hby, _⟩ | ⟨hax, _⟩ | ⟨hax, _⟩) <;> linarith
  simp only [channelGridX_apply, channelGridY_apply, channelGridZ_apply,
    channelPeriodicConductivityX_apply, channelPeriodicConductivityY_apply,
    channelPeriodicConductivityZ_apply, channelCellConductivityX_apply,
    channelCellConductivityY_apply, channelCellConductivityZ_apply, hf, ↓reduceIte, and_self]

private lemma channelGrid8_eval_in {a b : Fin 8} (ha3 : 3 ≤ a.1) (ha4 : a.1 ≤ 4)
    (hb3 : 3 ≤ b.1) (hb4 : b.1 ≤ 4) (c : Fin 8) (Ψ : ℝ) :
    channelGridX 8 8 8 1 Ψ (a, b, c) = (2 : ℝ) ^ Ψ ∧
      channelGridY 8 8 8 1 Ψ (a, b, c) = (5 : ℝ) ^ Ψ ∧
      channelGridZ 8 8 8 1 Ψ (a, b, c) = (10 : ℝ) ^ Ψ := by
  have ha3' : (3 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha3
  have ha4' : (a.1 : ℝ) ≤ 4 := by exact_mod_cast ha4
  have hb3' : (3 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hb3
  have hb4' : (b.1 : ℝ) ≤ 4 := by exact_mod_cast hb4
  have hc0 : (0 : ℝ) ≤ (c.1 : ℝ) := Nat.cast_nonneg c.1
  have hc7 : (c.1 : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  have ht : inChannelCell (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 a))
      (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 b))
      (Int.fract (((1 : ℕ) : ℝ) * voxelCenter 1 8 c)) := by
    rw [fract_one_mul_voxelCenter8 a, fract_one_mul_voxelCenter8 b, fract_one_mul_voxelCenter8 c,
      inChannelCell_iff]
    exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩)
  simp only [channelGridX_apply, channelGridY_apply, channelGridZ_apply,
    channelPeriodicConductivityX_apply, channelPeriodicConductivityY_apply,
    channelPeriodicConductivityZ_apply, channelCellConductivityX_apply,
    channelCellConductivityY_apply, channelCellConductivityZ_apply, ht, ↓reduceIte, and_self]

private lemma channelGrid8_mem_Icc {Ψ : ℝ} (hΨ : 0 < Ψ) (idx : GridIndex 8 8 8) :
    channelGridX 8 8 8 1 Ψ idx ∈ Set.Icc (1 / 100) ((2 : ℝ) ^ Ψ) ∧
    channelGridY 8 8 8 1 Ψ idx ∈ Set.Icc (1 / 10) ((5 : ℝ) ^ Ψ) ∧
    channelGridZ 8 8 8 1 Ψ idx ∈ Set.Icc 1 ((10 : ℝ) ^ Ψ) := by
  have h2 : (1 : ℝ) < (2 : ℝ) ^ Ψ := Real.one_lt_rpow (by norm_num) hΨ
  have h5 : (1 : ℝ) < (5 : ℝ) ^ Ψ := Real.one_lt_rpow (by norm_num) hΨ
  have h10 : (1 : ℝ) < (10 : ℝ) ^ Ψ := Real.one_lt_rpow (by norm_num) hΨ
  refine ⟨?_, ?_, ?_⟩
  · rw [channelGridX_apply, channelPeriodicConductivityX_apply, channelCellConductivityX_apply]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rw [channelGridY_apply, channelPeriodicConductivityY_apply, channelCellConductivityY_apply]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rw [channelGridZ_apply, channelPeriodicConductivityZ_apply, channelCellConductivityZ_apply]
    split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Exact ten extremal face and boundary conductivities on the `8 × 8 × 8` periodic channel cell
(`NPeriod = 1`) for every `0 < Ψ`. -/
theorem channelGrid8_extremal_conductivities {Ψ : ℝ} (hΨ : 0 < Ψ) :
    let h8 : 2 ≤ 8 := by decide
    let gx := channelGridX 8 8 8 1 Ψ
    let gy := channelGridY 8 8 8 1 Ψ
    let gz := channelGridZ 8 8 8 1 Ψ
    kappaXMin h8 h8 h8 gx = 1 / 100 ∧ kappaXMax h8 h8 h8 gx = (2 : ℝ) ^ Ψ ∧
    kappaYMin h8 h8 h8 gy = 1 / 10 ∧ kappaYMax h8 h8 h8 gy = (5 : ℝ) ^ Ψ ∧
    kappaZMin h8 h8 h8 gz = 1 ∧ kappaZMax h8 h8 h8 gz = (10 : ℝ) ^ Ψ ∧
    kappaInMin h8 h8 h8 gz = 1 ∧ kappaInMax h8 h8 h8 gz = (10 : ℝ) ^ Ψ ∧
    kappaOutMin h8 h8 h8 gz = 1 ∧ kappaOutMax h8 h8 h8 gz = (10 : ℝ) ^ Ψ := by
  intro h8 gx gy gz
  have hmem := channelGrid8_mem_Icc hΨ
  have hmX : ∀ i j k, harmonicFaceX gx i j k ∈ Set.Icc (1 / 100) ((2 : ℝ) ^ Ψ) := fun i j k ↦ by
    rw [harmonicFaceX_apply]; exact harmonicMean_mem_Icc (by norm_num) (hmem _).1 (hmem _).1
  have hmY : ∀ i j k, harmonicFaceY gy i j k ∈ Set.Icc (1 / 10) ((5 : ℝ) ^ Ψ) := fun i j k ↦ by
    rw [harmonicFaceY_apply]; exact harmonicMean_mem_Icc (by norm_num) (hmem _).2.1 (hmem _).2.1
  have hmZ : ∀ i j k, harmonicFaceZ gz i j k ∈ Set.Icc 1 ((10 : ℝ) ^ Ψ) := fun i j k ↦ by
    rw [harmonicFaceZ_apply]; exact harmonicMean_mem_Icc zero_lt_one (hmem _).2.2 (hmem _).2.2
  have h2ne : ((2 : ℝ) ^ Ψ) ≠ 0 := (Real.rpow_pos_of_pos two_pos Ψ).ne'
  have h5ne : ((5 : ℝ) ^ Ψ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) Ψ).ne'
  have h10ne : ((10 : ℝ) ^ Ψ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) Ψ).ne'
  let i0 : Fin 7 := ⟨0, by decide⟩; let i3 : Fin 7 := ⟨3, by decide⟩
  let c0 : Fin 8 := ⟨0, by decide⟩; let c3 : Fin 8 := ⟨3, by decide⟩
  refine ⟨le_antisymm ?_ ((le_kappaXMin_iff h8 h8 h8 gx _).mpr fun i j k ↦ (hmX i j k).1),
    le_antisymm ((kappaXMax_le_iff h8 h8 h8 gx _).mpr fun i j k ↦ (hmX i j k).2) ?_,
    le_antisymm ?_ ((le_kappaYMin_iff h8 h8 h8 gy _).mpr fun i j k ↦ (hmY i j k).1),
    le_antisymm ((kappaYMax_le_iff h8 h8 h8 gy _).mpr fun i j k ↦ (hmY i j k).2) ?_,
    le_antisymm ?_ ((le_kappaZMin_iff h8 h8 h8 gz _).mpr fun i j k ↦ (hmZ i j k).1),
    le_antisymm ((kappaZMax_le_iff h8 h8 h8 gz _).mpr fun i j k ↦ (hmZ i j k).2) ?_,
    le_antisymm ?_ ((le_kappaInMin_iff h8 h8 h8 gz _).mpr fun i j ↦ (hmem _).2.2.1),
    le_antisymm ((kappaInMax_le_iff h8 h8 h8 gz _).mpr fun i j ↦ (hmem _).2.2.2) ?_,
    le_antisymm ?_ ((le_kappaOutMin_iff h8 h8 h8 gz _).mpr fun i j ↦ (hmem _).2.2.1),
    le_antisymm ((kappaOutMax_le_iff h8 h8 h8 gz _).mpr fun i j ↦ (hmem _).2.2.2) ?_⟩
  · have h := (le_kappaXMin_iff h8 h8 h8 gx _).mp le_rfl i0 c0 c0
    rw [harmonicFaceX_apply] at h; dsimp only [gx, i0, c0] at h
    rwa [(channelGrid8_eval_out (by decide) (by decide) _ Ψ).1,
      (channelGrid8_eval_out (by decide) (by decide) _ Ψ).1,
      harmonicMean_self (by norm_num)] at h
  · have h := (kappaXMax_le_iff h8 h8 h8 gx _).mp le_rfl i3 c3 c3
    rw [harmonicFaceX_apply] at h; dsimp only [gx, i3, c3] at h
    rwa [(channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).1,
      (channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).1,
      harmonicMean_self h2ne] at h
  · have h := (le_kappaYMin_iff h8 h8 h8 gy _).mp le_rfl c0 i0 c0
    rw [harmonicFaceY_apply] at h; dsimp only [gy, i0, c0] at h
    rwa [(channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.1,
      (channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.1,
      harmonicMean_self (by norm_num)] at h
  · have h := (kappaYMax_le_iff h8 h8 h8 gy _).mp le_rfl c3 i3 c3
    rw [harmonicFaceY_apply] at h; dsimp only [gy, i3, c3] at h
    rwa [(channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.1,
      (channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.1,
      harmonicMean_self h5ne] at h
  · have h := (le_kappaZMin_iff h8 h8 h8 gz _).mp le_rfl c0 c0 i0
    rw [harmonicFaceZ_apply] at h; dsimp only [gz, i0, c0] at h
    rwa [(channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.2,
      (channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.2,
      harmonicMean_self one_ne_zero] at h
  · have h := (kappaZMax_le_iff h8 h8 h8 gz _).mp le_rfl c3 c3 i3
    rw [harmonicFaceZ_apply] at h; dsimp only [gz, i3, c3] at h
    rwa [(channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.2,
      (channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.2,
      harmonicMean_self h10ne] at h
  · have h := (le_kappaInMin_iff h8 h8 h8 gz _).mp le_rfl c0 c0
    dsimp only [gz, c0] at h; rwa [(channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.2] at h
  · have h := (kappaInMax_le_iff h8 h8 h8 gz _).mp le_rfl c3 c3
    dsimp only [gz, c3] at h
    rwa [(channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.2] at h
  · have h := (le_kappaOutMin_iff h8 h8 h8 gz _).mp le_rfl c0 c0
    dsimp only [gz, c0] at h; rwa [(channelGrid8_eval_out (by decide) (by decide) _ Ψ).2.2] at h
  · have h := (kappaOutMax_le_iff h8 h8 h8 gz _).mp le_rfl c3 c3
    dsimp only [gz, c3] at h
    rwa [(channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ Ψ).2.2] at h

/-- Strict improvement of the LP-optimal condition number bound `maxRatio` (method `"opt"`) over
the unoptimized Rayleigh ratio `lambdaUpper / lambdaLower` with `unitReference` (method `"one"`)
on the `8 × 8 × 8` periodic 3D channel RVE for all `0 < Ψ`, together with exact evaluations at
`Ψ = 2` (`400 < 10000`) and `Ψ = 3` (`1250 < 100000`). -/
theorem anisotropic_channel_opt_lt_one_bound :
    let h8 : 2 ≤ 8 := by decide
    (∀ {Ψ : ℝ}, 0 < Ψ →
      let gx := channelGridX 8 8 8 1 Ψ
      let gy := channelGridY 8 8 8 1 Ψ
      let gz := channelGridZ 8 8 8 1 Ψ
      lambdaUpper h8 h8 h8 gx gy gz unitReference /
          lambdaLower h8 h8 h8 gx gy gz unitReference = 100 * (10 : ℝ) ^ Ψ ∧
        maxRatio h8 h8 h8 gx gy gz =
          max (max (100 * (2 : ℝ) ^ Ψ) (10 * (5 : ℝ) ^ Ψ)) ((10 : ℝ) ^ Ψ) ∧
        maxRatio h8 h8 h8 gx gy gz <
          lambdaUpper h8 h8 h8 gx gy gz unitReference /
            lambdaLower h8 h8 h8 gx gy gz unitReference) ∧
    (maxRatio h8 h8 h8 (channelGridX 8 8 8 1 2) (channelGridY 8 8 8 1 2)
        (channelGridZ 8 8 8 1 2) = 400 ∧
      lambdaUpper h8 h8 h8 (channelGridX 8 8 8 1 2) (channelGridY 8 8 8 1 2)
          (channelGridZ 8 8 8 1 2) unitReference /
        lambdaLower h8 h8 h8 (channelGridX 8 8 8 1 2) (channelGridY 8 8 8 1 2)
          (channelGridZ 8 8 8 1 2) unitReference = 10000) ∧
    (maxRatio h8 h8 h8 (channelGridX 8 8 8 1 3) (channelGridY 8 8 8 1 3)
        (channelGridZ 8 8 8 1 3) = 1250 ∧
      lambdaUpper h8 h8 h8 (channelGridX 8 8 8 1 3) (channelGridY 8 8 8 1 3)
          (channelGridZ 8 8 8 1 3) unitReference /
        lambdaLower h8 h8 h8 (channelGridX 8 8 8 1 3) (channelGridY 8 8 8 1 3)
          (channelGridZ 8 8 8 1 3) unitReference = 100000) := by
  intro h8
  have hgen : ∀ {Ψ : ℝ}, 0 < Ψ →
      let gx := channelGridX 8 8 8 1 Ψ
      let gy := channelGridY 8 8 8 1 Ψ
      let gz := channelGridZ 8 8 8 1 Ψ
      lambdaUpper h8 h8 h8 gx gy gz unitReference /
          lambdaLower h8 h8 h8 gx gy gz unitReference = 100 * (10 : ℝ) ^ Ψ ∧
        maxRatio h8 h8 h8 gx gy gz =
          max (max (100 * (2 : ℝ) ^ Ψ) (10 * (5 : ℝ) ^ Ψ)) ((10 : ℝ) ^ Ψ) ∧
        maxRatio h8 h8 h8 gx gy gz <
          lambdaUpper h8 h8 h8 gx gy gz unitReference /
            lambdaLower h8 h8 h8 gx gy gz unitReference := by
    intro Ψ hΨ gx gy gz
    obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2, hi1, hi2, ho1, ho2⟩ :=
      channelGrid8_extremal_conductivities hΨ
    have h2_lt_10 : (2 : ℝ) ^ Ψ < (10 : ℝ) ^ Ψ :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hΨ
    have h5_lt_10 : (5 : ℝ) ^ Ψ < (10 : ℝ) ^ Ψ :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hΨ
    have h10_pos : 0 < (10 : ℝ) ^ Ψ := Real.rpow_pos_of_pos (by norm_num) Ψ
    have hlo : lambdaLower h8 h8 h8 gx gy gz unitReference = 1 / 100 := by
      rw [lambdaLower_def, hx1, hy1, hz1, hi1, ho1]; norm_num
    have hhi : lambdaUpper h8 h8 h8 gx gy gz unitReference = (10 : ℝ) ^ Ψ := by
      rw [lambdaUpper_def, hx2, hy2, hz2, hi2, ho2]
      simp only [unitReference_κx, unitReference_κy, unitReference_κz, unitReference_κIn,
        unitReference_κOut, div_one]
      exact le_antisymm
        (max_le (max_le (max_le (max_le h2_lt_10.le h5_lt_10.le) le_rfl) le_rfl) le_rfl)
        (le_max_right _ _)
    have hone : lambdaUpper h8 h8 h8 gx gy gz unitReference /
        lambdaLower h8 h8 h8 gx gy gz unitReference = 100 * (10 : ℝ) ^ Ψ := by rw [hhi, hlo]; ring
    have hmax : maxRatio h8 h8 h8 gx gy gz =
        max (max (100 * (2 : ℝ) ^ Ψ) (10 * (5 : ℝ) ^ Ψ)) ((10 : ℝ) ^ Ψ) := by
      rw [maxRatio_def, hx1, hx2, hy1, hy2, hz1, hz2, hi1, hi2, ho1, ho2]
      rw [show (2 : ℝ) ^ Ψ / (1 / 100) = 100 * (2 : ℝ) ^ Ψ by ring,
        show (5 : ℝ) ^ Ψ / (1 / 10) = 10 * (5 : ℝ) ^ Ψ by ring, div_one,
        max_eq_left (le_max_right _ _), max_eq_left (le_max_right _ _)]
    refine ⟨hone, hmax, ?_⟩
    rw [hmax, hone]
    exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  refine ⟨hgen, ?_, ?_⟩
  · obtain ⟨hone2, hmax2, _⟩ := hgen (Ψ := 2) two_pos
    exact ⟨hmax2.trans (by norm_num), hone2.trans (by norm_num)⟩
  · obtain ⟨hone3, hmax3, _⟩ := hgen (Ψ := 3) (by norm_num)
    exact ⟨hmax3.trans (by norm_num), hone3.trans (by norm_num)⟩

private lemma rayleigh_quotient_ratio_le_precondCondNumber {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {M A : Matrix I I ℝ} (hM : M.PosDef) (hA : A.PosDef) {z₁ z₂ : I → ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (dotProduct z₂ (A *ᵥ z₂) / dotProduct z₂ (M *ᵥ z₂)) /
      (dotProduct z₁ (A *ᵥ z₁) / dotProduct z₁ (M *ᵥ z₁)) ≤ precondCondNumber M A := by
  set S : Matrix I I ℝ := CFC.sqrt M
  have := hM.posSemidef.nonneg
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp (by simpa using (CFC.sqrt_nonneg M).1)
  have hdetM : M.det ≠ 0 := isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hM.isUnit)
  have hdetS : IsUnit S.det := by
    rw [← CFC.sq_sqrt M, pow_two, det_mul, mul_ne_zero_iff] at hdetM
    exact hdetM.1.isUnit
  have hquadM : ∀ z : I → ℝ, dotProduct (S *ᵥ z) (S *ᵥ z) = dotProduct z (M *ᵥ z) := fun z ↦ by
    rw [hS_symm.dotProduct_mulVec_comm, mulVec_mulVec, ← pow_two, CFC.sq_sqrt M, dotProduct_comm]
  have hquadA : ∀ z : I → ℝ,
      dotProduct (S *ᵥ z) (symmPrecondMatrix M A *ᵥ (S *ᵥ z)) = dotProduct z (A *ᵥ z) :=
    fun z ↦ by
      rw [symmPrecondMatrix_def, mulVec_mulVec, Matrix.mul_assoc (S⁻¹ * A) S⁻¹ S,
        nonsing_inv_mul S hdetS, Matrix.mul_one, ← mulVec_mulVec, dotProduct_comm (S *ᵥ z),
        hS_symm.dotProduct_mulVec_comm, mulVec_mulVec, mul_nonsing_inv S hdetS, one_mulVec,
        dotProduct_comm]
  have hB := posDef_symmPrecondMatrix hM hA
  have hM1 : 0 < dotProduct z₁ (M *ᵥ z₁) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hz₁
  have hM2 : 0 < dotProduct z₂ (M *ᵥ z₂) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_pos hz₂
  have hmin : hB.isHermitian.isSymm.minEigenvalue ≤
      dotProduct z₁ (A *ᵥ z₁) / dotProduct z₁ (M *ᵥ z₁) :=
    (le_div_iff₀ hM1).mpr (by
      simpa only [hquadM z₁, hquadA z₁] using
        hB.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (S *ᵥ z₁))
  have hmax : dotProduct z₂ (A *ᵥ z₂) / dotProduct z₂ (M *ᵥ z₂) ≤
      hB.isHermitian.isSymm.maxEigenvalue :=
    (div_le_iff₀ hM2).mpr (by
      simpa only [hquadM z₂, hquadA z₂] using
        hB.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul (S *ᵥ z₂))
  rw [precondCondNumber_eq_spectralCond_symmPrecond hM hA, PosDef.spectralCond_def]
  exact div_le_div₀ hB.maxEigenvalue_pos.le hmax hB.isSymm_minEigenvalue_pos hmin

/-- Existence of a heterogeneous anisotropic `2 × 2 × 2` conductivity profile on which
`optimalReference` strictly lowers the actual spectral condition number `precondCondNumber`
compared to `unitReference`. -/
theorem exists_anisotropic_strict_precondCondNumber_lt :
    let h2 : 2 ≤ 2 := le_rfl
    ∃ κx κy κz : GridIndex 2 2 2 → ℝ,
      (∀ idx, 0 < κx idx ∧ 0 < κy idx ∧ 0 < κz idx) ∧
      (∃ a b, κz a ≠ κz b) ∧
      precondCondNumber (refMatrix 2 2 2 (optimalReference h2 h2 h2 κx κy κz))
        (tpfaMatrix κx κy κz) <
      precondCondNumber (refMatrix 2 2 2 unitReference) (tpfaMatrix κx κy κz) := by
  intro h2
  let κx : GridIndex 2 2 2 → ℝ := fun _ ↦ 1
  let κy : GridIndex 2 2 2 → ℝ := fun _ ↦ 1
  let κz : GridIndex 2 2 2 → ℝ := fun idx ↦ if idx.1.1 = 0 then 100 else 200
  have hκx : ∀ idx, 0 < κx idx := fun _ ↦ zero_lt_one
  have hκy : ∀ idx, 0 < κy idx := fun _ ↦ zero_lt_one
  have hκz : ∀ idx, 0 < κz idx := fun idx ↦ by dsimp [κz]; split_ifs <;> norm_num
  refine ⟨κx, κy, κz, fun idx ↦ ⟨hκx idx, hκy idx, hκz idx⟩,
    ⟨(0, 0, 0), (1, 0, 0), by simp [κz]⟩, ?_⟩
  have hopt_le : precondCondNumber (refMatrix 2 2 2 (optimalReference h2 h2 h2 κx κy κz))
      (tpfaMatrix κx κy κz) ≤ 2 := by
    refine (precondCondNumber_optimalReference_le_maxRatio h2 h2 h2 hκx hκy hκz).trans ?_
    have hmZ : ∀ i : Fin 2, ∀ j : Fin 2, ∀ k : Fin 1,
        harmonicFaceZ κz i j k ∈ Set.Icc (100 : ℝ) 200 := fun i j k ↦ by
      rw [harmonicFaceZ_apply]
      exact harmonicMean_mem_Icc (by norm_num)
        ⟨by dsimp [κz]; split_ifs <;> norm_num, by dsimp [κz]; split_ifs <;> norm_num⟩
        ⟨by dsimp [κz]; split_ifs <;> norm_num, by dsimp [κz]; split_ifs <;> norm_num⟩
    have hx_min : (1 : ℝ) ≤ kappaXMin h2 h2 h2 κx := (le_kappaXMin_iff h2 h2 h2 κx 1).mpr
      fun _ _ _ ↦ by simp [κx, harmonicFaceX_apply]
    have hx_max : kappaXMax h2 h2 h2 κx ≤ 1 := (kappaXMax_le_iff h2 h2 h2 κx 1).mpr
      fun _ _ _ ↦ by simp [κx, harmonicFaceX_apply]
    have hy_min : (1 : ℝ) ≤ kappaYMin h2 h2 h2 κy := (le_kappaYMin_iff h2 h2 h2 κy 1).mpr
      fun _ _ _ ↦ by simp [κy, harmonicFaceY_apply]
    have hy_max : kappaYMax h2 h2 h2 κy ≤ 1 := (kappaYMax_le_iff h2 h2 h2 κy 1).mpr
      fun _ _ _ ↦ by simp [κy, harmonicFaceY_apply]
    have hz_min : (100 : ℝ) ≤ kappaZMin h2 h2 h2 κz :=
      (le_kappaZMin_iff h2 h2 h2 κz 100).mpr fun i j k ↦ (hmZ i j k).1
    have hz_max : kappaZMax h2 h2 h2 κz ≤ 200 :=
      (kappaZMax_le_iff h2 h2 h2 κz 200).mpr fun i j k ↦ (hmZ i j k).2
    have hin_min : (100 : ℝ) ≤ kappaInMin h2 h2 h2 κz := (le_kappaInMin_iff h2 h2 h2 κz 100).mpr
      fun _ _ ↦ by dsimp [κz]; split_ifs <;> norm_num
    have hin_max : kappaInMax h2 h2 h2 κz ≤ 200 := (kappaInMax_le_iff h2 h2 h2 κz 200).mpr
      fun _ _ ↦ by dsimp [κz]; split_ifs <;> norm_num
    have hout_min : (100 : ℝ) ≤ kappaOutMin h2 h2 h2 κz :=
      (le_kappaOutMin_iff h2 h2 h2 κz 100).mpr fun _ _ ↦ by dsimp [κz]; split_ifs <;> norm_num
    have hout_max : kappaOutMax h2 h2 h2 κz ≤ 200 := (kappaOutMax_le_iff h2 h2 h2 κz 200).mpr
      fun _ _ ↦ by dsimp [κz]; split_ifs <;> norm_num
    rw [maxRatio_def]
    refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
    · exact (div_le_div₀ zero_le_one hx_max zero_lt_one hx_min).trans (by norm_num)
    · exact (div_le_div₀ zero_le_one hy_max zero_lt_one hy_min).trans (by norm_num)
    · exact (div_le_div₀ (by norm_num) hz_max (by norm_num) hz_min).trans (by norm_num)
    · exact (div_le_div₀ (by norm_num) hin_max (by norm_num) hin_min).trans (by norm_num)
    · exact (div_le_div₀ (by norm_num) hout_max (by norm_num) hout_min).trans (by norm_num)
  let z₁ : GridIndex 2 2 2 → ℝ := fun idx ↦
    if idx.1.1 = 0 then (if idx.2.1.1 = 0 then 1 else -1) else 0
  let z₂ : GridIndex 2 2 2 → ℝ := fun idx ↦
    if idx.1.1 = 1 then (if idx.2.2.1 = 0 then 1 else -1) else 0
  have hz₁ : z₁ ≠ 0 := fun h0 ↦ by simpa [z₁] using congrFun h0 (0, 0, 0)
  have hz₂ : z₂ ≠ 0 := fun h0 ↦ by simpa [z₂] using congrFun h0 (1, 0, 0)
  have hM1 : refBilinear unitReference z₁ z₁ = 20 := by
    simp [refBilinear_def, refBilinearStar_def, Fin.sum_univ_two, z₁]; norm_num
  have hM2 : refBilinear unitReference z₂ z₂ = 20 := by
    simp [refBilinear_def, refBilinearStar_def, Fin.sum_univ_two, z₂]; norm_num
  have hA1 : tpfaBilinear κx κy κz z₁ z₁ = 812 := by
    simp [tpfaBilinear_def, tpfaBilinearStar_def, Fin.sum_univ_two, z₁, κx, κy, κz,
      harmonicMean_def]
    norm_num
  have hA2 : tpfaBilinear κx κy κz z₂ z₂ = 3204 := by
    simp [tpfaBilinear_def, tpfaBilinearStar_def, Fin.sum_univ_two, z₂, κx, κy, κz,
      harmonicMean_def]
    norm_num
  have hray := rayleigh_quotient_ratio_le_precondCondNumber
    (posDef_refMatrix 2 2 2 isPositive_unitReference) (posDef_tpfaMatrix hκx hκy hκz) hz₁ hz₂
  simp only [dotProduct_tpfaMatrix_mulVec, dotProduct_refMatrix_mulVec, hA1, hA2, hM1, hM2] at hray
  linarith

/-! ### 4. Joint Intended-Domain Non-Vacuity Theorem -/

/-- Comprehensive `8 × 8 × 8` heterogeneous anisotropic 3D RVE witness simultaneously satisfying
the hypotheses and conclusions of `posDef_tpfaMatrix`, `prop_cond_l2CondNumber`,
`isRefLPOptimal_optimalRefLP`, `isIneqPrimalOptimal_optimalRefLP`,
`precondCondNumber_optimalReference_le_maxRatio`, `energyNorm_pcgIterate_sub_le`,
`solveRefPreconditioner_spec`, and `solveRefPreconditionerFCT_spec`. -/
theorem joint_heterogeneous_rve_witness :
    let h8 : 2 ≤ 8 := by decide
    ∃ (h pIn pOut K' K'' : ℝ) (κx κy κz : GridIndex 8 8 8 → ℝ),
      0 < h ∧ pIn ≠ pOut ∧ 0 < K' ∧
      (∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧ κz idx ∈ Set.Icc K' K'') ∧
      (∃ a b, κz a ≠ κz b) ∧
      (tpfaMatrix κx κy κz).PosDef ∧
      (condLowerConst * (K' / K'') * (8 : ℝ) ^ 2 ≤ (tpfaMatrix κx κy κz).l2CondNumber ∧
        (tpfaMatrix κx κy κz).l2CondNumber ≤ condUpperConst * (K'' / K') * (8 : ℝ) ^ 2) ∧
      IsRefLPOptimal h8 h8 h8 κx κy κz (optimalRefLP h8 h8 h8 κx κy κz) ∧
      LinearProgramming.IsIneqPrimalOptimal refLPMatrix (refLPRhs h8 h8 h8 κx κy κz) refLPCost
        (refLPToSplit (optimalRefLP h8 h8 h8 κx κy κz)) ∧
      (let ref := optimalReference h8 h8 h8 κx κy κz
       let M := refMatrix 8 8 8 ref
       let A := tpfaMatrix κx κy κz
       let b := WithLp.toLp 2 (tpfaRhs κz pIn pOut)
       precondCondNumber M A ≤ maxRatio h8 h8 h8 κx κy κz ∧
       (∀ (x₀ : EuclideanSpace ℝ (GridIndex 8 8 8)) (n : ℕ),
         let x_star := A⁻¹.toEuclideanLin b
         let κ := precondCondNumber M A
         A.energyNorm (pcgIterate M A b x₀ n - x_star) ≤
           2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ n * A.energyNorm (x₀ - x_star)) ∧
       (∀ r : GridIndex 8 8 8 → ℝ,
         M *ᵥ solveRefPreconditioner ref r = r ∧ solveRefPreconditioner ref r = M⁻¹ *ᵥ r ∧
         M *ᵥ solveRefPreconditionerFCT ref r = r ∧
         solveRefPreconditionerFCT ref r = M⁻¹ *ᵥ r)) := by
  intro h8
  let h : ℝ := meshStep 1 8
  have hh_pos : 0 < h := meshStep_pos zero_lt_one
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
  let K' : ℝ := (1 / 100) / h ^ 2
  let K'' : ℝ := 100 / h ^ 2
  have hK' : 0 < K' := div_pos (by norm_num) hh2_pos
  let κx := scaledConductivity (channelGridX 8 8 8 1 2) h
  let κy := scaledConductivity (channelGridY 8 8 8 1 2) h
  let κz := scaledConductivity (channelGridZ 8 8 8 1 2) h
  have hmem : ∀ idx, κx idx ∈ Set.Icc K' K'' ∧ κy idx ∈ Set.Icc K' K'' ∧
      κz idx ∈ Set.Icc K' K'' := fun idx ↦ by
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ := channelGrid8_mem_Icc (Ψ := 2) two_pos idx
    dsimp only [κx, κy, κz, K', K'']
    rw [scaledConductivity_apply, scaledConductivity_apply, scaledConductivity_apply]
    exact ⟨⟨div_le_div_of_nonneg_right hx1 hh2_pos.le,
        div_le_div_of_nonneg_right (hx2.trans (by norm_num : (2 : ℝ) ^ (2 : ℝ) ≤ 100)) hh2_pos.le⟩,
      ⟨div_le_div_of_nonneg_right ((by norm_num : (1 / 100 : ℝ) ≤ 1 / 10).trans hy1) hh2_pos.le,
        div_le_div_of_nonneg_right (hy2.trans (by norm_num : (5 : ℝ) ^ (2 : ℝ) ≤ 100)) hh2_pos.le⟩,
      ⟨div_le_div_of_nonneg_right ((by norm_num : (1 / 100 : ℝ) ≤ 1).trans hz1) hh2_pos.le,
        div_le_div_of_nonneg_right
          (hz2.trans (by norm_num : (10 : ℝ) ^ (2 : ℝ) ≤ 100)) hh2_pos.le⟩⟩
  have hκx : ∀ idx, 0 < κx idx := fun idx ↦ hK'.trans_le (hmem idx).1.1
  have hκy : ∀ idx, 0 < κy idx := fun idx ↦ hK'.trans_le (hmem idx).2.1.1
  have hκz : ∀ idx, 0 < κz idx := fun idx ↦ hK'.trans_le (hmem idx).2.2.1
  have hhet : ∃ a b : GridIndex 8 8 8, κz a ≠ κz b := by
    let c0 : Fin 8 := ⟨0, by decide⟩; let c3 : Fin 8 := ⟨3, by decide⟩
    refine ⟨(c0, c0, c0), (c3, c3, c3), ?_⟩
    dsimp only [κz, c0, c3]
    rw [scaledConductivity_apply, scaledConductivity_apply,
      (channelGrid8_eval_out (by decide) (by decide) _ 2).2.2,
      (channelGrid8_eval_in (by decide) (by decide) (by decide) (by decide) _ 2).2.2]
    norm_num [h, meshStep_apply]
  have hA : (tpfaMatrix κx κy κz).PosDef := posDef_tpfaMatrix hκx hκy hκz
  have href : (optimalReference h8 h8 h8 κx κy κz).IsPositive :=
    isPositive_optimalReference h8 h8 h8 hκx hκy hκz
  have hM : (refMatrix 8 8 8 (optimalReference h8 h8 h8 κx κy κz)).PosDef :=
    posDef_refMatrix 8 8 8 href
  refine ⟨h, 1, 0, K', K'', κx, κy, κz, hh_pos, one_ne_zero, hK', hmem, hhet,
    hA, prop_cond_l2CondNumber hK' hmem, isRefLPOptimal_optimalRefLP h8 h8 h8 κx κy κz,
    isIneqPrimalOptimal_optimalRefLP h8 h8 h8 κx κy κz,
    precondCondNumber_optimalReference_le_maxRatio h8 h8 h8 hκx hκy hκz,
    fun x₀ n ↦ energyNorm_pcgIterate_sub_le hM hA _ x₀ n, fun r ↦ ?_⟩
  exact ⟨(solveRefPreconditioner_spec href r).1, (solveRefPreconditioner_spec href r).2,
    (solveRefPreconditionerFCT_spec href r).1, (solveRefPreconditionerFCT_spec href r).2⟩

end Papers.arxiv_2404_02433
