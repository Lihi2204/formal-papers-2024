module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonpil Kang, James F. Kelly, Anthony P.
   Austin, Francis X. Giraldo, "Multiscale Modeling Framework using Element-based Galerkin
   Methods for Moist Atmospheric Limited-Area Simulations", arXiv:2407.05927 (v1),
   https://arxiv.org/abs/2407.05927v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Implementation and Complexity Analysis for Spectral-Element MMF Simulations

This module formalizes under standard Lean axioms the distributed-memory parallel domain
partitioning and computational complexity analysis of the element-based Galerkin multiscale
modeling framework (MMF) compared against standard single-scale atmospheric simulations.

## Main declarations

* `Papers.arxiv_2407_05927.sspSimulatorCount`, `Papers.arxiv_2407_05927.mpiRankCount`:
  column SSP simulator count `N_{p,x} × N_{p,y}` and MPI rank count `N_r = N_{rx} × N_{ry}`.
* `Papers.arxiv_2407_05927.elemKernelFlops`, `Papers.arxiv_2407_05927.standardFlops`,
  `Papers.arxiv_2407_05927.mmfFlops`: per-element kernel cost `N_p^3 (816 N_p + 4635)` with
  `Θ(N_p^4)` growth, total FLOPs `F^S`, `F^M`, substitutions, and `F^M / F^S = 1/(R_t R_x R_z)+N_p`.
* `Papers.arxiv_2407_05927.standardBoundaryPoints`, `Papers.arxiv_2407_05927.mmfBoundaryPoints`,
  `Papers.arxiv_2407_05927.standardBytes`, `Papers.arxiv_2407_05927.mmfBytes`: lateral boundary
  node counts and MPI bytes `B^S`, `B^M` (`784 = 98 × 8` bytes per node per step), with `B^M ≤ B^S`
  and `B^M < B^S` whenever `1 < R_t R_z` or `1 < R_x`.
* `Papers.arxiv_2407_05927.arithmeticIntensity`,
  `Papers.arxiv_2407_05927.standardIntensityDisplay`,
  `Papers.arxiv_2407_05927.mmfIntensityDisplay`,
  `Papers.arxiv_2407_05927.standardArithmeticIntensity_lt_mmfArithmeticIntensity`: exact rational
  and 3-decimal isotropic arithmetic intensities, rounding bounds, amplification ratio
  `I^M / I^S = 2 (1 + R^2 N_p) / (1 + R)`, headline `I^S < I^M`, and 3D supercell verification.

## Source correspondence

Formalizes compiled sections of `arXiv:2407.05927v1`:

* `sections/Implementation.tex`:
  `sspSimulatorCount`, `mpiRankCount`.
* `sections/Complexity.tex`: `elemKernelFlops`,
  `isTheta_elemKernelFlops`, `standardFlopsDirect`, `mmfFlopsDirect`, `standardElemCount`,
  `mmfElemCount`, `standardStepCount`, `mmfStepCount`, `standardFlops`, `mmfFlops`,
  `standardFlopsDirect_eq_standardFlops`, `mmfFlopsDirect_eq_mmfFlops`,
  `mmfFlops_div_standardFlops`, `standardFlops_lt_mmfFlops`.
* `sections/Complexity.tex`: `standardBoundaryPoints`,
  `mmfBoundaryPoints`, `standardBytesDirect`, `mmfBytesDirect`, `standardBytes`, `mmfBytes`,
  `standardBytesDirect_eq_standardBytes`, `mmfBytesDirect_eq_mmfBytes`,
  `mmfBytes_le_standardBytes`, `mmfBytes_lt_standardBytes`.
* `sections/Complexity.tex`:
  `arithmeticIntensity`, `standardIntensityDisplay`, `mmfIntensityDisplay`,
  `standardArithmeticIntensity_isotropic_eq`, `mmfArithmeticIntensity_isotropic_eq`,
  `abs_leadCoeff_sub_display`, `abs_constCoeff_sub_display`, `display_factor_rel_error_lt`,
  `standardIntensityDisplay_rel_error_lt`, `mmfIntensityDisplay_rel_error_lt`,
  `mmfArithmeticIntensity_div_standard`, `mmfArithmeticIntensity_div_standard_sq`,
  `mmfIntensityDisplay_div_standard`, `mmfIntensityDisplay_div_standard_sq`,
  `standardArithmeticIntensity_lt_mmfArithmeticIntensity`,
  `standardIntensityDisplay_lt_mmfIntensityDisplay`.
* `sections/Supercell.tex` (`3D Supercell` benchmark):
  `supercell_mpiRankCount`, `supercell_flops_ratio`, `supercell_bytes_ratio`,
  `supercell_mmfBytes_lt_standardBytes`, `supercell_isotropic_standardIntensity`,
  `supercell_isotropic_mmfIntensity_R4`, `supercell_isotropic_intensity_ratio_R5`,
  `supercell_isotropic_headline`, `supercell_isotropic_standardIntensity_ne_display`,
  `supercell_isotropic_mmfIntensity_R4_ne_display`.

## Formalization Notes

In `sections/Complexity.tex` (`\label{eq:I}`, lines 86–92,
`arXiv:2407.05927v1`), literal `=` is written between `F^S / B^S` (resp. `F^M / B^M`) and the
3-decimal-rounded factor `0.520 N_p + 2.956` rather than `(816 / 1568) N_p + 4635 / 1568`. Both
exact rational and 3-decimal display formulas, `< 1 / 1000` relative error bounds, and concrete
non-equality witnesses (`supercell_isotropic_standardIntensity_ne_display`,
`supercell_isotropic_mmfIntensity_R4_ne_display`) are proved here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_05927

/-! ### Parallel Domain Partitioning -/

/-- Total number `N_{p,x} × N_{p,y}` of serial column-attached SSP simulators across an LSP grid. -/
def sspSimulatorCount (Npx Npy : ℕ) : ℕ := Npx * Npy
theorem sspSimulatorCount_def : sspSimulatorCount = fun Npx Npy ↦ Npx * Npy := by rfl
@[simp, grind =] theorem sspSimulatorCount_apply (Npx Npy : ℕ) :
    sspSimulatorCount Npx Npy = Npx * Npy := by rfl

/-- Positive horizontal grid point counts yield a positive SSP simulator count. -/
theorem sspSimulatorCount_pos {Npx Npy : ℕ} (hNpx : 0 < Npx) (hNpy : 0 < Npy) :
    0 < sspSimulatorCount Npx Npy := Nat.mul_pos hNpx hNpy

/-- Total number `N_r = N_{rx} × N_{ry}` of distributed-memory MPI ranks partitioning the domain. -/
def mpiRankCount (Nrx Nry : ℕ) : ℕ := Nrx * Nry
theorem mpiRankCount_def : mpiRankCount = fun Nrx Nry ↦ Nrx * Nry := by rfl
@[simp, grind =] theorem mpiRankCount_apply (Nrx Nry : ℕ) :
    mpiRankCount Nrx Nry = Nrx * Nry := by rfl

/-- Positive processor counts along both horizontal axes give a positive MPI rank count. -/
theorem mpiRankCount_pos {Nrx Nry : ℕ} (hNrx : 0 < Nrx) (hNry : 0 < Nry) :
    0 < mpiRankCount Nrx Nry := Nat.mul_pos hNrx hNry

/-- Real-cast expansion of `mpiRankCount` as `(Nrx : ℝ) * (Nry : ℝ)`. -/
theorem mpiRankCount_cast (Nrx Nry : ℕ) :
    (mpiRankCount Nrx Nry : ℝ) = (Nrx : ℝ) * (Nry : ℝ) := by simp [mpiRankCount]

/-! ### Floating-Point Operation Complexity -/

/-- Single-element per-step FLOP count `N_p^3 (816 N_p + 4635)` for a 3D spectral element. -/
def elemKernelFlops (Np : ℝ) : ℝ := Np ^ 3 * (816 * Np + 4635)
theorem elemKernelFlops_def : elemKernelFlops = fun Np ↦ Np ^ 3 * (816 * Np + 4635) := by rfl
@[simp, grind =] theorem elemKernelFlops_apply (Np : ℝ) :
    elemKernelFlops Np = Np ^ 3 * (816 * Np + 4635) := by rfl

/-- Nonnegativity of `elemKernelFlops` for `0 ≤ Np`. -/
theorem elemKernelFlops_nonneg {Np : ℝ} (hNp : 0 ≤ Np) : 0 ≤ elemKernelFlops Np := by
  unfold elemKernelFlops; positivity

/-- Strict positivity of `elemKernelFlops` for `0 < Np`. -/
theorem elemKernelFlops_pos {Np : ℝ} (hNp : 0 < Np) : 0 < elemKernelFlops Np := by
  unfold elemKernelFlops; positivity

/-- Strict monotonicity of `elemKernelFlops` on `[0, ∞)`. -/
theorem strictMonoOn_elemKernelFlops : StrictMonoOn elemKernelFlops (Set.Ici 0) := by
  intro a ha b _ hab
  have hpow3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by decide)
  have hpow4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by decide)
  unfold elemKernelFlops; linarith

/-- Quartic asymptotic growth `Θ(N_p^4)` of `elemKernelFlops` as `N_p → ∞` from gradient and
divergence kernels. -/
theorem isTheta_elemKernelFlops :
    Asymptotics.IsTheta Filter.atTop elemKernelFlops (fun Np : ℝ ↦ Np ^ 4) := by
  refine ⟨Asymptotics.IsBigO.of_bound 5451 ?_, Asymptotics.IsBigO.of_bound (1 / 816) ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun Np hNp ↦ ?_⟩
    have hNp0 : 0 ≤ Np := by linarith
    rw [Real.norm_of_nonneg (elemKernelFlops_nonneg hNp0), Real.norm_of_nonneg (by positivity),
      elemKernelFlops_apply]
    have hdiff : 0 ≤ 4635 * Np ^ 3 * (Np - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun Np hNp ↦ ?_⟩
    have hNp0 : 0 ≤ Np := by linarith
    have hpow3 : 0 ≤ Np ^ 3 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (elemKernelFlops_nonneg hNp0),
      elemKernelFlops_apply]
    linarith

/-- Total FLOPs `F^S = N_t^S N_e^S N_p^3 (816 N_p + 4635)` of a standard simulation. -/
def standardFlopsDirect (NtS NeS Np : ℝ) : ℝ := NtS * NeS * Np ^ 3 * (816 * Np + 4635)
theorem standardFlopsDirect_def :
    standardFlopsDirect = fun NtS NeS Np ↦ NtS * NeS * Np ^ 3 * (816 * Np + 4635) := by rfl
@[simp, grind =] theorem standardFlopsDirect_apply (NtS NeS Np : ℝ) :
    standardFlopsDirect NtS NeS Np = NtS * NeS * Np ^ 3 * (816 * Np + 4635) := by rfl

/-- Total FLOPs `F^M = N_t^M N_e^M (1 + R_t R_x R_z N_p) N_p^3 (816 N_p + 4635)` of an MMF run. -/
def mmfFlopsDirect (NtM NeM Rt Rx Rz Np : ℝ) : ℝ :=
  NtM * NeM * (1 + Rt * Rx * Rz * Np) * Np ^ 3 * (816 * Np + 4635)
theorem mmfFlopsDirect_def : mmfFlopsDirect =
    fun NtM NeM Rt Rx Rz Np ↦ NtM * NeM * (1 + Rt * Rx * Rz * Np) * Np ^ 3 * (816 * Np + 4635) :=
  by rfl
@[simp, grind =] theorem mmfFlopsDirect_apply (NtM NeM Rt Rx Rz Np : ℝ) :
    mmfFlopsDirect NtM NeM Rt Rx Rz Np =
      NtM * NeM * (1 + Rt * Rx * Rz * Np) * Np ^ 3 * (816 * Np + 4635) := by rfl

/-- Spectral element count `N_e^S = (L_x L_y L_z) / (N^3 Δx Δy Δz)` of a standard simulation. -/
noncomputable def standardElemCount (Lx Ly Lz N dx dy dz : ℝ) : ℝ :=
  (Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)
theorem standardElemCount_def :
    standardElemCount = fun Lx Ly Lz N dx dy dz ↦ (Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz) := by rfl
@[simp, grind =] theorem standardElemCount_apply (Lx Ly Lz N dx dy dz : ℝ) :
    standardElemCount Lx Ly Lz N dx dy dz = (Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz) := by rfl

/-- LSP spectral element count `N_e^M = (L_x L_y L_z) / (N^3 R_x R_z Δx Δy Δz)` of an MMF run. -/
noncomputable def mmfElemCount (Lx Ly Lz N Rx Rz dx dy dz : ℝ) : ℝ :=
  (Lx * Ly * Lz) / (N ^ 3 * Rx * Rz * dx * dy * dz)
theorem mmfElemCount_def : mmfElemCount =
    fun Lx Ly Lz N Rx Rz dx dy dz ↦ (Lx * Ly * Lz) / (N ^ 3 * Rx * Rz * dx * dy * dz) := by rfl
@[simp, grind =] theorem mmfElemCount_apply (Lx Ly Lz N Rx Rz dx dy dz : ℝ) :
    mmfElemCount Lx Ly Lz N Rx Rz dx dy dz = (Lx * Ly * Lz) / (N ^ 3 * Rx * Rz * dx * dy * dz) :=
  by rfl

/-- Time-step count `N_t^S = T / Δt` of a standard simulation over time horizon `T`. -/
noncomputable def standardStepCount (T dt : ℝ) : ℝ := T / dt
theorem standardStepCount_def : standardStepCount = fun T dt ↦ T / dt := by rfl
@[simp, grind =] theorem standardStepCount_apply (T dt : ℝ) :
    standardStepCount T dt = T / dt := by rfl

/-- LSP time-step count `N_t^M = T / (R_t Δt)` of an MMF simulation. -/
noncomputable def mmfStepCount (T Rt dt : ℝ) : ℝ := T / (Rt * dt)
theorem mmfStepCount_def : mmfStepCount = fun T Rt dt ↦ T / (Rt * dt) := by rfl
@[simp, grind =] theorem mmfStepCount_apply (T Rt dt : ℝ) :
    mmfStepCount T Rt dt = T / (Rt * dt) := by rfl

/-- Substituted total FLOPs `F^S` of a standard simulation in terms of mesh parameters. -/
noncomputable def standardFlops (T dt Lx Ly Lz N dx dy dz Np : ℝ) : ℝ :=
  (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) * Np ^ 3 * (816 * Np + 4635)
theorem standardFlops_def : standardFlops = fun T dt Lx Ly Lz N dx dy dz Np ↦
    (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) * Np ^ 3 * (816 * Np + 4635) := by rfl
@[simp, grind =] theorem standardFlops_apply (T dt Lx Ly Lz N dx dy dz Np : ℝ) :
    standardFlops T dt Lx Ly Lz N dx dy dz Np =
      (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) * Np ^ 3 * (816 * Np + 4635) := by rfl

/-- Substituted total FLOPs `F^M` of an MMF simulation in terms of mesh and refinement ratios. -/
noncomputable def mmfFlops (T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ) : ℝ :=
  (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) *
    (1 / (Rt * Rx * Rz) + Np) * Np ^ 3 * (816 * Np + 4635)
theorem mmfFlops_def : mmfFlops = fun T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np ↦
    (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) *
      (1 / (Rt * Rx * Rz) + Np) * Np ^ 3 * (816 * Np + 4635) := by rfl
@[simp, grind =] theorem mmfFlops_apply (T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ) :
    mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np =
      (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) *
        (1 / (Rt * Rx * Rz) + Np) * Np ^ 3 * (816 * Np + 4635) := by rfl

/-- Substituting `standardStepCount` and `standardElemCount` into `standardFlopsDirect`. -/
theorem standardFlopsDirect_eq_standardFlops (T dt Lx Ly Lz N dx dy dz Np : ℝ) :
    standardFlopsDirect (standardStepCount T dt) (standardElemCount Lx Ly Lz N dx dy dz) Np =
      standardFlops T dt Lx Ly Lz N dx dy dz Np := by rfl

/-- Substituting `mmfStepCount` and `mmfElemCount` into `mmfFlopsDirect` (`Rt, Rx, Rz ≠ 0`). -/
theorem mmfFlopsDirect_eq_mmfFlops {Rt Rx Rz : ℝ} (hRt : Rt ≠ 0) (hRx : Rx ≠ 0) (hRz : Rz ≠ 0)
    (T dt Lx Ly Lz N dx dy dz Np : ℝ) :
    mmfFlopsDirect (mmfStepCount T Rt dt) (mmfElemCount Lx Ly Lz N Rx Rz dx dy dz) Rt Rx Rz Np =
      mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np := by
  have hR : Rt * Rx * Rz ≠ 0 := mul_ne_zero (mul_ne_zero hRt hRx) hRz
  have hfac : (Rt * Rx * Rz)⁻¹ * (1 + Rt * Rx * Rz * Np) = 1 / (Rt * Rx * Rz) + Np := by
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hR, one_mul, one_div]
  calc
    mmfFlopsDirect (mmfStepCount T Rt dt) (mmfElemCount Lx Ly Lz N Rx Rz dx dy dz) Rt Rx Rz Np =
        (T / dt) * ((Lx * Ly * Lz) / (N ^ 3 * dx * dy * dz)) *
          ((Rt * Rx * Rz)⁻¹ * (1 + Rt * Rx * Rz * Np)) * Np ^ 3 * (816 * Np + 4635) := by
      simp only [mmfFlopsDirect_apply, mmfStepCount_apply, mmfElemCount_apply, div_eq_mul_inv,
        mul_inv]; ring
    _ = mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np := by rw [hfac, mmfFlops_apply]

private lemma mmfFlops_eq_mul_standardFlops (T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ) :
    mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np =
      (1 / (Rt * Rx * Rz) + Np) * standardFlops T dt Lx Ly Lz N dx dy dz Np := by
  simp only [mmfFlops_apply, standardFlops_apply]; ring

/-- Strict positivity of `standardFlops` for positive parameters. -/
theorem standardFlops_pos {T dt Lx Ly Lz N dx dy dz Np : ℝ} (hT : 0 < T) (hdt : 0 < dt)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdy : 0 < dy)
    (hdz : 0 < dz) (hNp : 0 < Np) :
    0 < standardFlops T dt Lx Ly Lz N dx dy dz Np := by unfold standardFlops; positivity

/-- Strict positivity of `mmfFlops` for positive parameters. -/
theorem mmfFlops_pos {T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ} (hT : 0 < T) (hdt : 0 < dt)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdy : 0 < dy)
    (hdz : 0 < dz) (hRt : 0 < Rt) (hRx : 0 < Rx) (hRz : 0 < Rz) (hNp : 0 < Np) :
    0 < mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np := by unfold mmfFlops; positivity

/-- Exact FLOP ratio `F^M / F^S = 1 / (R_t R_x R_z) + N_p` for positive simulation parameters. -/
theorem mmfFlops_div_standardFlops {T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdy : 0 < dy) (hdz : 0 < dz) (hRt : 0 < Rt) (hRx : 0 < Rx) (hRz : 0 < Rz) (hNp : 0 < Np) :
    mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np / standardFlops T dt Lx Ly Lz N dx dy dz Np =
      1 / (Rt * Rx * Rz) + Np := by
  simp only [mmfFlops_apply, standardFlops_apply]; field_simp

/-- Strict FLOP increase `F^S < F^M` for positive parameters and `1 ≤ Np`. -/
theorem standardFlops_lt_mmfFlops {T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdy : 0 < dy) (hdz : 0 < dz) (hRt : 0 < Rt) (hRx : 0 < Rx) (hRz : 0 < Rz) (hNp : 1 ≤ Np) :
    standardFlops T dt Lx Ly Lz N dx dy dz Np < mmfFlops T dt Lx Ly Lz N dx dy dz Rt Rx Rz Np := by
  have hNp0 : 0 < Np := by linarith
  have hinv : 0 < 1 / (Rt * Rx * Rz) := by positivity
  rw [mmfFlops_eq_mul_standardFlops]
  exact lt_mul_of_one_lt_left (standardFlops_pos hT hdt hLx hLy hLz hN hdx hdy hdz hNp0)
    (by linarith)

/-! ### Distributed-Memory MPI Communication Complexity -/

/-- Lateral partition boundary node count `N_{p,Γ}^S` per MPI rank in a standard simulation. -/
noncomputable def standardBoundaryPoints (Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) : ℝ :=
  2 * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2
theorem standardBoundaryPoints_def : standardBoundaryPoints = fun Lx Ly Lz Nrx Nry N dx dy dz Np ↦
    2 * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl
@[simp, grind =] theorem standardBoundaryPoints_apply (Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) :
    standardBoundaryPoints Lx Ly Lz Nrx Nry N dx dy dz Np =
      2 * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl

/-- Lateral partition boundary node count `N_{p,Γ}^M` per MPI rank in an MMF simulation. -/
noncomputable def mmfBoundaryPoints (Lx Ly Lz Rx Rz Nrx Nry N dx dy dz Np : ℝ) : ℝ :=
  2 * (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (Rz * N * dz)) * Np ^ 2
theorem mmfBoundaryPoints_def : mmfBoundaryPoints = fun Lx Ly Lz Rx Rz Nrx Nry N dx dy dz Np ↦
    2 * (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (Rz * N * dz)) * Np ^ 2 := by rfl
@[simp, grind =] theorem mmfBoundaryPoints_apply (Lx Ly Lz Rx Rz Nrx Nry N dx dy dz Np : ℝ) :
    mmfBoundaryPoints Lx Ly Lz Rx Rz Nrx Nry N dx dy dz Np =
      2 * (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (Rz * N * dz)) * Np ^ 2 := by rfl

/-- Total MPI communication bytes `B^S = N_t^S N_r (784 N_{p,Γ}^S)` (`784 = 98 × 8` bytes). -/
def standardBytesDirect (NtS Nr NpGammaS : ℝ) : ℝ := NtS * Nr * (784 * NpGammaS)
theorem standardBytesDirect_def :
    standardBytesDirect = fun NtS Nr NpGammaS ↦ NtS * Nr * (784 * NpGammaS) := by rfl
@[simp, grind =] theorem standardBytesDirect_apply (NtS Nr NpGammaS : ℝ) :
    standardBytesDirect NtS Nr NpGammaS = NtS * Nr * (784 * NpGammaS) := by rfl

/-- Total MPI communication bytes `B^M = N_t^M N_r (784 N_{p,Γ}^M)` for an MMF simulation. -/
def mmfBytesDirect (NtM Nr NpGammaM : ℝ) : ℝ := NtM * Nr * (784 * NpGammaM)
theorem mmfBytesDirect_def :
    mmfBytesDirect = fun NtM Nr NpGammaM ↦ NtM * Nr * (784 * NpGammaM) := by rfl
@[simp, grind =] theorem mmfBytesDirect_apply (NtM Nr NpGammaM : ℝ) :
    mmfBytesDirect NtM Nr NpGammaM = NtM * Nr * (784 * NpGammaM) := by rfl

/-- Substituted total MPI communication bytes `B^S` of a standard simulation (`1568 = 784 × 2`). -/
noncomputable def standardBytes (Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) : ℝ :=
  1568 * Nr * (T / dt) * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2
theorem standardBytes_def : standardBytes = fun Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np ↦
    1568 * Nr * (T / dt) *
      (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl
@[simp, grind =] theorem standardBytes_apply (Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) :
    standardBytes Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np =
      1568 * Nr * (T / dt) *
        (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl

/-- Substituted total MPI communication bytes `B^M` of an MMF simulation. -/
noncomputable def mmfBytes (Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) : ℝ :=
  (1568 * Nr / (Rt * Rz)) * (T / dt) *
    (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2
theorem mmfBytes_def : mmfBytes = fun Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np ↦
    (1568 * Nr / (Rt * Rz)) * (T / dt) *
      (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl
@[simp, grind =] theorem mmfBytes_apply (Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) :
    mmfBytes Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np =
      (1568 * Nr / (Rt * Rz)) * (T / dt) *
        (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) * (Lz / (N * dz)) * Np ^ 2 := by rfl

/-- Substituting `standardStepCount` and `standardBoundaryPoints` into `standardBytesDirect`. -/
theorem standardBytesDirect_eq_standardBytes (Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) :
    standardBytesDirect (standardStepCount T dt) Nr
        (standardBoundaryPoints Lx Ly Lz Nrx Nry N dx dy dz Np) =
      standardBytes Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by
  simp only [standardBytesDirect_apply, standardStepCount_apply, standardBoundaryPoints_apply,
    standardBytes_apply]; ring

/-- Substituting `mmfStepCount` and `mmfBoundaryPoints` into `mmfBytesDirect` (`Rt, Rz ≠ 0`). -/
theorem mmfBytesDirect_eq_mmfBytes {Rt Rz : ℝ} (hRt : Rt ≠ 0) (hRz : Rz ≠ 0)
    (Nr Rx T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ) :
    mmfBytesDirect (mmfStepCount T Rt dt) Nr
        (mmfBoundaryPoints Lx Ly Lz Rx Rz Nrx Nry N dx dy dz Np) =
      mmfBytes Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by
  simp only [mmfBytesDirect_apply, mmfStepCount_apply, mmfBoundaryPoints_apply, mmfBytes_apply]
  field_simp; ring

/-- Strict positivity of `standardBytes` for positive simulation parameters. -/
theorem standardBytes_pos {Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ} (hNr : 0 < Nr)
    (hT : 0 < T) (hdt : 0 < dt) (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hNrx : 0 < Nrx)
    (hNry : 0 < Nry) (hN : 0 < N) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (hNp : 0 < Np) :
    0 < standardBytes Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by unfold standardBytes; positivity

/-- Strict positivity of `mmfBytes` for positive simulation parameters. -/
theorem mmfBytes_pos {Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ} (hNr : 0 < Nr)
    (hRt : 0 < Rt) (hRx : 0 < Rx) (hRz : 0 < Rz) (hT : 0 < T) (hdt : 0 < dt) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hLz : 0 < Lz) (hNrx : 0 < Nrx) (hNry : 0 < Nry) (hN : 0 < N) (hdx : 0 < dx)
    (hdy : 0 < dy) (hdz : 0 < dz) (hNp : 0 < Np) :
    0 < mmfBytes Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by unfold mmfBytes; positivity

/-- Communication monotonicity `B^M ≤ B^S` for `1 ≤ Rt`, `1 ≤ Rx`, `1 ≤ Rz` and positive
parameters. -/
theorem mmfBytes_le_standardBytes {Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ}
    (hNr : 0 < Nr) (hRt : 1 ≤ Rt) (hRx : 1 ≤ Rx) (hRz : 1 ≤ Rz) (hT : 0 < T) (hdt : 0 < dt)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hNrx : 0 < Nrx) (hNry : 0 < Nry) (hN : 0 < N)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (hNp : 0 < Np) :
    mmfBytes Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np ≤
      standardBytes Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by
  have hRtRz : 1 ≤ Rt * Rz := one_le_mul_of_one_le_of_one_le hRt hRz
  have hdenx_pos : 0 < Nrx * N * dx := by positivity
  have hdenx : Nrx * N * dx ≤ Rx * Nrx * N * dx := by nlinarith
  have htermx := div_le_div_of_nonneg_left hLx.le hdenx_pos hdenx
  have hprod : (1568 * Nr / (Rt * Rz)) * (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) ≤
      (1568 * Nr) * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) :=
    mul_le_mul (div_le_self (by positivity) hRtRz) (by linarith) (by positivity) (by positivity)
  have h := mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ (T / dt) * (Lz / (N * dz)) * Np ^ 2 by positivity)
  simp only [mmfBytes_apply, standardBytes_apply]; linarith

/-- Strict MPI communication reduction `B^M < B^S` whenever `1 ≤ Rt`, `1 ≤ Rx`, `1 ≤ Rz` and
`1 < Rt * Rz` or `1 < Rx`. -/
theorem mmfBytes_lt_standardBytes {Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np : ℝ}
    (hNr : 0 < Nr) (hRt : 1 ≤ Rt) (hRx : 1 ≤ Rx) (hRz : 1 ≤ Rz) (href : 1 < Rt * Rz ∨ 1 < Rx)
    (hT : 0 < T) (hdt : 0 < dt) (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hNrx : 0 < Nrx)
    (hNry : 0 < Nry) (hN : 0 < N) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (hNp : 0 < Np) :
    mmfBytes Nr Rt Rx Rz T dt Lx Ly Lz Nrx Nry N dx dy dz Np <
      standardBytes Nr T dt Lx Ly Lz Nrx Nry N dx dy dz Np := by
  have hRtRz : 1 ≤ Rt * Rz := one_le_mul_of_one_le_of_one_le hRt hRz
  have hdenx_pos : 0 < Nrx * N * dx := by positivity
  have hdenx : Nrx * N * dx ≤ Rx * Nrx * N * dx := by nlinarith
  have hsum0 : 0 < Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy) := by positivity
  have hprod : (1568 * Nr / (Rt * Rz)) * (Lx / (Rx * Nrx * N * dx) + Ly / (Nry * N * dy)) <
      (1568 * Nr) * (Lx / (Nrx * N * dx) + Ly / (Nry * N * dy)) := by
    rcases href with hRtRz_lt | hRx_lt
    · have htermx := div_le_div_of_nonneg_left hLx.le hdenx_pos hdenx
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (div_lt_self (by positivity) hRtRz_lt) hsum0)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · have hdenx_lt : Nrx * N * dx < Rx * Nrx * N * dx := by nlinarith
      have htermx_lt := div_lt_div_of_pos_left hLx hdenx_pos hdenx_lt
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hRtRz) hsum0.le)
        (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  have h := mul_lt_mul_of_pos_right hprod
    (show 0 < (T / dt) * (Lz / (N * dz)) * Np ^ 2 by positivity)
  simp only [mmfBytes_apply, standardBytes_apply]; linarith

/-! ### Arithmetic Intensity and Amplification Analysis -/

/-- Arithmetic intensity `I = F / B` (FLOPs per byte of distributed-memory MPI communication). -/
noncomputable def arithmeticIntensity (F B : ℝ) : ℝ := F / B
theorem arithmeticIntensity_def : arithmeticIntensity = fun F B ↦ F / B := by rfl
@[simp, grind =] theorem arithmeticIntensity_apply (F B : ℝ) :
    arithmeticIntensity F B = F / B := by rfl

/-- Three-decimal-rounded isotropic arithmetic intensity display formula for the standard run. -/
noncomputable def standardIntensityDisplay (Nrx N dx L Np : ℝ) : ℝ :=
  (1 / (2 * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956)
theorem standardIntensityDisplay_def : standardIntensityDisplay =
    fun Nrx N dx L Np ↦ (1 / (2 * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956) := by rfl
@[simp, grind =] theorem standardIntensityDisplay_apply (Nrx N dx L Np : ℝ) :
    standardIntensityDisplay Nrx N dx L Np =
      (1 / (2 * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956) := by rfl

/-- Three-decimal-rounded isotropic arithmetic intensity display formula for the MMF run. -/
noncomputable def mmfIntensityDisplay (R Nrx N dx L Np : ℝ) : ℝ :=
  ((1 / R + R * Np) / ((1 / R + 1) * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956)
theorem mmfIntensityDisplay_def : mmfIntensityDisplay = fun R Nrx N dx L Np ↦
    ((1 / R + R * Np) / ((1 / R + 1) * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956) :=
  by rfl
@[simp, grind =] theorem mmfIntensityDisplay_apply (R Nrx N dx L Np : ℝ) :
    mmfIntensityDisplay R Nrx N dx L Np =
      ((1 / R + R * Np) / ((1 / R + 1) * (Nrx * N * dx / L))) * Np * ((0.520 : ℝ) * Np + 2.956) :=
  by rfl

/-- Exact closed-form isotropic arithmetic intensity of the standard simulation (`N_{rx} = N_{ry}`,
`N_r = N_{rx}^2`, `L_x = L_y = L`, `Δx = Δy`, with `816 / 1568 = 51 / 98` and `4635 / 1568`). -/
theorem standardArithmeticIntensity_isotropic_eq {T dt L Lz N dx dz Nrx Np : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) :
    arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
        (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) =
      (1 / (2 * (Nrx * N * dx / L))) * Np * ((816 / 1568 : ℝ) * Np + 4635 / 1568) := by
  have := hT.ne'; have := hdt.ne'; have := hL.ne'; have := hLz.ne'
  have := hN.ne'; have := hdx.ne'; have := hdz.ne'; have := hNrx.ne'; have := hNp.ne'
  simp only [arithmeticIntensity_apply, standardFlops_apply, standardBytes_apply]; field_simp; ring

/-- Exact closed-form isotropic arithmetic intensity of the MMF simulation (`N_{rx} = N_{ry}`,
`N_r = N_{rx}^2`, `L_x = L_y = L`, `Δx = Δy`, `R_x = R_t = R`, `R_z = 1`). -/
theorem mmfArithmeticIntensity_isotropic_eq {T dt L Lz N dx dz Nrx Np R : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) (hR : 0 < R) :
    arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) =
      ((1 / R + R * Np) / ((1 / R + 1) * (Nrx * N * dx / L))) *
        Np * ((816 / 1568 : ℝ) * Np + 4635 / 1568) := by
  have := hT.ne'; have := hdt.ne'; have := hL.ne'; have := hLz.ne'; have := hN.ne'
  have := hdx.ne'; have := hdz.ne'; have := hNrx.ne'; have := hNp.ne'; have := hR.ne'
  have hR1 : 1 + R ≠ 0 := by positivity
  simp only [arithmeticIntensity_apply, mmfFlops_apply, mmfBytes_apply]; field_simp

/-- Exact absolute rounding error `|(816 / 1568) - 0.520| = 1 / 2450` (`816 / 1568 = 51 / 98`). -/
theorem abs_leadCoeff_sub_display : |(816 / 1568 : ℝ) - 0.520| = 1 / 2450 := by norm_num

/-- Exact absolute rounding error `|(4635 / 1568) - 2.956| = 1 / 196000`. -/
theorem abs_constCoeff_sub_display : |(4635 / 1568 : ℝ) - 2.956| = 1 / 196000 := by norm_num

/-- For `0 ≤ Np`, `0.520 Np + 2.956` has relative error `< 1 / 1000` from the exact factor. -/
theorem display_factor_rel_error_lt {Np : ℝ} (hNp : 0 ≤ Np) :
    |((816 / 1568 : ℝ) * Np + 4635 / 1568) - ((0.520 : ℝ) * Np + 2.956)| /
        ((816 / 1568 : ℝ) * Np + 4635 / 1568) < 1 / 1000 := by
  rw [div_lt_iff₀ (by positivity), abs_lt]; constructor <;> linarith

/-- Relative rounding error of `standardIntensityDisplay` is strictly below `1 / 1000`. -/
theorem standardIntensityDisplay_rel_error_lt {T dt L Lz N dx dz Nrx Np : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) :
    |arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
          (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) -
        standardIntensityDisplay Nrx N dx L Np| /
      arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
        (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) < 1 / 1000 := by
  rw [standardArithmeticIntensity_isotropic_eq hT hdt hL hLz hN hdx hdz hNrx hNp,
    standardIntensityDisplay_apply, ← mul_sub]
  have hpref : 0 < (1 / (2 * (Nrx * N * dx / L))) * Np := by positivity
  rw [abs_mul, abs_of_pos hpref, mul_div_mul_left _ _ hpref.ne']
  exact display_factor_rel_error_lt hNp.le

/-- Relative rounding error of `mmfIntensityDisplay` is strictly below `1 / 1000`. -/
theorem mmfIntensityDisplay_rel_error_lt {T dt L Lz N dx dz Nrx Np R : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) (hR : 0 < R) :
    |arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
          (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) -
        mmfIntensityDisplay R Nrx N dx L Np| /
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) < 1 / 1000 := by
  rw [mmfArithmeticIntensity_isotropic_eq hT hdt hL hLz hN hdx hdz hNrx hNp hR,
    mmfIntensityDisplay_apply, ← mul_sub]
  have hpref : 0 < ((1 / R + R * Np) / ((1 / R + 1) * (Nrx * N * dx / L))) * Np := by positivity
  rw [abs_mul, abs_of_pos hpref, mul_div_mul_left _ _ hpref.ne']
  exact display_factor_rel_error_lt hNp.le

/-- Exact isotropic amplification factor `I^M / I^S = 2 (1 / R + R N_p) / (1 / R + 1)`. -/
theorem mmfArithmeticIntensity_div_standard {T dt L Lz N dx dz Nrx Np R : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) (hR : 0 < R) :
    arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) /
      arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
        (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) =
      2 * (1 / R + R * Np) / (1 / R + 1) := by
  rw [mmfArithmeticIntensity_isotropic_eq hT hdt hL hLz hN hdx hdz hNrx hNp hR,
    standardArithmeticIntensity_isotropic_eq hT hdt hL hLz hN hdx hdz hNrx hNp]
  have := hL.ne'; have := hN.ne'; have := hdx.ne'; have := hNrx.ne'; have := hNp.ne'
  have hR1 : 1 / R + 1 ≠ 0 := by positivity
  have hkern : (816 / 1568 : ℝ) * Np + 4635 / 1568 ≠ 0 := by positivity
  field_simp

/-- Polynomial form `I^M / I^S = 2 (1 + R^2 N_p) / (1 + R)` of the amplification factor. -/
theorem mmfArithmeticIntensity_div_standard_sq {T dt L Lz N dx dz Nrx Np R : ℝ} (hT : 0 < T)
    (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx) (hdz : 0 < dz)
    (hNrx : 0 < Nrx) (hNp : 0 < Np) (hR : 0 < R) :
    arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) /
      arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
        (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) =
      2 * (1 + R ^ 2 * Np) / (1 + R) := by
  rw [mmfArithmeticIntensity_div_standard hT hdt hL hLz hN hdx hdz hNrx hNp hR]
  have := hR.ne'; have hR1 : 1 + R ≠ 0 := by positivity
  field_simp

/-- The 3-decimal display formulas share the ratio `2 (1 / R + R N_p) / (1 / R + 1)`. -/
theorem mmfIntensityDisplay_div_standard {R Nrx N dx L Np : ℝ} (hR : 0 < R) (hNrx : 0 < Nrx)
    (hN : 0 < N) (hdx : 0 < dx) (hL : 0 < L) (hNp : 0 < Np) :
    mmfIntensityDisplay R Nrx N dx L Np / standardIntensityDisplay Nrx N dx L Np =
      2 * (1 / R + R * Np) / (1 / R + 1) := by
  simp only [mmfIntensityDisplay_apply, standardIntensityDisplay_apply]
  have := hL.ne'; have := hN.ne'; have := hdx.ne'; have := hNrx.ne'; have := hNp.ne'
  have hR1 : 1 / R + 1 ≠ 0 := by positivity
  have hkern : (0.520 : ℝ) * Np + 2.956 ≠ 0 := by positivity
  field_simp

/-- Polynomial ratio `2 (1 + R^2 N_p) / (1 + R)` for the 3-decimal display formulas. -/
theorem mmfIntensityDisplay_div_standard_sq {R Nrx N dx L Np : ℝ} (hR : 0 < R) (hNrx : 0 < Nrx)
    (hN : 0 < N) (hdx : 0 < dx) (hL : 0 < L) (hNp : 0 < Np) :
    mmfIntensityDisplay R Nrx N dx L Np / standardIntensityDisplay Nrx N dx L Np =
      2 * (1 + R ^ 2 * Np) / (1 + R) := by
  rw [mmfIntensityDisplay_div_standard hR hNrx hN hdx hL hNp]
  have := hR.ne'; have hR1 : 1 + R ≠ 0 := by positivity
  field_simp

private lemma standardArithmeticIntensity_isotropic_pos {T dt L Lz N dx dz Nrx Np : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 0 < Np) :
    0 < arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
      (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  rw [standardArithmeticIntensity_isotropic_eq hT hdt hL hLz hN hdx hdz hNrx hNp]; positivity

/-- For all `1 ≤ R` and `1 ≤ Np` with positive isotropic parameters, `(1 + R N_p) I^S ≤ I^M`. -/
theorem one_add_mul_standardIntensity_le_mmfIntensity {T dt L Lz N dx dz Nrx Np R : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 1 ≤ Np) (hR : 1 ≤ R) :
    (1 + R * Np) * arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
          (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) ≤
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  have hNp0 : 0 < Np := by linarith
  have hIS := standardArithmeticIntensity_isotropic_pos hT hdt hL hLz hN hdx hdz hNrx hNp0
  rw [← le_div_iff₀ hIS,
    mmfArithmeticIntensity_div_standard_sq hT hdt hL hLz hN hdx hdz hNrx hNp0 (by linarith),
    le_div_iff₀ (by positivity)]
  have hRNp : 1 ≤ R * Np := one_le_mul_of_one_le_of_one_le hR hNp
  have hnonneg : 0 ≤ (R - 1) * (R * Np - 1) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Strict quantitative amplification `(1 + R N_p) I^S < I^M` whenever `1 < R` and `1 ≤ Np`. -/
theorem one_add_mul_standardIntensity_lt_mmfIntensity {T dt L Lz N dx dz Nrx Np R : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 1 ≤ Np) (hR : 1 < R) :
    (1 + R * Np) * arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
          (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) <
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  have hNp0 : 0 < Np := by linarith
  have hIS := standardArithmeticIntensity_isotropic_pos hT hdt hL hLz hN hdx hdz hNrx hNp0
  rw [← lt_div_iff₀ hIS,
    mmfArithmeticIntensity_div_standard_sq hT hdt hL hLz hN hdx hdz hNrx hNp0 (by linarith),
    lt_div_iff₀ (by positivity)]
  have hRNp : 1 < R * Np := by nlinarith
  have hpos : 0 < (R - 1) * (R * Np - 1) := mul_pos (by linarith) (by linarith)
  linarith

/-- Quantitative doubling bound `2 I^S ≤ I^M` for all `1 ≤ R` and `1 ≤ Np`. -/
theorem two_mul_standardIntensity_le_mmfIntensity {T dt L Lz N dx dz Nrx Np R : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 1 ≤ Np) (hR : 1 ≤ R) :
    2 * arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
          (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) ≤
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  have hNp0 : 0 < Np := by linarith
  have hIS := standardArithmeticIntensity_isotropic_pos hT hdt hL hLz hN hdx hdz hNrx hNp0
  have hRNp : 1 ≤ R * Np := one_le_mul_of_one_le_of_one_le hR hNp
  have hle := one_add_mul_standardIntensity_le_mmfIntensity hT hdt hL hLz hN hdx hdz hNrx hNp hR
  nlinarith

/-- Strict quantitative bound `(R N_p) I^S < I^M` for all `1 ≤ R` and `0 < Np`. -/
theorem mul_standardIntensity_lt_mmfIntensity {T dt L Lz N dx dz Nrx Np R : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 0 < Np) (hR : 1 ≤ R) :
    (R * Np) * arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
          (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) <
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  have hR0 : 0 < R := by linarith
  have hIS := standardArithmeticIntensity_isotropic_pos hT hdt hL hLz hN hdx hdz hNrx hNp
  rw [← lt_div_iff₀ hIS,
    mmfArithmeticIntensity_div_standard_sq hT hdt hL hLz hN hdx hdz hNrx hNp hR0,
    lt_div_iff₀ (by positivity)]
  have hnonneg : 0 ≤ R * Np * (R - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- Headline arithmetic-intensity theorem: under isotropic partitioning and refinement (`1 ≤ R` and
`1 ≤ Np`) with positive domain, mesh, and time parameters, `I^S < I^M`. -/
theorem standardArithmeticIntensity_lt_mmfArithmeticIntensity {T dt L Lz N dx dz Nrx Np R : ℝ}
    (hT : 0 < T) (hdt : 0 < dt) (hL : 0 < L) (hLz : 0 < Lz) (hN : 0 < N) (hdx : 0 < dx)
    (hdz : 0 < dz) (hNrx : 0 < Nrx) (hNp : 1 ≤ Np) (hR : 1 ≤ R) :
    arithmeticIntensity (standardFlops T dt L L Lz N dx dx dz Np)
        (standardBytes (Nrx * Nrx) T dt L L Lz Nrx Nrx N dx dx dz Np) <
      arithmeticIntensity (mmfFlops T dt L L Lz N dx dx dz R R 1 Np)
        (mmfBytes (Nrx * Nrx) R R 1 T dt L L Lz Nrx Nrx N dx dx dz Np) := by
  have hNp0 : 0 < Np := by linarith
  have hIS := standardArithmeticIntensity_isotropic_pos hT hdt hL hLz hN hdx hdz hNrx hNp0
  have h2 := two_mul_standardIntensity_le_mmfIntensity hT hdt hL hLz hN hdx hdz hNrx hNp hR
  linarith

/-- Headline inequality for the 3-decimal isotropic arithmetic intensity display formulas:
`standardIntensityDisplay < mmfIntensityDisplay` for all `1 ≤ R` and `1 ≤ Np`. -/
theorem standardIntensityDisplay_lt_mmfIntensityDisplay {R Nrx N dx L Np : ℝ} (hR : 1 ≤ R)
    (hNrx : 0 < Nrx) (hN : 0 < N) (hdx : 0 < dx) (hL : 0 < L) (hNp : 1 ≤ Np) :
    standardIntensityDisplay Nrx N dx L Np < mmfIntensityDisplay R Nrx N dx L Np := by
  have hR0 : 0 < R := by linarith
  have hNp0 : 0 < Np := by linarith
  have hIS : 0 < standardIntensityDisplay Nrx N dx L Np := by
    unfold standardIntensityDisplay; positivity
  rw [← one_lt_div hIS, mmfIntensityDisplay_div_standard_sq hR0 hNrx hN hdx hL hNp0,
    one_lt_div (by positivity)]
  have hRNp : 1 ≤ R * Np := one_le_mul_of_one_le_of_one_le hR hNp
  nlinarith

/-! ### Concrete 3D Supercell Spectral-Element Benchmark Verification -/

/-- The `18 × 12` horizontal MPI rank decomposition of the 3D supercell LSP domain uses `216`
distributed-memory cores. -/
theorem supercell_mpiRankCount : mpiRankCount 18 12 = 216 := by norm_num

/-- On the 3D supercell benchmark (`Lx = 150000`, `Ly = 100000`, `Lz = 24000`, `N = 4`, `Np = 5`,
fine spacing `500` m, `T = 9600` s, `dt = 0.5` s, `Rt = 4`, `Rx = 5`, `Rz = 1`), the FLOP ratio is
`101 / 20 = 5.05`. -/
theorem supercell_flops_ratio :
    mmfFlops 9600 0.5 150000 100000 24000 4 500 500 500 4 5 1 5 /
      standardFlops 9600 0.5 150000 100000 24000 4 500 500 500 5 = 101 / 20 := by
  rw [mmfFlops_div_standardFlops (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- On the 216-rank (`18 × 12`) 3D supercell benchmark (`Rt = 4`, `Rx = 5`, `Rz = 1`), the MPI
byte ratio is `3 / 20 = 0.15` (85% byte reduction). -/
theorem supercell_bytes_ratio :
    mmfBytes 216 4 5 1 9600 0.5 150000 100000 24000 18 12 4 500 500 500 5 /
      standardBytes 216 9600 0.5 150000 100000 24000 18 12 4 500 500 500 5 = 3 / 20 := by
  simp only [mmfBytes_apply, standardBytes_apply]; norm_num

/-- Strict MPI communication reduction on the 216-rank 3D supercell benchmark. -/
theorem supercell_mmfBytes_lt_standardBytes :
    mmfBytes 216 4 5 1 9600 0.5 150000 100000 24000 18 12 4 500 500 500 5 <
      standardBytes 216 9600 0.5 150000 100000 24000 18 12 4 500 500 500 5 :=
  mmfBytes_lt_standardBytes (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Exact rational standard arithmetic intensity `155625 / 896` FLOPs/byte (`≈ 173.69`) on the
isotropic supercell-scale configuration (`N = 4`, `Np = 5`, `L = 150000`, `Lz = 24000`,
`dx = dz = 500`, `T = 9600`, `dt = 0.5`, `Nrx = 6`). -/
theorem supercell_isotropic_standardIntensity :
    arithmeticIntensity (standardFlops 9600 0.5 150000 150000 24000 4 500 500 500 5)
      (standardBytes (6 * 6) 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) = 155625 / 896 := by
  rw [standardArithmeticIntensity_isotropic_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Exact rational MMF arithmetic intensity `2521125 / 448` FLOPs/byte (`≈ 5627.51`, `32.4×` over
standard) on the isotropic supercell-scale configuration at `R = 4`. -/
theorem supercell_isotropic_mmfIntensity_R4 :
    arithmeticIntensity (mmfFlops 9600 0.5 150000 150000 24000 4 500 500 500 4 4 1 5)
      (mmfBytes (6 * 6) 4 4 1 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) =
      2521125 / 448 := by
  rw [mmfArithmeticIntensity_isotropic_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- On the isotropic supercell-scale configuration at `R = 5` and `Np = 5`, the MMF arithmetic
intensity is `42` times the standard arithmetic intensity. -/
theorem supercell_isotropic_intensity_ratio_R5 :
    arithmeticIntensity (mmfFlops 9600 0.5 150000 150000 24000 4 500 500 500 5 5 1 5)
        (mmfBytes (6 * 6) 5 5 1 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) /
      arithmeticIntensity (standardFlops 9600 0.5 150000 150000 24000 4 500 500 500 5)
        (standardBytes (6 * 6) 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) = 42 := by
  rw [mmfArithmeticIntensity_div_standard_sq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]; norm_num

/-- Concrete instantiation of `I^S < 21 I^S < I^M` on the isotropic 3D supercell spectral-element
parameters at `R = 4`, `Np = 5`. -/
theorem supercell_isotropic_headline :
    arithmeticIntensity (standardFlops 9600 0.5 150000 150000 24000 4 500 500 500 5)
        (standardBytes (6 * 6) 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) <
      arithmeticIntensity (mmfFlops 9600 0.5 150000 150000 24000 4 500 500 500 4 4 1 5)
        (mmfBytes (6 * 6) 4 4 1 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) ∧
    (1 + 4 * 5 : ℝ) *
        arithmeticIntensity (standardFlops 9600 0.5 150000 150000 24000 4 500 500 500 5)
          (standardBytes (6 * 6) 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) <
      arithmeticIntensity (mmfFlops 9600 0.5 150000 150000 24000 4 500 500 500 4 4 1 5)
        (mmfBytes (6 * 6) 4 4 1 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) :=
  ⟨standardArithmeticIntensity_lt_mmfArithmeticIntensity (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    one_add_mul_standardIntensity_lt_mmfIntensity (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- On the isotropic 3D supercell benchmark, the exact rational standard arithmetic intensity
`155625 / 896` strictly differs from the 3-decimal-rounded display value `1389 / 8`. -/
theorem supercell_isotropic_standardIntensity_ne_display :
    arithmeticIntensity (standardFlops 9600 0.5 150000 150000 24000 4 500 500 500 5)
      (standardBytes (6 * 6) 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) ≠
      standardIntensityDisplay 6 4 500 150000 5 := by
  rw [supercell_isotropic_standardIntensity, standardIntensityDisplay_apply]; norm_num

/-- On the isotropic 3D supercell benchmark at `R = 4`, the exact rational MMF arithmetic intensity
`2521125 / 448` strictly differs from the 3-decimal-rounded display value `112509 / 20`. -/
theorem supercell_isotropic_mmfIntensity_R4_ne_display :
    arithmeticIntensity (mmfFlops 9600 0.5 150000 150000 24000 4 500 500 500 4 4 1 5)
      (mmfBytes (6 * 6) 4 4 1 9600 0.5 150000 150000 24000 6 6 4 500 500 500 5) ≠
      mmfIntensityDisplay 4 6 4 500 150000 5 := by
  rw [supercell_isotropic_mmfIntensity_R4, mmfIntensityDisplay_apply]; norm_num

end Papers.arxiv_2407_05927
