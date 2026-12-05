module

public import PaperLib.Analysis.WholeSpaceSchrodinger.EssentialSpectrum
public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import PaperLib.Analysis.WholeSpaceSchrodinger.RellichPotential

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Reaction-Diffusion Pulse Persistence: Setup, Assumptions, and Linearized Operator

This module formalizes the functional-analytic setup, standing hypotheses, linearized operator
`L₀`, spectral properties, perturbation reformulation, and constant-potential zero-mode remark
from Section 1 of Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations
in dimensions two and three* (`arXiv:2412.16831`).

In dimensions `d = 2, 3`, the Sobolev space `H²(ℝᵈ)` is modeled by `TauCeti.LaplacianH2Space`
with graph norm `‖u‖²_{H²} = ‖u‖²_{L²} + ‖Δu‖²_{L²}`, which embeds continuously into
`C₀(ℝᵈ, ℝ)` (hence `L^∞(ℝᵈ)`). Under Assumptions 1.1–1.2, the positive exponentially decaying
pulse `w₀` defines an element of `H²(ℝᵈ)`, and the linearized operator
`L₀ = -Δ + a(3 w₀² - 2 w₀) + σ₀` is a shifted Schrödinger operator `-Δ + δ + V` with
`V ∈ C₀(ℝᵈ, ℝ)`. By Weyl's essential spectrum theorem, `σ_ess(L₀) = [δ, +∞)` (`δ > 0`), so
`L₀` is Fredholm of index `0` and admits a bounded inverse `L₀⁻¹ : L²(ℝᵈ) → H²(ℝᵈ)` under
Assumption 1.3 (`ker L₀ = {0}`).

## Main declarations

- **Dimension and Sobolev embedding**: `Papers.arxiv_2412_16831.finrank_euclid_lt_four`,
  `Papers.arxiv_2412_16831.nontrivial_euclid`, `Papers.arxiv_2412_16831.sobolevEmbed`,
  `Papers.arxiv_2412_16831.sobolevConst`, `Papers.arxiv_2412_16831.sobolevBall`,
  `Papers.arxiv_2412_16831.mem_sobolevBall_iff`.
- **Assumptions 1.1 and 1.2**: `Papers.arxiv_2412_16831.IsBackgroundPotential`,
  `Papers.arxiv_2412_16831.IsUnperturbedPulse`, `Papers.arxiv_2412_16831.IsPerturbationPotential`.
- **Unperturbed pulse in `H²(ℝᵈ)`**: `Papers.arxiv_2412_16831.unperturbedPulseH2`,
  `Papers.arxiv_2412_16831.toL2CLM_unperturbedPulseH2_ae`,
  `Papers.arxiv_2412_16831.laplacianCLM_unperturbedPulseH2_ae`,
  `Papers.arxiv_2412_16831.sobolevEmbed_unperturbedPulseH2`,
  `Papers.arxiv_2412_16831.unperturbedPulseH2_ne_zero`,
  `Papers.arxiv_2412_16831.norm_unperturbedPulseH2_pos`.
- **Linearized operator `L₀` and Assumption 1.3**:
  `Papers.arxiv_2412_16831.linearizedPotential`, `Papers.arxiv_2412_16831.linearizedOp`,
  `Papers.arxiv_2412_16831.linearizedOp_ae`, `Papers.arxiv_2412_16831.linearizedOpPMap`,
  `Papers.arxiv_2412_16831.essentialSpectrum_linearizedOpPMap`,
  `Papers.arxiv_2412_16831.isFredholm_linearizedOp`, `Papers.arxiv_2412_16831.linearizedOpCLE`,
  `Papers.arxiv_2412_16831.linearizedOpInv`, `Papers.arxiv_2412_16831.linearizedOp_linearizedOpInv`,
  `Papers.arxiv_2412_16831.linearizedOpInv_linearizedOp`.
- **Stationary perturbation equations and constant-potential zero modes**:
  `SolvesPerturbedStationary`, `SolvesPerturbationEq`,
  `Papers.arxiv_2412_16831.solvesPerturbedStationary_add_iff_solvesPerturbationEq`,
  `Papers.arxiv_2412_16831.partialDeriv_mem_ker_linearizedOp_of_const`,
  `Papers.arxiv_2412_16831.ker_linearizedOp_ne_bot_of_const`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2412.16831`):
- Eq. `\label{rd}`, `\label{st}`, `\label{st0}`: `Papers.arxiv_2412_16831.IsUnperturbedPulse`.
- Eq. `\label{h2n}`, `\label{em}`, `\label{b}`: `TauCeti.LaplacianH2Space`,
  `Papers.arxiv_2412_16831.sobolevEmbed`, `Papers.arxiv_2412_16831.sobolevConst`,
  `Papers.arxiv_2412_16831.norm_sobolevEmbed_le`, `Papers.arxiv_2412_16831.sobolevBall`.
- Assumption 1.1 (`\label{w0}`): `Papers.arxiv_2412_16831.IsBackgroundPotential`,
  `Papers.arxiv_2412_16831.IsUnperturbedPulse`, `Papers.arxiv_2412_16831.unperturbedPulseH2`.
- Eq. `\label{stp}`, Assumption 1.2 (`\label{ass2}`), `\label{0p}`, `\label{pert}`:
  `IsPerturbationPotential`, `SolvesPerturbedStationary`,
  `Papers.arxiv_2412_16831.SolvesPerturbationEq`,
  `Papers.arxiv_2412_16831.solvesPerturbedStationary_add_iff_solvesPerturbationEq`.
- Eq. `\label{l0}`, `\label{ess}`, Assumption 1.3, `\label{l2h2}`, `\label{l0-}`, and the
  constant-`σ₀` zero-mode remark: `Papers.arxiv_2412_16831.linearizedPotential`,
  `Papers.arxiv_2412_16831.linearizedOp`, `Papers.arxiv_2412_16831.linearizedOpPMap`,
  `Papers.arxiv_2412_16831.essentialSpectrum_linearizedOpPMap`,
  `Papers.arxiv_2412_16831.linearizedOpCLE`, `Papers.arxiv_2412_16831.linearizedOpInv`,
  `Papers.arxiv_2412_16831.partialDeriv_mem_ker_linearizedOp_of_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16831

open Filter InnerProductSpace Laplacian MeasureTheory Module TopologicalSpace
open scoped ContDiff ENNReal Topology ZeroAtInfty

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem volume_restrict_top_eq (d : ℕ) :
    (volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d])) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem aeEq_of_aeEq_top {d : ℕ} {f g : ℝ^[d] → ℝ}
    (h : f =ᵐ[(volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))] g) :
    f =ᵐ[volume] g := by
  rwa [volume_restrict_top_eq] at h

/-! ### Dimension and Sobolev Embedding -/

section SobolevSetup

variable {d : ℕ}

/-- In spatial dimensions `d = 2` or `d = 3`, the real dimension of `ℝᵈ` is strictly less than
`4`, placing `H²(ℝᵈ)` in the subcritical Sobolev embedding regime `H²(ℝᵈ) ↪ C₀(ℝᵈ, ℝ)`. -/
theorem finrank_euclid_lt_four (hd : d = 2 ∨ d = 3) :
    Module.finrank ℝ (ℝ^[d]) < 4 := by
  rw [finrank_euclideanSpace_fin]
  rcases hd with rfl | rfl <;> norm_num

/-- In dimensions `d = 2` or `d = 3`, the Euclidean space `ℝᵈ` is nontrivial. -/
theorem nontrivial_euclid (hd : d = 2 ∨ d = 3) : Nontrivial (ℝ^[d]) :=
  Module.finrank_pos_iff.mp <| by
    rw [finrank_euclideanSpace_fin]
    rcases hd with rfl | rfl <;> norm_num

/-- The Sobolev embedding `H²(ℝᵈ) →L[ℝ] C₀(ℝᵈ, ℝ)` for `d = 2, 3`, sending each `H²` function to
its unique continuous representative vanishing at infinity. -/
def sobolevEmbed (hd : d = 2 ∨ d = 3) :
    TauCeti.LaplacianH2Space (ℝ^[d]) →L[ℝ] C₀(ℝ^[d], ℝ) :=
  TauCeti.LaplacianH2Space.toZeroAtInftyCLM (finrank_euclid_lt_four hd)

/-- Defining formula for `Papers.arxiv_2412_16831.sobolevEmbed`. -/
theorem sobolevEmbed_def (hd : d = 2 ∨ d = 3) :
    sobolevEmbed (d := d) hd =
      TauCeti.LaplacianH2Space.toZeroAtInftyCLM (finrank_euclid_lt_four hd) := by rfl

/-- Applying `Papers.arxiv_2412_16831.sobolevEmbed` evaluates
`TauCeti.LaplacianH2Space.toZeroAtInftyCLM`. -/
theorem sobolevEmbed_apply (hd : d = 2 ∨ d = 3) (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    sobolevEmbed hd u =
      TauCeti.LaplacianH2Space.toZeroAtInftyCLM (finrank_euclid_lt_four hd) u := by rfl

/-- Almost everywhere on `ℝᵈ`, `toL2CLM u` agrees with its continuous representative
`sobolevEmbed hd u`. -/
theorem toL2CLM_ae_eq_sobolevEmbed (hd : d = 2 ∨ d = 3) (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    (TauCeti.LaplacianH2Space.toL2CLM u : ℝ^[d] → ℝ) =ᵐ[volume] sobolevEmbed hd u := by
  rw [sobolevEmbed_apply]
  exact TauCeti.LaplacianH2Space.toL2CLM_ae_eq_toZeroAtInfty (finrank_euclid_lt_four hd) u

/-- `sobolevEmbed hd u` is the unique element of `C₀(ℝᵈ, ℝ)` representing `toL2CLM u`. -/
theorem sobolevEmbed_eq_iff (hd : d = 2 ∨ d = 3) (u : TauCeti.LaplacianH2Space (ℝ^[d]))
    (g : C₀(ℝ^[d], ℝ)) :
    sobolevEmbed hd u = g ↔ (TauCeti.LaplacianH2Space.toL2CLM u : ℝ^[d] → ℝ) =ᵐ[volume] g := by
  rw [sobolevEmbed_apply]
  exact TauCeti.LaplacianH2Space.toZeroAtInftyCLM_eq_iff (finrank_euclid_lt_four hd) u g

/-- The Sobolev embedding `Papers.arxiv_2412_16831.sobolevEmbed` is injective. -/
theorem sobolevEmbed_injective (hd : d = 2 ∨ d = 3) :
    Function.Injective (sobolevEmbed (d := d) hd) := by
  rw [sobolevEmbed_def]
  exact TauCeti.LaplacianH2Space.toZeroAtInftyCLM_injective (finrank_euclid_lt_four hd)

/-- Strict positive Sobolev embedding constant `c_e := ‖sobolevEmbed hd‖ + 1` in dimensions
`d = 2, 3`. -/
def sobolevConst (hd : d = 2 ∨ d = 3) : ℝ :=
  ‖sobolevEmbed (d := d) hd‖ + 1

/-- Defining formula for `Papers.arxiv_2412_16831.sobolevConst`. -/
theorem sobolevConst_def (hd : d = 2 ∨ d = 3) :
    sobolevConst (d := d) hd = ‖sobolevEmbed (d := d) hd‖ + 1 := by rfl

/-- The Sobolev embedding constant `sobolevConst hd` is strictly positive. -/
theorem sobolevConst_pos (hd : d = 2 ∨ d = 3) : 0 < sobolevConst (d := d) hd := by
  rw [sobolevConst_def]
  positivity

/-- Uniform `L^∞` Sobolev bound: `‖sobolevEmbed hd u‖ ≤ sobolevConst hd * ‖u‖`. -/
theorem norm_sobolevEmbed_le (hd : d = 2 ∨ d = 3) (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    ‖sobolevEmbed hd u‖ ≤ sobolevConst hd * ‖u‖ := by
  rw [sobolevConst_def]
  exact ((sobolevEmbed hd).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u))

/-- Pointwise Sobolev bound: `|sobolevEmbed hd u x| ≤ sobolevConst hd * ‖u‖`. -/
theorem abs_sobolevEmbed_le (hd : d = 2 ∨ d = 3) (u : TauCeti.LaplacianH2Space (ℝ^[d]))
    (x : ℝ^[d]) :
    |sobolevEmbed hd u x| ≤ sobolevConst hd * ‖u‖ := by
  have hpt : |sobolevEmbed hd u x| ≤ ‖sobolevEmbed hd u‖ := by
    simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ZeroAtInftyContinuousMap.toBCF_apply,
      Real.norm_eq_abs] using (sobolevEmbed hd u).toBCF.norm_coe_le_norm x
  exact hpt.trans (norm_sobolevEmbed_le hd u)

/-- The closed ball `B_ρ := {u ∈ H²(ℝᵈ) | ‖u‖_{H²} ≤ ρ}` of radius `ρ` centered at `0`. -/
def sobolevBall (ρ : ℝ) : Set (TauCeti.LaplacianH2Space (ℝ^[d])) :=
  Metric.closedBall 0 ρ

/-- Defining formula for `Papers.arxiv_2412_16831.sobolevBall`. -/
theorem sobolevBall_def (ρ : ℝ) :
    sobolevBall (d := d) ρ = Metric.closedBall 0 ρ := by rfl

/-- `Papers.arxiv_2412_16831.sobolevBall ρ` equals `Metric.closedBall 0 ρ`. -/
theorem sobolevBall_eq_closedBall (ρ : ℝ) :
    sobolevBall (d := d) ρ = Metric.closedBall 0 ρ := by rfl

/-- Membership in `Papers.arxiv_2412_16831.sobolevBall ρ` is equivalent to `‖u‖ ≤ ρ`. -/
@[simp]
theorem mem_sobolevBall_iff {ρ : ℝ} {u : TauCeti.LaplacianH2Space (ℝ^[d])} :
    u ∈ sobolevBall ρ ↔ ‖u‖ ≤ ρ := by
  rw [sobolevBall_def, mem_closedBall_zero_iff]

/-- The zero element belongs to `Papers.arxiv_2412_16831.sobolevBall ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_sobolevBall {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : TauCeti.LaplacianH2Space (ℝ^[d])) ∈ sobolevBall ρ :=
  mem_sobolevBall_iff.mpr <| by simpa only [norm_zero] using hρ

/-- `Papers.arxiv_2412_16831.sobolevBall ρ` is a closed subset of `H²(ℝᵈ)`. -/
theorem isClosed_sobolevBall (ρ : ℝ) : IsClosed (sobolevBall (d := d) ρ) := by
  rw [sobolevBall_def]
  exact Metric.isClosed_closedBall

end SobolevSetup

/-! ### Assumptions 1.1 and 1.2 -/

section Assumptions

variable {d : ℕ}

/-- Smooth real-valued background potential `σ₀ : ℝᵈ → ℝ` tending to a strictly positive limit
`δ > 0` at infinity. -/
def IsBackgroundPotential (δ : ℝ) (σ₀ : ℝ^[d] → ℝ) : Prop :=
  0 < δ ∧ ContDiff ℝ ∞ σ₀ ∧ Tendsto σ₀ (cocompact (ℝ^[d])) (𝓝 δ)

/-- Defining equivalence for `Papers.arxiv_2412_16831.IsBackgroundPotential`. -/
theorem isBackgroundPotential_def {δ : ℝ} {σ₀ : ℝ^[d] → ℝ} :
    IsBackgroundPotential δ σ₀ ↔
      0 < δ ∧ ContDiff ℝ ∞ σ₀ ∧ Tendsto σ₀ (cocompact (ℝ^[d])) (𝓝 δ) :=
  Iff.rfl

/-- The asymptotic limit `δ` of a background potential is strictly positive. -/
theorem IsBackgroundPotential.pos {δ : ℝ} {σ₀ : ℝ^[d] → ℝ}
    (hbg : IsBackgroundPotential δ σ₀) : 0 < δ :=
  hbg.1

/-- A background potential `σ₀` is smooth (`C^∞`). -/
theorem IsBackgroundPotential.contDiff {δ : ℝ} {σ₀ : ℝ^[d] → ℝ}
    (hbg : IsBackgroundPotential δ σ₀) : ContDiff ℝ ∞ σ₀ :=
  hbg.2.1

/-- A background potential `σ₀` tends to `δ` at infinity. -/
theorem IsBackgroundPotential.tendsto {δ : ℝ} {σ₀ : ℝ^[d] → ℝ}
    (hbg : IsBackgroundPotential δ σ₀) : Tendsto σ₀ (cocompact (ℝ^[d])) (𝓝 δ) :=
  hbg.2.2

/-- Every background potential `σ₀` is globally bounded on `ℝᵈ`. -/
theorem IsBackgroundPotential.exists_bound {δ : ℝ} {σ₀ : ℝ^[d] → ℝ}
    (hbg : IsBackgroundPotential δ σ₀) : ∃ M > 0, ∀ x, |σ₀ x| ≤ M := by
  let g : C₀(ℝ^[d], ℝ) :=
    { toFun := fun x ↦ σ₀ x - δ
      continuous_toFun := hbg.contDiff.continuous.sub continuous_const
      zero_at_infty' := by
        simpa only [sub_self] using hbg.tendsto.sub (tendsto_const_nhds (x := δ)) }
  refine ⟨‖g‖ + δ + 1, by linarith [norm_nonneg g, hbg.pos], fun x ↦ ?_⟩
  have hg : |σ₀ x - δ| ≤ ‖g‖ := by
    change |g x| ≤ ‖g‖
    simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ZeroAtInftyContinuousMap.toBCF_apply,
      Real.norm_eq_abs] using g.toBCF.norm_coe_le_norm x
  calc |σ₀ x| = |(σ₀ x - δ) + δ| := by ring_nf
    _ ≤ |σ₀ x - δ| + |δ| := abs_add_le _ _
    _ ≤ ‖g‖ + δ := by rw [abs_of_pos hbg.pos]; gcongr
    _ ≤ ‖g‖ + δ + 1 := le_add_of_nonneg_right zero_le_one

/-- Smooth strictly positive exponentially decaying pulse solution `w₀ : ℝᵈ → ℝ` of the
unperturbed stationary reaction-diffusion equation `Δ w₀ + a w₀²(1 - w₀) - σ₀ w₀ = 0` with
`a > 0`. -/
def IsUnperturbedPulse (a : ℝ) (σ₀ w₀ : ℝ^[d] → ℝ) : Prop :=
  0 < a ∧ ContDiff ℝ ∞ w₀ ∧ (∀ x, 0 < w₀ x) ∧
    (∃ C > 0, ∃ α > 0, ∀ x, w₀ x ≤ C * Real.exp (-α * ‖x‖)) ∧
    (∀ x, Δ w₀ x + a * w₀ x ^ 2 * (1 - w₀ x) - σ₀ x * w₀ x = 0)

/-- Defining equivalence for `Papers.arxiv_2412_16831.IsUnperturbedPulse`. -/
theorem isUnperturbedPulse_def {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} :
    IsUnperturbedPulse a σ₀ w₀ ↔
      0 < a ∧ ContDiff ℝ ∞ w₀ ∧ (∀ x, 0 < w₀ x) ∧
        (∃ C > 0, ∃ α > 0, ∀ x, w₀ x ≤ C * Real.exp (-α * ‖x‖)) ∧
        (∀ x, Δ w₀ x + a * w₀ x ^ 2 * (1 - w₀ x) - σ₀ x * w₀ x = 0) :=
  Iff.rfl

/-- The reproduction coefficient `a` of an unperturbed pulse is strictly positive. -/
theorem IsUnperturbedPulse.a_pos {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : 0 < a :=
  hw₀.1

/-- An unperturbed pulse `w₀` is smooth (`C^∞`). -/
theorem IsUnperturbedPulse.contDiff {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : ContDiff ℝ ∞ w₀ :=
  hw₀.2.1

/-- An unperturbed pulse `w₀` is strictly positive everywhere on `ℝᵈ`. -/
theorem IsUnperturbedPulse.pos {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (x : ℝ^[d]) : 0 < w₀ x :=
  hw₀.2.2.1 x

/-- An unperturbed pulse `w₀` satisfies an exponential upper bound `w₀ x ≤ C * exp (-α * ‖x‖)`
with `C > 0` and `α > 0`. -/
theorem IsUnperturbedPulse.exp_decay {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    ∃ C > 0, ∃ α > 0, ∀ x, w₀ x ≤ C * Real.exp (-α * ‖x‖) :=
  hw₀.2.2.2.1

/-- An unperturbed pulse `w₀` solves the stationary PDE `Δ w₀ + a w₀² (1 - w₀) - σ₀ w₀ = 0`
everywhere on `ℝᵈ`. -/
theorem IsUnperturbedPulse.pde {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (x : ℝ^[d]) :
    Δ w₀ x + a * w₀ x ^ 2 * (1 - w₀ x) - σ₀ x * w₀ x = 0 :=
  hw₀.2.2.2.2 x

/-- An unperturbed pulse `w₀` is globally bounded on `ℝᵈ`. -/
theorem IsUnperturbedPulse.exists_bound {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : ∃ C > 0, ∀ x, w₀ x ≤ C := by
  obtain ⟨C, hC, α, hα, hbound⟩ := hw₀.exp_decay
  refine ⟨C, hC, fun x ↦ (hbound x).trans ?_⟩
  have hexp : Real.exp (-α * ‖x‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (norm_nonneg x))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hC.le

/-- An unperturbed pulse `w₀` tends to `0` at infinity (`cocompact (ℝᵈ)`). -/
theorem IsUnperturbedPulse.tendsto_cocompact {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    Tendsto w₀ (cocompact (ℝ^[d])) (𝓝 0) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := hw₀.exp_decay
  have hmul : Tendsto (fun x : ℝ^[d] ↦ -α * ‖x‖) (cocompact (ℝ^[d])) atBot := by
    simpa only [neg_mul] using
      tendsto_neg_atBot_iff.mpr (tendsto_norm_cocompact_atTop.const_mul_atTop hα)
  have hexp : Tendsto (fun x : ℝ^[d] ↦ C * Real.exp (-α * ‖x‖)) (cocompact (ℝ^[d])) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun x ↦ (hw₀.pos x).le) hbound

/-- An unperturbed pulse `w₀` viewed as a continuous function vanishing at infinity in
`C₀(ℝᵈ, ℝ)`. -/
def IsUnperturbedPulse.toZeroAtInfty {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : C₀(ℝ^[d], ℝ) where
  toFun := w₀
  continuous_toFun := hw₀.contDiff.continuous
  zero_at_infty' := hw₀.tendsto_cocompact

/-- Evaluating `IsUnperturbedPulse.toZeroAtInfty` at `x` yields `w₀ x`. -/
@[simp]
theorem IsUnperturbedPulse.toZeroAtInfty_apply {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (x : ℝ^[d]) :
    hw₀.toZeroAtInfty x = w₀ x := by rfl

/-- An unperturbed pulse `w₀` belongs to `L²(ℝᵈ)`. -/
theorem IsUnperturbedPulse.memLp_two {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : MemLp w₀ 2 volume := by
  obtain ⟨C, hC, α, hα, hbound⟩ := hw₀.exp_decay
  refine (memLp_two_iff_integrable_sq hw₀.contDiff.continuous.aestronglyMeasurable).2 ?_
  have hexp : Integrable (fun x : ℝ^[d] ↦ Real.exp (-((2 * α) * ‖x‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm volume (by positivity)
  refine (hexp.const_mul (C ^ 2)).mono'
    (hw₀.contDiff.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hle : w₀ x ^ 2 ≤ C ^ 2 * Real.exp (-((2 * α) * ‖x‖)) := by
    calc w₀ x ^ 2 ≤ (C * Real.exp (-α * ‖x‖)) ^ 2 :=
          pow_le_pow_left₀ (hw₀.pos x).le (hbound x) 2
      _ = C ^ 2 * (Real.exp (-α * ‖x‖)) ^ 2 := mul_pow _ _ _
      _ = C ^ 2 * Real.exp (2 * (-α * ‖x‖)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ = C ^ 2 * Real.exp (-((2 * α) * ‖x‖)) := by ring_nf
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hle

/-- If `σ₀` is bounded on `ℝᵈ`, the Laplacian `Δ w₀` of an unperturbed pulse `w₀` belongs to
`L²(ℝᵈ)`. -/
theorem IsUnperturbedPulse.laplacian_memLp_two_of_bdd {a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {M : ℝ} (hM : ∀ x, |σ₀ x| ≤ M) :
    MemLp (Δ w₀) 2 volume := by
  obtain ⟨C, hC, hCbound⟩ := hw₀.exists_bound
  let K : ℝ := M + a * C * (1 + C)
  have hΔ_cont : Continuous (Δ w₀) := (hw₀.contDiff.of_le (by simp)).continuous_laplacian
  refine (hw₀.memLp_two.const_mul K).mono' hΔ_cont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hpde : Δ w₀ x = (σ₀ x - a * w₀ x * (1 - w₀ x)) * w₀ x := by
    linarith [hw₀.pde x]
  have hw_abs : |w₀ x| ≤ C := by
    rw [abs_of_pos (hw₀.pos x)]
    exact hCbound x
  have h1w : |1 - w₀ x| ≤ 1 + C := by
    calc |1 - w₀ x| ≤ |(1 : ℝ)| + |w₀ x| := abs_sub _ _
      _ ≤ 1 + C := by rw [abs_one]; gcongr
  have hcoef : |σ₀ x - a * w₀ x * (1 - w₀ x)| ≤ K := by
    have ha0 : 0 ≤ a := hw₀.a_pos.le
    have hC0 : 0 ≤ C := hC.le
    calc |σ₀ x - a * w₀ x * (1 - w₀ x)|
        ≤ |σ₀ x| + |a * w₀ x * (1 - w₀ x)| := abs_sub _ _
      _ = |σ₀ x| + a * |w₀ x| * |1 - w₀ x| := by
          rw [abs_mul, abs_mul, abs_of_pos hw₀.a_pos]
      _ ≤ M + a * C * (1 + C) := by
          have hmul : a * |w₀ x| * |1 - w₀ x| ≤ a * C * (1 + C) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_abs ha0) h1w (abs_nonneg _) (by positivity)
          linarith [hM x]
  rw [Real.norm_eq_abs, hpde, abs_mul, abs_of_pos (hw₀.pos x)]
  exact mul_le_mul_of_nonneg_right hcoef (hw₀.pos x).le

/-- Under the background potential hypothesis on `σ₀`, the Laplacian `Δ w₀` of an unperturbed
pulse `w₀` belongs to `L²(ℝᵈ)`. -/
theorem IsUnperturbedPulse.laplacian_memLp_two {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (hbg : IsBackgroundPotential δ σ₀) :
    MemLp (Δ w₀) 2 volume := by
  obtain ⟨_, _, hM⟩ := hbg.exists_bound
  exact hw₀.laplacian_memLp_two_of_bdd hM

/-- Nontrivial smooth real-valued perturbation potential `σ₁ : ℝᵈ → ℝ` tending to `0` at
infinity. -/
def IsPerturbationPotential (σ₁ : ℝ^[d] → ℝ) : Prop :=
  σ₁ ≠ 0 ∧ ContDiff ℝ ∞ σ₁ ∧ Tendsto σ₁ (cocompact (ℝ^[d])) (𝓝 0)

/-- Defining equivalence for `Papers.arxiv_2412_16831.IsPerturbationPotential`. -/
theorem isPerturbationPotential_def {σ₁ : ℝ^[d] → ℝ} :
    IsPerturbationPotential σ₁ ↔
      σ₁ ≠ 0 ∧ ContDiff ℝ ∞ σ₁ ∧ Tendsto σ₁ (cocompact (ℝ^[d])) (𝓝 0) :=
  Iff.rfl

/-- A perturbation potential `σ₁` is not identically zero. -/
theorem IsPerturbationPotential.ne_zero {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : σ₁ ≠ 0 :=
  hσ₁.1

/-- A perturbation potential `σ₁` is smooth (`C^∞`). -/
theorem IsPerturbationPotential.contDiff {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : ContDiff ℝ ∞ σ₁ :=
  hσ₁.2.1

/-- A perturbation potential `σ₁` tends to `0` at infinity. -/
theorem IsPerturbationPotential.tendsto {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : Tendsto σ₁ (cocompact (ℝ^[d])) (𝓝 0) :=
  hσ₁.2.2

/-- A perturbation potential `σ₁` viewed as an element of `C₀(ℝᵈ, ℝ)`. -/
def IsPerturbationPotential.toZeroAtInfty {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : C₀(ℝ^[d], ℝ) where
  toFun := σ₁
  continuous_toFun := hσ₁.contDiff.continuous
  zero_at_infty' := hσ₁.tendsto

/-- Evaluating `IsPerturbationPotential.toZeroAtInfty` at `x` yields `σ₁ x`. -/
@[simp]
theorem IsPerturbationPotential.toZeroAtInfty_apply {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) (x : ℝ^[d]) :
    hσ₁.toZeroAtInfty x = σ₁ x := by rfl

/-- A perturbation potential `σ₁` is nonzero at some point `x ∈ ℝᵈ`. -/
theorem IsPerturbationPotential.exists_ne_zero {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : ∃ x, σ₁ x ≠ 0 :=
  Function.ne_iff.mp hσ₁.ne_zero

/-- Every perturbation potential `σ₁` admits a strict positive uniform bound on `ℝᵈ`. -/
theorem IsPerturbationPotential.exists_bound {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁) : ∃ M > 0, ∀ x, |σ₁ x| ≤ M := by
  refine ⟨‖hσ₁.toZeroAtInfty‖ + 1, by positivity, fun x ↦ ?_⟩
  have hx : |σ₁ x| ≤ ‖hσ₁.toZeroAtInfty‖ := by
    simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ZeroAtInftyContinuousMap.toBCF_apply,
      Real.norm_eq_abs, IsPerturbationPotential.toZeroAtInfty_apply] using
      hσ₁.toZeroAtInfty.toBCF.norm_coe_le_norm x
  exact hx.trans (le_add_of_nonneg_right zero_le_one)

end Assumptions

/-! ### The Unperturbed Pulse in `H²(ℝᵈ)` -/

section PulseH2

variable {d : ℕ} {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}

private theorem exists_unperturbedPulseH2 (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    ∃ u : TauCeti.LaplacianH2Space (ℝ^[d]),
      (TauCeti.LaplacianH2Space.toL2CLM u : ℝ^[d] → ℝ) =ᵐ[volume] w₀ ∧
      (TauCeti.LaplacianH2Space.laplacianCLM u : ℝ^[d] → ℝ) =ᵐ[volume] Δ w₀ :=
  TauCeti.LaplacianH2Space.exists_of_contDiff_memLp
    (hw₀.contDiff.of_le (by simp)) hw₀.memLp_two (hw₀.laplacian_memLp_two hbg)

/-- The unperturbed pulse `w₀` as an element of `TauCeti.LaplacianH2Space (ℝ^[d])`. -/
def unperturbedPulseH2 (_hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) : TauCeti.LaplacianH2Space (ℝ^[d]) :=
  (exists_unperturbedPulseH2 hbg hw₀).choose

/-- Almost everywhere on `ℝᵈ`, the `L²` image of `unperturbedPulseH2` equals `w₀`. -/
theorem toL2CLM_unperturbedPulseH2_ae (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    (TauCeti.LaplacianH2Space.toL2CLM (unperturbedPulseH2 hd hbg hw₀) : ℝ^[d] → ℝ) =ᵐ[volume] w₀ :=
  (exists_unperturbedPulseH2 hbg hw₀).choose_spec.1

/-- Almost everywhere on `ℝᵈ`, the weak Laplacian of `unperturbedPulseH2` equals `Δ w₀`. -/
theorem laplacianCLM_unperturbedPulseH2_ae (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    (TauCeti.LaplacianH2Space.laplacianCLM (unperturbedPulseH2 hd hbg hw₀) : ℝ^[d] → ℝ)
      =ᵐ[volume] Δ w₀ :=
  (exists_unperturbedPulseH2 hbg hw₀).choose_spec.2

/-- The Sobolev embedding sends `unperturbedPulseH2` to `w₀` as an element of `C₀(ℝᵈ, ℝ)`. -/
theorem sobolevEmbed_unperturbedPulseH2_eq (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀) = hw₀.toZeroAtInfty :=
  (sobolevEmbed_eq_iff hd (unperturbedPulseH2 hd hbg hw₀) hw₀.toZeroAtInfty).2
    (toL2CLM_unperturbedPulseH2_ae hd hbg hw₀)

/-- As a real-valued function on `ℝᵈ`, the Sobolev representative of `unperturbedPulseH2` equals
`w₀` everywhere. -/
theorem sobolevEmbed_unperturbedPulseH2 (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    (sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀) : ℝ^[d] → ℝ) = w₀ := by
  rw [sobolevEmbed_unperturbedPulseH2_eq]
  rfl

/-- Pointwise evaluation of `sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀)` recovers `w₀ x`. -/
@[simp]
theorem sobolevEmbed_unperturbedPulseH2_apply (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) (x : ℝ^[d]) :
    sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀) x = w₀ x := by
  rw [sobolevEmbed_unperturbedPulseH2]

/-- The unperturbed pulse `unperturbedPulseH2` is nonzero in `H²(ℝᵈ)`. -/
theorem unperturbedPulseH2_ne_zero (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    unperturbedPulseH2 hd hbg hw₀ ≠ 0 := by
  intro hzero
  have h0 : sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀) = 0 := by
    rw [hzero, map_zero]
  have hval : sobolevEmbed hd (unperturbedPulseH2 hd hbg hw₀) 0 = 0 := by
    rw [h0]
    rfl
  rw [sobolevEmbed_unperturbedPulseH2_apply] at hval
  exact (hw₀.pos 0).ne' hval

/-- The `H²(ℝᵈ)` norm of `unperturbedPulseH2` is strictly positive. -/
theorem norm_unperturbedPulseH2_pos (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    0 < ‖unperturbedPulseH2 hd hbg hw₀‖ :=
  norm_pos_iff.mpr (unperturbedPulseH2_ne_zero hd hbg hw₀)

end PulseH2

/-! ### Linearized Operator `L₀`, Essential Spectrum, and Invertibility -/

section LinearizedOperator

variable {d : ℕ} {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}

/-- The decaying potential `V(x) = a (3 w₀(x)² - 2 w₀(x)) + (σ₀(x) - δ)` in `C₀(ℝᵈ, ℝ)`
appearing in the decomposition `L₀ = -Δ + δ + V`. -/
def linearizedPotential (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    C₀(ℝ^[d], ℝ) where
  toFun x := a * (3 * w₀ x ^ 2 - 2 * w₀ x) + (σ₀ x - δ)
  continuous_toFun :=
    ((continuous_const.mul ((continuous_const.mul (hw₀.contDiff.continuous.pow 2)).sub
      (continuous_const.mul hw₀.contDiff.continuous))).add
      (hbg.contDiff.continuous.sub continuous_const))
  zero_at_infty' := by
    have hw_lim : Tendsto (fun x : ℝ^[d] ↦ a * (3 * w₀ x ^ 2 - 2 * w₀ x))
        (cocompact (ℝ^[d])) (𝓝 0) := by
      have h0 : a * (3 * (0 : ℝ) ^ 2 - 2 * 0) = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul (hw₀.tendsto_cocompact.pow 2)).sub
        (tendsto_const_nhds.mul hw₀.tendsto_cocompact)))
    have hσ_lim : Tendsto (fun x : ℝ^[d] ↦ σ₀ x - δ) (cocompact (ℝ^[d])) (𝓝 0) := by
      simpa only [sub_self] using hbg.tendsto.sub (tendsto_const_nhds (x := δ))
    simpa only [add_zero] using hw_lim.add hσ_lim

/-- Pointwise formula for `Papers.arxiv_2412_16831.linearizedPotential`. -/
@[simp]
theorem linearizedPotential_apply (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (x : ℝ^[d]) :
    linearizedPotential hbg hw₀ x = a * (3 * w₀ x ^ 2 - 2 * w₀ x) + (σ₀ x - δ) := by rfl

/-- The linearized operator `L₀ = -Δ + a(3 w₀² - 2 w₀) + σ₀ : H²(ℝᵈ) →L[ℝ] L²(ℝᵈ)` for
`d = 2, 3`, represented as `realSchrodingerOp δ (linearizedPotential hbg hw₀)`. -/
def linearizedOp (_hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    TauCeti.LaplacianH2Space (ℝ^[d]) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) :=
  TauCeti.LaplacianH2Space.realSchrodingerOp δ (linearizedPotential hbg hw₀)

/-- Defining formula for `Papers.arxiv_2412_16831.linearizedOp`. -/
theorem linearizedOp_def (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    linearizedOp hd hbg hw₀ =
      TauCeti.LaplacianH2Space.realSchrodingerOp δ (linearizedPotential hbg hw₀) := by rfl

/-- Applying `Papers.arxiv_2412_16831.linearizedOp` evaluates `realSchrodingerOp`. -/
theorem linearizedOp_apply (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    linearizedOp hd hbg hw₀ u =
      TauCeti.LaplacianH2Space.realSchrodingerOp δ (linearizedPotential hbg hw₀) u := by rfl

/-- Almost everywhere on `ℝᵈ`, `linearizedOp hd hbg hw₀ u` equals
`-Δ u(x) + (a (3 w₀(x)² - 2 w₀(x)) + σ₀(x)) u(x)`. -/
theorem linearizedOp_ae (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    (linearizedOp hd hbg hw₀ u : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ -(TauCeti.LaplacianH2Space.laplacianCLM u x) +
        (a * (3 * w₀ x ^ 2 - 2 * w₀ x) + σ₀ x) * (TauCeti.LaplacianH2Space.toL2CLM u x) := by
  have hdef : linearizedOp hd hbg hw₀ u =
      -TauCeti.LaplacianH2Space.laplacianCLM u +
        δ • TauCeti.LaplacianH2Space.toL2CLM u +
        TauCeti.LaplacianH2Space.mulC0CLM (linearizedPotential hbg hw₀) u := by
    rw [linearizedOp_apply, TauCeti.LaplacianH2Space.realSchrodingerOp_apply,
      TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply]
  have h1 := aeEq_of_aeEq_top (Lp.coeFn_add
    (-TauCeti.LaplacianH2Space.laplacianCLM u + δ • TauCeti.LaplacianH2Space.toL2CLM u)
    (TauCeti.LaplacianH2Space.mulC0CLM (linearizedPotential hbg hw₀) u))
  have h2 := aeEq_of_aeEq_top (Lp.coeFn_add (-TauCeti.LaplacianH2Space.laplacianCLM u)
    (δ • TauCeti.LaplacianH2Space.toL2CLM u))
  have h3 := aeEq_of_aeEq_top (Lp.coeFn_neg (TauCeti.LaplacianH2Space.laplacianCLM u))
  have h4 := aeEq_of_aeEq_top (Lp.coeFn_smul δ (TauCeti.LaplacianH2Space.toL2CLM u))
  have h5 := TauCeti.LaplacianH2Space.mulC0CLM_ae (linearizedPotential hbg hw₀) u
  rw [hdef]
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, Pi.add_apply, hx2, Pi.add_apply, hx3, Pi.neg_apply, hx4, Pi.smul_apply, smul_eq_mul,
    hx5, linearizedPotential_apply]
  ring

/-- The complexified self-adjoint Schrödinger operator corresponding to `L₀` on
`Lp ℂ 2 (volume : Measure ℝᵈ)`. -/
def linearizedOpPMap (_hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    Lp ℂ 2 (volume : Measure (ℝ^[d])) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ^[d])) :=
  TauCeti.schrodingerPMap δ (linearizedPotential hbg hw₀)

/-- Defining formula for `Papers.arxiv_2412_16831.linearizedOpPMap`. -/
theorem linearizedOpPMap_def (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    linearizedOpPMap hd hbg hw₀ =
      TauCeti.schrodingerPMap δ (linearizedPotential hbg hw₀) := by rfl

/-- **Essential spectrum of `L₀`.** In dimensions `d = 2, 3`, the real essential spectrum of the
linearized operator `L₀` is `σ_ess(L₀) = [δ, +∞)`. -/
theorem essentialSpectrum_linearizedOpPMap (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    (linearizedOpPMap hd hbg hw₀).realNonDiscreteSpectrum = Set.Ici δ := by
  have : Nontrivial (ℝ^[d]) := nontrivial_euclid hd
  rw [linearizedOpPMap_def]
  exact TauCeti.realNonDiscreteSpectrum_schrodingerPMap δ (linearizedPotential hbg hw₀)

/-- Under the background-potential and unperturbed-pulse hypotheses, the linearized operator
`L₀ : H²(ℝᵈ) →L[ℝ] L²(ℝᵈ)` is Fredholm of index `0`. -/
theorem isFredholm_linearizedOp (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    (linearizedOp hd hbg hw₀).IsFredholm ∧ (linearizedOp hd hbg hw₀).index = 0 := by
  rw [linearizedOp_def]
  exact TauCeti.LaplacianH2Space.isFredholm_realSchrodingerOp hbg.pos (linearizedPotential hbg hw₀)

/-- Kernel bridge: `L₀` has trivial kernel on `H²(ℝᵈ)` if and only if its complexification
`linearizedOpPMap` has trivial kernel on `L²(ℝᵈ, ℂ)`. -/
theorem ker_linearizedOp_eq_bot_iff_ker_linearizedOpPMap_eq_bot (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀) :
    LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥ ↔
      LinearPMap.ker (linearizedOpPMap hd hbg hw₀) = ⊥ := by
  rw [linearizedOp_def, linearizedOpPMap_def, LinearMap.ker_eq_bot]
  exact TauCeti.LaplacianH2Space.injective_realSchrodingerOp_iff_ker_schrodingerPMap_eq_bot
    δ (linearizedPotential hbg hw₀)

/-- Under the trivial-kernel hypothesis (`ker L₀ = {0}`), `L₀ : H²(ℝᵈ) ≃L[ℝ] L²(ℝᵈ)` is a
continuous linear equivalence. -/
def linearizedOpCLE (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    TauCeti.LaplacianH2Space (ℝ^[d]) ≃L[ℝ]
      Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) :=
  TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective hbg.pos (linearizedPotential hbg hw₀)
    (LinearMap.ker_eq_bot.mp <| by rwa [← linearizedOp_def hd hbg hw₀])

/-- Coercing `Papers.arxiv_2412_16831.linearizedOpCLE` to a continuous linear map recovers
`Papers.arxiv_2412_16831.linearizedOp`. -/
theorem coe_linearizedOpCLE (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    (linearizedOpCLE hd hbg hw₀ hker : TauCeti.LaplacianH2Space (ℝ^[d]) →L[ℝ] _) =
      linearizedOp hd hbg hw₀ :=
  TauCeti.LaplacianH2Space.coe_realSchrodingerCLEOfInjective hbg.pos
    (linearizedPotential hbg hw₀) _

/-- Applying `linearizedOpCLE` evaluates `linearizedOp`. -/
theorem linearizedOpCLE_apply (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    linearizedOpCLE hd hbg hw₀ hker u = linearizedOp hd hbg hw₀ u :=
  TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_apply hbg.pos
    (linearizedPotential hbg hw₀) _ u

/-- Under the trivial-kernel hypothesis (`ker L₀ = {0}`), the bounded inverse operator
`L₀⁻¹ : L²(ℝᵈ) →L[ℝ] H²(ℝᵈ)`. -/
def linearizedOpInv (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))) →L[ℝ]
      TauCeti.LaplacianH2Space (ℝ^[d]) :=
  (linearizedOpCLE hd hbg hw₀ hker).symm.toContinuousLinearMap

/-- Defining formula for `Papers.arxiv_2412_16831.linearizedOpInv`. -/
theorem linearizedOpInv_def (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    linearizedOpInv hd hbg hw₀ hker =
      (linearizedOpCLE hd hbg hw₀ hker).symm.toContinuousLinearMap := by rfl

/-- Right-inverse identity `L₀ (L₀⁻¹ f) = f` for `f ∈ L²(ℝᵈ)`. -/
theorem linearizedOp_linearizedOpInv (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    (f : Lp ℝ 2 ((volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d])))) :
    linearizedOp hd hbg hw₀ (linearizedOpInv hd hbg hw₀ hker f) = f := by
  rw [linearizedOpInv_def, linearizedOp_def]
  exact TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_apply_symm_apply hbg.pos
    (linearizedPotential hbg hw₀) _ f

/-- Left-inverse identity `L₀⁻¹ (L₀ u) = u` for `u ∈ H²(ℝᵈ)`. -/
theorem linearizedOpInv_linearizedOp (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥)
    (u : TauCeti.LaplacianH2Space (ℝ^[d])) :
    linearizedOpInv hd hbg hw₀ hker (linearizedOp hd hbg hw₀ u) = u := by
  rw [linearizedOpInv_def, linearizedOp_def]
  exact TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_symm_apply_apply hbg.pos
    (linearizedPotential hbg hw₀) _ u

end LinearizedOperator

/-! ### Perturbation Equations and Constant-Potential Zero Modes -/

section PerturbationAndZeroModes

variable {d : ℕ}

/-- Perturbed stationary reaction-diffusion equation
`Δ w + a w²(1 - w) - (σ₀ + ε σ₁) w = 0` almost everywhere on `ℝᵈ` for `w ∈ H²(ℝᵈ)`. -/
def SolvesPerturbedStationary (_hd : d = 2 ∨ d = 3) (a : ℝ) (σ₀ σ₁ : ℝ^[d] → ℝ)
    (ε : ℝ) (w : TauCeti.LaplacianH2Space (ℝ^[d])) : Prop :=
  ∀ᵐ x ∂volume,
    (TauCeti.LaplacianH2Space.laplacianCLM w x) +
      a * (TauCeti.LaplacianH2Space.toL2CLM w x) ^ 2 *
        (1 - TauCeti.LaplacianH2Space.toL2CLM w x) -
      (σ₀ x + ε * σ₁ x) * (TauCeti.LaplacianH2Space.toL2CLM w x) = 0

/-- Defining equivalence for `Papers.arxiv_2412_16831.SolvesPerturbedStationary`. -/
theorem solvesPerturbedStationary_def (hd : d = 2 ∨ d = 3) (a : ℝ) (σ₀ σ₁ : ℝ^[d] → ℝ)
    (ε : ℝ) (w : TauCeti.LaplacianH2Space (ℝ^[d])) :
    SolvesPerturbedStationary hd a σ₀ σ₁ ε w ↔
      ∀ᵐ x ∂volume,
        (TauCeti.LaplacianH2Space.laplacianCLM w x) +
          a * (TauCeti.LaplacianH2Space.toL2CLM w x) ^ 2 *
            (1 - TauCeti.LaplacianH2Space.toL2CLM w x) -
          (σ₀ x + ε * σ₁ x) * (TauCeti.LaplacianH2Space.toL2CLM w x) = 0 :=
  Iff.rfl

/-- Perturbation equation around `w₀`:
`L₀ wₚ = a(1 - 3 w₀) wₚ² - a wₚ³ - ε σ₁ (w₀ + wₚ)` almost everywhere on `ℝᵈ` for
`wₚ ∈ H²(ℝᵈ)`. -/
def SolvesPerturbationEq {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (σ₁ : ℝ^[d] → ℝ) (ε : ℝ) (wp : TauCeti.LaplacianH2Space (ℝ^[d])) : Prop :=
  ∀ᵐ x ∂volume,
    (linearizedOp hd hbg hw₀ wp x) =
      a * (1 - 3 * w₀ x) * (TauCeti.LaplacianH2Space.toL2CLM wp x) ^ 2 -
        a * (TauCeti.LaplacianH2Space.toL2CLM wp x) ^ 3 -
        ε * σ₁ x * (w₀ x + TauCeti.LaplacianH2Space.toL2CLM wp x)

/-- Defining equivalence for `Papers.arxiv_2412_16831.SolvesPerturbationEq`. -/
theorem solvesPerturbationEq_def {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ} (hd : d = 2 ∨ d = 3)
    (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (σ₁ : ℝ^[d] → ℝ) (ε : ℝ) (wp : TauCeti.LaplacianH2Space (ℝ^[d])) :
    SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp ↔
      ∀ᵐ x ∂volume,
        (linearizedOp hd hbg hw₀ wp x) =
          a * (1 - 3 * w₀ x) * (TauCeti.LaplacianH2Space.toL2CLM wp x) ^ 2 -
            a * (TauCeti.LaplacianH2Space.toL2CLM wp x) ^ 3 -
            ε * σ₁ x * (w₀ x + TauCeti.LaplacianH2Space.toL2CLM wp x) :=
  Iff.rfl

/-- **Perturbation ansatz equivalence**: `w = w₀ + wₚ` solves the perturbed stationary equation
if and only if `wₚ` solves the perturbation equation for `L₀`. -/
theorem solvesPerturbedStationary_add_iff_solvesPerturbationEq {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (σ₁ : ℝ^[d] → ℝ) (ε : ℝ) (wp : TauCeti.LaplacianH2Space (ℝ^[d])) :
    SolvesPerturbedStationary hd a σ₀ σ₁ ε (unperturbedPulseH2 hd hbg hw₀ + wp) ↔
      SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp := by
  rw [solvesPerturbedStationary_def, solvesPerturbationEq_def]
  let w₀H2 := unperturbedPulseH2 hd hbg hw₀
  have hval_add : (TauCeti.LaplacianH2Space.toL2CLM (w₀H2 + wp) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.LaplacianH2Space.toL2CLM w₀H2 x +
        TauCeti.LaplacianH2Space.toL2CLM wp x := by
    rw [map_add]
    exact aeEq_of_aeEq_top (Lp.coeFn_add (TauCeti.LaplacianH2Space.toL2CLM w₀H2)
      (TauCeti.LaplacianH2Space.toL2CLM wp))
  have hlap_add : (TauCeti.LaplacianH2Space.laplacianCLM (w₀H2 + wp) : ℝ^[d] → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.LaplacianH2Space.laplacianCLM w₀H2 x +
        TauCeti.LaplacianH2Space.laplacianCLM wp x := by
    rw [map_add]
    exact aeEq_of_aeEq_top (Lp.coeFn_add (TauCeti.LaplacianH2Space.laplacianCLM w₀H2)
      (TauCeti.LaplacianH2Space.laplacianCLM wp))
  refine eventually_congr ?_
  filter_upwards [hval_add, hlap_add, toL2CLM_unperturbedPulseH2_ae hd hbg hw₀,
    laplacianCLM_unperturbedPulseH2_ae hd hbg hw₀, linearizedOp_ae hd hbg hw₀ wp]
    with x h1 h2 h3 h4 h5
  have hpde := hw₀.pde x
  rw [h1, h2, h3, h4, h5]
  constructor <;> intro h <;> linarith

private theorem laplacian_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 3 f) (v x : E) :
    Δ (fun y ↦ fderiv ℝ f y v) x = fderiv ℝ (Δ f) x v := by
  set b := stdOrthonormalBasis ℝ E
  let g : E → ℝ := fun y ↦ fderiv ℝ f y v
  have hf2 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hf3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hf2.fderiv_right (m := 1) (by norm_num)
  have hg_cd : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hf2
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (ContDiff.differentiable (hg_cd.fderiv_right (m := 1) (by norm_num)) one_ne_zero) x
  let evDiag (i : Fin (finrank ℝ E)) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := ∑ i, evDiag i
  have hΔf_eq : Δ f = L ∘ fderiv ℝ (fderiv ℝ f) := by
    ext y
    rw [TauCeti.laplacian_eq_traceL f y, TauCeti.traceL_apply]
    simp [L, evDiag, b]
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    hf3.differentiable one_ne_zero x
  have hR : fderiv ℝ (Δ f) x v =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v (b i) (b i) := by
    rw [hΔf_eq, fderiv_comp x L.differentiableAt hdiff2, L.fderiv]
    simp [L, evDiag]
  have hL : Δ g x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hg'
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg_fderiv : ∀ y, fderiv ℝ g y (b i) = fderiv ℝ (fderiv ℝ f) y v (b i) := by
    intro y
    have hdiff1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hf2.differentiable (by norm_num)) y
    have hcomp : fderiv ℝ g y =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) y) := by
      rw [show g = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f from rfl,
        fderiv_comp y (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt hdiff1,
        (ContinuousLinearMap.apply ℝ ℝ v).fderiv]
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) v
  simp_rw [hg_fderiv]
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have hev_eq : (fun y ↦ fderiv ℝ (fderiv ℝ f) y v (b i)) = ev ∘ fderiv ℝ (fderiv ℝ f) :=
    rfl
  rw [hev_eq, fderiv_comp x ev.differentiableAt hdiff2, ev.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply]
  have hsymm := (hf2.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
  exact congrArg (fun l : E →L[ℝ] ℝ ↦ l (b i)) (hsymm.eq (b i) v)

/-- **Constant-potential zero-mode remark**: if `σ₀` is constant (`∀ x, σ₀ x = δ`), then every
partial derivative `∂_{x_k} w₀` lies in `H²(ℝᵈ)` and belongs to `ker L₀`. -/
theorem partialDeriv_mem_ker_linearizedOp_of_const {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hconst : ∀ x, σ₀ x = δ) (k : Fin d) :
    ∃ ψ : TauCeti.LaplacianH2Space (ℝ^[d]),
      (TauCeti.LaplacianH2Space.toL2CLM ψ : ℝ^[d] → ℝ) =ᵐ[volume]
        (fun x ↦ fderiv ℝ w₀ x (EuclideanSpace.single k 1)) ∧
      ψ ∈ LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap := by
  let v : ℝ^[d] := EuclideanSpace.single k (1 : ℝ)
  let g : ℝ^[d] → ℝ := fun x ↦ fderiv ℝ w₀ x v
  have hg_cd : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hw₀.contDiff.fderiv_right (m := 2) (by simp))
  have hw₀_val : (TauCeti.Wkp.value 2 (TauCeti.LaplacianH2Space.toWkpCLE
      (unperturbedPulseH2 hd hbg hw₀)) : ℝ^[d] → ℝ) =ᵐ[
        (volume : Measure (ℝ^[d])).restrict ((⊤ : Opens (ℝ^[d])) : Set (ℝ^[d]))] w₀ := by
    rw [TauCeti.LaplacianH2Space.toWkpCLE_apply, ← TauCeti.LaplacianH2Space.toL2CLM_apply]
    exact ae_restrict_of_ae (toL2CLM_unperturbedPulseH2_ae hd hbg hw₀)
  have hiter1 : MemLp (iteratedFDeriv ℝ 1 w₀) 2 volume := by
    have hmem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2
      (TauCeti.LaplacianH2Space.toWkpCLE (unperturbedPulseH2 hd hbg hw₀))
      (hw₀.contDiff.of_le (by simp)).contDiffOn hw₀_val 1 (by norm_num)
    rwa [volume_restrict_top_eq] at hmem
  have hg_memLp : MemLp g 2 volume := by
    refine (hiter1.norm.const_mul ‖v‖).mono' hg_cd.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_one, mul_comm]
    exact ContinuousLinearMap.le_opNorm (fderiv ℝ w₀ x) v
  have hΔg_eq : ∀ x, Δ g x = (a * (3 * w₀ x ^ 2 - 2 * w₀ x) + δ) * g x := by
    intro x
    have hΔw_eq : Δ w₀ = fun y ↦ δ * w₀ y - a * w₀ y ^ 2 + a * w₀ y ^ 3 := by
      ext y
      have hy := hw₀.pde y
      rw [hconst y] at hy
      linarith
    have hw_diff : DifferentiableAt ℝ w₀ x := hw₀.contDiff.differentiable (by simp) x
    have hf_rhs : HasFDerivAt (fun y ↦ δ * w₀ y - a * w₀ y ^ 2 + a * w₀ y ^ 3)
        (((δ - 2 * a * w₀ x + 3 * a * w₀ x ^ 2)) • fderiv ℝ w₀ x) x := by
      have h1 : HasFDerivAt (fun y ↦ δ * w₀ y) (δ • fderiv ℝ w₀ x) x :=
        hw_diff.hasFDerivAt.const_mul δ
      have h2 : HasFDerivAt (fun y ↦ a * w₀ y ^ 2) ((a * (2 * w₀ x)) • fderiv ℝ w₀ x) x := by
        convert (hw_diff.hasFDerivAt.pow 2).const_mul a using 1
        ext z
        simp only [smul_apply, smul_eq_mul]
        ring
      have h3 : HasFDerivAt (fun y ↦ a * w₀ y ^ 3)
          ((a * (3 * w₀ x ^ 2)) • fderiv ℝ w₀ x) x := by
        convert (hw_diff.hasFDerivAt.pow 3).const_mul a using 1
        ext z
        simp only [smul_apply, smul_eq_mul]
        ring
      convert (h1.sub h2).add h3 using 1
      ext z
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [show Δ g x = fderiv ℝ (Δ w₀) x v from
      laplacian_fderiv_apply (hw₀.contDiff.of_le (by simp)) v x, hΔw_eq, hf_rhs.fderiv]
    simp only [smul_apply, smul_eq_mul, g]
    ring
  have hΔg_memLp : MemLp (Δ g) 2 volume := by
    obtain ⟨C, hCpos, hC⟩ := hw₀.exists_bound
    let K : ℝ := |δ| + a * (3 * C ^ 2 + 2 * C)
    refine (hg_memLp.norm.const_mul K).mono'
      hg_cd.continuous_laplacian.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hw_abs : |w₀ x| ≤ C := by
      rw [abs_of_pos (hw₀.pos x)]
      exact hC x
    have ha0 : 0 ≤ a := hw₀.a_pos.le
    have hC0 : 0 ≤ C := hCpos.le
    have hcoef : |a * (3 * w₀ x ^ 2 - 2 * w₀ x) + δ| ≤ K := by
      have h3 : |3 * w₀ x ^ 2 - 2 * w₀ x| ≤ 3 * C ^ 2 + 2 * C := by
        have hsq : |w₀ x| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
        calc |3 * w₀ x ^ 2 - 2 * w₀ x| ≤ |3 * w₀ x ^ 2| + |2 * w₀ x| := abs_sub _ _
          _ = 3 * |w₀ x| ^ 2 + 2 * |w₀ x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
          _ ≤ 3 * C ^ 2 + 2 * C := by linarith
      calc |a * (3 * w₀ x ^ 2 - 2 * w₀ x) + δ|
          ≤ a * |3 * w₀ x ^ 2 - 2 * w₀ x| + |δ| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_of_pos hw₀.a_pos]
        _ ≤ a * (3 * C ^ 2 + 2 * C) + |δ| := by linarith [mul_le_mul_of_nonneg_left h3 ha0]
        _ = K := by ring
    rw [hΔg_eq x, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  obtain ⟨ψ, hψ_val, hψ_lap⟩ :=
    TauCeti.LaplacianH2Space.exists_of_contDiff_memLp hg_cd hg_memLp hΔg_memLp
  refine ⟨ψ, hψ_val, ?_⟩
  rw [LinearMap.mem_ker]
  apply Lp.ext
  have hae : (linearizedOp hd hbg hw₀ ψ : ℝ^[d] → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [linearizedOp_ae hd hbg hw₀ ψ, hψ_val, hψ_lap] with x hx hxv hxl
    rw [hx, hxv, hxl, hΔg_eq x, hconst x, Pi.zero_apply]
    ring
  exact Filter.EventuallyEq.trans (ae_restrict_of_ae hae) (Lp.coeFn_zero ℝ 2 _).symm

/-- When `σ₀` is constant (`∀ x, σ₀ x = δ`), the linearized operator `L₀` has a nontrivial kernel
in dimensions `d = 2, 3`. -/
theorem ker_linearizedOp_ne_bot_of_const {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
    (hconst : ∀ x, σ₀ x = δ) :
    LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap ≠ ⊥ := by
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  let k : Fin d := ⟨0, hd_pos⟩
  let v : ℝ^[d] := EuclideanSpace.single k (1 : ℝ)
  obtain ⟨ψ, hψ_val, hψ_ker⟩ := partialDeriv_mem_ker_linearizedOp_of_const hd hbg hw₀ hconst k
  intro hbot
  rw [hbot, Submodule.mem_bot] at hψ_ker
  have hzero : (TauCeti.LaplacianH2Space.toL2CLM ψ : ℝ^[d] → ℝ) =ᵐ[volume] 0 := by
    rw [hψ_ker, map_zero]
    exact aeEq_of_aeEq_top (Lp.coeFn_zero ℝ 2 _)
  have hae : (fun x : ℝ^[d] ↦ fderiv ℝ w₀ x v) =ᵐ[volume] 0 := hψ_val.symm.trans hzero
  have hcont : Continuous (fun x : ℝ^[d] ↦ fderiv ℝ w₀ x v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hw₀.contDiff.continuous_fderiv (by simp)))
  have hderiv_zero : ∀ x : ℝ^[d], fderiv ℝ w₀ x v = 0 :=
    fun x ↦ congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).1 hae) x
  let γ : ℝ → ℝ := fun t ↦ w₀ (t • v)
  let lineCLM : ℝ →L[ℝ] ℝ^[d] := ContinuousLinearMap.toSpanSingleton ℝ v
  have hγ_eq : γ = w₀ ∘ lineCLM := by ext s; simp [γ, lineCLM]
  have hγ_deriv : ∀ t : ℝ, deriv γ t = 0 := fun t ↦ by
    have hline : HasDerivAt lineCLM (lineCLM 1) t := lineCLM.hasFDerivAt.hasDerivAt
    have hcomp : HasDerivAt (w₀ ∘ lineCLM) (fderiv ℝ w₀ (lineCLM t) (lineCLM 1)) t :=
      (hw₀.contDiff.differentiable (by simp) (lineCLM t)).hasFDerivAt.comp_hasDerivAt t hline
    rw [hγ_eq, hcomp.deriv, show lineCLM 1 = v by simp [lineCLM], hderiv_zero]
  have hγ_const : ∀ t : ℝ, γ t = γ 0 := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ hγ_eq ▸ (hw₀.contDiff.differentiable (by simp) (lineCLM s)).comp s
      lineCLM.differentiableAt) hγ_deriv t 0
  have hv_norm : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one k
  have hline_lim : Tendsto (fun t : ℝ ↦ t • v) atTop (cocompact (ℝ^[d])) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hnorm : (fun t : ℝ ↦ ‖t • v‖) = fun t ↦ |t| := by
      ext t; rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
    rw [hnorm]
    exact tendsto_abs_atTop_atTop
  have hconst_lim : Tendsto (fun _ : ℝ ↦ γ 0) atTop (𝓝 0) := by
    have hfun : γ = fun _ : ℝ ↦ γ 0 := funext hγ_const
    exact hfun ▸ hw₀.tendsto_cocompact.comp hline_lim
  have hw0_zero : w₀ 0 = 0 := by
    have h0 : γ 0 = 0 := tendsto_const_nhds_iff.mp hconst_lim
    simpa only [γ, zero_smul] using h0
  exact (hw₀.pos 0).ne' hw0_zero

end PerturbationAndZeroModes

end Papers.arxiv_2412_16831

end
