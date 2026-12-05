module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Ruth E.
   Baker, "Travelling waves in a minimal go-or-grow model of cell invasion", arXiv:2404.11251,
   https://arxiv.org/abs/2404.11251. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.FisherKPP.GeneralSpeed
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2404_11251.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fast Phenotypic Switching Limit and Fisher–KPP Reduction (`arXiv:2404.11251`)

This module formalizes the fast phenotypic switching limit of the minimal go-or-grow PDE system
from Section 2.1 of Carles Falcó, Rebecca M. Crossley, and Ruth E. Baker, *Travelling waves in a
minimal go-or-grow model of cell invasion* (`arXiv:2404.11251`), in Lean with standard axioms.

Specifically, we formalize:

* **Quasi-steady fractions and `ε`-scaling residual**: `fastFrac₁` (`fastFrac₁_def`), `fastFrac₂`
  (`fastFrac₂_def`, `fastFrac₂_eq_one_sub_fastFrac₁`), `quasiSteady₁` (`quasiSteady₁_def`), and
  `quasiSteady₂` (`quasiSteady₂_def`, `quasiSteady₁_add_quasiSteady₂`), the exact switching balance
  residual under `Γᵢ(ρ) = Γ̃ᵢ(ρ) / ε`, and uniform `O(ε)` convergence to the quasi-steady
  relation as `ε → 0⁺`.
* **Effective density-dependent coefficients and divergence-form PDE**: `effectiveDiffusivity`
  `D(ρ) = (quasiSteady₁)'(ρ)` and `effectiveProliferation` `r(ρ) = Γ₁(ρ)(1 - ρ)/(Γ₁(ρ) + Γ₂(ρ))`,
  the spatial Laplacian–divergence identity `Δ (quasiSteady₁ ∘ u) = div (D(u) ∇u)`, and the
  resulting scalar reaction–diffusion PDE `IsFastLimitSol`.
* **Signs, monotonicity, and hypothesis sharpness**: `0 ≤ D(ρ)` for all `ρ ≥ 0` and
  `r'(ρ) ≤ 0` (as well as `AntitoneOn r [0, 1]`) under `IsMonotoneSwitching`, together with
  explicit sharpness counterexamples showing why `MonotoneOn Γ₂` (for `D ≥ 0`) and `ρ ≤ 1` (for
  `r' ≤ 0`) cannot be dropped.
* **Small-density degenerate diffusion asymptotics**: when `Γ₂(0) = 0` and `Γ₁(0) ≠ 0`,
  `D(0) = 0`, `D'(0) = 2 Γ₂'(0) / Γ₁(0)`, and `D(ρ) - (2 Γ₂'(0) / Γ₁(0)) ρ = O(ρ²)` as `ρ → 0`.
* **Constant switching and Fisher–KPP reduction**: `IsFKPPDiffSol` and
  `IsFKPPDiffTravelingFront` for `∂ₜ ρ = θ Δ ρ + (1 - θ) ρ (1 - ρ)`, spatial rescaling
  equivalence with `TauCeti.PDE.IsTravelingFront`, exact travelling-front existence threshold
  `2 √(θ (1 - θ)) ≤ c`, and the universal bound `2 √(θ (1 - θ)) ≤ 1`.

## Main declarations

* `Papers.arxiv_2404_11251.fastFrac₁`, `Papers.arxiv_2404_11251.fastFrac₂`
* `Papers.arxiv_2404_11251.quasiSteady₁`, `Papers.arxiv_2404_11251.quasiSteady₂`
* `Papers.arxiv_2404_11251.IsGoOrGrowSol.fastSwitching_balance_residual`
* `Papers.arxiv_2404_11251.tendsto_sub_quasiSteady_fast_limit`
* `Papers.arxiv_2404_11251.effectiveDiffusivity`,
  `Papers.arxiv_2404_11251.effectiveProliferation`
* `Papers.arxiv_2404_11251.laplacian_quasiSteady₁_eq_spatialDiv`
* `Papers.arxiv_2404_11251.IsFastLimitSol`,
  `Papers.arxiv_2404_11251.isFastLimitSol_of_quasiSteady`
* `Papers.arxiv_2404_11251.IsMonotoneSwitching.effectiveDiffusivity_nonneg`,
  `Papers.arxiv_2404_11251.antitoneOn_effectiveProliferation_Icc`,
  `Papers.arxiv_2404_11251.IsMonotoneSwitching.deriv_effectiveProliferation_nonpos`
* `Papers.arxiv_2404_11251.sharpness_effectiveDiffusivity_neg_of_decreasing_gamma2`,
  `Papers.arxiv_2404_11251.sharpness_deriv_effectiveProliferation_pos_of_gt_one`
* `Papers.arxiv_2404_11251.hasDerivAt_effectiveDiffusivity_zero`,
  `Papers.arxiv_2404_11251.effectiveDiffusivity_isBigO_sq`
* `Papers.arxiv_2404_11251.IsFKPPDiffSol`,
  `Papers.arxiv_2404_11251.IsFKPPDiffTravelingFront`,
  `Papers.arxiv_2404_11251.exists_isFKPPDiffTravelingFront_iff`,
  `Papers.arxiv_2404_11251.fkppDiffMinSpeed_le_one`

## Source correspondence

Formalizes Section 2.1 of `main.tex` (fast reaction scaling,
quasi-steady state fractions, effective density-dependent diffusion and proliferation coefficients,
nonnegativity and monotonicity properties, low-density degenerate-diffusion expansion, and the
constant-switching Fisher–KPP reduction and wave-speed threshold).

## Formalization Notes

* Section 2.1 (line 123): `IsMonotoneSwitching.effectiveDiffusivity_nonneg` additionally requires
  `MonotoneOn Γ₂ (Ici 0)` (`sharpness_effectiveDiffusivity_neg_of_decreasing_gamma2`), and
  `antitoneOn_effectiveProliferation_Icc` /
  `IsMonotoneSwitching.deriv_effectiveProliferation_nonpos` require restricting to `[0, 1]`
  (`sharpness_deriv_effectiveProliferation_pos_of_gt_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_11251

open Asymptotics Filter InnerProductSpace Laplacian PaperLib.Analysis.PDE Set TauCeti.PDE
open scoped Gradient RealInnerProductSpace Topology

/-! ### Fast-switching fractions and quasi-steady reduction -/

section FastSwitchingFractions

/-- Quasi-steady fraction of the invasive phenotype `ρ₁ / ρ = Γ₂(ρ) / (Γ₁(ρ) + Γ₂(ρ))`. -/
def fastFrac₁ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ)

theorem fastFrac₁_def (Γ₁ Γ₂ : ℝ → ℝ) :
    fastFrac₁ Γ₁ Γ₂ = fun ρ ↦ Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

@[simp, grind =]
theorem fastFrac₁_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    fastFrac₁ Γ₁ Γ₂ ρ = Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

/-- Quasi-steady fraction of the proliferative phenotype `ρ₂ / ρ = Γ₁(ρ) / (Γ₁(ρ) + Γ₂(ρ))`. -/
def fastFrac₂ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Γ₁ ρ / (Γ₁ ρ + Γ₂ ρ)

theorem fastFrac₂_def (Γ₁ Γ₂ : ℝ → ℝ) :
    fastFrac₂ Γ₁ Γ₂ = fun ρ ↦ Γ₁ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

@[simp, grind =]
theorem fastFrac₂_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    fastFrac₂ Γ₁ Γ₂ ρ = Γ₁ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

theorem fastFrac₁_add_fastFrac₂ {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    fastFrac₁ Γ₁ Γ₂ ρ + fastFrac₂ Γ₁ Γ₂ ρ = 1 := by
  rw [fastFrac₁_apply, fastFrac₂_apply]
  field_simp [hsum]
  ring

theorem fastFrac₂_eq_one_sub_fastFrac₁ {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    fastFrac₂ Γ₁ Γ₂ ρ = 1 - fastFrac₁ Γ₁ Γ₂ ρ := by
  linarith [fastFrac₁_add_fastFrac₂ hsum]

theorem fastFrac₁_nonneg {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    0 ≤ fastFrac₁ Γ₁ Γ₂ ρ :=
  div_nonneg h₂ (add_nonneg h₁ h₂)

theorem fastFrac₂_nonneg {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    0 ≤ fastFrac₂ Γ₁ Γ₂ ρ :=
  div_nonneg h₁ (add_nonneg h₁ h₂)

theorem fastFrac₁_le_one {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    fastFrac₁ Γ₁ Γ₂ ρ ≤ 1 := by
  rw [fastFrac₁_apply]
  by_cases hsum : Γ₁ ρ + Γ₂ ρ = 0
  · simp [hsum]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum))).mpr
      (le_add_of_nonneg_left h₁)

theorem fastFrac₂_le_one {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    fastFrac₂ Γ₁ Γ₂ ρ ≤ 1 := by
  rw [fastFrac₂_apply]
  by_cases hsum : Γ₁ ρ + Γ₂ ρ = 0
  · simp [hsum]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum))).mpr
      (le_add_of_nonneg_right h₂)

theorem fastFrac₁_mem_Icc {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    fastFrac₁ Γ₁ Γ₂ ρ ∈ Icc 0 1 :=
  ⟨fastFrac₁_nonneg h₁ h₂, fastFrac₁_le_one h₁ h₂⟩

theorem fastFrac₂_mem_Icc {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) :
    fastFrac₂ Γ₁ Γ₂ ρ ∈ Icc 0 1 :=
  ⟨fastFrac₂_nonneg h₁ h₂, fastFrac₂_le_one h₁ h₂⟩

theorem fastFrac₁_mem_Ioo {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 < Γ₁ ρ) (h₂ : 0 < Γ₂ ρ) :
    fastFrac₁ Γ₁ Γ₂ ρ ∈ Ioo 0 1 :=
  ⟨div_pos h₂ (add_pos h₁ h₂), (div_lt_one (add_pos h₁ h₂)).mpr (lt_add_of_pos_left _ h₁)⟩

theorem fastFrac₂_mem_Ioo {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (h₁ : 0 < Γ₁ ρ) (h₂ : 0 < Γ₂ ρ) :
    fastFrac₂ Γ₁ Γ₂ ρ ∈ Ioo 0 1 :=
  ⟨div_pos h₁ (add_pos h₁ h₂), (div_lt_one (add_pos h₁ h₂)).mpr (lt_add_of_pos_right _ h₂)⟩

@[simp]
theorem fastFrac₁_const (γ₁ γ₂ ρ : ℝ) :
    fastFrac₁ (constSwitching γ₁) (constSwitching γ₂) ρ = γ₂ / (γ₁ + γ₂) :=
  rfl

@[simp]
theorem fastFrac₂_const (γ₁ γ₂ ρ : ℝ) :
    fastFrac₂ (constSwitching γ₁) (constSwitching γ₂) ρ = γ₁ / (γ₁ + γ₂) :=
  rfl

/-- Quasi-steady density of the invasive phenotype `ρ ↦ (Γ₂(ρ) / (Γ₁(ρ) + Γ₂(ρ))) * ρ`. -/
def quasiSteady₁ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  fastFrac₁ Γ₁ Γ₂ ρ * ρ

theorem quasiSteady₁_def (Γ₁ Γ₂ : ℝ → ℝ) :
    quasiSteady₁ Γ₁ Γ₂ = fun ρ ↦ fastFrac₁ Γ₁ Γ₂ ρ * ρ :=
  rfl

@[simp, grind =]
theorem quasiSteady₁_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    quasiSteady₁ Γ₁ Γ₂ ρ = fastFrac₁ Γ₁ Γ₂ ρ * ρ :=
  rfl

/-- Quasi-steady density of the proliferative phenotype `ρ ↦ (Γ₁(ρ) / (Γ₁(ρ) + Γ₂(ρ))) * ρ`. -/
def quasiSteady₂ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  fastFrac₂ Γ₁ Γ₂ ρ * ρ

theorem quasiSteady₂_def (Γ₁ Γ₂ : ℝ → ℝ) :
    quasiSteady₂ Γ₁ Γ₂ = fun ρ ↦ fastFrac₂ Γ₁ Γ₂ ρ * ρ :=
  rfl

@[simp, grind =]
theorem quasiSteady₂_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    quasiSteady₂ Γ₁ Γ₂ ρ = fastFrac₂ Γ₁ Γ₂ ρ * ρ :=
  rfl

private lemma quasiSteady₁_zero (Γ₁ Γ₂ : ℝ → ℝ) : quasiSteady₁ Γ₁ Γ₂ 0 = 0 := by simp

private lemma quasiSteady₂_zero (Γ₁ Γ₂ : ℝ → ℝ) : quasiSteady₂ Γ₁ Γ₂ 0 = 0 := by simp

theorem quasiSteady₁_nonneg {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) (hρ : 0 ≤ ρ) : 0 ≤ quasiSteady₁ Γ₁ Γ₂ ρ :=
  mul_nonneg (fastFrac₁_nonneg h₁ h₂) hρ

theorem quasiSteady₂_nonneg {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) (hρ : 0 ≤ ρ) : 0 ≤ quasiSteady₂ Γ₁ Γ₂ ρ :=
  mul_nonneg (fastFrac₂_nonneg h₁ h₂) hρ

theorem quasiSteady₁_add_quasiSteady₂ {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ} (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    quasiSteady₁ Γ₁ Γ₂ ρ + quasiSteady₂ Γ₁ Γ₂ ρ = ρ := by
  rw [quasiSteady₁_apply, quasiSteady₂_apply, ← add_mul, fastFrac₁_add_fastFrac₂ hsum, one_mul]

theorem quasiSteady₁_mul_eq_quasiSteady₂_mul {Γ₁ Γ₂ : ℝ → ℝ} (ρ : ℝ) :
    quasiSteady₁ Γ₁ Γ₂ ρ * Γ₁ ρ = quasiSteady₂ Γ₁ Γ₂ ρ * Γ₂ ρ := by
  rw [quasiSteady₁_apply, quasiSteady₂_apply, fastFrac₁_apply, fastFrac₂_apply]
  ring

/-- Any splitting `ρ₁ + ρ₂ = ρ` satisfying the switching equilibrium `ρ₁ Γ₁(ρ) = ρ₂ Γ₂(ρ)` with
`Γ₁(ρ) + Γ₂(ρ) ≠ 0` coincides with the quasi-steady densities `(quasiSteady₁, quasiSteady₂)`. -/
theorem eq_quasiSteady_of_switching_balance {Γ₁ Γ₂ : ℝ → ℝ} {ρ₁ ρ₂ ρ : ℝ}
    (hadd : ρ₁ + ρ₂ = ρ) (hbal : ρ₁ * Γ₁ ρ = ρ₂ * Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    ρ₁ = quasiSteady₁ Γ₁ Γ₂ ρ ∧ ρ₂ = quasiSteady₂ Γ₁ Γ₂ ρ := by
  have h1 : ρ₁ * (Γ₁ ρ + Γ₂ ρ) = Γ₂ ρ * ρ := by
    calc
      ρ₁ * (Γ₁ ρ + Γ₂ ρ) = ρ₁ * Γ₁ ρ + ρ₁ * Γ₂ ρ := by ring
      _ = ρ₂ * Γ₂ ρ + ρ₁ * Γ₂ ρ := by rw [hbal]
      _ = Γ₂ ρ * ρ := by rw [← hadd]; ring
  have hρ₁ : ρ₁ = quasiSteady₁ Γ₁ Γ₂ ρ := by
    rw [quasiSteady₁_apply, fastFrac₁_apply]
    field_simp [hsum]
    linarith [h1]
  exact ⟨hρ₁, by linarith [hadd, hρ₁, quasiSteady₁_add_quasiSteady₂ hsum]⟩

/-- Exact switching-balance residual under `ε`-scaled switching rates `Γ̃ᵢ(ρ) / ε`. -/
theorem IsGoOrGrowSol.fastSwitching_balance_residual {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ} {ε : ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) ρ₁ ρ₂)
    (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    ρ₁ t x * Γ₁Tilde (ρ₁ t x + ρ₂ t x) - ρ₂ t x * Γ₂Tilde (ρ₁ t x + ρ₂ t x) =
      ε * (Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t) := by
  have hpde := h.pde_one ht x
  have hmul : ε * deriv (fun s ↦ ρ₁ s x) t =
      ε * Δ (ρ₁ t) x - (ρ₁ t x * Γ₁Tilde (ρ₁ t x + ρ₂ t x) -
        ρ₂ t x * Γ₂Tilde (ρ₁ t x + ρ₂ t x)) := by
    rw [hpde]
    field_simp [hε]
    ring
  linarith

/-- Exact deviation of the invasive density `ρ₁` from its quasi-steady value under `ε`-scaled
switching rates `Γ̃ᵢ(ρ) / ε`. -/
theorem IsGoOrGrowSol.sub_quasiSteady₁_eq {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ} {ε : ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) ρ₁ ρ₂)
    (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d))
    (hsum : Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x) ≠ 0) :
    ρ₁ t x - quasiSteady₁ Γ₁Tilde Γ₂Tilde (ρ₁ t x + ρ₂ t x) =
      ε * (Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t) /
        (Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x)) := by
  have hres := h.fastSwitching_balance_residual hε ht x
  rw [quasiSteady₁_apply, fastFrac₁_apply]
  field_simp [hsum]
  linarith [hres]

/-- Exact deviation of the proliferative density `ρ₂` from its quasi-steady value under `ε`-scaled
switching rates `Γ̃ᵢ(ρ) / ε`. -/
theorem IsGoOrGrowSol.sub_quasiSteady₂_eq {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ} {ε : ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) ρ₁ ρ₂)
    (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d))
    (hsum : Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x) ≠ 0) :
    ρ₂ t x - quasiSteady₂ Γ₁Tilde Γ₂Tilde (ρ₁ t x + ρ₂ t x) =
      -(ε * (Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t)) /
        (Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x)) := by
  have h1 := h.sub_quasiSteady₁_eq hε ht x hsum
  have hadd := quasiSteady₁_add_quasiSteady₂ (Γ₁ := Γ₁Tilde) (Γ₂ := Γ₂Tilde) hsum
  rw [neg_div]
  linarith [h1, hadd]

/-- Uniform pointwise `O(|ε|)` bound on the quasi-steady error of `ρ₁`. -/
theorem IsGoOrGrowSol.abs_sub_quasiSteady₁_le {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ} {ε : ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) ρ₁ ρ₂)
    (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) {M δ : ℝ}
    (hM : |Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t| ≤ M)
    (hδ : 0 < δ) (hsum : δ ≤ Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x)) :
    |ρ₁ t x - quasiSteady₁ Γ₁Tilde Γ₂Tilde (ρ₁ t x + ρ₂ t x)| ≤ (M / δ) * |ε| := by
  have hpos : 0 < Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x) := hδ.trans_le hsum
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hM
  rw [h.sub_quasiSteady₁_eq hε ht x hpos.ne', abs_div, abs_mul, abs_of_pos hpos]
  calc
    |ε| * |Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t| /
        (Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x))
      ≤ |ε| * M / δ := by gcongr
    _ = (M / δ) * |ε| := by ring

/-- Uniform pointwise `O(|ε|)` bound on the quasi-steady error of `ρ₂`. -/
theorem IsGoOrGrowSol.abs_sub_quasiSteady₂_le {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ} {ε : ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) ρ₁ ρ₂)
    (hε : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) {M δ : ℝ}
    (hM : |Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t| ≤ M)
    (hδ : 0 < δ) (hsum : δ ≤ Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x)) :
    |ρ₂ t x - quasiSteady₂ Γ₁Tilde Γ₂Tilde (ρ₁ t x + ρ₂ t x)| ≤ (M / δ) * |ε| := by
  have hpos : 0 < Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x) := hδ.trans_le hsum
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans hM
  rw [h.sub_quasiSteady₂_eq hε ht x hpos.ne', abs_div, abs_neg, abs_mul, abs_of_pos hpos]
  calc
    |ε| * |Δ (ρ₁ t) x - deriv (fun s ↦ ρ₁ s x) t| /
        (Γ₁Tilde (ρ₁ t x + ρ₂ t x) + Γ₂Tilde (ρ₁ t x + ρ₂ t x))
      ≤ |ε| * M / δ := by gcongr
    _ = (M / δ) * |ε| := by ring

/-- In the fast-switching limit `ε → 0⁺`, any family `(ρ₁^ε, ρ₂^ε)` solving the `ε`-scaled
system with uniformly bounded residual `|Δ ρ₁^ε - ∂ₜ ρ₁^ε| ≤ M` and uniformly positive rate sum
`Γ̃₁ + Γ̃₂ ≥ δ > 0` satisfies `ρᵢ^ε - quasiSteadyᵢ(ρ^ε) = O(ε)`. -/
theorem sub_quasiSteady_isBigO_fast_limit {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ}
    {ρ₁ε ρ₂ε : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {M δ : ℝ} (hδ : 0 < δ)
    (hsol : ∀ᶠ ε in 𝓝[>] 0,
      IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) (ρ₁ε ε) (ρ₂ε ε))
    (hM : ∀ᶠ ε in 𝓝[>] 0, |Δ (ρ₁ε ε t) x - deriv (fun s ↦ ρ₁ε ε s x) t| ≤ M)
    (hsum : ∀ᶠ ε in 𝓝[>] 0,
      δ ≤ Γ₁Tilde (ρ₁ε ε t x + ρ₂ε ε t x) + Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x)) :
    (fun ε ↦ ρ₁ε ε t x - quasiSteady₁ Γ₁Tilde Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x)) =O[𝓝[>] 0] id ∧
      (fun ε ↦ ρ₂ε ε t x - quasiSteady₂ Γ₁Tilde Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x)) =O[𝓝[>] 0] id := by
  refine ⟨IsBigO.of_bound (M / δ) ?_, IsBigO.of_bound (M / δ) ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hsol, hM, hsum] with ε hε hs hm hsu
    simpa [Real.norm_eq_abs] using hs.abs_sub_quasiSteady₁_le hε.ne' ht x hm hδ hsu
  · filter_upwards [self_mem_nhdsWithin, hsol, hM, hsum] with ε hε hs hm hsu
    simpa [Real.norm_eq_abs] using hs.abs_sub_quasiSteady₂_le hε.ne' ht x hm hδ hsu

/-- Convergence `ρᵢ^ε - quasiSteadyᵢ(ρ₁^ε + ρ₂^ε) → 0` as `ε → 0⁺` under uniform residual and
rate-sum bounds. -/
theorem tendsto_sub_quasiSteady_fast_limit {d : ℕ} {Γ₁Tilde Γ₂Tilde : ℝ → ℝ}
    {ρ₁ε ρ₂ε : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {M δ : ℝ} (hδ : 0 < δ)
    (hsol : ∀ᶠ ε in 𝓝[>] 0,
      IsGoOrGrowSol (fun r ↦ Γ₁Tilde r / ε) (fun r ↦ Γ₂Tilde r / ε) (ρ₁ε ε) (ρ₂ε ε))
    (hM : ∀ᶠ ε in 𝓝[>] 0, |Δ (ρ₁ε ε t) x - deriv (fun s ↦ ρ₁ε ε s x) t| ≤ M)
    (hsum : ∀ᶠ ε in 𝓝[>] 0,
      δ ≤ Γ₁Tilde (ρ₁ε ε t x + ρ₂ε ε t x) + Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x)) :
    Tendsto (fun ε ↦ ρ₁ε ε t x - quasiSteady₁ Γ₁Tilde Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ρ₂ε ε t x - quasiSteady₂ Γ₁Tilde Γ₂Tilde (ρ₁ε ε t x + ρ₂ε ε t x))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hO₁, hO₂⟩ := sub_quasiSteady_isBigO_fast_limit ht x hδ hsol hM hsum
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨hO₁.trans_tendsto hid, hO₂.trans_tendsto hid⟩

end FastSwitchingFractions

/-! ### Effective diffusivity, proliferation rate, and divergence-form PDE -/

section EffectiveCoefficients

/-- Density-dependent effective diffusion coefficient
`D(ρ) = ((Γ₁(ρ) Γ₂'(ρ) - Γ₁'(ρ) Γ₂(ρ)) / (Γ₁(ρ) + Γ₂(ρ))^2) * ρ + Γ₂(ρ) / (Γ₁(ρ) + Γ₂(ρ))`. -/
def effectiveDiffusivity (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2 * ρ + Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ)

theorem effectiveDiffusivity_def (Γ₁ Γ₂ : ℝ → ℝ) :
    effectiveDiffusivity Γ₁ Γ₂ = fun ρ ↦
      (Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2 * ρ +
        Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

@[simp, grind =]
theorem effectiveDiffusivity_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    effectiveDiffusivity Γ₁ Γ₂ ρ =
      (Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2 * ρ +
        Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

/-- Density-dependent effective per-capita proliferation rate
`r(ρ) = Γ₁(ρ) (1 - ρ) / (Γ₁(ρ) + Γ₂(ρ))`. -/
def effectiveProliferation (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Γ₁ ρ * (1 - ρ) / (Γ₁ ρ + Γ₂ ρ)

theorem effectiveProliferation_def (Γ₁ Γ₂ : ℝ → ℝ) :
    effectiveProliferation Γ₁ Γ₂ = fun ρ ↦ Γ₁ ρ * (1 - ρ) / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

@[simp, grind =]
theorem effectiveProliferation_apply (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    effectiveProliferation Γ₁ Γ₂ ρ = Γ₁ ρ * (1 - ρ) / (Γ₁ ρ + Γ₂ ρ) :=
  rfl

theorem effectiveProliferation_mul_eq_quasiSteady₂ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    effectiveProliferation Γ₁ Γ₂ ρ * ρ = quasiSteady₂ Γ₁ Γ₂ ρ * (1 - ρ) := by
  rw [effectiveProliferation_apply, quasiSteady₂_apply, fastFrac₂_apply]
  ring

theorem effectiveProliferation_mul_eq_fastFrac₂ (Γ₁ Γ₂ : ℝ → ℝ) (ρ : ℝ) :
    effectiveProliferation Γ₁ Γ₂ ρ * ρ = fastFrac₂ Γ₁ Γ₂ ρ * ρ * (1 - ρ) := by
  rw [effectiveProliferation_mul_eq_quasiSteady₂, quasiSteady₂_apply]

theorem hasDerivAt_fastFrac₁ {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    HasDerivAt (fastFrac₁ Γ₁ Γ₂)
      ((Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2) ρ := by
  rw [fastFrac₁_def]
  convert h₂.hasDerivAt.div (h₁.hasDerivAt.fun_add h₂.hasDerivAt) hsum using 1
  ring

theorem hasDerivAt_quasiSteady₁ {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    HasDerivAt (quasiSteady₁ Γ₁ Γ₂) (effectiveDiffusivity Γ₁ Γ₂ ρ) ρ := by
  rw [quasiSteady₁_def]
  convert (hasDerivAt_fastFrac₁ h₁ h₂ hsum).fun_mul (hasDerivAt_id ρ) using 1
  · rfl
  · rw [effectiveDiffusivity_apply, fastFrac₁_apply]
    simp only [id_eq]
    ring

theorem deriv_quasiSteady₁_eq_effectiveDiffusivity {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    deriv (quasiSteady₁ Γ₁ Γ₂) ρ = effectiveDiffusivity Γ₁ Γ₂ ρ :=
  (hasDerivAt_quasiSteady₁ h₁ h₂ hsum).deriv

theorem contDiffAt_quasiSteady₁ {n : WithTop ℕ∞} {Γ₁ Γ₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : ContDiffAt ℝ n Γ₁ r) (h₂ : ContDiffAt ℝ n Γ₂ r) (hsum : Γ₁ r + Γ₂ r ≠ 0) :
    ContDiffAt ℝ n (quasiSteady₁ Γ₁ Γ₂) r :=
  (h₂.div (h₁.add h₂) hsum).mul contDiffAt_id

theorem effectiveDiffusivity_eventuallyEq_deriv_quasiSteady₁ {Γ₁ Γ₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : ContDiffAt ℝ 1 Γ₁ r) (h₂ : ContDiffAt ℝ 1 Γ₂ r) (hsum : Γ₁ r + Γ₂ r ≠ 0) :
    effectiveDiffusivity Γ₁ Γ₂ =ᶠ[𝓝 r] deriv (quasiSteady₁ Γ₁ Γ₂) := by
  have hev₁ : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Γ₁ y :=
    (h₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev₂ : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Γ₂ y :=
    (h₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_ne : ∀ᶠ y in 𝓝 r, Γ₁ y + Γ₂ y ≠ 0 :=
    (h₁.continuousAt.add h₂.continuousAt).eventually_ne hsum
  filter_upwards [hev₁, hev₂, hev_ne] with y hy₁ hy₂ hys
  exact (deriv_quasiSteady₁_eq_effectiveDiffusivity hy₁ hy₂ hys).symm

private lemma contDiffAt_deriv_of_contDiffAt_succ {n : ℕ} {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f r) : ContDiffAt ℝ n (deriv f) r := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) r := hf.fderiv_right le_rfl
  have hev : ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) ∘ fderiv ℝ f = deriv f := by
    funext y
    simp
  rw [← hev]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r hfd

theorem contDiffAt_effectiveDiffusivity {n : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : ContDiffAt ℝ (n + 1 : ℕ) Γ₁ r) (h₂ : ContDiffAt ℝ (n + 1 : ℕ) Γ₂ r)
    (hsum : Γ₁ r + Γ₂ r ≠ 0) :
    ContDiffAt ℝ n (effectiveDiffusivity Γ₁ Γ₂) r := by
  have hn : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast
    exact Nat.succ_pos n
  have hev := effectiveDiffusivity_eventuallyEq_deriv_quasiSteady₁ (h₁.of_le hn) (h₂.of_le hn) hsum
  exact (contDiffAt_deriv_of_contDiffAt_succ
    (contDiffAt_quasiSteady₁ h₁ h₂ hsum)).congr_of_eventuallyEq hev

theorem differentiableAt_effectiveDiffusivity {Γ₁ Γ₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : ContDiffAt ℝ 2 Γ₁ r) (h₂ : ContDiffAt ℝ 2 Γ₂ r) (hsum : Γ₁ r + Γ₂ r ≠ 0) :
    DifferentiableAt ℝ (effectiveDiffusivity Γ₁ Γ₂) r :=
  (contDiffAt_effectiveDiffusivity (n := 1) h₁ h₂ hsum).differentiableAt (by norm_num)

private lemma differentiableAt_spatialGrad {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (spatialGrad u) x := by
  have hEq : spatialGrad u =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ u :=
    funext fun y ↦ spatialGrad_eq_gradient u y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).differentiableAt.comp x
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private lemma spatialGrad_comp_real {d : ℕ} {F : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F (u x))
    (hu : DifferentiableAt ℝ u x) :
    spatialGrad (fun y ↦ F (u y)) x = deriv F (u x) • spatialGrad u x := by
  ext i
  have hfd : fderiv ℝ (fun y ↦ F (u y)) x = deriv F (u x) • fderiv ℝ u x :=
    (hF.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
  rw [PiLp.smul_apply, spatialGrad_apply, partialDeriv_apply, hfd, smul_apply,
    spatialGrad_apply, partialDeriv_apply]

/-- **Spatial divergence identity**: for `u : ℝ^d → ℝ` of class `C²` at `x` and `Γ₁, Γ₂` of
class `C²` at `u x` with `Γ₁ (u x) + Γ₂ (u x) ≠ 0`,
`Δ (quasiSteady₁ Γ₁ Γ₂ ∘ u) x = div (D(u) ∇u) x`. -/
theorem laplacian_quasiSteady₁_eq_spatialDiv {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (h₁ : ContDiffAt ℝ 2 Γ₁ (u x)) (h₂ : ContDiffAt ℝ 2 Γ₂ (u x))
    (hsum : Γ₁ (u x) + Γ₂ (u x) ≠ 0) :
    Δ (fun y ↦ quasiSteady₁ Γ₁ Γ₂ (u y)) x =
      spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (u y) • spatialGrad u y) x := by
  have hq : ContDiffAt ℝ 2 (quasiSteady₁ Γ₁ Γ₂) (u x) := contDiffAt_quasiSteady₁ h₁ h₂ hsum
  have hD : DifferentiableAt ℝ (effectiveDiffusivity Γ₁ Γ₂) (u x) :=
    differentiableAt_effectiveDiffusivity h₁ h₂ hsum
  have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hDu : DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (u y)) x := hD.comp x hud
  have hev := effectiveDiffusivity_eventuallyEq_deriv_quasiSteady₁
    (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) hsum
  have hval_eq : effectiveDiffusivity Γ₁ Γ₂ (u x) = deriv (quasiSteady₁ Γ₁ Γ₂) (u x) :=
    (deriv_quasiSteady₁_eq_effectiveDiffusivity
      (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num)) hsum).symm
  rw [show (fun y ↦ quasiSteady₁ Γ₁ Γ₂ (u y)) = quasiSteady₁ Γ₁ Γ₂ ∘ u from rfl,
    hq.laplacian_comp hu, spatialDiv_smul hDu (differentiableAt_spatialGrad hu),
    spatialGrad_comp_real hD hud, spatialDiv_spatialGrad hu, real_inner_smul_left,
    real_inner_self_eq_norm_sq, spatialGrad_eq_gradient, hev.deriv_eq, hval_eq]

/-- Classical PDE solution predicate for the single-population fast-switching limit equation
`∂ₜ ρ = div (D(ρ) ∇ρ) + r(ρ) ρ` on `ℝ^d × [0, ∞)`. -/
def IsFastLimitSol {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
    (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
    (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
    (∀ t ≥ 0, ∀ x, Γ₁ (ρ t x) + Γ₂ (ρ t x) ≠ 0) ∧
    (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
      spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (ρ t y) • spatialGrad (ρ t) y) x +
        effectiveProliferation Γ₁ Γ₂ (ρ t x) * ρ t x)

theorem isFastLimitSol_def {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFastLimitSol Γ₁ Γ₂ ρ =
      ((∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
        (∀ t ≥ 0, ∀ x, Γ₁ (ρ t x) + Γ₂ (ρ t x) ≠ 0) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
          spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (ρ t y) • spatialGrad (ρ t) y) x +
            effectiveProliferation Γ₁ Γ₂ (ρ t x) * ρ t x)) :=
  rfl

@[simp, grind =]
theorem isFastLimitSol_iff {d : ℕ} (Γ₁ Γ₂ : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFastLimitSol Γ₁ Γ₂ ρ ↔
      (∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
        (∀ t ≥ 0, ∀ x, Γ₁ (ρ t x) + Γ₂ (ρ t x) ≠ 0) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
          spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (ρ t y) • spatialGrad (ρ t) y) x +
            effectiveProliferation Γ₁ Γ₂ (ρ t x) * ρ t x) :=
  Iff.rfl

section FastLimitSolAPI

variable {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

theorem IsFastLimitSol.contDiff (h : IsFastLimitSol Γ₁ Γ₂ ρ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (ρ t) := h.1 t ht

theorem IsFastLimitSol.differentiableAt_time (h : IsFastLimitSol Γ₁ Γ₂ ρ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : DifferentiableAt ℝ (fun s ↦ ρ s x) t := h.2.1 t ht x

theorem IsFastLimitSol.nonneg (h : IsFastLimitSol Γ₁ Γ₂ ρ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ρ t x := h.2.2.1 t ht x

theorem IsFastLimitSol.rate_sum_ne_zero (h : IsFastLimitSol Γ₁ Γ₂ ρ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : Γ₁ (ρ t x) + Γ₂ (ρ t x) ≠ 0 := h.2.2.2.1 t ht x

theorem IsFastLimitSol.pde (h : IsFastLimitSol Γ₁ Γ₂ ρ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ ρ s x) t =
      spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (ρ t y) • spatialGrad (ρ t) y) x +
        effectiveProliferation Γ₁ Γ₂ (ρ t x) * ρ t x := h.2.2.2.2 t ht x

end FastLimitSolAPI

/-- Pointwise equivalence between the total-density evolution equation under exact quasi-steady
fractions and the single-population reaction–diffusion equation with `effectiveDiffusivity` and
`effectiveProliferation`. -/
theorem quasiSteady_totalDensity_pde_eq {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρt : ContDiffAt ℝ 2 (totalDensity ρ₁ ρ₂ t) x)
    (h₁ : ContDiffAt ℝ 2 Γ₁ (totalDensity ρ₁ ρ₂ t x))
    (h₂ : ContDiffAt ℝ 2 Γ₂ (totalDensity ρ₁ ρ₂ t x))
    (hsum : Γ₁ (totalDensity ρ₁ ρ₂ t x) + Γ₂ (totalDensity ρ₁ ρ₂ t x) ≠ 0)
    (hqs₁ : ∀ y, ρ₁ t y = quasiSteady₁ Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t y))
    (hqs₂ : ρ₂ t x = quasiSteady₂ Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t x))
    (hpde : deriv (fun s ↦ totalDensity ρ₁ ρ₂ s x) t =
      Δ (ρ₁ t) x + ρ₂ t x * (1 - totalDensity ρ₁ ρ₂ t x)) :
    deriv (fun s ↦ totalDensity ρ₁ ρ₂ s x) t =
      spatialDiv (fun y ↦ effectiveDiffusivity Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t y) •
        spatialGrad (totalDensity ρ₁ ρ₂ t) y) x +
        effectiveProliferation Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t x) * totalDensity ρ₁ ρ₂ t x := by
  have hρ₁ : ρ₁ t = fun y ↦ quasiSteady₁ Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t y) := funext hqs₁
  rw [hpde, hρ₁, laplacian_quasiSteady₁_eq_spatialDiv hρt h₁ h₂ hsum, hqs₂,
    effectiveProliferation_mul_eq_quasiSteady₂]

/-- Global reduction from exact quasi-steady two-phenotype densities satisfying the total-density
evolution equation to `IsFastLimitSol`. -/
theorem isFastLimitSol_of_quasiSteady {d : ℕ} {Γ₁ Γ₂ : ℝ → ℝ}
    {ρ₁ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ∀ t ≥ 0, ContDiff ℝ 2 (totalDensity ρ₁ ρ₂ t))
    (hdt : ∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ totalDensity ρ₁ ρ₂ s x) t)
    (hnn : ∀ t ≥ 0, ∀ x, 0 ≤ totalDensity ρ₁ ρ₂ t x)
    (hΓ₁ : ContDiff ℝ 2 Γ₁) (hΓ₂ : ContDiff ℝ 2 Γ₂)
    (hsum : ∀ t ≥ 0, ∀ x, Γ₁ (totalDensity ρ₁ ρ₂ t x) + Γ₂ (totalDensity ρ₁ ρ₂ t x) ≠ 0)
    (hqs₁ : ∀ t ≥ 0, ∀ y, ρ₁ t y = quasiSteady₁ Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t y))
    (hqs₂ : ∀ t ≥ 0, ∀ x, ρ₂ t x = quasiSteady₂ Γ₁ Γ₂ (totalDensity ρ₁ ρ₂ t x))
    (hpde : ∀ t ≥ 0, ∀ x, deriv (fun s ↦ totalDensity ρ₁ ρ₂ s x) t =
      Δ (ρ₁ t) x + ρ₂ t x * (1 - totalDensity ρ₁ ρ₂ t x)) :
    IsFastLimitSol Γ₁ Γ₂ (totalDensity ρ₁ ρ₂) :=
  ⟨hcd, hdt, hnn, hsum, fun t ht x ↦
    quasiSteady_totalDensity_pde_eq (hcd t ht).contDiffAt hΓ₁.contDiffAt hΓ₂.contDiffAt
      (hsum t ht x) (hqs₁ t ht) (hqs₂ t ht x) (hpde t ht x)⟩

end EffectiveCoefficients

/-! ### Sign of `D(ρ)`, monotonicity of `r(ρ)`, and hypothesis sharpness -/

section DiffusivityAndProliferationSign

private lemma antitoneOn_Ici_deriv_nonpos {f : ℝ → ℝ} {ρ : ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hρ : 0 ≤ ρ) (hf : DifferentiableAt ℝ f ρ) :
    deriv f ρ ≤ 0 := by
  have hslope : Tendsto (fun t ↦ (f t - f ρ) / (t - ρ)) (𝓝[>] ρ) (𝓝 (deriv f ρ)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    exact (h.mono_left (nhdsWithin_mono ρ fun _ hx ↦ ne_of_gt hx)).congr fun x ↦
      slope_def_field _ _ _
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hρ (hρ.trans ht.le) ht.le))
    (sub_nonneg.mpr ht.le)

private lemma monotoneOn_Ici_deriv_nonneg {f : ℝ → ℝ} {ρ : ℝ}
    (hmono : MonotoneOn f (Ici 0)) (hρ : 0 ≤ ρ) (hf : DifferentiableAt ℝ f ρ) :
    0 ≤ deriv f ρ := by
  have hanti : AntitoneOn (fun y ↦ -f y) (Ici 0) := fun a ha b hb hab ↦ neg_le_neg (hmono ha hb hab)
  have hle := antitoneOn_Ici_deriv_nonpos hanti hρ hf.neg
  have hneg : deriv (fun y ↦ -f y) ρ = -deriv f ρ := hf.hasDerivAt.neg.deriv
  linarith

/-- Pointwise nonnegativity of `effectiveDiffusivity` from nonnegativity of `Γ₁, Γ₂, ρ`,
`Γ₁' ≤ 0`, and `Γ₂' ≥ 0`. -/
theorem effectiveDiffusivity_nonneg_of_deriv {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) (hd₁ : deriv Γ₁ ρ ≤ 0) (hd₂ : 0 ≤ deriv Γ₂ ρ)
    (hρ : 0 ≤ ρ) : 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ := by
  rw [effectiveDiffusivity_apply]
  have hnum : 0 ≤ Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ := by
    nlinarith [mul_nonneg h₁ hd₂, mul_nonpos_of_nonpos_of_nonneg hd₁ h₂]
  exact add_nonneg (mul_nonneg (div_nonneg hnum (sq_nonneg _)) hρ)
    (div_nonneg h₂ (add_nonneg h₁ h₂))

/-- Under `IsMonotoneSwitching`, the effective diffusion coefficient satisfies `D(ρ) ≥ 0` for all
`ρ ≥ 0` at every differentiability point. -/
theorem IsMonotoneSwitching.effectiveDiffusivity_nonneg {Γ₁ Γ₂ : ℝ → ℝ}
    (hmono : IsMonotoneSwitching Γ₁ Γ₂) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) :
    0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ :=
  effectiveDiffusivity_nonneg_of_deriv (hmono.nonneg_one hρ) (hmono.nonneg_two hρ)
    (antitoneOn_Ici_deriv_nonpos hmono.antitoneOn_one hρ h₁)
    (monotoneOn_Ici_deriv_nonneg hmono.monotoneOn_two hρ h₂) hρ

/-- Strict positivity of `effectiveDiffusivity` when `Γ₂(ρ) > 0` (along with `Γ₁(ρ) ≥ 0`,
`Γ₁'(ρ) ≤ 0`, `Γ₂'(ρ) ≥ 0`, `ρ ≥ 0`). -/
theorem effectiveDiffusivity_pos_of_pos {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 < Γ₂ ρ) (hd₁ : deriv Γ₁ ρ ≤ 0) (hd₂ : 0 ≤ deriv Γ₂ ρ)
    (hρ : 0 ≤ ρ) : 0 < effectiveDiffusivity Γ₁ Γ₂ ρ := by
  rw [effectiveDiffusivity_apply]
  have hnum : 0 ≤ Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ := by
    nlinarith [mul_nonneg h₁ hd₂, mul_nonpos_of_nonpos_of_nonneg hd₁ h₂.le]
  have hterm₁ : 0 ≤ (Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2 * ρ :=
    mul_nonneg (div_nonneg hnum (sq_nonneg _)) hρ
  have hterm₂ : 0 < Γ₂ ρ / (Γ₁ ρ + Γ₂ ρ) := div_pos h₂ (add_pos_of_nonneg_of_pos h₁ h₂)
  linarith

/-- Without differentiability, `fastFrac₂ Γ₁ Γ₂` is non-increasing on any set `s` where `Γ₁, Γ₂`
are nonnegative, `Γ₁` is non-increasing, and `Γ₂` is non-decreasing. -/
theorem antitoneOn_fastFrac₂_of_monotone {Γ₁ Γ₂ : ℝ → ℝ} {s : Set ℝ}
    (hnn : ∀ ρ ∈ s, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ) (hanti : AntitoneOn Γ₁ s) (hmono : MonotoneOn Γ₂ s) :
    AntitoneOn (fastFrac₂ Γ₁ Γ₂) s := by
  intro a ha b hb hab
  rw [fastFrac₂_apply, fastFrac₂_apply]
  have ha₁ := (hnn a ha).1
  have ha₂ := (hnn a ha).2
  have hb₁ := (hnn b hb).1
  have hb₂ := (hnn b hb).2
  by_cases hsum_b : Γ₁ b + Γ₂ b = 0
  · rw [show Γ₁ b = 0 by linarith, zero_div]
    exact div_nonneg ha₁ (add_nonneg ha₁ ha₂)
  · have hpos_b : 0 < Γ₁ b + Γ₂ b := lt_of_le_of_ne (add_nonneg hb₁ hb₂) (Ne.symm hsum_b)
    by_cases hsum_a : Γ₁ a + Γ₂ a = 0
    · have ha_zero : Γ₁ a = 0 := by linarith
      have hb_zero : Γ₁ b = 0 := le_antisymm ((hanti ha hb hab).trans_eq ha_zero) hb₁
      rw [ha_zero, hb_zero, zero_div, zero_div]
    · have hpos_a : 0 < Γ₁ a + Γ₂ a := lt_of_le_of_ne (add_nonneg ha₁ ha₂) (Ne.symm hsum_a)
      rw [div_le_div_iff₀ hpos_b hpos_a]
      have h1 : Γ₁ b * Γ₂ a ≤ Γ₁ a * Γ₂ a := mul_le_mul_of_nonneg_right (hanti ha hb hab) ha₂
      have h2 : Γ₁ a * Γ₂ a ≤ Γ₁ a * Γ₂ b := mul_le_mul_of_nonneg_left (hmono ha hb hab) ha₁
      linarith

/-- On the biological density range `[0, 1]`, `effectiveProliferation` is non-increasing whenever
`Γ₁, Γ₂ ≥ 0`, `Γ₁` is non-increasing, and `Γ₂` is non-decreasing (no differentiability required).
-/
theorem antitoneOn_effectiveProliferation_Icc {Γ₁ Γ₂ : ℝ → ℝ}
    (hnn : ∀ ρ ∈ Icc (0 : ℝ) 1, 0 ≤ Γ₁ ρ ∧ 0 ≤ Γ₂ ρ)
    (hanti : AntitoneOn Γ₁ (Icc 0 1)) (hmono : MonotoneOn Γ₂ (Icc 0 1)) :
    AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) := by
  intro a ha b hb hab
  have hfrac : fastFrac₂ Γ₁ Γ₂ b ≤ fastFrac₂ Γ₁ Γ₂ a :=
    antitoneOn_fastFrac₂_of_monotone hnn hanti hmono ha hb hab
  have hfrac_nn_b : 0 ≤ fastFrac₂ Γ₁ Γ₂ b := fastFrac₂_nonneg (hnn b hb).1 (hnn b hb).2
  have heq : ∀ x, effectiveProliferation Γ₁ Γ₂ x = fastFrac₂ Γ₁ Γ₂ x * (1 - x) := fun x ↦ by
    rw [effectiveProliferation_apply, fastFrac₂_apply]
    ring
  rw [heq a, heq b]
  exact mul_le_mul hfrac (sub_le_sub_left hab 1) (sub_nonneg.mpr hb.2) (hfrac_nn_b.trans hfrac)

theorem IsMonotoneSwitching.antitoneOn_effectiveProliferation_Icc {Γ₁ Γ₂ : ℝ → ℝ}
    (h : IsMonotoneSwitching Γ₁ Γ₂) :
    AntitoneOn (effectiveProliferation Γ₁ Γ₂) (Icc 0 1) :=
  Papers.arxiv_2404_11251.antitoneOn_effectiveProliferation_Icc
    (fun _ hρ ↦ ⟨h.nonneg_one hρ.1, h.nonneg_two hρ.1⟩)
    (h.antitoneOn_one.mono Icc_subset_Ici_self)
    (h.monotoneOn_two.mono Icc_subset_Ici_self)

theorem hasDerivAt_effectiveProliferation {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    HasDerivAt (effectiveProliferation Γ₁ Γ₂)
      ((deriv Γ₁ ρ * Γ₂ ρ * (1 - ρ) - Γ₁ ρ * (Γ₁ ρ + Γ₂ ρ) -
        Γ₁ ρ * deriv Γ₂ ρ * (1 - ρ)) / (Γ₁ ρ + Γ₂ ρ) ^ 2) ρ := by
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ρ := by
    simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id ρ)
  have hnum : HasDerivAt (fun x ↦ Γ₁ x * (1 - x)) (deriv Γ₁ ρ * (1 - ρ) + Γ₁ ρ * (-1)) ρ :=
    h₁.hasDerivAt.mul h1x
  have hden : HasDerivAt (fun x ↦ Γ₁ x + Γ₂ x) (deriv Γ₁ ρ + deriv Γ₂ ρ) ρ :=
    h₁.hasDerivAt.add h₂.hasDerivAt
  rw [effectiveProliferation_def]
  convert hnum.div hden hsum using 1
  ring

theorem deriv_effectiveProliferation_eq {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ) (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    deriv (effectiveProliferation Γ₁ Γ₂) ρ =
      (deriv Γ₁ ρ * Γ₂ ρ * (1 - ρ) - Γ₁ ρ * (Γ₁ ρ + Γ₂ ρ) -
        Γ₁ ρ * deriv Γ₂ ρ * (1 - ρ)) / (Γ₁ ρ + Γ₂ ρ) ^ 2 :=
  (hasDerivAt_effectiveProliferation h₁ h₂ hsum).deriv

/-- Derivative sign `r'(ρ) ≤ 0` for `ρ ≤ 1` when `Γ₁, Γ₂ ≥ 0`, `Γ₁' ≤ 0`, `Γ₂' ≥ 0`, and
`Γ₁ + Γ₂ ≠ 0`. -/
theorem deriv_effectiveProliferation_nonpos_of_deriv {Γ₁ Γ₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ Γ₁ ρ) (h₂ : 0 ≤ Γ₂ ρ) (hd₁ : deriv Γ₁ ρ ≤ 0) (hd₂ : 0 ≤ deriv Γ₂ ρ)
    (hρ : ρ ≤ 1) (hf₁ : DifferentiableAt ℝ Γ₁ ρ) (hf₂ : DifferentiableAt ℝ Γ₂ ρ)
    (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0 := by
  rw [deriv_effectiveProliferation_eq hf₁ hf₂ hsum]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have ht₁ : deriv Γ₁ ρ * Γ₂ ρ * (1 - ρ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd₁ h₂) h1ρ
  have ht₂ : 0 ≤ Γ₁ ρ * (Γ₁ ρ + Γ₂ ρ) := mul_nonneg h₁ (add_nonneg h₁ h₂)
  have ht₃ : 0 ≤ Γ₁ ρ * deriv Γ₂ ρ * (1 - ρ) := mul_nonneg (mul_nonneg h₁ hd₂) h1ρ
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- Under `IsMonotoneSwitching`, `r'(ρ) ≤ 0` holds at every differentiability point `ρ ∈ [0, 1]`
with `Γ₁ ρ + Γ₂ ρ ≠ 0`. -/
theorem IsMonotoneSwitching.deriv_effectiveProliferation_nonpos {Γ₁ Γ₂ : ℝ → ℝ}
    (hmono : IsMonotoneSwitching Γ₁ Γ₂) {ρ : ℝ} (hρ : ρ ∈ Icc 0 1)
    (h₁ : DifferentiableAt ℝ Γ₁ ρ) (h₂ : DifferentiableAt ℝ Γ₂ ρ)
    (hsum : Γ₁ ρ + Γ₂ ρ ≠ 0) :
    deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0 :=
  deriv_effectiveProliferation_nonpos_of_deriv (hmono.nonneg_one hρ.1) (hmono.nonneg_two hρ.1)
    (antitoneOn_Ici_deriv_nonpos hmono.antitoneOn_one hρ.1 h₁)
    (monotoneOn_Ici_deriv_nonneg hmono.monotoneOn_two hρ.1 h₂) hρ.2 h₁ h₂ hsum

/-- **Sharpness of `MonotoneOn Γ₂` for `D ≥ 0`**: with constant (non-increasing) `Γ₁(ρ) = 1` and
positive smooth decreasing `Γ₂(ρ) = (1 + ρ²)⁻¹`, the effective diffusivity becomes strictly
negative at `ρ = 2` (`D(2) = -1 / 18 < 0`). -/
theorem sharpness_effectiveDiffusivity_neg_of_decreasing_gamma2 :
    let Γ₁ : ℝ → ℝ := constSwitching 1
    let Γ₂ : ℝ → ℝ := fun ρ ↦ (1 + ρ ^ 2)⁻¹
    ContDiff ℝ ⊤ Γ₁ ∧ ContDiff ℝ ⊤ Γ₂ ∧ Antitone Γ₁ ∧
      (∀ ρ : ℝ, 0 < Γ₁ ρ ∧ 0 < Γ₂ ρ) ∧
      effectiveDiffusivity Γ₁ Γ₂ 2 = -(1 / 18 : ℝ) ∧
      effectiveDiffusivity Γ₁ Γ₂ 2 < 0 := by
  intro Γ₁ Γ₂
  have hden : ∀ ρ : ℝ, (1 : ℝ) + ρ ^ 2 ≠ 0 := fun ρ ↦ by positivity
  have hcd₂ : ContDiff ℝ ⊤ Γ₂ := (contDiff_const.add (contDiff_id.pow 2)).inv hden
  have hpos : ∀ ρ : ℝ, 0 < Γ₁ ρ ∧ 0 < Γ₂ ρ := fun ρ ↦
    ⟨by simp [Γ₁], inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ρ))⟩
  have hd₂ : HasDerivAt Γ₂ (-(2 * (2 : ℝ)) / (1 + (2 : ℝ) ^ 2) ^ 2) 2 :=
    (by simpa using (hasDerivAt_pow 2 (2 : ℝ)).const_add (1 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * 2) 2).inv (hden 2)
  have hval : effectiveDiffusivity Γ₁ Γ₂ 2 = -(1 / 18 : ℝ) := by
    rw [effectiveDiffusivity_apply, deriv_constSwitching, hd₂.deriv]
    simp only [Γ₁, Γ₂, constSwitching_apply]
    norm_num
  exact ⟨contDiff_constSwitching 1, hcd₂, antitone_constSwitching 1, hpos, hval, by linarith⟩

/-- **Sharpness of `ρ ≤ 1` for `r' ≤ 0`**: even when `Γ₁ = hillDecSwitching 1 1` and
`Γ₂ = constSwitching 10` satisfy `IsMonotoneSwitching` and are `C^∞` and strictly positive
everywhere, `r'(3) = 19 / 10201 > 0`. -/
theorem sharpness_deriv_effectiveProliferation_pos_of_gt_one :
    let Γ₁ : ℝ → ℝ := hillDecSwitching 1 1
    let Γ₂ : ℝ → ℝ := constSwitching 10
    IsMonotoneSwitching Γ₁ Γ₂ ∧ ContDiff ℝ ⊤ Γ₁ ∧ ContDiff ℝ ⊤ Γ₂ ∧
      (∀ ρ : ℝ, 0 < Γ₁ ρ ∧ 0 < Γ₂ ρ) ∧
      deriv (effectiveProliferation Γ₁ Γ₂) 3 = (19 / 10201 : ℝ) ∧
      0 < deriv (effectiveProliferation Γ₁ Γ₂) 3 := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    ⟨fun ρ _ ↦ ⟨hillDecSwitching_nonneg zero_le_one 1 ρ, constSwitching_nonneg (by norm_num) ρ⟩,
      antitoneOn_hillDecSwitching zero_le_one one_ne_zero,
      monotoneOn_constSwitching 10 (Ici 0)⟩
  have hcd₁ : ContDiff ℝ ⊤ Γ₁ := contDiff_hillDecSwitching one_ne_zero 1
  have hcd₂ : ContDiff ℝ ⊤ Γ₂ := contDiff_constSwitching 10
  have hpos : ∀ ρ : ℝ, 0 < Γ₁ ρ ∧ 0 < Γ₂ ρ := fun ρ ↦
    ⟨hillDecSwitching_pos zero_lt_one one_ne_zero ρ, by simp [Γ₂]⟩
  have hsum : Γ₁ 3 + Γ₂ 3 ≠ 0 := (add_pos (hpos 3).1 (hpos 3).2).ne'
  have hval : deriv (effectiveProliferation Γ₁ Γ₂) 3 = (19 / 10201 : ℝ) := by
    rw [deriv_effectiveProliferation_eq ((hcd₁.differentiable (by simp)) 3)
        ((hcd₂.differentiable (by simp)) 3) hsum,
      deriv_hillDecSwitching one_ne_zero 1 3, deriv_constSwitching]
    simp only [Γ₁, Γ₂, hillDecSwitching_apply, constSwitching_apply]
    norm_num
  exact ⟨hmono, hcd₁, hcd₂, hpos, hval, by linarith⟩

end DiffusivityAndProliferationSign

/-! ### Small-density degenerate diffusion asymptotics -/

section SmallDensityAsymptotics

theorem effectiveDiffusivity_zero_of_gamma2_zero {Γ₁ Γ₂ : ℝ → ℝ} (hΓ₂ : Γ₂ 0 = 0) :
    effectiveDiffusivity Γ₁ Γ₂ 0 = 0 := by
  simp [effectiveDiffusivity_apply, hΓ₂]

/-- First-order derivative of `effectiveDiffusivity` at `0` when `Γ₂(0) = 0` and `Γ₁(0) ≠ 0`:
`D'(0) = 2 Γ₂'(0) / Γ₁(0)`. -/
theorem hasDerivAt_effectiveDiffusivity_zero {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 Γ₁ 0) (h₂ : ContDiffAt ℝ 2 Γ₂ 0)
    (hΓ₂ : Γ₂ 0 = 0) (hΓ₁ : Γ₁ 0 ≠ 0) :
    HasDerivAt (effectiveDiffusivity Γ₁ Γ₂) (2 * deriv Γ₂ 0 / Γ₁ 0) 0 := by
  have hsum : Γ₁ 0 + Γ₂ 0 ≠ 0 := by simpa [hΓ₂] using hΓ₁
  let q : ℝ → ℝ := fun ρ ↦ (Γ₁ ρ * deriv Γ₂ ρ - deriv Γ₁ ρ * Γ₂ ρ) / (Γ₁ ρ + Γ₂ ρ) ^ 2
  have hq_cont : ContinuousAt q 0 :=
    ((h₁.continuousAt.mul (contDiffAt_deriv_of_contDiffAt_succ (n := 1) h₂).continuousAt).sub
      ((contDiffAt_deriv_of_contDiffAt_succ (n := 1) h₁).continuousAt.mul h₂.continuousAt)).div
      ((h₁.continuousAt.add h₂.continuousAt).pow 2) (pow_ne_zero 2 hsum)
  have hq0 : q 0 = deriv Γ₂ 0 / Γ₁ 0 := by
    simp only [q, hΓ₂, mul_zero, sub_zero, add_zero]
    field_simp [hΓ₁]
  have hterm₁ : HasDerivAt (fun ρ ↦ q ρ * ρ) (deriv Γ₂ 0 / Γ₁ 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hq0 ▸ hq_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [slope_def_field, mul_zero, sub_zero, sub_zero,
      mul_div_cancel_right₀ _ (mem_compl_singleton_iff.mp hρ)]
  have hterm₂ : HasDerivAt (fastFrac₁ Γ₁ Γ₂) (deriv Γ₂ 0 / Γ₁ 0) 0 := by
    have h := hasDerivAt_fastFrac₁ (h₁.differentiableAt (by norm_num))
      (h₂.differentiableAt (by norm_num)) hsum
    have hval : (Γ₁ 0 * deriv Γ₂ 0 - deriv Γ₁ 0 * Γ₂ 0) / (Γ₁ 0 + Γ₂ 0) ^ 2 =
        deriv Γ₂ 0 / Γ₁ 0 := by
      simp only [hΓ₂, mul_zero, sub_zero, add_zero]
      field_simp [hΓ₁]
    rwa [hval] at h
  have heq : effectiveDiffusivity Γ₁ Γ₂ = fun ρ ↦ q ρ * ρ + fastFrac₁ Γ₁ Γ₂ ρ := rfl
  rw [heq]
  convert hterm₁.fun_add hterm₂ using 1
  ring

theorem deriv_effectiveDiffusivity_zero {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 Γ₁ 0) (h₂ : ContDiffAt ℝ 2 Γ₂ 0)
    (hΓ₂ : Γ₂ 0 = 0) (hΓ₁ : Γ₁ 0 ≠ 0) :
    deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 2 * deriv Γ₂ 0 / Γ₁ 0 :=
  (hasDerivAt_effectiveDiffusivity_zero h₁ h₂ hΓ₂ hΓ₁).deriv

/-- Little-`o` small-density approximation `D(ρ) - (2 Γ₂'(0) / Γ₁(0)) ρ = o(ρ)` as `ρ → 0` under
`C²` switching rates with `Γ₂(0) = 0` and `Γ₁(0) ≠ 0`. -/
theorem effectiveDiffusivity_isLittleO_id {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 2 Γ₁ 0) (h₂ : ContDiffAt ℝ 2 Γ₂ 0)
    (hΓ₂ : Γ₂ 0 = 0) (hΓ₁ : Γ₁ 0 ≠ 0) :
    (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - (2 * deriv Γ₂ 0 / Γ₁ 0) * ρ) =o[𝓝 0] id := by
  have heq₁ : (fun x' : ℝ ↦ effectiveDiffusivity Γ₁ Γ₂ x' - effectiveDiffusivity Γ₁ Γ₂ 0 -
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * deriv Γ₂ 0 / Γ₁ 0)) (x' - 0)) =
      fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - (2 * deriv Γ₂ 0 / Γ₁ 0) * ρ := by
    funext ρ
    rw [effectiveDiffusivity_zero_of_gamma2_zero hΓ₂, sub_zero, sub_zero,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, mul_comm]
  have heq₂ : (fun x' : ℝ ↦ x' - 0) = id := funext sub_zero
  rw [← heq₁, ← heq₂]
  exact (hasDerivAt_effectiveDiffusivity_zero h₁ h₂ hΓ₂ hΓ₁).hasFDerivAt.isLittleO

private lemma exists_abs_lt_mvt_zero {f : ℝ → ℝ} {r ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ : |ρ| < r)
    (hr : ∀ ⦃y : ℝ⦄, dist y 0 < r → DifferentiableAt ℝ f y) :
    ∃ ξ, ξ ≠ 0 ∧ |ξ| < |ρ| ∧ f ρ - f 0 = deriv f ξ * ρ := by
  have hr' : ∀ ⦃y : ℝ⦄, |y| ≤ |ρ| → DifferentiableAt ℝ f y := fun y hy ↦
    hr (by simpa [Real.dist_eq] using hy.trans_lt hρ)
  rcases lt_or_gt_of_ne hρ0 with hlt | hgt
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun y hy ↦ (hr' (abs_le.mpr ⟨(neg_abs_le _).trans hy.1,
        hy.2.trans (abs_nonneg _)⟩)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hr' (abs_le.mpr ⟨(neg_abs_le _).trans hy.1.le,
        hy.2.le.trans (abs_nonneg _)⟩)).hasDerivAt)
    refine ⟨ξ, hξ.2.ne,
      abs_lt.mpr ⟨(neg_abs_le _).trans_lt hξ.1, hξ.2.trans_le (abs_nonneg _)⟩, ?_⟩
    have h1 : deriv f ξ * (0 - ρ) = f 0 - f ρ := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hξeq
    linarith
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      (fun y hy ↦ (hr' (abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans hy.1,
        hy.2.trans (le_abs_self _)⟩)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hr' (abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans hy.1.le,
        hy.2.le.trans (le_abs_self _)⟩)).hasDerivAt)
    refine ⟨ξ, hξ.1.ne',
      abs_lt.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans_lt hξ.1,
        hξ.2.trans_le (le_abs_self _)⟩, ?_⟩
    have h1 : deriv f ξ * (ρ - 0) = f ρ - f 0 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hξeq
    linarith

/-- Quadratic error bound `D(ρ) - (2 Γ₂'(0) / Γ₁(0)) ρ = O(ρ²)` as `ρ → 0` under `C³`
switching rates with `Γ₂(0) = 0` and `Γ₁(0) ≠ 0`. -/
theorem effectiveDiffusivity_isBigO_sq {Γ₁ Γ₂ : ℝ → ℝ}
    (h₁ : ContDiffAt ℝ 3 Γ₁ 0) (h₂ : ContDiffAt ℝ 3 Γ₂ 0)
    (hΓ₂ : Γ₂ 0 = 0) (hΓ₁ : Γ₁ 0 ≠ 0) :
    (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - (2 * deriv Γ₂ 0 / Γ₁ 0) * ρ) =O[𝓝 0]
      (fun ρ ↦ ρ ^ 2) := by
  have hsum : Γ₁ 0 + Γ₂ 0 ≠ 0 := by simpa [hΓ₂] using hΓ₁
  have hD_cd : ContDiffAt ℝ 2 (effectiveDiffusivity Γ₁ Γ₂) 0 :=
    contDiffAt_effectiveDiffusivity (n := 2) h₁ h₂ hsum
  have hD0 : effectiveDiffusivity Γ₁ Γ₂ 0 = 0 := effectiveDiffusivity_zero_of_gamma2_zero hΓ₂
  have hD'0 : deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 2 * deriv Γ₂ 0 / Γ₁ 0 :=
    deriv_effectiveDiffusivity_zero (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) hΓ₂ hΓ₁
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hD_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have hD'_bigO : (fun ξ ↦ deriv (effectiveDiffusivity Γ₁ Γ₂) ξ -
      deriv (effectiveDiffusivity Γ₁ Γ₂) 0) =O[𝓝 0] (fun ξ ↦ ξ) := by
    simpa [sub_zero] using
      ((contDiffAt_deriv_of_contDiffAt_succ (n := 1) hD_cd).differentiableAt
        (by norm_num)).hasFDerivAt.isBigO_sub
  obtain ⟨C, hC_ev⟩ := hD'_bigO.bound
  obtain ⟨s, hs_pos, hs⟩ := Metric.eventually_nhds_iff.mp hC_ev
  refine IsBigO.of_bound C ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r s, lt_min hr_pos hs_pos, fun ρ hρ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hρ
  by_cases hρ0 : ρ = 0
  · rw [hρ0, hD0]
    simp
  · obtain ⟨ξ, hξ0, hξ_abs, hξeq⟩ := exists_abs_lt_mvt_zero hρ0 (hρ.trans_le (min_le_left _ _)) hr
    have hCξ : |deriv (effectiveDiffusivity Γ₁ Γ₂) ξ -
        deriv (effectiveDiffusivity Γ₁ Γ₂) 0| ≤ C * |ξ| := by
      simpa [Real.norm_eq_abs] using hs (by
        rw [Real.dist_eq, sub_zero]
        exact hξ_abs.trans (hρ.trans_le (min_le_right _ _)))
    have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hCξ) (abs_pos.mpr hξ0)
    have hdiff_val : effectiveDiffusivity Γ₁ Γ₂ ρ - (2 * deriv Γ₂ 0 / Γ₁ 0) * ρ =
        (deriv (effectiveDiffusivity Γ₁ Γ₂) ξ - deriv (effectiveDiffusivity Γ₁ Γ₂) 0) * ρ := by
      rw [← hD'0]
      linarith [hD0, hξeq]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ρ), hdiff_val, abs_mul]
    calc
      |deriv (effectiveDiffusivity Γ₁ Γ₂) ξ - deriv (effectiveDiffusivity Γ₁ Γ₂) 0| * |ρ|
        ≤ (C * |ξ|) * |ρ| := mul_le_mul_of_nonneg_right hCξ (abs_nonneg ρ)
      _ ≤ (C * |ρ|) * |ρ| := by gcongr
      _ = C * ρ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Explicit effective diffusivity formula for constant `Γ₁ = γ₁` and linear `Γ₂(ρ) = β ρ`,
together with its `O(ρ²)` degenerate-diffusion expansion around `0`. -/
theorem effectiveDiffusivity_const_linear {γ₁ β : ℝ} (hγ₁ : γ₁ ≠ 0) :
    (∀ ρ : ℝ, effectiveDiffusivity (constSwitching γ₁) (linearSwitching β) ρ =
      (2 * γ₁ * β * ρ + β ^ 2 * ρ ^ 2) / (γ₁ + β * ρ) ^ 2) ∧
      (fun ρ ↦ effectiveDiffusivity (constSwitching γ₁) (linearSwitching β) ρ -
        (2 * β / γ₁) * ρ) =O[𝓝 0] (fun ρ ↦ ρ ^ 2) := by
  refine ⟨fun ρ ↦ ?_, ?_⟩
  · rw [effectiveDiffusivity_apply, deriv_constSwitching, deriv_linearSwitching]
    simp only [constSwitching_apply, linearSwitching_apply]
    by_cases hden : γ₁ + β * ρ = 0
    · simp [hden]
    · field_simp [hden]
      ring
  · have hO := effectiveDiffusivity_isBigO_sq (contDiff_constSwitching γ₁).contDiffAt
      (contDiff_linearSwitching β).contDiffAt (linearSwitching_zero β) hγ₁
    rw [deriv_linearSwitching, constSwitching_apply] at hO
    exact hO

/-- For the Hill-type pair `(hillDecSwitching γ₁ k, hillIncSwitching β k)`, `Γ₂(0) = Γ₂'(0) = 0`,
so the effective diffusivity vanishes quadratically at the origin (`D(ρ) = O(ρ²)`). -/
theorem effectiveDiffusivity_hill_isBigO_sq {γ₁ β k : ℝ} (hγ₁ : γ₁ ≠ 0) (hk : k ≠ 0) :
    effectiveDiffusivity (hillDecSwitching γ₁ k) (hillIncSwitching β k) =O[𝓝 0]
      (fun ρ ↦ ρ ^ 2) := by
  have hO := effectiveDiffusivity_isBigO_sq (contDiff_hillDecSwitching hk γ₁).contDiffAt
    (contDiff_hillIncSwitching hk β).contDiffAt (hillIncSwitching_zero β k)
    (by simpa [hillDecSwitching_zero] using hγ₁)
  rw [deriv_hillIncSwitching_zero hk β, mul_zero, zero_div] at hO
  have heq : (fun ρ ↦ effectiveDiffusivity (hillDecSwitching γ₁ k) (hillIncSwitching β k) ρ -
      0 * ρ) = effectiveDiffusivity (hillDecSwitching γ₁ k) (hillIncSwitching β k) :=
    funext fun _ ↦ by ring
  rwa [heq] at hO

end SmallDensityAsymptotics

/-! ### Constant switching rates and Fisher–KPP reduction -/

section ConstantSwitchingFKPP

theorem effectiveDiffusivity_constSwitching (γ₁ γ₂ ρ : ℝ) :
    effectiveDiffusivity (constSwitching γ₁) (constSwitching γ₂) ρ = γ₂ / (γ₁ + γ₂) := by
  rw [effectiveDiffusivity_apply, deriv_constSwitching, deriv_constSwitching]
  simp

theorem effectiveProliferation_constSwitching {γ₁ γ₂ : ℝ} (hsum : γ₁ + γ₂ ≠ 0) (ρ : ℝ) :
    effectiveProliferation (constSwitching γ₁) (constSwitching γ₂) ρ =
      (1 - γ₂ / (γ₁ + γ₂)) * (1 - ρ) := by
  rw [effectiveProliferation_apply]
  simp only [constSwitching_apply]
  field_simp [hsum]
  ring

/-- The rescaled Fisher–KPP logistic reaction `s ↦ (1 - θ) * (s * (1 - s))`. -/
def fkppReaction (θ s : ℝ) : ℝ :=
  (1 - θ) * (s * (1 - s))

theorem fkppReaction_def (θ : ℝ) :
    fkppReaction θ = fun s ↦ (1 - θ) * (s * (1 - s)) :=
  rfl

@[simp, grind =]
theorem fkppReaction_apply (θ s : ℝ) :
    fkppReaction θ s = (1 - θ) * (s * (1 - s)) :=
  rfl

/-- For every `θ < 1`, `fkppReaction θ` satisfies `TauCeti.PDE.IsFisherKPP`. -/
theorem isFisherKPP_fkppReaction {θ : ℝ} (hθ : θ < 1) : IsFisherKPP (fkppReaction θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  rw [isFisherKPP_iff]
  refine ⟨contDiffOn_const.mul (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)),
    by simp, by simp, fun s hs ↦ mul_pos h1θ (mul_pos hs.1 (sub_pos.mpr hs.2)), ?_⟩
  intro a ha b hb hab
  have h1 : fkppReaction θ a / a = (1 - θ) * (1 - a) := by
    rw [fkppReaction_apply]; field_simp [ha.1.ne']
  have h2 : fkppReaction θ b / b = (1 - θ) * (1 - b) := by
    rw [fkppReaction_apply]; field_simp [hb.1.ne']
  dsimp only
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hab 1) h1θ.le

@[simp]
theorem kppDerivZero_fkppReaction (θ : ℝ) : kppDerivZero (fkppReaction θ) = 1 - θ := by
  have hderiv : HasDerivAt (fkppReaction θ) ((1 - θ) * (1 * (1 - 0) + 0 * (0 - 1))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id (0 : ℝ)))).const_mul (1 - θ)
  have hderiv' : HasDerivWithinAt (fkppReaction θ) (1 - θ) (Icc 0 1) 0 := by
    convert hderiv.hasDerivWithinAt using 1
    ring
  rw [kppDerivZero_def]
  exact hderiv'.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))

@[simp]
theorem kppMinimalSpeed_fkppReaction (θ : ℝ) :
    kppMinimalSpeed (fkppReaction θ) = 2 * Real.sqrt (1 - θ) := by
  rw [kppMinimalSpeed_def, kppDerivZero_fkppReaction]

/-- Classical PDE solution predicate for the rescaled Fisher–KPP equation
`∂ₜ ρ = θ Δ ρ + (1 - θ) ρ (1 - ρ)` on `ℝ^d × [0, ∞)`. -/
def IsFKPPDiffSol {d : ℕ} (θ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
    (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
    (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
    (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
      θ * Δ (ρ t) x + (1 - θ) * (ρ t x * (1 - ρ t x)))

theorem isFKPPDiffSol_def {d : ℕ} (θ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFKPPDiffSol θ ρ =
      ((∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
          θ * Δ (ρ t) x + (1 - θ) * (ρ t x * (1 - ρ t x)))) :=
  rfl

@[simp, grind =]
theorem isFKPPDiffSol_iff {d : ℕ} (θ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFKPPDiffSol θ ρ ↔
      (∀ t ≥ 0, ContDiff ℝ 2 (ρ t)) ∧
        (∀ t ≥ 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
        (∀ t ≥ 0, ∀ x, 0 ≤ ρ t x) ∧
        (∀ t ≥ 0, ∀ x, deriv (fun s ↦ ρ s x) t =
          θ * Δ (ρ t) x + (1 - θ) * (ρ t x * (1 - ρ t x))) :=
  Iff.rfl

/-- For constant switching rates `γ₁ + γ₂ ≠ 0`, `IsFastLimitSol` reduces exactly to the
rescaled Fisher–KPP equation `IsFKPPDiffSol` with `θ = γ₂ / (γ₁ + γ₂)`. -/
theorem isFastLimitSol_constSwitching_iff {d : ℕ} {γ₁ γ₂ : ℝ} (hsum : γ₁ + γ₂ ≠ 0)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFastLimitSol (constSwitching γ₁) (constSwitching γ₂) ρ ↔
      IsFKPPDiffSol (γ₂ / (γ₁ + γ₂)) ρ := by
  have hrhs : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      ContDiffAt ℝ 2 u x →
        spatialDiv (fun y ↦ effectiveDiffusivity (constSwitching γ₁) (constSwitching γ₂) (u y) •
          spatialGrad u y) x +
          effectiveProliferation (constSwitching γ₁) (constSwitching γ₂) (u x) * u x =
        (γ₂ / (γ₁ + γ₂)) * Δ u x +
          (1 - γ₂ / (γ₁ + γ₂)) * (u x * (1 - u x)) := by
    intro u x hu
    simp_rw [effectiveDiffusivity_constSwitching, effectiveProliferation_constSwitching hsum]
    rw [spatialDiv_smul (differentiableAt_const _) (differentiableAt_spatialGrad hu),
      spatialDiv_spatialGrad hu]
    have hzero : spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ γ₂ / (γ₁ + γ₂)) x = 0 := by
      ext i; simp
    rw [hzero, inner_zero_left, zero_add]
    ring
  rw [isFastLimitSol_iff, isFKPPDiffSol_iff]
  constructor
  · rintro ⟨hcd, hdt, hnn, -, hpde⟩
    exact ⟨hcd, hdt, hnn, fun t ht x ↦ by
      rw [hpde t ht x, hrhs (ρ t) x (hcd t ht).contDiffAt]⟩
  · rintro ⟨hcd, hdt, hnn, hpde⟩
    exact ⟨hcd, hdt, hnn, fun _ _ _ ↦ hsum, fun t ht x ↦ by
      rw [hpde t ht x, hrhs (ρ t) x (hcd t ht).contDiffAt]⟩

/-- One-dimensional travelling wave front of speed `c` for the rescaled Fisher–KPP equation
`θ U'' + c U' + (1 - θ) U (1 - U) = 0`. -/
def IsFKPPDiffTravelingFront (θ c : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧
    (∀ z, U z ∈ Ioo 0 1) ∧
    StrictAnti U ∧
    Tendsto U atBot (𝓝 1) ∧
    Tendsto U atTop (𝓝 0) ∧
    (∀ z, θ * deriv (deriv U) z + c * deriv U z + (1 - θ) * (U z * (1 - U z)) = 0)

theorem isFKPPDiffTravelingFront_def (θ c : ℝ) (U : ℝ → ℝ) :
    IsFKPPDiffTravelingFront θ c U =
      (ContDiff ℝ 2 U ∧
        (∀ z, U z ∈ Ioo 0 1) ∧
        StrictAnti U ∧
        Tendsto U atBot (𝓝 1) ∧
        Tendsto U atTop (𝓝 0) ∧
        (∀ z, θ * deriv (deriv U) z + c * deriv U z + (1 - θ) * (U z * (1 - U z)) = 0)) :=
  rfl

@[simp, grind =]
theorem isFKPPDiffTravelingFront_iff (θ c : ℝ) (U : ℝ → ℝ) :
    IsFKPPDiffTravelingFront θ c U ↔
      ContDiff ℝ 2 U ∧
        (∀ z, U z ∈ Ioo 0 1) ∧
        StrictAnti U ∧
        Tendsto U atBot (𝓝 1) ∧
        Tendsto U atTop (𝓝 0) ∧
        (∀ z, θ * deriv (deriv U) z + c * deriv U z + (1 - θ) * (U z * (1 - U z)) = 0) :=
  Iff.rfl

section FKPPFrontAPI

variable {θ c : ℝ} {U : ℝ → ℝ}

theorem IsFKPPDiffTravelingFront.contDiff (hU : IsFKPPDiffTravelingFront θ c U) :
    ContDiff ℝ 2 U := hU.1

theorem IsFKPPDiffTravelingFront.mem_Ioo (hU : IsFKPPDiffTravelingFront θ c U) (z : ℝ) :
    U z ∈ Ioo 0 1 := hU.2.1 z

theorem IsFKPPDiffTravelingFront.strictAnti (hU : IsFKPPDiffTravelingFront θ c U) :
    StrictAnti U := hU.2.2.1

theorem IsFKPPDiffTravelingFront.tendsto_atBot (hU : IsFKPPDiffTravelingFront θ c U) :
    Tendsto U atBot (𝓝 1) := hU.2.2.2.1

theorem IsFKPPDiffTravelingFront.tendsto_atTop (hU : IsFKPPDiffTravelingFront θ c U) :
    Tendsto U atTop (𝓝 0) := hU.2.2.2.2.1

theorem IsFKPPDiffTravelingFront.ode (hU : IsFKPPDiffTravelingFront θ c U) (z : ℝ) :
    θ * deriv (deriv U) z + c * deriv U z + (1 - θ) * (U z * (1 - U z)) = 0 := hU.2.2.2.2.2 z

/-- Every `IsFKPPDiffTravelingFront` profile generates a planar wave solution
`ρ(t, x) = U(⟪r, x⟫ - c t)` of `IsFKPPDiffSol θ` along any unit direction `‖r‖ = 1`. -/
theorem IsFKPPDiffTravelingFront.to_isFKPPDiffSol {d : ℕ}
    (hU : IsFKPPDiffTravelingFront θ c U) {r : EuclideanSpace ℝ (Fin d)} (hr : ‖r‖ = 1) :
    IsFKPPDiffSol θ (fun t x ↦ U (⟪r, x⟫_ℝ - c * t)) := by
  have hU_diff : Differentiable ℝ U := hU.contDiff.differentiable (by norm_num)
  refine ⟨fun t _ ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ (hU.mem_Ioo _).1.le, fun t _ x ↦ ?_⟩
  · have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪r, y⟫_ℝ - c * t) =
          fun y ↦ innerSL ℝ r y + (-c * t) from funext fun y ↦ by
            simp [innerSL_apply_apply]; ring]
      exact (innerSL ℝ r).contDiff.add contDiff_const
    exact hU.contDiff.comp hlin
  · exact (hU_diff _).comp t ((hasDerivAt_const t ⟪r, x⟫_ℝ).fun_sub
      ((hasDerivAt_id t).const_mul c)).differentiableAt
  · set z := ⟪r, x⟫_ℝ - c * t
    have htime_inner : HasDerivAt (fun s ↦ ⟪r, x⟫_ℝ - c * s) (-c) t := by
      simpa using (hasDerivAt_const t ⟪r, x⟫_ℝ).fun_sub ((hasDerivAt_id t).const_mul c)
    have htime : deriv (fun s ↦ U (⟪r, x⟫_ℝ - c * s)) t = -c * deriv U z := by
      simpa [Function.comp_def, mul_comm] using ((hU_diff z).hasDerivAt.comp t htime_inner).deriv
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪r, y⟫_ℝ - c * t
    have hq_eq : q = fun y ↦ innerSL ℝ r y + (-c * t) := funext fun y ↦ by
      simp [q, innerSL_apply_apply]; ring
    have hq_cd : ContDiff ℝ 2 q := by rw [hq_eq]; exact (innerSL ℝ r).contDiff.add contDiff_const
    have hq_fderiv : fderiv ℝ q = fun _ ↦ innerSL ℝ r := funext fun y ↦ by
      rw [hq_eq]; exact ((innerSL ℝ r).hasFDerivAt.add_const _).fderiv
    have hq_grad : ∇ q x = r := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hq_fderiv, innerSL_apply_apply]
    have hq_lap : Δ q x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hq_fderiv, fderiv_const_apply]; simp
    have hlap : Δ (fun y ↦ U (⟪r, y⟫_ℝ - c * t)) x = deriv (deriv U) z := by
      change Δ (U ∘ q) x = deriv (deriv U) z
      rw [hU.contDiff.contDiffAt.laplacian_comp hq_cd.contDiffAt, hq_grad, hr, hq_lap]
      simp [q, z]
    rw [htime, hlap]
    linarith [hU.ode z]

end FKPPFrontAPI

private lemma rescale_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (a s : ℝ) :
    deriv (fun t ↦ U (a * t)) s = a * deriv U (a * s) := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have h := (hd (a * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul a)
  simpa [Function.comp_def, mul_comm] using h.deriv

private lemma rescale_deriv_deriv {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (a s : ℝ) :
    deriv (deriv (fun t ↦ U (a * t))) s = a ^ 2 * deriv (deriv U) (a * s) := by
  have hd_eq : deriv (fun t ↦ U (a * t)) = fun t ↦ a * deriv U (a * t) :=
    funext (rescale_deriv hU a)
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) U := by exact_mod_cast hU
  have hdU : Differentiable ℝ (deriv U) :=
    (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  rw [hd_eq]
  have h1 : HasDerivAt (fun t ↦ deriv U (a * t)) (deriv (deriv U) (a * s) * a) s := by
    simpa [Function.comp_def] using (hdU (a * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul a)
  convert (h1.const_mul a).deriv using 1
  ring

/-- Spatial rescaling equivalence: for `0 < θ`, `U` is a travelling front for
`θ U'' + c U' + (1 - θ) U (1 - U) = 0` if and only if `s ↦ U (√θ * s)` is a
`TauCeti.PDE.IsTravelingFront` of speed `c / √θ` for `fkppReaction θ`. -/
theorem isFKPPDiffTravelingFront_iff_isTravelingFront {θ : ℝ} (hθ : 0 < θ) (c : ℝ) (U : ℝ → ℝ) :
    IsFKPPDiffTravelingFront θ c U ↔
      IsTravelingFront (fkppReaction θ) (c / Real.sqrt θ) (fun s ↦ U (Real.sqrt θ * s)) := by
  set a := Real.sqrt θ
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hθ
  have ha_sq : a ^ 2 = θ := Real.sq_sqrt hθ.le
  let ψ : ℝ → ℝ := fun s ↦ U (a * s)
  have hU_eq : U = fun z ↦ ψ (a⁻¹ * z) := funext fun z ↦ by
    simp [ψ, mul_inv_cancel_left₀ ha_pos.ne']
  have hcd_iff : ContDiff ℝ 2 U ↔ ContDiff ℝ 2 ψ :=
    ⟨fun hU ↦ hU.comp (contDiff_const.mul contDiff_id),
      fun hψ ↦ hU_eq ▸ hψ.comp (contDiff_const.mul contDiff_id)⟩
  have hmem_iff : (∀ z, U z ∈ Ioo 0 1) ↔ (∀ s, ψ s ∈ Ioo 0 1) :=
    ⟨fun h s ↦ h (a * s), fun h z ↦ by simpa [ψ, mul_inv_cancel_left₀ ha_pos.ne'] using h (a⁻¹ * z)⟩
  have hanti_iff : StrictAnti U ↔ StrictAnti ψ :=
    ⟨fun h _ _ hlt ↦ h (mul_lt_mul_of_pos_left hlt ha_pos),
      fun h _ _ hlt ↦ by
        simpa [ψ, mul_inv_cancel_left₀ ha_pos.ne'] using
          h (mul_lt_mul_of_pos_left hlt (inv_pos.mpr ha_pos))⟩
  have hbot_iff : Tendsto U atBot (𝓝 1) ↔ Tendsto ψ atBot (𝓝 1) :=
    ⟨fun h ↦ h.comp (tendsto_id.const_mul_atBot ha_pos),
      fun h ↦ hU_eq ▸ h.comp (tendsto_id.const_mul_atBot (inv_pos.mpr ha_pos))⟩
  have htop_iff : Tendsto U atTop (𝓝 0) ↔ Tendsto ψ atTop (𝓝 0) :=
    ⟨fun h ↦ h.comp (tendsto_id.const_mul_atTop ha_pos),
      fun h ↦ hU_eq ▸ h.comp (tendsto_id.const_mul_atTop (inv_pos.mpr ha_pos))⟩
  rw [isTravelingFront_iff]
  constructor
  · rintro ⟨hcd, hmem, hanti, hbot, htop, hode⟩
    refine ⟨hcd_iff.mp hcd, hmem_iff.mp hmem, hanti_iff.mp hanti, hbot_iff.mp hbot,
      htop_iff.mp htop, fun s ↦ ?_⟩
    rw [rescale_deriv_deriv hcd a s, rescale_deriv hcd a s, ha_sq,
      kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmem (a * s))), fkppReaction_apply]
    have hmul : c / a * (a * deriv U (a * s)) = c * deriv U (a * s) := by field_simp [ha_pos.ne']
    rw [hmul]
    exact hode (a * s)
  · rintro ⟨hcd, hmem, hanti, hbot, htop, hode⟩
    have hcdU : ContDiff ℝ 2 U := hcd_iff.mpr hcd
    have hmemU : ∀ z, U z ∈ Ioo 0 1 := hmem_iff.mpr hmem
    refine ⟨hcdU, hmemU, hanti_iff.mpr hanti, hbot_iff.mpr hbot, htop_iff.mpr htop, fun z ↦ ?_⟩
    set s := a⁻¹ * z
    have hzs : a * s = z := mul_inv_cancel_left₀ ha_pos.ne' z
    have hodes := hode s
    rw [rescale_deriv_deriv hcdU a s, rescale_deriv hcdU a s, ha_sq, hzs,
      kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmemU z)), fkppReaction_apply] at hodes
    have hmul : c / a * (a * deriv U z) = c * deriv U z := by field_simp [ha_pos.ne']
    rwa [hmul] at hodes

private lemma sqrt_mul_sqrt_sub {θ : ℝ} (hθ1 : θ ≤ 1) :
    Real.sqrt (1 - θ) * Real.sqrt θ = Real.sqrt (θ * (1 - θ)) := by
  rw [← Real.sqrt_mul (sub_nonneg.mpr hθ1), mul_comm]

/-- Existence of normalized travelling fronts `U 0 = 1 / 2` for `IsFKPPDiffTravelingFront` at
every supercritical or critical speed `2 √(θ (1 - θ)) ≤ c`. -/
theorem exists_isFKPPDiffTravelingFront_of_ge {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc : 2 * Real.sqrt (θ * (1 - θ)) ≤ c) :
    ∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront θ c U ∧ U 0 = 1 / 2 := by
  have ha : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
  have hc' : kppMinimalSpeed (fkppReaction θ) ≤ c / Real.sqrt θ := by
    rw [kppMinimalSpeed_fkppReaction, le_div_iff₀ ha]
    simpa [mul_assoc, sqrt_mul_sqrt_sub hθ1.le] using hc
  obtain ⟨ψ, hψ, hψ0⟩ :=
    exists_isTravelingFront_of_ge_minimalSpeed (isFisherKPP_fkppReaction hθ1) hc'
  refine ⟨fun z ↦ ψ (z / Real.sqrt θ), ?_, by simpa using hψ0⟩
  have heq : (fun s ↦ ψ (Real.sqrt θ * s / Real.sqrt θ)) = ψ := funext fun s ↦ by
    rw [mul_div_cancel_left₀ _ ha.ne']
  rw [isFKPPDiffTravelingFront_iff_isTravelingFront hθ0, heq]
  exact hψ

/-- Non-existence of travelling fronts for `IsFKPPDiffTravelingFront` at any subcritical speed
`c < 2 √(θ (1 - θ))`. -/
theorem not_exists_isFKPPDiffTravelingFront_of_lt {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc : c < 2 * Real.sqrt (θ * (1 - θ))) :
    ¬ ∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront θ c U := by
  rintro ⟨U, hU⟩
  have ha : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
  have hc' : c / Real.sqrt θ < kppMinimalSpeed (fkppReaction θ) := by
    rw [kppMinimalSpeed_fkppReaction, div_lt_iff₀ ha]
    simpa [mul_assoc, sqrt_mul_sqrt_sub hθ1.le] using hc
  exact not_exists_isTravelingFront_of_lt_minimalSpeed (isFisherKPP_fkppReaction hθ1) hc'
    ⟨_, (isFKPPDiffTravelingFront_iff_isTravelingFront hθ0 c U).mp hU⟩

/-- Exact speed threshold for the fast-limit Fisher–KPP equation: for `θ ∈ (0, 1)`, travelling
fronts exist if and only if `2 √(θ (1 - θ)) ≤ c`. -/
theorem exists_isFKPPDiffTravelingFront_iff {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront θ c U) ↔ 2 * Real.sqrt (θ * (1 - θ)) ≤ c := by
  constructor
  · intro hex
    by_contra hlt
    push Not at hlt
    exact not_exists_isFKPPDiffTravelingFront_of_lt hθ0 hθ1 hlt hex
  · intro hc
    obtain ⟨U, hU, -⟩ := exists_isFKPPDiffTravelingFront_of_ge hθ0 hθ1 hc
    exact ⟨U, hU⟩

/-- Fast-limit Fisher–KPP travelling-front threshold expressed directly in terms of positive
constant switching rates `γ₁, γ₂ > 0`: fronts exist if and only if
`2 √(γ₁ γ₂) / (γ₁ + γ₂) ≤ c`. -/
theorem exists_isFKPPDiffTravelingFront_constSwitching_iff {γ₁ γ₂ c : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (γ₂ / (γ₁ + γ₂)) c U) ↔
      2 * Real.sqrt (γ₁ * γ₂) / (γ₁ + γ₂) ≤ c := by
  have hsum : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
  have hθ0 : 0 < γ₂ / (γ₁ + γ₂) := div_pos hγ₂ hsum
  have hθ1 : γ₂ / (γ₁ + γ₂) < 1 := (div_lt_one hsum).mpr (by linarith)
  have heq : 2 * Real.sqrt ((γ₂ / (γ₁ + γ₂)) * (1 - γ₂ / (γ₁ + γ₂))) =
      2 * Real.sqrt (γ₁ * γ₂) / (γ₁ + γ₂) := by
    have hprod : (γ₂ / (γ₁ + γ₂)) * (1 - γ₂ / (γ₁ + γ₂)) = (γ₁ * γ₂) / (γ₁ + γ₂) ^ 2 := by
      field_simp [hsum.ne']; ring
    rw [hprod, Real.sqrt_div (mul_pos hγ₁ hγ₂).le, Real.sqrt_sq hsum.le]
    ring
  rw [exists_isFKPPDiffTravelingFront_iff hθ0 hθ1, heq]

/-- For every `θ ∈ [0, 1]`, the fast-limit Fisher–KPP minimal speed `2 √(θ (1 - θ))` never exceeds
`1`. -/
theorem fkppDiffMinSpeed_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    2 * Real.sqrt (θ * (1 - θ)) ≤ 1 := by
  have hsq : Real.sqrt (θ * (1 - θ)) ^ 2 = θ * (1 - θ) :=
    Real.sq_sqrt (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
  nlinarith [Real.sqrt_nonneg (θ * (1 - θ)), sq_nonneg (2 * θ - 1)]

/-- Strict bound `2 √(θ (1 - θ)) < 1` whenever `θ ∈ [0, 1]` and `θ ≠ 1 / 2`. -/
theorem fkppDiffMinSpeed_lt_one_of_ne_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hne : θ ≠ 1 / 2) : 2 * Real.sqrt (θ * (1 - θ)) < 1 := by
  have hsq : 0 < (2 * θ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (by linarith))
  have hlt : θ * (1 - θ) < 1 / 4 := by linarith
  have hsqrt : Real.sqrt (θ * (1 - θ)) < Real.sqrt (1 / 4) :=
    Real.sqrt_lt_sqrt (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) hlt
  calc
    2 * Real.sqrt (θ * (1 - θ)) < 2 * Real.sqrt (1 / 4) := by linarith
    _ = 1 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num

end ConstantSwitchingFKPP

/-! ### Benchmark witnesses -/

section Witnesses

/-- Non-vacuity witness on constant switching rates `γ₁ = 1 / 2`, `γ₂ = 1`: `θ = 2 / 3`, the
effective diffusivity is `2 / 3`, the FKPP minimal speed is strictly below `1`, a travelling front
exists at speed `1`, and its planar lift in `ℝ²` solves `IsFastLimitSol`. -/
theorem fastLimit_constSwitching_witness :
    (∀ ρ : ℝ, effectiveDiffusivity (constSwitching (1 / 2)) (constSwitching 1) ρ = 2 / 3) ∧
      (∀ ρ : ℝ, effectiveProliferation (constSwitching (1 / 2)) (constSwitching 1) ρ * ρ =
        (1 / 3) * (ρ * (1 - ρ))) ∧
      2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) < 1 ∧
      ∃ U : ℝ → ℝ, IsFKPPDiffTravelingFront (2 / 3) 1 U ∧ U 0 = 1 / 2 ∧
        IsFastLimitSol (constSwitching (1 / 2)) (constSwitching 1)
          (fun t (x : EuclideanSpace ℝ (Fin 2)) ↦
            U (⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ - t)) := by
  have htheta : (1 : ℝ) / ((1 / 2 : ℝ) + 1) = 2 / 3 := by norm_num
  have hmin_lt : 2 * Real.sqrt ((2 / 3 : ℝ) * (1 - 2 / 3)) < 1 :=
    fkppDiffMinSpeed_lt_one_of_ne_half (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U, hU, hU0⟩ := exists_isFKPPDiffTravelingFront_of_ge (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) hmin_lt.le
  have hsol := hU.to_isFKPPDiffSol (show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp)
  have hfast : IsFastLimitSol (constSwitching (1 / 2)) (constSwitching 1)
      (fun t (x : EuclideanSpace ℝ (Fin 2)) ↦ U (⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ - t)) := by
    rw [isFastLimitSol_constSwitching_iff (by norm_num), htheta]
    simpa [one_mul] using hsol
  refine ⟨fun ρ ↦ by rw [effectiveDiffusivity_constSwitching, htheta], fun ρ ↦ ?_,
    hmin_lt, U, hU, hU0, hfast⟩
  rw [effectiveProliferation_constSwitching (by norm_num), htheta]
  ring

/-- Benchmark witness on `(constSwitching (1 / 2), linearSwitching (3 / 2))`:
nonnegative effective diffusivity on `[0, ∞)`, non-increasing effective proliferation on `[0, 1]`,
`D(0) = 0`, `D'(0) = 6`, and quadratic error `D(ρ) - 6 ρ = O(ρ²)`. -/
theorem fastLimit_const_linear_witness :
    let Γ₁ := constSwitching (1 / 2)
    let Γ₂ := linearSwitching (3 / 2)
    effectiveDiffusivity Γ₁ Γ₂ 0 = 0 ∧
      deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 6 ∧
      (fun ρ ↦ effectiveDiffusivity Γ₁ Γ₂ ρ - 6 * ρ) =O[𝓝 0] (fun ρ ↦ ρ ^ 2) ∧
      (∀ ρ ≥ 0, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0) := by
  intro Γ₁ Γ₂
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    isMonotoneSwitching_const_linear (by norm_num) (by norm_num)
  have hcd₁ : ∀ ρ : ℝ, ContDiffAt ℝ 2 Γ₁ ρ := fun ρ ↦ (contDiff_constSwitching (1 / 2)).contDiffAt
  have hcd₂ : ∀ ρ : ℝ, ContDiffAt ℝ 2 Γ₂ ρ := fun ρ ↦ (contDiff_linearSwitching (3 / 2)).contDiffAt
  have hDd0 : deriv (effectiveDiffusivity Γ₁ Γ₂) 0 = 6 := by
    rw [deriv_effectiveDiffusivity_zero (hcd₁ 0) (hcd₂ 0) (linearSwitching_zero (3 / 2))
      (by simp [Γ₁]), deriv_linearSwitching]
    simp only [Γ₁, constSwitching_apply]; norm_num
  have hO := (effectiveDiffusivity_const_linear (γ₁ := 1 / 2) (β := 3 / 2) (by norm_num)).2
  rw [show (2 : ℝ) * (3 / 2) / (1 / 2) = 6 by norm_num] at hO
  refine ⟨effectiveDiffusivity_zero_of_gamma2_zero (linearSwitching_zero (3 / 2)), hDd0, hO,
    fun ρ hρ ↦ hmono.effectiveDiffusivity_nonneg hρ
      ((hcd₁ ρ).differentiableAt (by norm_num)) ((hcd₂ ρ).differentiableAt (by norm_num)),
    fun ρ hρ ↦ hmono.deriv_effectiveProliferation_nonpos hρ
      ((hcd₁ ρ).differentiableAt (by norm_num)) ((hcd₂ ρ).differentiableAt (by norm_num)) ?_⟩
  have h2 : 0 ≤ Γ₂ ρ := linearSwitching_nonneg (by norm_num) hρ.1
  dsimp [Γ₁]
  linarith [show (0 : ℝ) < constSwitching (1 / 2) ρ by norm_num]

/-- Benchmark witness on `(hillDecSwitching (1 / 2) (1 / 2), hillIncSwitching (3 / 2) (1 / 2))`:
nonnegative `D(ρ)` on `[0, ∞)`, non-increasing `r(ρ)` on `[0, 1]`, and quadratic vanishing
`D(ρ) = O(ρ²)` at `0`. -/
theorem fastLimit_hill_witness :
    let Γ₁ := hillDecSwitching (1 / 2) (1 / 2)
    let Γ₂ := hillIncSwitching (3 / 2) (1 / 2)
    effectiveDiffusivity Γ₁ Γ₂ 0 = 0 ∧
      effectiveDiffusivity Γ₁ Γ₂ =O[𝓝 0] (fun ρ ↦ ρ ^ 2) ∧
      (∀ ρ ≥ 0, 0 ≤ effectiveDiffusivity Γ₁ Γ₂ ρ) ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, deriv (effectiveProliferation Γ₁ Γ₂) ρ ≤ 0) := by
  intro Γ₁ Γ₂
  have hk : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hmono : IsMonotoneSwitching Γ₁ Γ₂ :=
    isMonotoneSwitching_hill (by norm_num) (by norm_num) hk
  have hdiff₁ : ∀ ρ : ℝ, DifferentiableAt ℝ Γ₁ ρ := fun ρ ↦
    (hasDerivAt_hillDecSwitching hk (1 / 2) ρ).differentiableAt
  have hdiff₂ : ∀ ρ : ℝ, DifferentiableAt ℝ Γ₂ ρ := fun ρ ↦
    (hasDerivAt_hillIncSwitching hk (3 / 2) ρ).differentiableAt
  refine ⟨effectiveDiffusivity_zero_of_gamma2_zero (hillIncSwitching_zero (3 / 2) (1 / 2)),
    effectiveDiffusivity_hill_isBigO_sq (by norm_num) hk,
    fun ρ hρ ↦ hmono.effectiveDiffusivity_nonneg hρ (hdiff₁ ρ) (hdiff₂ ρ),
    fun ρ hρ ↦ hmono.deriv_effectiveProliferation_nonpos hρ (hdiff₁ ρ) (hdiff₂ ρ) ?_⟩
  have h1 : 0 < Γ₁ ρ := hillDecSwitching_pos (by norm_num) hk ρ
  have h2 : 0 ≤ Γ₂ ρ := hillIncSwitching_nonneg (by norm_num) (1 / 2) ρ
  linarith

end Witnesses

end Papers.arxiv_2404_11251
