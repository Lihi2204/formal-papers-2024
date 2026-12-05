module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.ModalEnergyStability
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct

import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Fixed-Rank Modal Macro-Micro BUG Integrator: AP, Energy Stability, and Conservation

Formalizes the fully discrete fixed-rank modal macro-micro Basis-Update & Galerkin (BUG) scheme
from Section 4.1 (`eq:FDKstep`–`eq:DLRAmacFD`) of `arXiv:2402.16746`, its asymptotic-preserving
diffusion limit (`theorem:APBUG`) including the rank `r ≥ 2` invertibility analysis, linear
energy stability (`theorem:DLRALinMacMicEnStab`), and local and global mass conservation
(`eq:ConsPhi`) on periodic and zero-boundary grids.

## Main declarations

- `fixedRankBugSInit`, `fixedRankBugAdvecK`, `fixedRankBugAdvecL`, `fixedRankBugAdvecS`,
  `lowRankGridMicro`, `fixedRankBugZMicro`: fixed-rank BUG operators and low-rank grid
  microscopic reconstruction.
- `IsFixedRankBUGStep`: fully discrete fixed-rank modal macro-micro BUG step (`eq:FDKstep`–
  `eq:DLRAmacFD`) with corrected `Ψ` outside `δ⁰`.
- `fixedRankBug_eq_diffusion_at_zero`, `fixedRankBug_SL_invertible_impossible_of_two_le_rank`,
  `fixedRankBug_r_one_SL_invertible_exists`, `tendsto_fixedRankBug_diffusion_limit`,
  `discreteDiffusionStencil_psi_omission_ne`: asymptotic preservation at `ε = 0` and as `ε → 0`.
- `matFrobNorm_proj_mul_proj_le`, `fixedRankBug_linear_energy_stable`: orthogonal projection
  Frobenius contraction and linear energy stability (`theorem:DLRALinMacMicEnStab`).
- `fixedRankBug_local_mass_conservation`, `fixedRankBug_global_mass_conservation`,
  `fixedRankBug_global_mass_conservation_zeroBC`: local and global mass balance laws.

## Source correspondence

- `main.tex`, Section 4.1 (`eq:FDKstep`–`eq:DLRAmacFD`,
  `\label{theorem:APBUG}`, `\label{theorem:DLRALinMacMicEnStab}`, `\eqref{eq:ConsPhi}`).

## Source discrepancies

- In `\label{theorem:APBUG}` (`main.tex:555`), the limiting PDE retains `Ψ` (`DPlanckC`) on
  the LHS `(1 + 2 a Ψ / c_ν)` while omitting `Ψ` inside the RHS spatial diffusion flux
  `(1 / σ^a) ∂_x T`; `discreteDiffusionStencil_psi_omission_ne` records the RHS flux diff.
- In the proof of `\label{theorem:APBUG}` (`main.tex:567`), invertibility of
  `S_Lᵀ (X₀ᵀ diag(σaf) X₀)` fails whenever `r ≥ 2` since the `ε = 0` L-step right-hand side has
  rank at most `1` (`fixedRankBug_SL_invertible_impossible_of_two_le_rank`). The `ε → 0`
  diffusion limit nonetheless holds for every `r ≥ 1` (`tendsto_fixedRankBug_diffusion_limit`).
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix
open Filter

/-! ### 1. Fixed-Rank BUG Operators and Discrete Step Predicate -/

/-- Re-projected initial coefficient matrix `S̃^n = X₁ᵀ X₀ S₀ V₀ᵀ V₁` (`main.tex:534`). -/
noncomputable def fixedRankBugSInit {Nx N r : ℕ} (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := X₁ᵀ * X₀ * S₀ * V₀ᵀ * V₁

/-- Definitional expansion of `fixedRankBugSInit`. -/
theorem fixedRankBugSInit_def {Nx N r : ℕ} (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) :
    fixedRankBugSInit X₀ X₁ S₀ V₀ V₁ = X₁ᵀ * X₀ * S₀ * V₀ᵀ * V₁ := (rfl)

/-- Entrywise evaluation of `fixedRankBugSInit`. -/
@[simp] theorem fixedRankBugSInit_apply {Nx N r : ℕ} (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) (p q : Fin r) :
    fixedRankBugSInit X₀ X₁ S₀ V₀ V₁ p q = (X₁ᵀ * X₀ * S₀ * V₀ᵀ * V₁) p q := (rfl)

/-- K-step projected upwind advection operator (`main.tex:512`):
`(V₀ᵀ A⁺ V₀) *ᵥ D⁻ K₀_i + (V₀ᵀ A⁻ V₀) *ᵥ D⁺ K₀_i`. -/
noncomputable def fixedRankBugAdvecK (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ) (K₀ : Matrix (Fin Nx) (Fin r) ℝ) (i : Fin Nx) : Fin r → ℝ :=
  (V₀ᵀ * fluxMatrixPos N * V₀) *ᵥ diffMinus dx K₀ i +
    (V₀ᵀ * fluxMatrixNeg N * V₀) *ᵥ diffPlus dx K₀ i

/-- Definitional expansion of `fixedRankBugAdvecK`. -/
theorem fixedRankBugAdvecK_def (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ) (K₀ : Matrix (Fin Nx) (Fin r) ℝ) :
    fixedRankBugAdvecK N Nx r dx V₀ K₀ = fun i ↦
      (V₀ᵀ * fluxMatrixPos N * V₀) *ᵥ diffMinus dx K₀ i +
        (V₀ᵀ * fluxMatrixNeg N * V₀) *ᵥ diffPlus dx K₀ i := (rfl)

/-- Entrywise evaluation of `fixedRankBugAdvecK`. -/
@[simp] theorem fixedRankBugAdvecK_apply (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ) (K₀ : Matrix (Fin Nx) (Fin r) ℝ) (i : Fin Nx) :
    fixedRankBugAdvecK N Nx r dx V₀ K₀ i =
      (V₀ᵀ * fluxMatrixPos N * V₀) *ᵥ diffMinus dx K₀ i +
        (V₀ᵀ * fluxMatrixNeg N * V₀) *ᵥ diffPlus dx K₀ i := (rfl)

/-- L-step projected upwind advection operator (`main.tex:524`). -/
noncomputable def fixedRankBugAdvecL (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (L₀ : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  fluxMatrixPos N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffMinus dx X₀ i) (X₀ i)) +
    fluxMatrixNeg N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffPlus dx X₀ i) (X₀ i))

/-- Definitional expansion of `fixedRankBugAdvecL`. -/
theorem fixedRankBugAdvecL_def (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (L₀ : Matrix (Fin N) (Fin r) ℝ) :
    fixedRankBugAdvecL N Nx r dx X₀ L₀ =
      fluxMatrixPos N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffMinus dx X₀ i) (X₀ i)) +
        fluxMatrixNeg N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffPlus dx X₀ i) (X₀ i)) :=
  (rfl)

/-- Entrywise evaluation of `fixedRankBugAdvecL`. -/
@[simp] theorem fixedRankBugAdvecL_apply (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (L₀ : Matrix (Fin N) (Fin r) ℝ) (k : Fin N) (p : Fin r) :
    fixedRankBugAdvecL N Nx r dx X₀ L₀ k p =
      (fluxMatrixPos N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffMinus dx X₀ i) (X₀ i)) +
        fluxMatrixNeg N * L₀ * (∑ i : Fin Nx, Matrix.vecMulVec (diffPlus dx X₀ i) (X₀ i))) k p :=
  (rfl)

/-- S-step Galerkin upwind advection operator (`main.tex:537`). -/
noncomputable def fixedRankBugAdvecS (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₁ : Matrix (Fin Nx) (Fin r) ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffMinus dx X₁ i)) * S * (V₁ᵀ * fluxMatrixPos N * V₁) +
    (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffPlus dx X₁ i)) * S * (V₁ᵀ * fluxMatrixNeg N * V₁)

/-- Definitional expansion of `fixedRankBugAdvecS`. -/
theorem fixedRankBugAdvecS_def (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₁ : Matrix (Fin Nx) (Fin r) ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    fixedRankBugAdvecS N Nx r dx X₁ V₁ S =
      (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffMinus dx X₁ i)) * S *
          (V₁ᵀ * fluxMatrixPos N * V₁) +
        (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffPlus dx X₁ i)) * S *
          (V₁ᵀ * fluxMatrixNeg N * V₁) := (rfl)

/-- Entrywise evaluation of `fixedRankBugAdvecS`. -/
@[simp] theorem fixedRankBugAdvecS_apply (N Nx r : ℕ) [NeZero Nx] (dx : ℝ)
    (X₁ : Matrix (Fin Nx) (Fin r) ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (p q : Fin r) :
    fixedRankBugAdvecS N Nx r dx X₁ V₁ S p q =
      ((∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffMinus dx X₁ i)) * S *
          (V₁ᵀ * fluxMatrixPos N * V₁) +
        (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffPlus dx X₁ i)) * S *
          (V₁ᵀ * fluxMatrixNeg N * V₁)) p q := (rfl)

/-- Low-rank grid microscopic moments `g_{i+1/2, k} = (X S Vᵀ)_{ik}` (`main.tex:601`). -/
noncomputable def lowRankGridMicro {Nx N r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (i : Fin Nx) : Fin N → ℝ :=
  fun k ↦ (X * S * Vᵀ) i k

/-- Definitional expansion of `lowRankGridMicro`. -/
theorem lowRankGridMicro_def {Nx N r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) :
    lowRankGridMicro X S V = fun i k ↦ (X * S * Vᵀ) i k := (rfl)

/-- Entrywise evaluation of `lowRankGridMicro`. -/
@[simp] theorem lowRankGridMicro_apply {Nx N r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (i : Fin Nx) (k : Fin N) :
    lowRankGridMicro X S V i k = (X * S * Vᵀ) i k := (rfl)

/-- Row representation `lowRankGridMicro X S V i = V *ᵥ (Sᵀ *ᵥ X i)`. -/
theorem lowRankGridMicro_row {Nx N r : ℕ} (X : Matrix (Fin Nx) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (i : Fin Nx) :
    lowRankGridMicro X S V i = V *ᵥ (Sᵀ *ᵥ X i) := by
  ext k; rw [lowRankGridMicro_apply, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [mul_comm (V k q)]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Integer-indexed low-rank microscopic moments `g_i = V *ᵥ (Sᵀ *ᵥ X i)` for zero-BC domains. -/
noncomputable def fixedRankBugZMicro {N r : ℕ} (X : ℤ → Fin r → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (i : ℤ) : Fin N → ℝ :=
  V *ᵥ (Sᵀ *ᵥ X i)

/-- Definitional expansion of `fixedRankBugZMicro`. -/
theorem fixedRankBugZMicro_def {N r : ℕ} (X : ℤ → Fin r → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) :
    fixedRankBugZMicro X S V = fun i ↦ V *ᵥ (Sᵀ *ᵥ X i) := (rfl)

/-- Entrywise evaluation of `fixedRankBugZMicro`. -/
@[simp] theorem fixedRankBugZMicro_apply {N r : ℕ} (X : ℤ → Fin r → ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (i : ℤ) :
    fixedRankBugZMicro X S V i = V *ᵥ (Sᵀ *ᵥ X i) := (rfl)

/-- Fully discrete fixed-rank modal macro-micro BUG step (`eq:FDKstep`–`eq:DLRAmacFD`,
`main.tex:508-547`) with corrected `Ψ` placement outside `δ⁰`. -/
def IsFixedRankBUGStep (N Nx r : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) (S₀ S₁ : Matrix (Fin r) (Fin r) ℝ)
    (K₁ : Matrix (Fin Nx) (Fin r) ℝ) (L₁ : Matrix (Fin N) (Fin r) ℝ) : Prop :=
  let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ; let SInit := fixedRankBugSInit X₀ X₁ S₀ V₀ V₁
  let f : Fin Nx → ℝ := fun i ↦
    faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i
  X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ X₁.IsOrthonormalCols ∧ V₁.IsOrthonormalCols ∧
  (∃ S_K : Matrix (Fin r) (Fin r) ℝ, K₁ = X₁ * S_K) ∧
  (∃ S_L : Matrix (Fin r) (Fin r) ℝ, L₁ = V₁ * S_Lᵀ) ∧
  (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - K₀ i)) +
    ε • fixedRankBugAdvecK N Nx r dx V₀ K₀ i + f i • (V₀ᵀ *ᵥ momentCouplingVec N) =
      (-σaf i) • K₁ i) ∧
  ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - L₀)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ L₀ -
    Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ f) - L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
  ((ε ^ 2 / c) • (dt⁻¹ • (S₁ - SInit)) = (-ε) • fixedRankBugAdvecS N Nx r dx X₁ V₁ SInit -
    Matrix.vecMulVec (X₁ᵀ *ᵥ f) (V₁ᵀ *ᵥ momentCouplingVec N) -
    (X₁ᵀ * Matrix.diagonal σaf * X₁) * S₁) ∧
  (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
    (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i) =
      -σac i * h₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)

/-- Definitional expansion of `IsFixedRankBUGStep`. -/
theorem isFixedRankBUGStep_def (N Nx r : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) (S₀ S₁ : Matrix (Fin r) (Fin r) ℝ)
    (K₁ : Matrix (Fin Nx) (Fin r) ℝ) (L₁ : Matrix (Fin N) (Fin r) ℝ) :
    IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ Ψ X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ ↔
      let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ; let SInit := fixedRankBugSInit X₀ X₁ S₀ V₀ V₁
      let f : Fin Nx → ℝ := fun i ↦
        faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i
      X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ X₁.IsOrthonormalCols ∧ V₁.IsOrthonormalCols ∧
      (∃ S_K : Matrix (Fin r) (Fin r) ℝ, K₁ = X₁ * S_K) ∧
      (∃ S_L : Matrix (Fin r) (Fin r) ℝ, L₁ = V₁ * S_Lᵀ) ∧
      (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - K₀ i)) +
        ε • fixedRankBugAdvecK N Nx r dx V₀ K₀ i + f i • (V₀ᵀ *ᵥ momentCouplingVec N) =
          (-σaf i) • K₁ i) ∧
      ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - L₀)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ L₀ -
        Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ f) -
        L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
      ((ε ^ 2 / c) • (dt⁻¹ • (S₁ - SInit)) = (-ε) • fixedRankBugAdvecS N Nx r dx X₁ V₁ SInit -
        Matrix.vecMulVec (X₁ᵀ *ᵥ f) (V₁ᵀ *ᵥ momentCouplingVec N) -
        (X₁ᵀ * Matrix.diagonal σaf * X₁) * S₁) ∧
      (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i) =
          -σac i * h₁ i) ∧
      (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) := Iff.rfl

/-- Simplification equivalence for `IsFixedRankBUGStep`. -/
@[simp] theorem isFixedRankBUGStep_iff (N Nx r : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ)
    (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ) (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ)
    (V₀ V₁ : Matrix (Fin N) (Fin r) ℝ) (S₀ S₁ : Matrix (Fin r) (Fin r) ℝ)
    (K₁ : Matrix (Fin Nx) (Fin r) ℝ) (L₁ : Matrix (Fin N) (Fin r) ℝ) :
    IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ Ψ X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ ↔
      let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ; let SInit := fixedRankBugSInit X₀ X₁ S₀ V₀ V₁
      let f : Fin Nx → ℝ := fun i ↦
        faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i
      X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ X₁.IsOrthonormalCols ∧ V₁.IsOrthonormalCols ∧
      (∃ S_K : Matrix (Fin r) (Fin r) ℝ, K₁ = X₁ * S_K) ∧
      (∃ S_L : Matrix (Fin r) (Fin r) ℝ, L₁ = V₁ * S_Lᵀ) ∧
      (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - K₀ i)) +
        ε • fixedRankBugAdvecK N Nx r dx V₀ K₀ i + f i • (V₀ᵀ *ᵥ momentCouplingVec N) =
          (-σaf i) • K₁ i) ∧
      ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - L₀)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ L₀ -
        Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ f) -
        L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
      ((ε ^ 2 / c) • (dt⁻¹ • (S₁ - SInit)) = (-ε) • fixedRankBugAdvecS N Nx r dx X₁ V₁ SInit -
        Matrix.vecMulVec (X₁ᵀ *ᵥ f) (V₁ᵀ *ᵥ momentCouplingVec N) -
        (X₁ᵀ * Matrix.diagonal σaf * X₁) * S₁) ∧
      (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i) =
          -σac i * h₁ i) ∧
      (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) := Iff.rfl

/-- Moment coupling dot product extracts the first Legendre moment scaled by `γ₁`. -/
theorem momentCouplingVec_dotProduct {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    momentCouplingVec N ⬝ᵥ v = legendreNorm 1 * v ⟨0, NeZero.pos N⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [dotProduct, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin m, momentCouplingVec (m + 1) j.succ * v j.succ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [momentCouplingVec_apply]
  rw [hrest, add_zero, momentCouplingVec_apply]; rfl

/-- Equivalence between `(1 / 2) * (b ⬝ᵥ D⁰ (X S Vᵀ)_i)` and `(γ₁ / 2) * D⁰ (X S Vᵀ)_{i, 1}` as
written in `eq:DLRAmesotFD` (`main.tex:543`). -/
theorem half_momentCouplingVec_dot_diffZero_lowRankGridMicro {N Nx r : ℕ} [NeZero N] [NeZero Nx]
    (dx : ℝ) (X : Matrix (Fin Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (i : Fin Nx) :
    (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X S V) i) =
      (legendreNorm 1 / 2) * diffZero dx (fun j ↦ (X * S * Vᵀ) j ⟨0, NeZero.pos N⟩) i := by
  rw [momentCouplingVec_dotProduct, diffZero_apply, diffZero_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lowRankGridMicro_apply]; ring

/-! ### 2. Asymptotic Preservation (`theorem:APBUG`) and Rank `≥ 2` Invertibility Analysis -/

private lemma momentCouplingVec_dot_self_eq' (N : ℕ) [NeZero N] :
    momentCouplingVec N ⬝ᵥ momentCouplingVec N = 2 / 3 := by
  rw [momentCouplingVec_dotProduct, momentCouplingVec_apply]
  simp only [↓reduceIte, ← sq, legendreNorm_sq, legendreNormSq_one]

private lemma rank_vecMulVec_le_one {m n : Type*} [Fintype n] (u : m → ℝ) (v : n → ℝ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  classical
  have hfac : Matrix.vecMulVec u v =
      Matrix.of (fun i (_ : Fin 1) ↦ u i) * Matrix.of (fun (_ : Fin 1) j ↦ v j) := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))

private lemma mulVec_vecMulVec {m n : Type*} [Fintype n] (u : m → ℝ) (v w : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_vecMulVec {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : p → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul {m n p : Type*} [Fintype n]
    (u : m → ℝ) (v : n → ℝ) (B : Matrix n p ℝ) :
    Matrix.vecMulVec u v * B = Matrix.vecMulVec u (Bᵀ *ᵥ v) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_vecMulVec {m : Type*} [Fintype m] (u v : m → ℝ) :
    (Matrix.vecMulVec u v).trace = u ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

private lemma mulVec_eq_zero_of_pos_diag {Nx r : ℕ} {X : Matrix (Fin Nx) (Fin r) ℝ}
    (hX : X.IsOrthonormalCols) {σ : Fin Nx → ℝ} (hσ : ∀ i, 0 < σ i) {v : Fin r → ℝ}
    (hv : (Xᵀ * Matrix.diagonal σ * X) *ᵥ v = 0) : v = 0 := by
  have hdot : v ⬝ᵥ ((Xᵀ * Matrix.diagonal σ * X) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct] at hdot
  simp only [Matrix.mulVec_diagonal] at hdot
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hσ i).le (sq_nonneg _)).mp (show ∑ i : Fin Nx, σ i * (X *ᵥ v) i ^ 2 = 0 by
    rw [← hdot]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hXv : X *ᵥ v = 0 := by
    ext i; rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with h0 | h0
    exacts [absurd h0 (hσ i).ne', sq_eq_zero_iff.mp h0]
  simpa only [Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mulVec] using
    (by rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_zero] : (Xᵀ * X) *ᵥ v = 0)

private lemma lStep_at_zero_eq {N Nx r : ℕ} [NeZero Nx] {a c c_ν dx dt : ℝ}
    {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ}
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ} {K₁ : Matrix (Fin Nx) (Fin r) ℝ}
    {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀) =
      Matrix.vecMulVec (-momentCouplingVec N)
        (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) := by
  have hL := hstep.2.2.2.2.2.2.2.1
  simp only [zero_pow two_ne_zero, zero_div, zero_smul, zero_mul, add_zero, neg_zero,
    zero_sub] at hL
  rw [show Matrix.vecMulVec (-momentCouplingVec N)
        (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) =
      -Matrix.vecMulVec (momentCouplingVec N)
        (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) by
    ext k q; simp [Matrix.vecMulVec_apply]]
  exact (sub_eq_zero.mp hL.symm).symm

private lemma rank_one_obstruction_of_LStep {N Nx r : ℕ} {σaf f : Fin Nx → ℝ}
    {X₀ : Matrix (Fin Nx) (Fin r) ℝ} {V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S_L : Matrix (Fin r) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hV₁ : V₁.IsOrthonormalCols) (hL₁ : L₁ = V₁ * S_Lᵀ)
    (hL_eq : L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀) =
      Matrix.vecMulVec (-momentCouplingVec N) (X₀ᵀ *ᵥ f)) :
    (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)).rank ≤ 1 ∧
      (IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) → r ≤ 1) := by
  have hrank : (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)).rank ≤ 1 := by
    rw [hL_eq]; exact rank_vecMulVec_le_one _ _
  refine ⟨hrank, fun ⟨u, hu⟩ ↦ ?_⟩
  have hV_eq : V₁ = (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) * (↑u⁻¹ : Matrix (Fin r) (Fin r) ℝ) :=
    calc V₁ = V₁ * ((↑u : Matrix (Fin r) (Fin r) ℝ) * (↑u⁻¹ : Matrix (Fin r) (Fin r) ℝ)) := by
          rw [u.mul_inv, Matrix.mul_one]
      _ = _ := by simp only [hu, hL₁, Matrix.mul_assoc]
  have hVrank : V₁.rank ≤ 1 := hV_eq ▸ (Matrix.rank_mul_le_left _ _).trans hrank
  rwa [hV₁.rank_eq] at hVrank

/-- **Rank `≥ 2` L-step rank-one obstruction (`main.tex:567` erratum)**: at `ε = 0`, the L-step
forces `L₁ (X₀ᵀ diag(σaf) X₀)` to have rank at most `1`, so `S_Lᵀ (X₀ᵀ diag(σaf) X₀)` is never
invertible when `2 ≤ r` and `V₁` has orthonormal columns. -/
theorem fixedRankBug_SL_invertible_impossible_of_two_le_rank {N Nx r : ℕ} [NeZero Nx]
    (h2r : 2 ≤ r) {a c c_ν dx dt : ℝ} {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ}
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ S_L : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hL₁ : L₁ = V₁ * S_Lᵀ)
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)).rank ≤ 1 ∧
      ¬ IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) := by
  have ⟨hrank, hle⟩ := rank_one_obstruction_of_LStep hstep.2.2.2.1 hL₁ (lStep_at_zero_eq hstep)
  exact ⟨hrank, fun hunit ↦ by have := hle hunit; omega⟩

/-- At `ε = 0`, under the invertibility condition `IsUnit (S_Lᵀ * (X₀ᵀ diag(σaf) X₀))` (forcing
`r = 1`), the updated bases span `u_ap` and `b`, `S₁ = -(X₁ᵀ *ᵥ u_ap) ⊗ (V₁ᵀ *ᵥ b)`, and
`lowRankGridMicro X₁ S₁ V₁ i = (-u_ap i) • b` (`main.tex:567-587`). -/
theorem fixedRankBug_ap_subspace_at_zero {N Nx r : ℕ} [NeZero Nx] [NeZero r]
    {a c c_ν dx dt : ℝ} {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ}
    (hσaf : ∀ i, 0 < σaf i)
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ S_K S_L : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hV₀b : V₀ᵀ *ᵥ momentCouplingVec N ≠ 0)
    (hK₁ : K₁ = X₁ * S_K) (hL₁ : L₁ = V₁ * S_Lᵀ)
    (hSL_unit : IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀)))
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    let u_ap : Fin Nx → ℝ := fun i ↦
      (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i
    (X₁ * X₁ᵀ) *ᵥ u_ap = u_ap ∧
      (V₁ * V₁ᵀ) *ᵥ momentCouplingVec N = momentCouplingVec N ∧
      S₁ = -Matrix.vecMulVec (X₁ᵀ *ᵥ u_ap) (V₁ᵀ *ᵥ momentCouplingVec N) ∧
      ∀ i : Fin Nx, lowRankGridMicro X₁ S₁ V₁ i = (-u_ap i) • momentCouplingVec N := by
  intro u_ap
  have hL_eq := lStep_at_zero_eq hstep
  rcases hstep with ⟨-, -, hX₁, hV₁, -, -, hK, -, hS, -⟩
  simp only [zero_pow two_ne_zero, zero_div, zero_smul, zero_mul, add_zero, neg_zero,
    zero_sub] at hK hS
  let f : Fin Nx → ℝ := fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i
  have hK_eq : K₁ = Matrix.vecMulVec (-u_ap) (V₀ᵀ *ᵥ momentCouplingVec N) := by
    ext i q; have hKi := congrFun (hK i) q
    simp only [zero_add, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.neg_apply,
      u_ap] at hKi ⊢
    field_simp [(hσaf i).ne'] at hKi ⊢; linarith
  have hPX_u : (X₁ * X₁ᵀ) *ᵥ u_ap = u_ap := by
    have hprojK : (X₁ * X₁ᵀ) * K₁ = K₁ := by
      rw [hK₁, Matrix.mul_assoc, ← Matrix.mul_assoc X₁ᵀ,
        Matrix.isOrthonormalCols_iff.mp hX₁, Matrix.one_mul]
    rw [hK_eq, mul_vecMulVec] at hprojK
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hV₀b
    ext i; have hcol := congrFun (congrFun hprojK i) q₀
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec_neg, Pi.neg_apply] at hcol
    exact neg_inj.mp (mul_right_cancel₀ hq₀ hcol)
  have hr1 : r = 1 := by
    have := (rank_one_obstruction_of_LStep hV₁ hL₁ hL_eq).2 hSL_unit
    have := NeZero.pos r; omega
  have hPV_b : (V₁ * V₁ᵀ) *ᵥ momentCouplingVec N = momentCouplingVec N := by
    obtain ⟨u, hu⟩ := hSL_unit
    let Minv : Matrix (Fin r) (Fin r) ℝ := ↑u⁻¹
    let w : Fin r → ℝ := -(Minvᵀ *ᵥ (X₀ᵀ *ᵥ f))
    have hV_eq : V₁ = Matrix.vecMulVec (momentCouplingVec N) w := by
      have h1 : V₁ = (L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) * Minv :=
        calc V₁ = V₁ * ((↑u : Matrix (Fin r) (Fin r) ℝ) * Minv) := by rw [u.mul_inv, Matrix.mul_one]
          _ = _ := by simp only [hu, hL₁, Matrix.mul_assoc]
      rw [h1, hL_eq, vecMulVec_mul]; ext k q
      simp only [Matrix.vecMulVec_apply, w, Pi.neg_apply, mul_neg, neg_mul]; rfl
    have hVV : V₁ᵀ * V₁ =
        (momentCouplingVec N ⬝ᵥ momentCouplingVec N) • Matrix.vecMulVec w w := by
      ext p q; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Matrix.transpose_apply, hV_eq, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htr1 : (V₁ᵀ * V₁).trace = 1 := by simp [Matrix.isOrthonormalCols_iff.mp hV₁, hr1]
    have hprod : (w ⬝ᵥ w) * (momentCouplingVec N ⬝ᵥ momentCouplingVec N) = 1 := by
      rw [mul_comm, ← trace_vecMulVec w w, ← smul_eq_mul, ← Matrix.trace_smul, ← hVV, htr1]
    have hPV_eq : V₁ * V₁ᵀ =
        (w ⬝ᵥ w) • Matrix.vecMulVec (momentCouplingVec N) (momentCouplingVec N) := by
      ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Matrix.transpose_apply, hV_eq, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hPV_eq, Matrix.smul_mulVec, mulVec_vecMulVec, smul_smul, hprod, one_smul]
  have hS_eq : S₁ = -Matrix.vecMulVec (X₁ᵀ *ᵥ u_ap) (V₁ᵀ *ᵥ momentCouplingVec N) := by
    have hGS : (X₁ᵀ * Matrix.diagonal σaf * X₁) * S₁ =
        -Matrix.vecMulVec (X₁ᵀ *ᵥ f) (V₁ᵀ *ᵥ momentCouplingVec N) :=
      (sub_eq_zero.mp hS.symm).symm
    have hf_eq : X₁ᵀ *ᵥ f = (X₁ᵀ * Matrix.diagonal σaf * X₁) *ᵥ (X₁ᵀ *ᵥ u_ap) := by
      rw [← Matrix.mulVec_mulVec,
        show X₁ *ᵥ (X₁ᵀ *ᵥ u_ap) = u_ap by rw [Matrix.mulVec_mulVec, hPX_u],
        ← Matrix.mulVec_mulVec]
      congr 1; ext i; simp only [Matrix.mulVec_diagonal, f, u_ap]; field_simp [(hσaf i).ne']
    have hG_eq : (X₁ᵀ * Matrix.diagonal σaf * X₁) *
        (S₁ - (-Matrix.vecMulVec (X₁ᵀ *ᵥ u_ap) (V₁ᵀ *ᵥ momentCouplingVec N))) = 0 := by
      rw [Matrix.mul_sub, hGS, Matrix.mul_neg, mul_vecMulVec, ← hf_eq, sub_self]
    ext p q; exact sub_eq_zero.mp (congrFun (mulVec_eq_zero_of_pos_diag hX₁ hσaf
      (by ext p'; exact congrFun (congrFun hG_eq p') q)) p)
  have hmicro : ∀ i : Fin Nx,
      lowRankGridMicro X₁ S₁ V₁ i = (-u_ap i) • momentCouplingVec N := fun i ↦ by
    have hrow_mat : X₁ * S₁ * V₁ᵀ = Matrix.vecMulVec (-u_ap) (momentCouplingVec N) := by
      rw [hS_eq, Matrix.mul_neg, Matrix.neg_mul, mul_vecMulVec, vecMulVec_mul,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, hPX_u, Matrix.mulVec_mulVec, hPV_b]
      ext j k; simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.neg_apply, neg_mul]
    ext k; simp only [lowRankGridMicro_apply, hrow_mat, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply]
  exact ⟨hPX_u, hPV_b, hS_eq, hmicro⟩

/-- **Theorem 3 (`theorem:APBUG`, exact `ε = 0` limit)**: at `ε = 0` (`N, Nx, r ≥ 1`), when
`V₀ᵀ b ≠ 0` and `IsUnit (S_Lᵀ * (X₀ᵀ diag(σaf) X₀))`, the fixed-rank modal macro-micro BUG
scheme reduces identically to the discrete diffusion stencil `eq:APLin` (`main.tex:552-589`). -/
theorem fixedRankBug_eq_diffusion_at_zero {N Nx r : ℕ} [NeZero N] [NeZero Nx] [NeZero r]
    {a c c_ν dx dt : ℝ} (hcν : 0 < c_ν) (hdx : 0 < dx) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ} (hσaf : ∀ i, 0 < σaf i)
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ S_K S_L : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hV₀b : V₀ᵀ *ᵥ momentCouplingVec N ≠ 0)
    (hK₁ : K₁ = X₁ * S_K) (hL₁ : L₁ = V₁ * S_Lᵀ)
    (hSL_unit : IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀)))
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    ∀ i : Fin Nx,
      (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) =
        (2 * a * c / (3 * c_ν)) *
          (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
            (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
  obtain ⟨-, -, -, hmicro⟩ := fixedRankBug_ap_subspace_at_zero hσaf hV₀b hK₁ hL₁ hSL_unit hstep
  rcases hstep with ⟨-, -, -, -, -, -, -, -, -, hmes, hmac⟩
  intro i
  have hmes_i := hmes i
  simp only [zero_pow two_ne_zero, zero_div, zero_mul, zero_add] at hmes_i
  have hdot : ∀ j : Fin Nx, momentCouplingVec N ⬝ᵥ lowRankGridMicro X₁ S₁ V₁ j =
      -(2 / 3 : ℝ) * (faceAvg Ψ j / σaf j) * (a * c * ((T₀ (j + 1) - T₀ j) / dx)) := fun j ↦ by
    rw [hmicro j, dotProduct_smul, smul_eq_mul, momentCouplingVec_dot_self_eq']
    dsimp only; rw [deltaZero_apply, smul_eq_mul]; ring
  rw [diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul, hdot i, hdot (i - 1),
    sub_add_cancel] at hmes_i
  have hTdiff : T₁ i - T₀ i = ((2 / c_ν) * σac i * h₁ i) * dt := (div_eq_iff hdt).mp (hmac i)
  rw [hTdiff, mul_div_cancel_right₀ _ hdt, show (1 + 2 * a * Ψ i / c_ν) *
      ((2 / c_ν) * σac i * h₁ i) =
      (2 / c_ν) * ((1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i)) by ring,
    show (1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i) =
      -(1 / 2 : ℝ) * (dx⁻¹ * ((-(2 / 3 : ℝ) * (faceAvg Ψ i / σaf i) *
        (a * c * ((T₀ (i + 1) - T₀ i) / dx))) - (-(2 / 3 : ℝ) *
        (faceAvg Ψ (i - 1) / σaf (i - 1)) * (a * c * ((T₀ i - T₀ (i - 1)) / dx))))) by
      linarith [hmes_i, show (1 + 2 * a * Ψ i / c_ν) * (σac i * h₁ i) =
        a * (2 / c_ν) * σac i * Ψ i * h₁ i + σac i * h₁ i by ring]]
  field_simp [hcν.ne', hdx.ne']; ring

/-- **Non-vacuous `r = 1` witness at `ε = 0`**: when `r = 1`, `IsFixedRankBUGStep` at `ε = 0`
is jointly satisfiable with `IsUnit (S_Lᵀ * (X₀ᵀ diag(σaf) X₀))` and `V₀ᵀ b ≠ 0` (`N = 1,
Nx = 2, r = 1`). -/
theorem fixedRankBug_r_one_SL_invertible_exists :
    ∃ (T₀ T₁ h₁ : Fin 2 → ℝ) (X₀ X₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (V₀ V₁ : Matrix (Fin 1) (Fin 1) ℝ) (S₀ S₁ S_K S_L : Matrix (Fin 1) (Fin 1) ℝ)
      (K₁ : Matrix (Fin 2) (Fin 1) ℝ) (L₁ : Matrix (Fin 1) (Fin 1) ℝ),
      let σ : Fin 2 → ℝ := ![1, 1]
      let Ψ : Fin 2 → ℝ := ![1, 1]
      V₀ᵀ *ᵥ momentCouplingVec 1 ≠ 0 ∧ K₁ = X₁ * S_K ∧ L₁ = V₁ * S_Lᵀ ∧
      IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σ * X₀)) ∧
      IsFixedRankBUGStep 1 2 1 1 1 1 0 1 1 σ σ T₀ 0 T₁ h₁ Ψ X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁ := by
  let T₀ : Fin 2 → ℝ := ![0, 1]
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let X₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1 / Real.sqrt 2; -(1 / Real.sqrt 2)]
  let V₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]; let V₁ : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let S_K : Matrix (Fin 1) (Fin 1) ℝ := !![-Real.sqrt (4 / 3)]
  let S_L : Matrix (Fin 1) (Fin 1) ℝ := !![Real.sqrt (2 / 3)]
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := !![Real.sqrt (4 / 3)]
  let K₁ : Matrix (Fin 2) (Fin 1) ℝ := X₁ * S_K; let L₁ : Matrix (Fin 1) (Fin 1) ℝ := V₁ * S_Lᵀ
  let h₁ : Fin 2 → ℝ := fun i ↦
    -(1 / 6 : ℝ) * (momentCouplingVec 1 ⬝ᵥ diffZero 1 (lowRankGridMicro X₁ S₁ V₁) i)
  let T₁ : Fin 2 → ℝ := fun i ↦ T₀ i + 2 * h₁ i
  refine ⟨T₀, T₁, h₁, X₀, X₁, V₀, V₁, S₀, S₁, S_K, S_L, K₁, L₁, ?_, rfl, rfl, ?_, ?_⟩
  · intro h0; have h00 := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      momentCouplingVec_apply, Fin.val_zero, ↓reduceIte, V₀, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_fin_one, one_mul, Pi.zero_apply] at h00
    exact (legendreNorm_ne_zero 1) h00
  · refine ⟨⟨S_Lᵀ * (X₀ᵀ * Matrix.diagonal ![1, 1] * X₀), !![(Real.sqrt (2 / 3))⁻¹], ?_, ?_⟩,
      rfl⟩ <;> · ext i j; fin_cases i; fin_cases j; simp [S_L, X₀, Matrix.mul_apply,
        Fin.sum_univ_two]
  · have hX₁ : X₁.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
      simp only [X₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div,
        mul_neg, neg_mul, neg_neg, Matrix.one_apply_eq]
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hl1 : legendreNorm 1 = Real.sqrt (2 / 3) := by rw [legendreNorm_def, legendreNormSq_one]
    have hs43 : Real.sqrt (4 / 3) = Real.sqrt 2 * Real.sqrt (2 / 3) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hD : X₀ᵀ * Matrix.diagonal (![1, 1] : Fin 2 → ℝ) * X₀ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨by rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [X₀,
        Matrix.mul_apply, Fin.sum_univ_two],
      by rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [V₀,
        Matrix.mul_apply],
      hX₁,
      by rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [V₁,
        Matrix.mul_apply],
      ⟨S_K, rfl⟩, ⟨S_L, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; ext q; fin_cases q; fin_cases i <;>
        simp [K₁, X₁, S_K, V₀, faceAvg_apply, deltaZero_apply, momentCouplingVec_apply,
          Matrix.mulVec, dotProduct, T₀, hl1, hs43]
    · rw [hD, Matrix.mul_one]; ext k q; fin_cases k; fin_cases q
      simp [L₁, V₁, S_L, X₀, faceAvg_apply, deltaZero_apply, momentCouplingVec_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        T₀, hl1, Function.swap, Matrix.vecHead]
    · ext p q; fin_cases p; fin_cases q
      simp [S₁, X₁, V₁, faceAvg_apply, deltaZero_apply, momentCouplingVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, T₀, hl1, hs43]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2]; ring
    · intro i; fin_cases i <;> · simp [h₁]; ring
    · intro i; fin_cases i <;> simp [T₁]

/-- **Erratum witness (`main.tex:555`)**: the limiting diffusion PDE in `theorem:APBUG` retains
`Ψ` (`DPlanckC`) on the LHS `(1 + 2 a Ψ / c_ν)` while omitting `Ψ` inside the RHS spatial
diffusion flux `(1 / σ^a) ∂_x T`; for `Ψ = ![2, 2, 2]`, `T₀ = ![0, 1, 0]`, `σaf = ![1, 1, 1]`,
`a = c = c_ν = dx = 1`, the RHS discrete flux stencil differs strictly. -/
theorem discreteDiffusionStencil_psi_omission_ne :
    let Ψ : Fin 3 → ℝ := ![2, 2, 2]
    let Ψ_omitted : Fin 3 → ℝ := ![1, 1, 1]
    let T₀ : Fin 3 → ℝ := ![0, 1, 0]
    let σaf : Fin 3 → ℝ := ![1, 1, 1]
    ((2 * 1 * 1 / (3 * 1)) *
      (((faceAvg Ψ 0 / σaf 0) * (T₀ (0 + 1) - T₀ 0) -
        (faceAvg Ψ (0 - 1) / σaf (0 - 1)) * (T₀ 0 - T₀ (0 - 1))) / 1 ^ 2)) ≠
      ((2 * 1 * 1 / (3 * 1)) *
        (((faceAvg Ψ_omitted 0 / σaf 0) * (T₀ (0 + 1) - T₀ 0) -
          (faceAvg Ψ_omitted (0 - 1) / σaf (0 - 1)) * (T₀ 0 - T₀ (0 - 1))) / 1 ^ 2)) := by
  intro Ψ Ψ_omitted T₀ σaf
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have hm1 : (0 : Fin 3) - 1 = 2 := by decide
  simp only [faceAvg_apply, h01, hm1, Ψ, Ψ_omitted, T₀, σaf]; norm_num

private lemma orthoProj_props {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    [DecidableEq r] {Q : Matrix m r ℝ} (hQ : Q.IsOrthonormalCols) :
    let P := Q * Qᵀ
    Pᵀ = P ∧ P * P = P ∧ Pᵀ * (1 - P) = 0 ∧ (1 - P)ᵀ * P = 0 := by
  intro P
  have hPT : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have hPP : P * P = P := by
    rw [show P * P = Q * (Qᵀ * Q) * Qᵀ by simp only [P, Matrix.mul_assoc],
      Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]
  exact ⟨hPT, hPP, by rw [hPT, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self],
    by rw [Matrix.transpose_sub, Matrix.transpose_one, hPT, Matrix.sub_mul, Matrix.one_mul, hPP,
      sub_self]⟩

private lemma entry_sq_le_of_pos_diag_add_nonneg {m r : ℕ} {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : X.IsOrthonormalCols) {σ : Fin m → ℝ} {σ0 α M : ℝ} (hσ0 : 0 < σ0)
    (hσ : ∀ i, σ0 ≤ σ i) (hα : 0 ≤ α) {w y : Fin r → ℝ}
    (hwy : (α • (1 : Matrix (Fin r) (Fin r) ℝ) + Xᵀ * Matrix.diagonal σ * X) *ᵥ w = y)
    (hy : y ⬝ᵥ y ≤ M) (p : Fin r) : w p ^ 2 ≤ M / σ0 ^ 2 := by
  have hquad : σ0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ y := by
    rw [← hwy, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hXw : w ⬝ᵥ w = (X *ᵥ w) ⬝ᵥ (X *ᵥ w) := by
      rw [show w ⬝ᵥ w = w ⬝ᵥ ((Xᵀ * X) *ᵥ w) by
          rw [Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mulVec],
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    have h2 : σ0 * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((Xᵀ * Matrix.diagonal σ * X) *ᵥ w) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hXw,
        dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]; nlinarith [hσ i, mul_self_nonneg ((X *ᵥ w) i)]
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [mul_nonneg hα hww]
  have hsq : 0 ≤ ∑ q : Fin r, (σ0 * w q - y q) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : σ0 ^ 2 * (w ⬝ᵥ w) - 2 * σ0 * (w ⬝ᵥ y) + (y ⬝ᵥ y) =
      ∑ q : Fin r, (σ0 * w q - y q) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot : w ⬝ᵥ w ≤ M / σ0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hσ0)).mpr (by nlinarith)
  simp only [dotProduct, ← sq] at hdot
  exact (Finset.single_le_sum (f := fun q ↦ w q ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ p)).trans hdot

private lemma proj_compl_dot_self_le {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (z : Fin m → ℝ) :
    ((1 - Q * Qᵀ) *ᵥ z) ⬝ᵥ ((1 - Q * Qᵀ) *ᵥ z) ≤ z ⬝ᵥ z := by
  let P : Matrix (Fin m) (Fin m) ℝ := Q * Qᵀ
  have hcross : (P *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (orthoProj_props hQ).2.2.2, Matrix.zero_mulVec, zero_dotProduct]
  have hsplit : z ⬝ᵥ z = (P *ᵥ z) ⬝ᵥ (P *ᵥ z) + ((1 - P) *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z) := by
    conv_lhs => rw [show z = P *ᵥ z + (1 - P) *ᵥ z by
      rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, hcross,
      dotProduct_comm ((1 - P) *ᵥ z) (P *ᵥ z), hcross]; ring
  have hPz : 0 ≤ (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  change ((1 - P) *ᵥ z) ⬝ᵥ ((1 - P) *ᵥ z) ≤ z ⬝ᵥ z; linarith

private lemma abs_le_one_of_isOrthonormalCols {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (i : Fin m) (q : Fin r) : |Q i q| ≤ 1 := by
  have hdiag := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) q) q
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hsq : Q i q ^ 2 ≤ 1 := (le_of_eq (by rw [Matrix.transpose_apply]; ring)).trans <|
    (Finset.single_le_sum (f := fun j ↦ Qᵀ q j * Q j q)
      (fun j _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _)
      (Finset.mem_univ i)).trans_eq hdiag
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_mul_le_card {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {CA CB : ℝ}
    (hA : ∀ i j, |A i j| ≤ CA) (hB : ∀ j k, |B j k| ≤ CB) (i : Fin m) (k : Fin p) :
    |(A * B) i k| ≤ (n : ℝ) * (CA * CB) := by
  rw [Matrix.mul_apply]
  calc |∑ j : Fin n, A i j * B j k|
      ≤ ∑ j : Fin n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, CA * CB := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hA i j))
    _ = (n : ℝ) * (CA * CB) := by simp

private lemma abs_transpose_mulVec_le {m r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (v : Fin m → ℝ) (p : Fin r) :
    |(Qᵀ *ᵥ v) p| ≤ ∑ i : Fin m, |v i| := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, Matrix.transpose_apply]
  exact (mul_le_mul_of_nonneg_right (abs_le_one_of_isOrthonormalCols hQ i p)
    (abs_nonneg _)).trans_eq (one_mul _)

private lemma tendsto_fin_sum {m : ℕ} {f : Fin m → ℝ → ℝ} {l : Fin m → ℝ}
    (hf : ∀ i : Fin m, Tendsto (f i) (nhds 0) (nhds (l i))) :
    Tendsto (fun ε ↦ ∑ i : Fin m, f i ε) (nhds 0) (nhds (∑ i : Fin m, l i)) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Fin.sum_univ_succ]; exact (hf 0).add (ih (fun i ↦ hf i.succ))

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun ε ↦ f ε ^ 2) (nhds 0) (nhds 0)) : Tendsto f (nhds 0) (nhds 0) := by
  rw [tendsto_order] at hf ⊢
  refine ⟨fun a ha ↦ (hf.2 (a ^ 2) (sq_pos_of_neg ha)).mono fun ε hε ↦ ?_,
    fun b hb ↦ (hf.2 (b ^ 2) (sq_pos_of_pos hb)).mono fun ε hε ↦ ?_⟩ <;>
    · by_contra hle; push Not at hle; nlinarith

private lemma tendsto_mul_zero_of_sq_le {α f : ℝ → ℝ} {M : ℝ}
    (hα : Tendsto α (nhds 0) (nhds 0)) (hf : ∀ᶠ ε in nhds (0 : ℝ), f ε ^ 2 ≤ M) :
    Tendsto (fun ε ↦ α ε * f ε) (nhds 0) (nhds 0) :=
  tendsto_zero_of_sq_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (hα.pow 2).mul_const M)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hf.mono fun ε hε ↦ by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hε (sq_nonneg _)))

private lemma tendsto_proj_compl_mulVec_zero {m r : ℕ} {Q : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {R : ℝ → Matrix (Fin r) (Fin r) ℝ} {M : ℝ → Matrix (Fin m) (Fin r) ℝ}
    (hQ : ∀ᶠ ε in nhds (0 : ℝ), (Q ε).IsOrthonormalCols)
    (hfac : ∀ᶠ ε in nhds (0 : ℝ), M ε = Q ε * R ε)
    (u : Fin m → ℝ) (y : Fin r → ℝ) {q₀ : Fin r} (hy : y q₀ ≠ 0)
    (hM_lim : ∀ i : Fin m, Tendsto (fun ε ↦ M ε i q₀) (nhds 0) (nhds (u i * y q₀))) :
    ∀ i : Fin m, Tendsto (fun ε ↦ ((1 - Q ε * (Q ε)ᵀ) *ᵥ u) i) (nhds 0) (nhds 0) := by
  let err : ℝ → Fin m → ℝ := fun ε j ↦ M ε j q₀ - u j * y q₀
  have herr_dot : Tendsto (fun ε ↦ err ε ⬝ᵥ err ε) (nhds 0) (nhds 0) := by
    simpa [dotProduct] using tendsto_fin_sum fun j : Fin m ↦
      have hj : Tendsto (fun ε ↦ err ε j) (nhds 0) (nhds 0) := by
        simpa [err] using (hM_lim j).sub (tendsto_const_nhds (x := u j * y q₀))
      hj.mul hj
  intro i
  have hsq_ev : ∀ᶠ ε in nhds (0 : ℝ),
      (y q₀ * ((1 - Q ε * (Q ε)ᵀ) *ᵥ u) i) ^ 2 ≤ err ε ⬝ᵥ err ε :=
    (hQ.and hfac).mono fun ε ⟨hQε, hfacε⟩ ↦ by
      have hM0 : (1 - Q ε * (Q ε)ᵀ) * M ε = 0 := by
        rw [hfacε, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (Q ε),
          Matrix.isOrthonormalCols_iff.mp hQε, Matrix.mul_one, sub_self, Matrix.zero_mul]
      have hcol0 : (1 - Q ε * (Q ε)ᵀ) *ᵥ (fun j ↦ M ε j q₀) = 0 := by
        ext j; rw [Matrix.mulVec, dotProduct, ← Matrix.mul_apply, hM0, Matrix.zero_apply]; rfl
      have hid : y q₀ • ((1 - Q ε * (Q ε)ᵀ) *ᵥ u) = -((1 - Q ε * (Q ε)ᵀ) *ᵥ err ε) := by
        rw [← Matrix.mulVec_smul, show (y q₀) • u = (fun j ↦ M ε j q₀) - err ε by
          ext j; simp [err, smul_eq_mul, mul_comm], Matrix.mulVec_sub, hcol0, zero_sub]
      calc (y q₀ * ((1 - Q ε * (Q ε)ᵀ) *ᵥ u) i) ^ 2
          = (((1 - Q ε * (Q ε)ᵀ) *ᵥ err ε) i) ^ 2 := by
            rw [← smul_eq_mul, ← Pi.smul_apply, congrFun hid i, Pi.neg_apply, neg_sq]
        _ ≤ ((1 - Q ε * (Q ε)ᵀ) *ᵥ err ε) ⬝ᵥ ((1 - Q ε * (Q ε)ᵀ) *ᵥ err ε) := by
            simp only [dotProduct, ← sq]; exact Finset.single_le_sum
              (f := fun j ↦ ((1 - Q ε * (Q ε)ᵀ) *ᵥ err ε) j ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i)
        _ ≤ err ε ⬝ᵥ err ε := proj_compl_dot_self_le hQε (err ε)
  simpa [hy, mul_zero] using (tendsto_zero_of_sq_tendsto_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_dot
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_ev)).const_mul (y q₀)⁻¹

private lemma fixedRankBugAdvecS_abs_le {N Nx r : ℕ} [NeZero Nx] (dx : ℝ)
    {X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {CS : ℝ}
    (hX₁ : X₁.IsOrthonormalCols) (hV₁ : V₁.IsOrthonormalCols) (hS : ∀ p q, |S p q| ≤ CS)
    (p q : Fin r) :
    let CF := ∑ k₁ : Fin N, ∑ k₂ : Fin N, (|fluxMatrixPos N k₁ k₂| + |fluxMatrixNeg N k₁ k₂|)
    |fixedRankBugAdvecS N Nx r dx X₁ V₁ S p q| ≤
      2 * ((r : ℝ) * (((r : ℝ) * (((Nx : ℝ) * (2 * |dx⁻¹|)) * CS)) *
        ((N : ℝ) * (((N : ℝ) * (1 * CF)) * 1)))) := by
  intro CF
  have hX1 := abs_le_one_of_isOrthonormalCols hX₁; have hV1 := abs_le_one_of_isOrthonormalCols hV₁
  have hdiff_bd : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |dx⁻¹ * (x - y)| ≤ 2 * |dx⁻¹| := fun x y hx hy ↦ by
    rw [abs_mul]; nlinarith [abs_sub x y, abs_nonneg (dx⁻¹)]
  have hdiff_sum : ∀ (D : Fin Nx → Fin r → ℝ), (∀ i b, |D i b| ≤ 2 * |dx⁻¹|) →
      ∀ a b, |(∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (D i)) a b| ≤ (Nx : ℝ) * (2 * |dx⁻¹|) :=
    fun D hD a b ↦ by
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
    calc |∑ i : Fin Nx, X₁ i a * D i b|
        ≤ ∑ i : Fin Nx, |X₁ i a * D i b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin Nx, (1 : ℝ) * (2 * |dx⁻¹|) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hX1 i a) (hD i b) (abs_nonneg _) zero_le_one
      _ = (Nx : ℝ) * (2 * |dx⁻¹|) := by simp
  have hdm := hdiff_sum (diffMinus dx X₁) fun i b ↦ by
    rw [congrFun (diffMinus_apply dx (X₁ : Fin Nx → Fin r → ℝ) i) b]
    exact hdiff_bd _ _ (hX1 i b) (hX1 (i - 1) b)
  have hdp := hdiff_sum (diffPlus dx X₁) fun i b ↦ by
    rw [congrFun (diffPlus_apply dx (X₁ : Fin Nx → Fin r → ℝ) i) b]
    exact hdiff_bd _ _ (hX1 (i + 1) b) (hX1 i b)
  have hfn : ∀ (A : Matrix (Fin N) (Fin N) ℝ), (∀ k₁ k₂, |A k₁ k₂| ≤ CF) →
      ∀ a b, |(V₁ᵀ * A * V₁) a b| ≤ (N : ℝ) * (((N : ℝ) * (1 * CF)) * 1) :=
    fun A hA a b ↦ abs_mul_le_card (abs_mul_le_card (fun j k ↦ hV1 k j) hA) hV1 a b
  have hsum_le : ∀ k₁ k₂ : Fin N, |fluxMatrixPos N k₁ k₂| + |fluxMatrixNeg N k₁ k₂| ≤ CF :=
    fun k₁ k₂ ↦ le_trans
      (Finset.single_le_sum (f := fun k₂' ↦ |fluxMatrixPos N k₁ k₂'| + |fluxMatrixNeg N k₁ k₂'|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k₂))
      (Finset.single_le_sum
        (f := fun k₁' ↦ ∑ k₂', (|fluxMatrixPos N k₁' k₂'| + |fluxMatrixNeg N k₁' k₂'|))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ k₁))
  have ht1 := abs_mul_le_card (abs_mul_le_card hdm hS)
    (hfn _ fun k₁ k₂ ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hsum_le k₁ k₂)) p q
  have ht2 := abs_mul_le_card (abs_mul_le_card hdp hS)
    (hfn _ fun k₁ k₂ ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hsum_le k₁ k₂)) p q
  rw [fixedRankBugAdvecS_apply, Matrix.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (two_mul _).symm)

private lemma tendsto_diffusion_of_micro_limit {N Nx r : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt σ0 : ℝ} (hc : 0 < c) (hcν : 0 < c_ν) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 < σ0) {σac σaf T₀ h₀ Ψ : Fin Nx → ℝ}
    (hσac : ∀ i, σ0 ≤ σac i) (hden : ∀ i, 0 < 1 + 2 * a * Ψ i / c_ν)
    {T₁ h₁ : ℝ → Fin Nx → ℝ} {X₀ : Matrix (Fin Nx) (Fin r) ℝ}
    {X₁ : ℝ → Matrix (Fin Nx) (Fin r) ℝ} {V₀ : Matrix (Fin N) (Fin r) ℝ}
    {V₁ : ℝ → Matrix (Fin N) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {S₁ : ℝ → Matrix (Fin r) (Fin r) ℝ} {K₁ : ℝ → Matrix (Fin Nx) (Fin r) ℝ}
    {L₁ : ℝ → Matrix (Fin N) (Fin r) ℝ}
    (hstep : ∀ᶠ ε in nhds (0 : ℝ), IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀
      (T₁ ε) (h₁ ε) Ψ X₀ (X₁ ε) V₀ (V₁ ε) S₀ (S₁ ε) (K₁ ε) (L₁ ε))
    (hmicro_lim : ∀ i k, Tendsto (fun ε ↦ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) i k) (nhds 0)
      (nhds (-((faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) *
        momentCouplingVec N k))) :
    ∀ i : Fin Nx, Tendsto (fun ε ↦ (1 + 2 * a * Ψ i / c_ν) * ((T₁ ε i - T₀ i) / dt)) (nhds 0)
      (nhds ((2 * a * c / (3 * c_ν)) * (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
        (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2))) := by
  let b := momentCouplingVec N
  let u_ap : Fin Nx → ℝ := fun i ↦ (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let J : Fin Nx → ℝ := fun j ↦
    -(2 / 3 : ℝ) * (faceAvg Ψ j / σaf j) * (a * c * ((T₀ (j + 1) - T₀ j) / dx))
  have hdot_lim : ∀ j : Fin Nx,
      Tendsto (fun ε ↦ b ⬝ᵥ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) j) (nhds 0) (nhds (J j)) :=
    fun j ↦ by
    have heq : ∑ k : Fin N, b k * (-u_ap j * b k) = J j := by
      have hb2 := momentCouplingVec_dot_self_eq' N; rw [dotProduct] at hb2
      rw [show ∑ k : Fin N, b k * (-u_ap j * b k) = -u_ap j * ∑ k : Fin N, b k * b k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hb2]
      simp only [u_ap, deltaZero_apply, smul_eq_mul, J]; ring
    have hsum : Tendsto (fun ε ↦ b ⬝ᵥ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) j) (nhds 0)
        (nhds (∑ k : Fin N, b k * (-u_ap j * b k))) :=
      tendsto_fin_sum fun k : Fin N ↦ (hmicro_lim j k).const_mul (b k)
    rwa [heq] at hsum
  have hdz_lim : ∀ i : Fin Nx,
      Tendsto (fun ε ↦ b ⬝ᵥ diffZero dx (lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε)) i) (nhds 0)
        (nhds (dx⁻¹ * (J i - J (i - 1)))) := fun i ↦ by
    rw [show (fun ε ↦ b ⬝ᵥ diffZero dx (lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε)) i) =
        fun ε ↦ dx⁻¹ * (b ⬝ᵥ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) i -
          b ⬝ᵥ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) (i - 1)) by
      ext ε; rw [diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]]
    exact ((hdot_lim i).sub (hdot_lim (i - 1))).const_mul dx⁻¹
  intro i
  have hσac_pos : 0 < σac i := lt_of_lt_of_le hσ0 (hσac i)
  have hev_h : ∀ᶠ ε in nhds (0 : ℝ),
      σac i * h₁ ε i = ((ε ^ 2 / (c * dt)) * h₀ i -
          (1 / 2 : ℝ) * (b ⬝ᵥ diffZero dx (lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε)) i)) /
          (ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν)) := hstep.mono fun ε hε ↦ by
    have hme := hε.2.2.2.2.2.2.2.2.2.1 i
    have hpos : 0 < ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν) :=
      add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (mul_pos (mul_pos hc hdt) hσac_pos).le)
        (hden i)
    have hid_mul : (ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν)) * (σac i * h₁ ε i) =
        (ε ^ 2 / c) * ((h₁ ε i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ ε i +
          σac i * h₁ ε i + (ε ^ 2 / (c * dt)) * h₀ i := by
      field_simp [hc.ne', hdt.ne', hσac_pos.ne', hcν.ne']; ring
    rw [eq_div_iff hpos.ne']; linarith
  have hnum : Tendsto (fun ε : ℝ ↦ (ε ^ 2 / (c * dt)) * h₀ i -
        (1 / 2 : ℝ) * (b ⬝ᵥ diffZero dx (lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε)) i))
      (nhds 0) (nhds (-(1 / 2 : ℝ) * (dx⁻¹ * (J i - J (i - 1))))) := by
    simpa using (((tendsto_id.pow 2).div_const (c * dt)).mul_const (h₀ i)).sub
      ((hdz_lim i).const_mul (1 / 2 : ℝ))
  have hden_lim : Tendsto (fun ε ↦ ε ^ 2 / (c * dt * σac i) + (1 + 2 * a * Ψ i / c_ν))
      (nhds 0) (nhds (1 + 2 * a * Ψ i / c_ν)) := by
    simpa using (((tendsto_id (x := nhds (0 : ℝ))).pow 2).div_const (c * dt * σac i)).add
      (tendsto_const_nhds (x := 1 + 2 * a * Ψ i / c_ν))
  have hh_lim := (hnum.div hden_lim (hden i).ne').congr' (hev_h.mono fun _ h ↦ h.symm)
  have hval : (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν) *
        (-(1 / 2 : ℝ) * (dx⁻¹ * (J i - J (i - 1))) / (1 + 2 * a * Ψ i / c_ν)) =
      (2 * a * c / (3 * c_ν)) * (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
        (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
    rw [mul_assoc (1 + 2 * a * Ψ i / c_ν), mul_comm (2 / c_ν), ← mul_assoc,
      mul_div_cancel₀ _ (hden i).ne']
    dsimp only [J]; rw [sub_add_cancel]; field_simp [hcν.ne', hdx.ne']; ring
  rw [← hval]
  exact (hh_lim.const_mul ((1 + 2 * a * Ψ i / c_ν) * (2 / c_ν))).congr'
    (hstep.mono fun ε hε ↦ by dsimp only; rw [hε.2.2.2.2.2.2.2.2.2.2 i]; ring)

/-- **Theorem 3 (`theorem:APBUG`, `ε → 0` asymptotic convergence for any rank `r ≥ 1`)**:
without assuming invertibility of `S_Lᵀ (X₀ᵀ diag(σaf) X₀)` or convergence of `(X₁ ε, V₁ ε)`,
the temperature tendency converges as `ε → 0` to the discrete diffusion stencil `eq:APLin`
(`main.tex:552-589`). -/
theorem tendsto_fixedRankBug_diffusion_limit {N Nx r : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt σ0 : ℝ} (hc : 0 < c) (hcν : 0 < c_ν) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 < σ0) {σac σaf T₀ h₀ Ψ : Fin Nx → ℝ}
    (hσac : ∀ i, σ0 ≤ σac i) (hσaf : ∀ i, σ0 ≤ σaf i)
    (hden : ∀ i, 0 < 1 + 2 * a * Ψ i / c_ν)
    {X₀ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ : Matrix (Fin r) (Fin r) ℝ}
    (hV₀b : V₀ᵀ *ᵥ momentCouplingVec N ≠ 0)
    (hX₀f : X₀ᵀ *ᵥ (fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i) ≠ 0)
    {T₁ h₁ : ℝ → Fin Nx → ℝ}
    {X₁ : ℝ → Matrix (Fin Nx) (Fin r) ℝ} {V₁ : ℝ → Matrix (Fin N) (Fin r) ℝ}
    {S₁ : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {K₁ : ℝ → Matrix (Fin Nx) (Fin r) ℝ} {L₁ : ℝ → Matrix (Fin N) (Fin r) ℝ}
    (hstep : ∀ᶠ ε in nhds (0 : ℝ), IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀
      (T₁ ε) (h₁ ε) Ψ X₀ (X₁ ε) V₀ (V₁ ε) S₀ (S₁ ε) (K₁ ε) (L₁ ε)) :
    ∀ i : Fin Nx, Tendsto (fun ε ↦ (1 + 2 * a * Ψ i / c_ν) * ((T₁ ε i - T₀ i) / dt)) (nhds 0)
      (nhds ((2 * a * c / (3 * c_ν)) * (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
        (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2))) := by
  classical
  let b := momentCouplingVec N
  let f_ap : Fin Nx → ℝ := fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let u_ap : Fin Nx → ℝ := fun i ↦ (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let α : ℝ → ℝ := fun ε ↦ ε ^ 2 / (c * dt)
  let G₀ : Matrix (Fin r) (Fin r) ℝ := X₀ᵀ * Matrix.diagonal σaf * X₀
  let K₀ := X₀ * S₀; let L₀ := V₀ * S₀ᵀ
  let SInit : ℝ → Matrix (Fin r) (Fin r) ℝ := fun ε ↦ fixedRankBugSInit X₀ (X₁ ε) S₀ V₀ (V₁ ε)
  let f : ℝ → Fin Nx → ℝ := fun ε i ↦ f_ap i + ε ^ 2 * deltaZero dx h₀ i
  have hX₀ : X₀.IsOrthonormalCols := (Classical.choose_spec (Filter.Eventually.exists hstep)).1
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := tendsto_id
  have hα : Tendsto α (nhds 0) (nhds 0) := by simpa [α] using (hid.pow 2).div_const (c * dt)
  have hα_nn : ∀ ε : ℝ, 0 ≤ α ε := fun ε ↦ div_nonneg (sq_nonneg ε) (mul_pos hc hdt).le
  have hσ_pos : ∀ i : Fin Nx, 0 < σaf i := fun i ↦ lt_of_lt_of_le hσ0 (hσaf i)
  have sq_bd : ∀ {x M : ℝ}, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun h ↦
    le_of_eq_of_le (sq_abs _).symm (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hα_mul : ∀ ε x y : ℝ, α ε * (x - y) = (ε ^ 2 / c) * (dt⁻¹ * (x - y)) :=
    fun _ _ _ ↦ by dsimp only [α]; ring
  have hf_lim : ∀ i : Fin Nx, Tendsto (fun ε ↦ f ε i) (nhds 0) (nhds (f_ap i)) := fun i ↦ by
    simpa [f] using (tendsto_const_nhds (x := f_ap i)).add ((hid.pow 2).mul_const _)
  have hK_lim : ∀ i q, Tendsto (fun ε ↦ K₁ ε i q) (nhds 0) (nhds (-u_ap i * (V₀ᵀ *ᵥ b) q)) :=
    fun i q ↦ by
    have hsol : ∀ᶠ ε in nhds (0 : ℝ), K₁ ε i q = (α ε * K₀ i q -
        ε * fixedRankBugAdvecK N Nx r dx V₀ K₀ i q - f ε i * (V₀ᵀ *ᵥ b) q) / (α ε + σaf i) :=
      hstep.mono fun ε hε ↦ by
        have hKi := congrFun (hε.2.2.2.2.2.2.1 i) q; have hαm := hα_mul ε (K₁ ε i q) (K₀ i q)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul] at hKi
        rw [eq_div_iff (add_pos_of_nonneg_of_pos (hα_nn ε) (hσ_pos i)).ne']
        dsimp only [K₀, f, f_ap, b] at hαm ⊢; linarith
    have hnum : Tendsto (fun ε ↦ α ε * K₀ i q - ε * fixedRankBugAdvecK N Nx r dx V₀ K₀ i q -
          f ε i * (V₀ᵀ *ᵥ b) q) (nhds 0) (nhds (-f_ap i * (V₀ᵀ *ᵥ b) q)) := by
      simpa using ((hα.mul_const (K₀ i q)).sub (hid.mul_const _)).sub ((hf_lim i).mul_const _)
    have hdiv := (hnum.div (by simpa using hα.add (tendsto_const_nhds (x := σaf i)))
      (hσ_pos i).ne').congr' (hsol.mono fun _ h ↦ h.symm)
    rwa [show (-f_ap i * (V₀ᵀ *ᵥ b) q) / σaf i = -u_ap i * (V₀ᵀ *ᵥ b) q by
      simp only [f_ap, u_ap]; field_simp [(hσ_pos i).ne']] at hdiv
  have hPX_lim : ∀ i : Fin Nx,
      Tendsto (fun ε ↦ ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i) (nhds 0) (nhds 0) := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hV₀b
    exact tendsto_proj_compl_mulVec_zero (R := fun ε ↦
        if h : ∃ S, K₁ ε = X₁ ε * S then Classical.choose h else 0)
      (hstep.mono fun _ h ↦ h.2.2.1) (hstep.mono fun ε hε ↦ by
        split_ifs with h; exacts [Classical.choose_spec h, absurd hε.2.2.2.2.1 h])
      u_ap (-(V₀ᵀ *ᵥ b)) (neg_ne_zero.mpr hq₀) fun i ↦ by
        simpa only [Pi.neg_apply, mul_neg, neg_mul] using hK_lim i q₀
  let R_L : ℝ → Matrix (Fin N) (Fin r) ℝ := fun ε ↦
    α ε • L₀ - ε • fixedRankBugAdvecL N Nx r dx X₀ L₀ - Matrix.vecMulVec b (X₀ᵀ *ᵥ f ε)
  have hRL_lim : ∀ k p,
      Tendsto (fun ε ↦ R_L ε k p) (nhds 0) (nhds (-b k * (X₀ᵀ *ᵥ f_ap) p)) := fun k p ↦ by
    have hXf : Tendsto (fun ε ↦ (X₀ᵀ *ᵥ f ε) p) (nhds 0) (nhds ((X₀ᵀ *ᵥ f_ap) p)) := by
      simp only [Matrix.mulVec, dotProduct]; exact tendsto_fin_sum fun i ↦ (hf_lim i).const_mul _
    simpa [R_L, Matrix.vecMulVec_apply] using
      ((hα.smul_const (L₀ k p)).sub (hid.smul_const _)).sub (hXf.const_mul (b k))
  have hL_eq : ∀ᶠ ε in nhds (0 : ℝ), ∀ k p, (L₁ ε * G₀) k p = R_L ε k p - α ε * L₁ ε k p :=
    hstep.mono fun ε hε k p ↦ by
      have hL := congrFun (congrFun hε.2.2.2.2.2.2.2.1 k) p
      have hαm := hα_mul ε (L₁ ε k p) (L₀ k p); rw [mul_sub] at hαm
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, R_L, L₀, G₀, f, f_ap,
        b] at hL hαm ⊢; linarith
  have hL_sq_le : ∀ k : Fin N, ∃ M : ℝ, ∀ᶠ ε in nhds (0 : ℝ), ∀ q, L₁ ε k q ^ 2 ≤ M := fun k ↦ by
    let Ck : ℝ := ∑ p : Fin r, (-b k * (X₀ᵀ *ᵥ f_ap) p) ^ 2 + 1
    refine ⟨Ck / σ0 ^ 2, ?_⟩
    have hdot_lim : Tendsto (fun ε ↦ R_L ε k ⬝ᵥ R_L ε k) (nhds 0)
        (nhds (∑ p : Fin r, (-b k * (X₀ᵀ *ᵥ f_ap) p) ^ 2)) := by
      simpa [dotProduct, ← sq] using tendsto_fin_sum fun p ↦ (hRL_lim k p).pow 2
    have hdot_bd : ∀ᶠ ε in nhds (0 : ℝ), R_L ε k ⬝ᵥ R_L ε k ≤ Ck :=
      ((tendsto_order.mp hdot_lim).2 Ck (by simp [Ck])).mono fun _ h ↦ h.le
    refine (hL_eq.and hdot_bd).mono fun ε ⟨hLeq, hbd⟩ q ↦ ?_
    have hvec : (α ε • (1 : Matrix (Fin r) (Fin r) ℝ) + G₀) *ᵥ (L₁ ε k) = R_L ε k := by
      ext p; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hsym : ∑ q', G₀ p q' * L₁ ε k q' = (L₁ ε * G₀) k p := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [← Matrix.transpose_apply G₀, show G₀ᵀ = G₀ by simp [G₀, Matrix.mul_assoc], mul_comm]
      rw [hsym, hLeq k p]; ring
    exact entry_sq_le_of_pos_diag_add_nonneg hX₀ hσ0 hσaf (hα_nn ε) hvec hbd q
  have hPV_lim : ∀ k : Fin N,
      Tendsto (fun ε ↦ ((1 - V₁ ε * (V₁ ε)ᵀ) *ᵥ b) k) (nhds 0) (nhds 0) := by
    obtain ⟨q₁, hq₁⟩ := Function.ne_iff.mp hX₀f
    have hfacLG : ∀ᶠ ε in nhds (0 : ℝ), L₁ ε * G₀ =
        V₁ ε * ((if h : ∃ S, L₁ ε = V₁ ε * Sᵀ then Classical.choose h else 0)ᵀ * G₀) :=
      hstep.mono fun ε hε ↦ by
        split_ifs with h
        · exact (congrArg (· * G₀) (Classical.choose_spec h)).trans (Matrix.mul_assoc _ _ _)
        · exact absurd hε.2.2.2.2.2.1 h
    have hLG_lim : ∀ k : Fin N,
        Tendsto (fun ε ↦ (L₁ ε * G₀) k q₁) (nhds 0) (nhds (-b k * (X₀ᵀ *ᵥ f_ap) q₁)) :=
      fun k ↦ by
      obtain ⟨Mk, hMk⟩ := hL_sq_le k
      exact Filter.Tendsto.congr' (hL_eq.mono fun _ h ↦ (h k q₁).symm)
        (by simpa using (hRL_lim k q₁).sub (tendsto_mul_zero_of_sq_le hα
          (hMk.mono fun _ h ↦ h q₁)))
    exact tendsto_proj_compl_mulVec_zero
      (R := fun ε ↦ (if h : ∃ S, L₁ ε = V₁ ε * Sᵀ then Classical.choose h else 0)ᵀ * G₀)
      (hstep.mono fun _ h ↦ h.2.2.2.1) hfacLG b (-(X₀ᵀ *ᵥ f_ap)) (neg_ne_zero.mpr hq₁)
      fun k ↦ by simpa only [Pi.neg_apply, mul_neg, neg_mul] using hLG_lim k
  let C_mid0 : ℝ := ∑ i : Fin Nx, ∑ k : Fin N, |(X₀ * S₀ * V₀ᵀ) i k|
  let C_SInit : ℝ := (Nx : ℝ) * (1 * ((N : ℝ) * (C_mid0 * 1)))
  have hSInit_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, |SInit ε p q| ≤ C_SInit :=
    hstep.mono fun ε hε p q ↦ by
      have hmid : ∀ i k, |(X₀ * S₀ * V₀ᵀ) i k| ≤ C_mid0 := fun i k ↦
        (Finset.single_le_sum (f := fun k' ↦ |(X₀ * S₀ * V₀ᵀ) i k'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ k)).trans (Finset.single_le_sum
            (f := fun i' ↦ ∑ k', |(X₀ * S₀ * V₀ᵀ) i' k'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      rw [show SInit ε = (X₁ ε)ᵀ * ((X₀ * S₀ * V₀ᵀ) * V₁ ε) by
        simp only [SInit, fixedRankBugSInit_def, Matrix.mul_assoc]]
      exact abs_mul_le_card (fun i p' ↦ abs_le_one_of_isOrthonormalCols hε.2.2.1 p' i)
        (abs_mul_le_card hmid (abs_le_one_of_isOrthonormalCols hε.2.2.2.1)) p q
  let CF : ℝ := ∑ k₁ : Fin N, ∑ k₂ : Fin N, (|fluxMatrixPos N k₁ k₂| + |fluxMatrixNeg N k₁ k₂|)
  let C_advecS : ℝ := 2 * ((r : ℝ) * (((r : ℝ) * (((Nx : ℝ) * (2 * |dx⁻¹|)) * C_SInit)) *
    ((N : ℝ) * (((N : ℝ) * (1 * CF)) * 1))))
  have hadvecS_bd : ∀ᶠ ε in nhds (0 : ℝ),
      ∀ p q, |fixedRankBugAdvecS N Nx r dx (X₁ ε) (V₁ ε) (SInit ε) p q| ≤ C_advecS :=
    (hstep.and hSInit_bd).mono fun ε ⟨hε, hSI⟩ p q ↦
      fixedRankBugAdvecS_abs_le dx hε.2.2.1 hε.2.2.2.1 hSI p q
  let C_f : ℝ := ∑ i : Fin Nx, (|f_ap i| + |deltaZero dx h₀ i|)
  let C_b : ℝ := ∑ k : Fin N, |b k|; let C_h0 : ℝ := ∑ i : Fin Nx, |deltaZero dx h₀ i|
  let C_RS : ℝ := (c * dt)⁻¹ * C_SInit + C_advecS + C_f * C_b
  let M_S1 : ℝ := (r : ℝ) * C_RS ^ 2 / σ0 ^ 2
  have heps_sq1 : ∀ᶠ ε in nhds (0 : ℝ), ε ^ 2 ≤ 1 :=
    ((tendsto_order.mp (hid.pow 2)).2 1 (by norm_num)).mono fun _ h ↦ h.le
  let G₁ : ℝ → Matrix (Fin r) (Fin r) ℝ := fun ε ↦ (X₁ ε)ᵀ * Matrix.diagonal σaf * X₁ ε
  have hS_eq : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, (G₁ ε * S₁ ε) p q =
      α ε * (SInit ε p q - S₁ ε p q) -
        ε * fixedRankBugAdvecS N Nx r dx (X₁ ε) (V₁ ε) (SInit ε) p q -
        ((X₁ ε)ᵀ *ᵥ f ε) p * ((V₁ ε)ᵀ *ᵥ b) q :=
    hstep.mono fun ε hε p q ↦ by
      have hS := congrFun (congrFun hε.2.2.2.2.2.2.2.2.1 p) q
      have hαm := hα_mul ε (S₁ ε p q) (SInit ε p q)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        G₁, SInit, f, f_ap, b] at hS hαm ⊢; linarith
  have hS1_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, S₁ ε p q ^ 2 ≤ M_S1 :=
    (hstep.and (hS_eq.and (hSInit_bd.and (hadvecS_bd.and heps_sq1)))).mono
      fun ε ⟨hε, hSeq, hSI, hadv, he1⟩ p q ↦ by
    have hε_abs : |ε| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hα_bd : α ε ≤ (c * dt)⁻¹ := by
      simpa [α] using div_le_div_of_nonneg_right he1 (mul_pos hc hdt).le
    let R_S : Matrix (Fin r) (Fin r) ℝ :=
      α ε • SInit ε - ε • fixedRankBugAdvecS N Nx r dx (X₁ ε) (V₁ ε) (SInit ε) -
        Matrix.vecMulVec ((X₁ ε)ᵀ *ᵥ f ε) ((V₁ ε)ᵀ *ᵥ b)
    have hS_vec : (α ε • (1 : Matrix (Fin r) (Fin r) ℝ) + G₁ ε) *ᵥ (fun p' ↦ S₁ ε p' q) =
        fun p' ↦ R_S p' q := by
      ext p'; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; change α ε * S₁ ε p' q + (G₁ ε * S₁ ε) p' q = R_S p' q
      rw [hSeq p' q]; simp only [R_S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]; ring
    have hRS_bd : ∀ p', |R_S p' q| ≤ C_RS := fun p' ↦ by
      have hXf : |((X₁ ε)ᵀ *ᵥ f ε) p'| ≤ C_f := (abs_transpose_mulVec_le hε.2.2.1 _ p').trans
        (Finset.sum_le_sum fun i _ ↦ (abs_add_le (f_ap i) _).trans (add_le_add le_rfl (by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
          exact (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)).trans_eq (one_mul _))))
      simp only [C_RS, R_S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hα_nn ε)]
      exact add_le_add (add_le_add
          (mul_le_mul hα_bd (hSI p' q) (abs_nonneg _) (inv_nonneg.mpr (mul_pos hc hdt).le))
          ((mul_le_mul hε_abs (hadv p' q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
        (mul_le_mul hXf (abs_transpose_mulVec_le hε.2.2.2.1 b q) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hy_le : (fun p' ↦ R_S p' q) ⬝ᵥ (fun p' ↦ R_S p' q) ≤ (r : ℝ) * C_RS ^ 2 := by
      simp only [dotProduct, ← sq]
      exact (Finset.sum_le_sum fun p' _ ↦ sq_bd (hRS_bd p')).trans_eq (by simp)
    exact entry_sq_le_of_pos_diag_add_nonneg hε.2.2.1 hσ0 hσaf (hα_nn ε) hS_vec hy_le p
  let S_star : ℝ → Matrix (Fin r) (Fin r) ℝ := fun ε ↦
    -Matrix.vecMulVec ((X₁ ε)ᵀ *ᵥ u_ap) ((V₁ ε)ᵀ *ᵥ b)
  let Δ : ℝ → Matrix (Fin r) (Fin r) ℝ := fun ε ↦ S₁ ε - S_star ε
  have hΔ_lim : ∀ p q, Tendsto (fun ε ↦ Δ ε p q) (nhds 0) (nhds 0) := by
    have hGΔ_lim : ∀ p q, Tendsto (fun ε ↦ (G₁ ε * Δ ε) p q) (nhds 0) (nhds 0) := fun p q ↦ by
      have hev : ∀ᶠ ε in nhds (0 : ℝ), (G₁ ε * Δ ε) p q =
          α ε * (SInit ε p q - S₁ ε p q) -
            ε * fixedRankBugAdvecS N Nx r dx (X₁ ε) (V₁ ε) (SInit ε) p q -
            ε ^ 2 * (((X₁ ε)ᵀ *ᵥ deltaZero dx h₀) p * ((V₁ ε)ᵀ *ᵥ b) q) -
            ∑ i : Fin Nx, ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i *
              (X₁ ε i p * σaf i * ((V₁ ε)ᵀ *ᵥ b) q) := hS_eq.mono fun ε hSeq ↦ by
        have hGstar : (G₁ ε * S_star ε) p q =
            -(((X₁ ε)ᵀ *ᵥ (Matrix.diagonal σaf *ᵥ ((X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap))) p *
              ((V₁ ε)ᵀ *ᵥ b) q) := by
          simp only [S_star, Matrix.mul_neg, Matrix.neg_apply, mul_vecMulVec,
            Matrix.vecMulVec_apply, G₁, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hf_id : f ε = Matrix.diagonal σaf *ᵥ u_ap + ε ^ 2 • deltaZero dx h₀ := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
            f, f_ap, u_ap, ← mul_assoc, mul_div_cancel₀ _ (hσ_pos i).ne']
        have hrem : ((X₁ ε)ᵀ *ᵥ (Matrix.diagonal σaf *ᵥ ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap))) p *
              ((V₁ ε)ᵀ *ᵥ b) q =
            ∑ i : Fin Nx, ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i *
              (X₁ ε i p * σaf i * ((V₁ ε)ᵀ *ᵥ b) q) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec_diagonal, Matrix.transpose_apply]; ring
        rw [Matrix.mul_sub, Matrix.sub_apply, hSeq p q, hGstar, hf_id,
          show (X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap = u_ap - (1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_sub,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul, hrem]; ring
      have ht1 : Tendsto (fun ε ↦ α ε * (SInit ε p q - S₁ ε p q)) (nhds 0) (nhds 0) :=
        tendsto_mul_zero_of_sq_le (M := 2 * C_SInit ^ 2 + 2 * M_S1) hα
          ((hSInit_bd.and hS1_bd).mono fun ε ⟨hSI, hS1⟩ ↦ by
            nlinarith [sq_nonneg (SInit ε p q + S₁ ε p q), sq_bd (hSI p q), hS1 p q])
      have ht2 := tendsto_mul_zero_of_sq_le (M := C_advecS ^ 2) hid
        (hadvecS_bd.mono fun ε hadv ↦ sq_bd (hadv p q))
      have ht3 := tendsto_mul_zero_of_sq_le (M := (C_h0 * C_b) ^ 2) (by simpa using hid.pow 2)
        (hstep.mono fun ε hε ↦ sq_bd (by
          rw [abs_mul]; exact mul_le_mul (abs_transpose_mulVec_le hε.2.2.1 _ p)
            (abs_transpose_mulVec_le hε.2.2.2.1 b q) (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
      have ht4 : Tendsto (fun ε ↦ ∑ i : Fin Nx, ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i *
          (X₁ ε i p * σaf i * ((V₁ ε)ᵀ *ᵥ b) q)) (nhds 0) (nhds 0) := by
        simpa using tendsto_fin_sum fun i ↦ tendsto_mul_zero_of_sq_le (M := (σaf i * C_b) ^ 2)
          (hPX_lim i) (hstep.mono fun ε hε ↦ sq_bd (by
            rw [abs_mul, abs_mul, abs_of_pos (hσ_pos i), ← one_mul (σaf i * C_b), mul_assoc]
            exact mul_le_mul (abs_le_one_of_isOrthonormalCols hε.2.2.1 i p)
              (mul_le_mul_of_nonneg_left (abs_transpose_mulVec_le hε.2.2.2.1 b q)
                (hσ_pos i).le) (mul_nonneg (hσ_pos i).le (abs_nonneg _)) zero_le_one))
      exact Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
        (by simpa using ((ht1.sub ht2).sub ht3).sub ht4)
    intro p q
    refine tendsto_zero_of_sq_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa [dotProduct] using (tendsto_fin_sum fun p' ↦
        (hGΔ_lim p' q).mul (hGΔ_lim p' q)).div_const (σ0 ^ 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (hstep.mono fun ε hε ↦ ?_))
    have hvec : ((0 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) + G₁ ε) *ᵥ (fun p' ↦ Δ ε p' q) =
        fun p' ↦ (G₁ ε * Δ ε) p' q := by
      ext p'; rw [zero_smul, zero_add, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact entry_sq_le_of_pos_diag_add_nonneg hε.2.2.1 hσ0 hσaf le_rfl hvec le_rfl p
  have hmicro_lim : ∀ i k,
      Tendsto (fun ε ↦ lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) i k) (nhds 0)
        (nhds (-u_ap i * b k)) := fun i k ↦ by
    have hsplit : ∀ ε : ℝ, lowRankGridMicro (X₁ ε) (S₁ ε) (V₁ ε) i k =
        (∑ p : Fin r, ∑ q : Fin r, Δ ε p q * (X₁ ε i p * V₁ ε k q)) -
          (u_ap i - ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i) *
            (b k - ((1 - V₁ ε * (V₁ ε)ᵀ) *ᵥ b) k) := fun ε ↦ by
      rw [lowRankGridMicro_apply, show S₁ ε = Δ ε + S_star ε from (sub_add_cancel _ _).symm,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
        show (X₁ ε * Δ ε * (V₁ ε)ᵀ) i k =
            ∑ p : Fin r, ∑ q : Fin r, Δ ε p q * (X₁ ε i p * V₁ ε k q) by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (X₁ ε * S_star ε * (V₁ ε)ᵀ) i k = -(u_ap i - ((1 - X₁ ε * (X₁ ε)ᵀ) *ᵥ u_ap) i) *
            (b k - ((1 - V₁ ε * (V₁ ε)ᵀ) *ᵥ b) k) by
          simp only [S_star, Matrix.mul_neg, Matrix.neg_mul, mul_vecMulVec, vecMulVec_mul,
            Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.neg_apply,
            Matrix.vecMulVec_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; ring]; ring
    simp_rw [hsplit]
    have hΔterm : Tendsto (fun ε ↦ ∑ p : Fin r, ∑ q : Fin r, Δ ε p q * (X₁ ε i p * V₁ ε k q))
        (nhds 0) (nhds 0) := by
      simpa using tendsto_fin_sum fun p ↦ tendsto_fin_sum fun q ↦
        tendsto_mul_zero_of_sq_le (M := 1) (hΔ_lim p q) (hstep.mono fun ε hε ↦ (sq_bd (by
          rw [abs_mul, ← mul_one (1 : ℝ)]
          exact mul_le_mul (abs_le_one_of_isOrthonormalCols hε.2.2.1 i p)
            (abs_le_one_of_isOrthonormalCols hε.2.2.2.1 k q) (abs_nonneg _) zero_le_one)).trans_eq
          (one_pow 2))
    simpa using hΔterm.sub (((tendsto_const_nhds (x := u_ap i)).sub (hPX_lim i)).mul
      ((tendsto_const_nhds (x := b k)).sub (hPV_lim k)))
  exact tendsto_diffusion_of_micro_limit hc hcν hdx hdt hσ0 hσac hden hstep hmicro_lim

/-! ### 3. Linear Energy Stability (`theorem:DLRALinMacMicEnStab`) -/

private lemma trace_transpose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℝ) : 0 ≤ (Cᵀ * C).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (C i j)

private lemma trace_proj_mul_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {Q : Matrix m r ℝ} (hQ : Q.IsOrthonormalCols) (B : Matrix m n ℝ) :
    ((Q * Qᵀ * B)ᵀ * (Q * Qᵀ * B)).trace ≤ (Bᵀ * B).trace := by
  classical
  let P : Matrix m m ℝ := Q * Qᵀ
  obtain ⟨-, -, hP1, h1P⟩ := orthoProj_props hQ
  have hcross1 : (P * B)ᵀ * ((1 - P) * B) = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Pᵀ, hP1,
      Matrix.zero_mul, Matrix.mul_zero]
  have hcross2 : ((1 - P) * B)ᵀ * (P * B) = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc (1 - P)ᵀ, h1P,
      Matrix.zero_mul, Matrix.mul_zero]
  have hsplit : (Bᵀ * B).trace =
      ((P * B)ᵀ * (P * B)).trace + (((1 - P) * B)ᵀ * ((1 - P) * B)).trace := by
    conv_lhs => rw [show B = P * B + (1 - P) * B by
      rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]]
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hcross1, hcross2,
      add_zero, zero_add, Matrix.trace_add]
  have hnn := trace_transpose_mul_self_nonneg ((1 - P) * B)
  change ((P * B)ᵀ * (P * B)).trace ≤ (Bᵀ * B).trace; linarith

private lemma trace_transpose_mul_eq_vecGridNormSq {Nx N : ℕ} (dx : ℝ)
    (A : Matrix (Fin Nx) (Fin N) ℝ) :
    vecGridNormSq dx (fun i ↦ A i) = (Aᵀ * A).trace * dx := by
  rw [vecGridNormSq_def, ← Finset.sum_mul, Matrix.trace]
  congr 1; simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  exact Finset.sum_comm

/-- **Orthogonal projection Frobenius contraction (`main.tex:620, 710`)**:
`‖X₁ (X₁ᵀ A V₁) V₁ᵀ‖² ≤ ‖A‖²` whenever `X₁` and `V₁` have orthonormal columns and `0 ≤ Δx`. -/
theorem matFrobNorm_proj_mul_proj_le {Nx N r : ℕ}
    {X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₁ : Matrix (Fin N) (Fin r) ℝ}
    (hX₁ : X₁.IsOrthonormalCols) (hV₁ : V₁.IsOrthonormalCols)
    {dx : ℝ} (hdx : 0 ≤ dx) (A : Matrix (Fin Nx) (Fin N) ℝ) :
    vecGridNormSq dx (fun i ↦ (X₁ * (X₁ᵀ * A * V₁) * V₁ᵀ) i) ≤
      vecGridNormSq dx (fun i ↦ A i) := by
  rw [trace_transpose_mul_eq_vecGridNormSq, trace_transpose_mul_eq_vecGridNormSq]
  refine mul_le_mul_of_nonneg_right ?_ hdx
  calc ((X₁ * (X₁ᵀ * A * V₁) * V₁ᵀ)ᵀ * (X₁ * (X₁ᵀ * A * V₁) * V₁ᵀ)).trace
      = (((X₁ * X₁ᵀ) * (A * (V₁ * V₁ᵀ)))ᵀ * ((X₁ * X₁ᵀ) * (A * (V₁ * V₁ᵀ)))).trace := by
        simp only [Matrix.mul_assoc]
    _ ≤ ((A * (V₁ * V₁ᵀ))ᵀ * (A * (V₁ * V₁ᵀ))).trace := trace_proj_mul_le hX₁ _
    _ = ((V₁ * V₁ᵀ * Aᵀ)ᵀ * (V₁ * V₁ᵀ * Aᵀ)).trace := by
        rw [Matrix.trace_mul_comm (A * (V₁ * V₁ᵀ))ᵀ]
        congr 1; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ ≤ ((Aᵀ)ᵀ * Aᵀ).trace := trace_proj_mul_le hV₁ Aᵀ
    _ = (Aᵀ * A).trace := by rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma trace_S_transpose_mul_proj {Nx N r : ℕ}
    (X₁ : Matrix (Fin Nx) (Fin r) ℝ) (S₁ : Matrix (Fin r) (Fin r) ℝ)
    (V₁ : Matrix (Fin N) (Fin r) ℝ) (M : Matrix (Fin Nx) (Fin N) ℝ) :
    (S₁ᵀ * (X₁ᵀ * M * V₁)).trace = ∑ i : Fin Nx, (X₁ * S₁ * V₁ᵀ) i ⬝ᵥ M i := by
  rw [show S₁ᵀ * (X₁ᵀ * M * V₁) = (S₁ᵀ * X₁ᵀ * M) * V₁ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show V₁ * (S₁ᵀ * X₁ᵀ * M) = (X₁ * S₁ * V₁ᵀ)ᵀ * M by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  exact Finset.sum_comm

private lemma fixedRankBugAdvecS_eq_proj {N Nx r : ℕ} [NeZero Nx] (dx : ℝ)
    (X₁ : Matrix (Fin Nx) (Fin r) ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    fixedRankBugAdvecS N Nx r dx X₁ V₁ S =
      X₁ᵀ * Matrix.of (advecOp N dx (lowRankGridMicro X₁ S V₁)) * V₁ := by
  let Dm : Matrix (Fin Nx) (Fin r) ℝ := Matrix.of (diffMinus dx X₁)
  let Dp : Matrix (Fin Nx) (Fin r) ℝ := Matrix.of (diffPlus dx X₁)
  have hDm : (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffMinus dx X₁ i)) = X₁ᵀ * Dm := by
    ext p a; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Dm]
  have hDp : (∑ i : Fin Nx, Matrix.vecMulVec (X₁ i) (diffPlus dx X₁ i)) = X₁ᵀ * Dp := by
    ext p a; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Dp]
  have hlin : ∀ (D : Fin Nx → Fin r → ℝ) (i₀ i₁ i₂ : Fin Nx) (k : Fin N),
      (∀ a, D i₀ a = dx⁻¹ * (X₁ i₁ a - X₁ i₂ a)) →
      dx⁻¹ * ((X₁ * S * V₁ᵀ) i₁ k - (X₁ * S * V₁ᵀ) i₂ k) = (Matrix.of D * S * V₁ᵀ) i₀ k :=
    fun D i₀ i₁ i₂ k hD ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_sub, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hD a]; ring
  have hdiffM : ∀ i k, diffMinus dx (lowRankGridMicro X₁ S V₁) i k = (Dm * S * V₁ᵀ) i k :=
    fun i k ↦ by
    simpa only [diffMinus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      lowRankGridMicro_apply] using hlin (diffMinus dx X₁) i i (i - 1) k fun a ↦ by
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
        congrFun (diffMinus_apply dx (X₁ : Fin Nx → Fin r → ℝ) i) a
  have hdiffP : ∀ i k, diffPlus dx (lowRankGridMicro X₁ S V₁) i k = (Dp * S * V₁ᵀ) i k :=
    fun i k ↦ by
    simpa only [diffPlus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      lowRankGridMicro_apply] using hlin (diffPlus dx X₁) i (i + 1) i k fun a ↦ by
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using
        congrFun (diffPlus_apply dx (X₁ : Fin Nx → Fin r → ℝ) i) a
  have hadv : Matrix.of (advecOp N dx (lowRankGridMicro X₁ S V₁)) =
      Dm * S * V₁ᵀ * fluxMatrixPos N + Dp * S * V₁ᵀ * fluxMatrixNeg N := by
    ext i k; simp only [Matrix.of_apply, advecOp_apply, Pi.add_apply, Matrix.add_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_
    · rw [hdiffM i l, ← Matrix.transpose_apply (fluxMatrixPos N) l k, fluxMatrixPos_transpose]
      simp only [Matrix.mul_apply]; ring
    · rw [hdiffP i l, ← Matrix.transpose_apply (fluxMatrixNeg N) l k, fluxMatrixNeg_transpose]
      simp only [Matrix.mul_apply]; ring
  rw [fixedRankBugAdvecS_def, hDm, hDp, hadv, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

/-- **Theorem 4 (`theorem:DLRALinMacMicEnStab`)**: under `SatisfiesCFL` (`eq:CFLCond`), the
linearized (`Ψ ≡ 1`) fixed-rank modal macro-micro BUG scheme dissipates the discrete energy
`e^{n+1} ≤ e^n` (`main.tex:617-711`). -/
theorem fixedRankBug_linear_energy_stable {N Nx r : ℕ} [NeZero Nx]
    {a c c_ν ε dx dt σ0 : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hcν : 0 < c_ν) (hε : 0 ≤ ε) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 ≤ σ0) (hcfl : SatisfiesCFL N c ε σ0 dx dt)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ}
    (hσac : ∀ i, σ0 ≤ σac i) (hσaf : ∀ i, σ0 ≤ σaf i)
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    modalEnergy N Nx a c c_ν ε dx T₁ h₁ (lowRankGridMicro X₁ S₁ V₁) ≤
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ (lowRankGridMicro X₀ S₀ V₀) := by
  rcases hstep with ⟨-, -, hX₁, hV₁, -, -, -, -, hS, hmes, hmac⟩
  let SInit := fixedRankBugSInit X₀ X₁ S₀ V₀ V₁
  let g₀ : Fin Nx → Fin N → ℝ := lowRankGridMicro X₀ S₀ V₀
  let g_ref : Fin Nx → Fin N → ℝ := lowRankGridMicro X₁ SInit V₁
  let g_step : Fin Nx → Fin N → ℝ := lowRankGridMicro X₁ S₁ V₁
  have hmes' : ∀ i : Fin Nx,
      (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx g_step i) = -σac i * h₁ i :=
    fun i ↦ by simpa using hmes i
  have href_norm : vecGridNormSq dx g_ref ≤ vecGridNormSq dx g₀ := by
    rw [show g_ref = fun i ↦ (X₁ * (X₁ᵀ * (X₀ * S₀ * V₀ᵀ) * V₁) * V₁ᵀ) i by
      ext i k; simp only [g_ref, lowRankGridMicro_apply, SInit, fixedRankBugSInit_def,
        Matrix.mul_assoc]]
    exact matFrobNorm_proj_mul_proj_le hX₁ hV₁ hdx.le (X₀ * S₀ * V₀ᵀ)
  refine linearModalEnergy_step_le ha hc hcν hε hdx hdt hσ0 hcfl hσac hmes' hmac ?_
    (fun _ ↦ rfl) href_norm le_rfl
  let u₀ : Fin Nx → ℝ := fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j
  let M_diff : Matrix (Fin Nx) (Fin N) ℝ := X₁ * S₁ * V₁ᵀ - X₁ * SInit * V₁ᵀ
  let M_src : Matrix (Fin Nx) (Fin N) ℝ :=
    Matrix.vecMulVec (fun i ↦ c * deltaZero dx u₀ i) (momentCouplingVec N)
  let M_damp : Matrix (Fin Nx) (Fin N) ℝ := Matrix.diagonal σaf * (X₁ * S₁ * V₁ᵀ)
  have hX1 : X₁ᵀ * X₁ = 1 := Matrix.isOrthonormalCols_iff.mp hX₁
  have hV1 : V₁ᵀ * V₁ = 1 := Matrix.isOrthonormalCols_iff.mp hV₁
  have hdiff_id : S₁ - SInit = X₁ᵀ * M_diff * V₁ := by
    have hm : ∀ S, X₁ᵀ * (X₁ * S * V₁ᵀ) * V₁ = S := fun S ↦ by
      simp only [Matrix.mul_assoc]; rw [hV1, Matrix.mul_one, ← Matrix.mul_assoc, hX1,
        Matrix.one_mul]
    simp only [M_diff, Matrix.mul_sub, Matrix.sub_mul, hm]
  have hsrc_id : Matrix.vecMulVec
      (X₁ᵀ *ᵥ (fun i ↦ faceAvg (fun _ ↦ 1) i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
        ε ^ 2 * deltaZero dx h₀ i)) (V₁ᵀ *ᵥ momentCouplingVec N) = X₁ᵀ * M_src * V₁ := by
    rw [show (fun i ↦ faceAvg (fun _ ↦ 1) i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
        ε ^ 2 * deltaZero dx h₀ i) = fun i ↦ c * deltaZero dx u₀ i by
      ext i; simp only [faceAvg_apply, deltaZero_apply, smul_eq_mul, u₀]; field_simp [hc.ne']; ring]
    dsimp only [M_src]; rw [mul_vecMulVec, vecMulVec_mul]
  have hdamp_id : (X₁ᵀ * Matrix.diagonal σaf * X₁) * S₁ = X₁ᵀ * M_damp * V₁ := by
    simp only [M_damp, Matrix.mul_assoc]; rw [hV1, Matrix.mul_one]
  have hS_tr := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ (S₁ᵀ * M).trace) hS
  rw [hdiff_id, fixedRankBugAdvecS_eq_proj, hsrc_id, hdamp_id] at hS_tr
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
    trace_S_transpose_mul_proj] at hS_tr
  have htr_src : ∑ i : Fin Nx, (X₁ * S₁ * V₁ᵀ) i ⬝ᵥ M_src i =
      ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) * (c * deltaZero dx u₀ i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [dotProduct, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M_src, Matrix.vecMulVec_apply, g_step, lowRankGridMicro_apply]; ring
  have htr_damp : ∑ i : Fin Nx, (X₁ * S₁ * V₁ᵀ) i ⬝ᵥ M_damp i =
      ∑ i : Fin Nx, σaf i * (g_step i ⬝ᵥ g_step i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [dotProduct, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [M_damp, Matrix.diagonal_mul, g_step, lowRankGridMicro_apply]; ring
  change (ε ^ 2 / c) • dt⁻¹ • ∑ i : Fin Nx, g_step i ⬝ᵥ (g_step i - g_ref i) =
      (-ε) • ∑ i : Fin Nx, g_step i ⬝ᵥ advecOp N dx g_ref i -
        ∑ i : Fin Nx, (X₁ * S₁ * V₁ᵀ) i ⬝ᵥ M_src i -
        ∑ i : Fin Nx, (X₁ * S₁ * V₁ᵀ) i ⬝ᵥ M_damp i at hS_tr
  rw [htr_src, htr_damp] at hS_tr
  have hpol_g : (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) * (vecGridNormSq dx g_step -
      vecGridNormSq dx g_ref + vecGridNormSq dx (g_step - g_ref)) =
      (dx / (2 * c)) *
        ((ε ^ 2 / c) * (dt⁻¹ * ∑ i : Fin Nx, g_step i ⬝ᵥ (g_step i - g_ref i))) := by
    simp only [dotProduct_sub, Finset.sum_sub_distrib]
    rw [sum_of_squares_dotProduct Finset.univ g_step g_ref]
    simp only [vecGridNormSq_def, Pi.sub_apply, ← Finset.sum_mul]
    field_simp [hc.ne', hdt.ne']; ring
  have hσ_bd : -(dx / (2 * c)) * ∑ i : Fin Nx, σaf i * (g_step i ⬝ᵥ g_step i) ≤
      -(σ0 / (2 * c)) * vecGridNormSq dx g_step := by
    rw [vecGridNormSq_def, ← Finset.sum_mul]
    have hle : σ0 * ∑ i : Fin Nx, (g_step i ⬝ᵥ g_step i) ≤
        ∑ i : Fin Nx, σaf i * (g_step i ⬝ᵥ g_step i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hσaf i) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hle (div_pos hdx (mul_pos two_pos hc)).le,
      show dx / (2 * c) * (σ0 * ∑ i : Fin Nx, g_step i ⬝ᵥ g_step i) =
        (σ0 / (2 * c)) * ((∑ i : Fin Nx, g_step i ⬝ᵥ g_step i) * dx) by ring]
  have hscaled := congrArg (fun x ↦ (dx / (2 * c)) * x) (by simpa only [smul_eq_mul] using hS_tr)
  have hsum_adv : (ε / (2 * c)) * ∑ i : Fin Nx, (g_step i ⬝ᵥ advecOp N dx g_ref i) * dx =
      (dx / (2 * c)) * (ε * ∑ i : Fin Nx, g_step i ⬝ᵥ advecOp N dx g_ref i) := by
    rw [← Finset.sum_mul]; ring
  have hsum_src : (1 / 2 : ℝ) * ∑ i : Fin Nx,
        (momentCouplingVec N ⬝ᵥ g_step i) * deltaZero dx u₀ i * dx = (dx / (2 * c)) *
      ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) * (c * deltaZero dx u₀ i) := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hc.ne']
  linarith [hpol_g, hscaled, hσ_bd, hsum_adv, hsum_src]

/-! ### 4. Local and Global Mass Conservation (`eq:ConsPhi`, `main.tex:713-727`) -/

private lemma sum_mass_diff_eq {ι : Type*} (s : Finset ι) {c c_ν dx dt : ℝ}
    (hc : c ≠ 0) (hdt : dt ≠ 0) (Φ₀ Φ₁ T₀ T₁ : ι → ℝ)
    (hterm : ∑ i ∈ s, ((Φ₁ i - Φ₀ i) / dt / c + (c_ν / 2) * ((T₁ i - T₀ i) / dt)) = 0) :
    ∑ i ∈ s, (Φ₁ i / c + (c_ν / 2) * T₁ i) * dx =
      ∑ i ∈ s, (Φ₀ i / c + (c_ν / 2) * T₀ i) * dx := by
  have h1 : ∑ i ∈ s, (Φ₁ i / c + (c_ν / 2) * T₁ i) * dx -
      ∑ i ∈ s, (Φ₀ i / c + (c_ν / 2) * T₀ i) * dx =
      (dt * dx) * ∑ i ∈ s, ((Φ₁ i - Φ₀ i) / dt / c + (c_ν / 2) * ((T₁ i - T₀ i) / dt)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hc, hdt]; ring
  rw [hterm, mul_zero] at h1; exact sub_eq_zero.mp h1

/-- **Local mass conservation (`eq:ConsPhi`, `main.tex:718, 721`)**: for the linearized fixed-rank
modal macro-micro BUG scheme (`Ψ ≡ 1`),
`(Φ¹_i - Φ⁰_i)/Δt + c (γ₁ / 2) D⁰ (X₁ S₁ V₁ᵀ)_{i, 1} = -c σac_i h¹_i` and
`(c_ν / 2) (T¹_i - T⁰_i)/Δt = σac_i h¹_i`. -/
theorem fixedRankBug_local_mass_conservation {N Nx r : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν ε dx dt : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ}
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    ∀ i : Fin Nx,
      ((scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt +
        c * ((legendreNorm 1 / 2) *
          diffZero dx (fun j ↦ (X₁ * S₁ * V₁ᵀ) j ⟨0, NeZero.pos N⟩) i) =
        -c * σac i * h₁ i) ∧
      (c_ν / 2) * ((T₁ i - T₀ i) / dt) = σac i * h₁ i := fun i ↦ by
  rcases hstep with ⟨-, -, -, -, -, -, -, -, -, hmes, hmac⟩
  have hTdiff : T₁ i - T₀ i = ((2 / c_ν) * σac i * h₁ i) * dt := (div_eq_iff hdt).mp (hmac i)
  refine ⟨?_, by rw [hTdiff, mul_div_cancel_right₀ _ hdt]; field_simp [hcν]⟩
  have he := hmes i; simp only [mul_one] at he
  rw [← half_momentCouplingVec_dot_diffZero_lowRankGridMicro]
  have h1 : (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt +
      c * ((1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i)) =
    c * ((ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
      (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (lowRankGridMicro X₁ S₁ V₁) i)) := by
    rw [show (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt =
        a * c * ((T₁ i - T₀ i) / dt) + ε ^ 2 * ((h₁ i - h₀ i) / dt) by
      simp only [scalarFluxGrid_apply]; ring, hmac i]
    field_simp [hc, hcν]; ring
  rw [h1, he]; ring

/-- **Periodic global mass conservation (`main.tex:726`)**: the linearized fixed-rank modal
macro-micro BUG scheme conserves `totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T h) T` over
periodic spatial grids. -/
theorem fixedRankBug_global_mass_conservation {N Nx r : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν ε dx dt : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ}
    {X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ} {V₀ V₁ : Matrix (Fin N) (Fin r) ℝ}
    {S₀ S₁ : Matrix (Fin r) (Fin r) ℝ}
    {K₁ : Matrix (Fin Nx) (Fin r) ℝ} {L₁ : Matrix (Fin N) (Fin r) ℝ}
    (hstep : IsFixedRankBUGStep N Nx r a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁ (fun _ ↦ 1)
      X₀ X₁ V₀ V₁ S₀ S₁ K₁ L₁) :
    totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₁ h₁) T₁ =
      totalDiscreteMass c c_ν dx (scalarFluxGrid a c ε T₀ h₀) T₀ := by
  rw [totalDiscreteMass_def, totalDiscreteMass_def]
  refine sum_mass_diff_eq Finset.univ hc hdt (scalarFluxGrid a c ε T₀ h₀)
    (scalarFluxGrid a c ε T₁ h₁) T₀ T₁ ?_
  have hterm : ∀ i : Fin Nx,
      (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt / c +
        (c_ν / 2) * ((T₁ i - T₀ i) / dt) = -(legendreNorm 1 / 2) *
          diffZero dx (fun j ↦ (X₁ * S₁ * V₁ᵀ) j ⟨0, NeZero.pos N⟩) i := fun i ↦ by
    rcases fixedRankBug_local_mass_conservation hc hcν hdt hstep i with ⟨hl1, hl2⟩
    have h1div := congrArg (· / c) (by rw [mul_assoc, hl2]; linarith [hl1] :
      (scalarFluxGrid a c ε T₁ h₁ i - scalarFluxGrid a c ε T₀ h₀ i) / dt +
        c * (c_ν / 2) * ((T₁ i - T₀ i) / dt) = -c * ((legendreNorm 1 / 2) *
          diffZero dx (fun j ↦ (X₁ * S₁ * V₁ᵀ) j ⟨0, NeZero.pos N⟩) i))
    field_simp [hc] at h1div ⊢; linarith
  simp_rw [hterm, ← Finset.mul_sum, sum_diffZero_eq_zero dx _, mul_zero]

/-- **Zero-boundary global mass conservation (`main.tex:726`, `940`)**: on an integer-indexed
grid over `Finset.Icc a₀ b₀` with zero-BC `g₁ (a₀ - 1) = 0` and `g₁ b₀ = 0` for
`g₁ = fixedRankBugZMicro X₁ S₁ V₁`, the linearized scheme preserves total discrete mass. -/
theorem fixedRankBug_global_mass_conservation_zeroBC {N r : ℕ}
    {a c c_ν ε dx dt : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) (hdt : dt ≠ 0)
    {a₀ b₀ : ℤ} {σac T₀ h₀ T₁ h₁ : ℤ → ℝ}
    {X₁ : ℤ → Fin r → ℝ} {S₁ : Matrix (Fin r) (Fin r) ℝ} {V₁ : Matrix (Fin N) (Fin r) ℝ}
    (hmes : ∀ i ∈ Finset.Icc a₀ b₀,
      (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * h₁ i +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ zDiffMinus dx (fixedRankBugZMicro X₁ S₁ V₁) i) =
        -σac i * h₁ i)
    (hmac : ∀ i ∈ Finset.Icc a₀ b₀, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)
    (ha₀ : fixedRankBugZMicro X₁ S₁ V₁ (a₀ - 1) = 0)
    (hb₀ : fixedRankBugZMicro X₁ S₁ V₁ b₀ = 0) :
    let Φ₀ : ℤ → ℝ := fun i ↦ a * c * T₀ i + ε ^ 2 * h₀ i
    let Φ₁ : ℤ → ℝ := fun i ↦ a * c * T₁ i + ε ^ 2 * h₁ i
    ∑ i ∈ Finset.Icc a₀ b₀, (Φ₁ i / c + (c_ν / 2) * T₁ i) * dx =
      ∑ i ∈ Finset.Icc a₀ b₀, (Φ₀ i / c + (c_ν / 2) * T₀ i) * dx := by
  intro Φ₀ Φ₁
  let g₁ := fixedRankBugZMicro X₁ S₁ V₁
  refine sum_mass_diff_eq (Finset.Icc a₀ b₀) hc hdt Φ₀ Φ₁ T₀ T₁ ?_
  have hdot_zero : ∑ i ∈ Finset.Icc a₀ b₀, (momentCouplingVec N ⬝ᵥ zDiffMinus dx g₁ i) = 0 := by
    rw [show (∑ i ∈ Finset.Icc a₀ b₀, momentCouplingVec N ⬝ᵥ zDiffMinus dx g₁ i) =
        momentCouplingVec N ⬝ᵥ (∑ i ∈ Finset.Icc a₀ b₀, zDiffMinus dx g₁ i) by
      simp only [dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_apply, Finset.mul_sum],
      sum_zDiffMinus_zeroBC dx g₁ ha₀ hb₀, dotProduct_zero]
  have hterm : ∀ i ∈ Finset.Icc a₀ b₀,
      (Φ₁ i - Φ₀ i) / dt / c + (c_ν / 2) * ((T₁ i - T₀ i) / dt) =
        -(1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ zDiffMinus dx g₁ i) := fun i hi ↦ by
    have hmi := hmac i hi; have hei := hmes i hi
    have hΦ : (Φ₁ i - Φ₀ i) / dt / c =
        a * ((T₁ i - T₀ i) / dt) + (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) := by
      dsimp only [Φ₁, Φ₀]; field_simp [hc]; ring
    rw [hΦ, show (c_ν / 2) * ((T₁ i - T₀ i) / dt) = σac i * h₁ i by rw [hmi]; field_simp [hcν],
      hmi]; dsimp only [g₁] at hei ⊢; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hdot_zero, mul_zero]

end Papers.arxiv_2402_16746
