module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2402_04803.ThreeStageBifurcation
public import Papers.arxiv_2402_04803.ThreeStageDefs

import PaperLib.Dynamics.DifferenceEquation.CubicJuryCriterion
import PaperLib.Dynamics.DifferenceEquation.SpectralInstabilityExt
import PaperLib.Dynamics.DiscreteStability.Basic
import PaperLib.Dynamics.DiscreteStability.Jury
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simultaneous Bifurcation of Positive Equilibria and Synchronous 2-Cycles

Formalization of Section 4 Proposition 2 (`\label{pr2}`, `\eqref{pr2-1}`–`\eqref{pr2-3}`, lines
1136–1259) of Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete models
with two time scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`), for both
`\eqref{mod41a}` (`slowReducedMap`) and `\eqref{mod42a}` (`fastReducedMap`), proved unconditionally
under standard Lean axioms.

## Main declarations

- `reducedThreeStageMapOfR0`, `slowReducedMapOfR0`, `fastReducedMapOfR0`, `withScaledFecundity`:
  `R₀`-parameterized reduced maps and fecundity-scaling bridge.
- `IsEquilibriumPair`, `IsPositiveEquilibriumPair`, `IsSynchronousTwoCycle`,
  `IsSynchronousTwoCyclePair`: equilibrium and synchronous 2-cycle pairs.
- `slowReducedMapOfR0_prop2`, `slowReducedMapOfR0_eqBranch`, `slowReducedMapOfR0_twoCycleBranch`,
  `fastReducedMapOfR0_prop2`, `fastReducedMapOfR0_eqBranch`, `fastReducedMapOfR0_twoCycleBranch`:
  Proposition 2 for `\eqref{mod41a}` and `\eqref{mod42a}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

open Filter Matrix Polynomial
open scoped Topology

/-! ### 1. `R₀`-parameterized reduced maps and rescaled fecundity -/

/-- Three-stage reduced map parameterized by the inherent net reproduction number `R₀`, via
`b = R₀ * (1 - s₂ * s₃) / s₁`. -/
def reducedThreeStageMapOfR0 (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  reducedThreeStageMap (R₀ * (1 - s₂ * s₃) / s₁) s₁ s₂ s₃ h₁ h₂

/-- Definitional characterization of `reducedThreeStageMapOfR0`. -/
theorem reducedThreeStageMapOfR0_def (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ) :
    reducedThreeStageMapOfR0 s₁ s₂ s₃ h₁ h₂ R₀ =
      reducedThreeStageMap (R₀ * (1 - s₂ * s₃) / s₁) s₁ s₂ s₃ h₁ h₂ := by rfl

@[simp] theorem reducedThreeStageMapOfR0_apply (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ)
    (Y : Fin 3 → ℝ) : reducedThreeStageMapOfR0 s₁ s₂ s₃ h₁ h₂ R₀ Y =
      reducedThreeStageMap (R₀ * (1 - s₂ * s₃) / s₁) s₁ s₂ s₃ h₁ h₂ Y := by rfl

@[simp] theorem reducedThreeStageMapOfR0_zero (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ)
    (Y : Fin 3 → ℝ) : reducedThreeStageMapOfR0 s₁ s₂ s₃ h₁ h₂ R₀ Y 0 =
      (R₀ * (1 - s₂ * s₃) / s₁) * h₁ (Y 1) * Y 1 := by rw [reducedThreeStageMapOfR0_def]; simp

@[simp] theorem reducedThreeStageMapOfR0_one (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ)
    (Y : Fin 3 → ℝ) :
    reducedThreeStageMapOfR0 s₁ s₂ s₃ h₁ h₂ R₀ Y 1 = s₁ * Y 0 + s₃ * h₂ (Y 1) * Y 2 := by
  rw [reducedThreeStageMapOfR0_def]; simp

@[simp] theorem reducedThreeStageMapOfR0_two (s₁ s₂ s₃ : ℝ) (h₁ h₂ : ℝ → ℝ) (R₀ : ℝ)
    (Y : Fin 3 → ℝ) :
    reducedThreeStageMapOfR0 s₁ s₂ s₃ h₁ h₂ R₀ Y 2 = s₂ * Y 1 + s₃ * (1 - h₂ (Y 1)) * Y 2 := by
  rw [reducedThreeStageMapOfR0_def]; simp

/-- Slow-survival reduced system `\eqref{mod41a}` parameterized by `\bar{R}_0`. -/
def slowReducedMapOfR0 (p : ThreeStageTwoPatchRates) (R₀ : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  reducedThreeStageMapOfR0 (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) R₀

/-- Definitional characterization of `slowReducedMapOfR0`. -/
theorem slowReducedMapOfR0_def (p : ThreeStageTwoPatchRates) (R₀ : ℝ) : slowReducedMapOfR0 p R₀ =
    reducedThreeStageMapOfR0 (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) R₀ := by rfl

@[simp] theorem slowReducedMapOfR0_apply (p : ThreeStageTwoPatchRates) (R₀ : ℝ) (Y : Fin 3 → ℝ) :
    slowReducedMapOfR0 p R₀ Y =
      reducedThreeStageMapOfR0 (sBar p 0) (sBar p 1) (sBar p 2) (h1Bar p) (h2Bar p) R₀ Y := by
  rfl

/-- Evaluating `slowReducedMapOfR0` at `slowR0 p` recovers `slowReducedMap p`. -/
@[simp] theorem slowReducedMapOfR0_slowR0 (p : ThreeStageTwoPatchRates) :
    slowReducedMapOfR0 p (slowR0 p) = slowReducedMap p := by
  have hs0 : sBar p 0 ≠ 0 := (sBar_pos p 0).ne'
  have hs12 : 1 - sBar p 1 * sBar p 2 ≠ 0 := by
    nlinarith [sBar_pos p 1, sBar_lt_one p 1, sBar_pos p 2, sBar_lt_one p 2]
  have hb : slowR0 p * (1 - sBar p 1 * sBar p 2) / sBar p 0 = bBar p := by
    rw [slowR0_def]; field_simp [hs0, hs12]
  rw [slowReducedMapOfR0_def, reducedThreeStageMapOfR0_def, hb]; ext Y; rw [slowReducedMap_def]

/-- Fast-survival reduced system `\eqref{mod42a}` parameterized by `\tilde{R}_0`. -/
def fastReducedMapOfR0 (p : ThreeStageTwoPatchRates) (R₀ : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  reducedThreeStageMapOfR0 (sTilde p 0) (sTilde p 1) (sTilde p 2) (h1Tilde p) (h2Tilde p) R₀

/-- Definitional characterization of `fastReducedMapOfR0`. -/
theorem fastReducedMapOfR0_def (p : ThreeStageTwoPatchRates) (R₀ : ℝ) : fastReducedMapOfR0 p R₀ =
    reducedThreeStageMapOfR0 (sTilde p 0) (sTilde p 1) (sTilde p 2) (h1Tilde p) (h2Tilde p) R₀ :=
  by rfl

@[simp] theorem fastReducedMapOfR0_apply (p : ThreeStageTwoPatchRates) (R₀ : ℝ) (Y : Fin 3 → ℝ) :
    fastReducedMapOfR0 p R₀ Y = reducedThreeStageMapOfR0 (sTilde p 0) (sTilde p 1) (sTilde p 2)
      (h1Tilde p) (h2Tilde p) R₀ Y := by rfl

/-- Evaluating `fastReducedMapOfR0` at `fastR0 p` recovers `fastReducedMap p`. -/
@[simp] theorem fastReducedMapOfR0_fastR0 (p : ThreeStageTwoPatchRates) :
    fastReducedMapOfR0 p (fastR0 p) = fastReducedMap p := by
  have hs0 : sTilde p 0 ≠ 0 := (sTilde_pos p 0).ne'
  have hs12 : 1 - sTilde p 1 * sTilde p 2 ≠ 0 := by
    nlinarith [sTilde_pos p 1, sTilde_lt_one p 1, sTilde_pos p 2, sTilde_lt_one p 2]
  have hb : fastR0 p * (1 - sTilde p 1 * sTilde p 2) / sTilde p 0 = bTilde p := by
    rw [fastR0_def]; field_simp [hs0, hs12]
  rw [fastReducedMapOfR0_def, reducedThreeStageMapOfR0_def, hb]; ext Y; rw [fastReducedMap_def]

/-- Scale both inherent patch fecundities `(\phi^1, \phi^2)` by a positive factor `r > 0`. -/
def withScaledFecundity (p : ThreeStageTwoPatchRates) (r : ℝ) (hr : 0 < r) :
    ThreeStageTwoPatchRates where
  s := p.s; hs_pos := p.hs_pos; hs_lt_one := p.hs_lt_one
  phi α := r * p.phi α; hphi_pos α := mul_pos hr (p.hphi_pos α)
  c := p.c; hc_pos := p.hc_pos; d := p.d; hd_pos := p.hd_pos
  v := p.v; hv_pos := p.hv_pos; hv_sum := p.hv_sum

/-- Definitional characterization of `withScaledFecundity`. -/
theorem withScaledFecundity_def (p : ThreeStageTwoPatchRates) (r : ℝ) (hr : 0 < r) :
    withScaledFecundity p r hr = { p with
      phi := fun α => r * p.phi α, hphi_pos := fun α => mul_pos hr (p.hphi_pos α) } := by rfl

section WithScaledFecundityAPI

variable (p : ThreeStageTwoPatchRates) (r : ℝ) (hr : 0 < r)

@[simp] theorem withScaledFecundity_s : (withScaledFecundity p r hr).s = p.s := by rfl
@[simp] theorem withScaledFecundity_phi (α : Fin 2) :
    (withScaledFecundity p r hr).phi α = r * p.phi α := by rfl
@[simp] theorem withScaledFecundity_c : (withScaledFecundity p r hr).c = p.c := by rfl
@[simp] theorem withScaledFecundity_d : (withScaledFecundity p r hr).d = p.d := by rfl
@[simp] theorem withScaledFecundity_v : (withScaledFecundity p r hr).v = p.v := by rfl
@[simp] theorem sBar_withScaledFecundity (i : Fin 3) :
    sBar (withScaledFecundity p r hr) i = sBar p i := by simp [sBar_def]
@[simp] theorem bBar_withScaledFecundity : bBar (withScaledFecundity p r hr) = r * bBar p := by
  simp only [bBar_def, withScaledFecundity_phi, withScaledFecundity_s, withScaledFecundity_v]; ring
@[simp] theorem h1Bar_withScaledFecundity (y₂ : ℝ) :
    h1Bar (withScaledFecundity p r hr) y₂ = h1Bar p y₂ := by
  simp only [h1Bar_def, bBar_withScaledFecundity, withScaledFecundity_phi, withScaledFecundity_s,
    withScaledFecundity_v, withScaledFecundity_c, mul_assoc, mul_div_mul_left _ _ hr.ne']
@[simp] theorem h2Bar_withScaledFecundity (y₂ : ℝ) :
    h2Bar (withScaledFecundity p r hr) y₂ = h2Bar p y₂ := by simp [h2Bar_def]
@[simp] theorem slowR0_withScaledFecundity :
    slowR0 (withScaledFecundity p r hr) = r * slowR0 p := by
  rw [slowR0_def, slowR0_def, bBar_withScaledFecundity, sBar_withScaledFecundity,
    sBar_withScaledFecundity, sBar_withScaledFecundity]; ring
@[simp] theorem sTilde_withScaledFecundity (i : Fin 3) :
    sTilde (withScaledFecundity p r hr) i = sTilde p i := by simp [sTilde_def]
@[simp] theorem bTilde_withScaledFecundity :
    bTilde (withScaledFecundity p r hr) = r * bTilde p := by
  simp only [bTilde_def, sTilde_withScaledFecundity, withScaledFecundity_phi, withScaledFecundity_v]
  ring
@[simp] theorem h1Tilde_withScaledFecundity (y₂ : ℝ) :
    h1Tilde (withScaledFecundity p r hr) y₂ = h1Tilde p y₂ := by
  simp only [h1Tilde_def, bTilde_withScaledFecundity, sTilde_withScaledFecundity,
    withScaledFecundity_phi, withScaledFecundity_v, withScaledFecundity_c,
    mul_assoc, mul_div_mul_left _ _ hr.ne']
@[simp] theorem h2Tilde_withScaledFecundity (y₂ : ℝ) :
    h2Tilde (withScaledFecundity p r hr) y₂ = h2Tilde p y₂ := by simp [h2Tilde_def]
@[simp] theorem fastR0_withScaledFecundity :
    fastR0 (withScaledFecundity p r hr) = r * fastR0 p := by
  rw [fastR0_def, fastR0_def, bTilde_withScaledFecundity, sTilde_withScaledFecundity,
    sTilde_withScaledFecundity, sTilde_withScaledFecundity]; ring

/-- Scaling inherent fecundities by `r > 0` matches evaluating `slowReducedMapOfR0` at
`r * slowR0 p`. -/
theorem slowReducedMap_withScaledFecundity :
    slowReducedMap (withScaledFecundity p r hr) = slowReducedMapOfR0 p (r * slowR0 p) := by
  rw [← slowReducedMapOfR0_slowR0 (withScaledFecundity p r hr), slowR0_withScaledFecundity,
    slowReducedMapOfR0_def, slowReducedMapOfR0_def, funext (h1Bar_withScaledFecundity p r hr),
    funext (h2Bar_withScaledFecundity p r hr)]
  simp only [sBar_withScaledFecundity]

/-- Scaling inherent fecundities by `r > 0` matches evaluating `fastReducedMapOfR0` at
`r * fastR0 p`. -/
theorem fastReducedMap_withScaledFecundity :
    fastReducedMap (withScaledFecundity p r hr) = fastReducedMapOfR0 p (r * fastR0 p) := by
  rw [← fastReducedMapOfR0_fastR0 (withScaledFecundity p r hr), fastR0_withScaledFecundity,
    fastReducedMapOfR0_def, fastReducedMapOfR0_def, funext (h1Tilde_withScaledFecundity p r hr),
    funext (h2Tilde_withScaledFecundity p r hr)]
  simp only [sTilde_withScaledFecundity]

end WithScaledFecundityAPI

/-! ### 2. Equilibrium pairs and synchronous 2-cycle pairs -/

/-- `(R₀, Y)` is an equilibrium pair of `F` when `0 ≤ R₀`, `Y ∈ \mathbf{R}_+^3`, and
`F R₀ Y = Y` (`ADE2019.tex:1136-1139`). -/
def IsEquilibriumPair (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ) (Y : Fin 3 → ℝ) : Prop :=
  0 ≤ R₀ ∧ (∀ i, 0 ≤ Y i) ∧ F R₀ Y = Y

/-- Definitional characterization of `IsEquilibriumPair`. -/
theorem isEquilibriumPair_def (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ) (Y : Fin 3 → ℝ) :
    IsEquilibriumPair F R₀ Y = (0 ≤ R₀ ∧ (∀ i, 0 ≤ Y i) ∧ F R₀ Y = Y) := by rfl

@[simp, grind =] theorem isEquilibriumPair_iff {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {R₀ : ℝ}
    {Y : Fin 3 → ℝ} : IsEquilibriumPair F R₀ Y ↔ 0 ≤ R₀ ∧ (∀ i, 0 ≤ Y i) ∧ F R₀ Y = Y := by rfl

theorem IsEquilibriumPair.mem_nonnegCone3 {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {R₀ : ℝ}
    {Y : Fin 3 → ℝ} (h : IsEquilibriumPair F R₀ Y) : Y ∈ nonnegCone3 :=
  mem_nonnegCone3_iff.mpr h.2.1

/-- `(R₀, Y)` is a positive equilibrium pair of `F` when `0 < R₀`, `Y` is entrywise strictly
positive, and `F R₀ Y = Y`. -/
def IsPositiveEquilibriumPair (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ) (Y : Fin 3 → ℝ) :
    Prop := 0 < R₀ ∧ (∀ i, 0 < Y i) ∧ F R₀ Y = Y

/-- Definitional characterization of `IsPositiveEquilibriumPair`. -/
theorem isPositiveEquilibriumPair_def (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ)
    (Y : Fin 3 → ℝ) :
    IsPositiveEquilibriumPair F R₀ Y = (0 < R₀ ∧ (∀ i, 0 < Y i) ∧ F R₀ Y = Y) := by rfl

@[simp, grind =] theorem isPositiveEquilibriumPair_iff {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {R₀ : ℝ} {Y : Fin 3 → ℝ} :
    IsPositiveEquilibriumPair F R₀ Y ↔ 0 < R₀ ∧ (∀ i, 0 < Y i) ∧ F R₀ Y = Y := by rfl

/-- Every positive equilibrium pair is an equilibrium pair. -/
theorem IsPositiveEquilibriumPair.isEquilibriumPair {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {R₀ : ℝ}
    {Y : Fin 3 → ℝ} (h : IsPositiveEquilibriumPair F R₀ Y) : IsEquilibriumPair F R₀ Y :=
  ⟨h.1.le, fun i => (h.2.1 i).le, h.2.2⟩

/-- `(Y₂, Y₁₃)` is a synchronous 2-cycle of `f` when `Y₂ = (0, y₂, 0)^T` (`y₂ > 0`),
`Y₁₃ = (y₁, 0, y₃)^T` (`y₁, y₃ > 0`), `f Y₂ = Y₁₃`, and `f Y₁₃ = Y₂` (`ADE2019.tex:1141-1149`). -/
def IsSynchronousTwoCycle (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Y₂ Y₁₃ : Fin 3 → ℝ) : Prop :=
  Y₂ 0 = 0 ∧ 0 < Y₂ 1 ∧ Y₂ 2 = 0 ∧ 0 < Y₁₃ 0 ∧ Y₁₃ 1 = 0 ∧ 0 < Y₁₃ 2 ∧
    f Y₂ = Y₁₃ ∧ f Y₁₃ = Y₂

/-- Definitional characterization of `IsSynchronousTwoCycle`. -/
theorem isSynchronousTwoCycle_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Y₂ Y₁₃ : Fin 3 → ℝ) :
    IsSynchronousTwoCycle f Y₂ Y₁₃ = (Y₂ 0 = 0 ∧ 0 < Y₂ 1 ∧ Y₂ 2 = 0 ∧ 0 < Y₁₃ 0 ∧
      Y₁₃ 1 = 0 ∧ 0 < Y₁₃ 2 ∧ f Y₂ = Y₁₃ ∧ f Y₁₃ = Y₂) := by rfl

@[simp, grind =] theorem isSynchronousTwoCycle_iff {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Y₂ Y₁₃ : Fin 3 → ℝ} : IsSynchronousTwoCycle f Y₂ Y₁₃ ↔ Y₂ 0 = 0 ∧ 0 < Y₂ 1 ∧ Y₂ 2 = 0 ∧
      0 < Y₁₃ 0 ∧ Y₁₃ 1 = 0 ∧ 0 < Y₁₃ 2 ∧ f Y₂ = Y₁₃ ∧ f Y₁₃ = Y₂ := by rfl

/-- Both points of a synchronous 2-cycle are fixed points of `f^[2]`. -/
theorem IsSynchronousTwoCycle.iterate_two_left {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Y₂ Y₁₃ : Fin 3 → ℝ} (h : IsSynchronousTwoCycle f Y₂ Y₁₃) : f^[2] Y₂ = Y₂ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

theorem IsSynchronousTwoCycle.iterate_two_right {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Y₂ Y₁₃ : Fin 3 → ℝ} (h : IsSynchronousTwoCycle f Y₂ Y₁₃) : f^[2] Y₁₃ = Y₁₃ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1]

/-- `(R₀, (Y₂, Y₁₃))` is a synchronous 2-cycle pair of `F` when `0 ≤ R₀` and `(Y₂, Y₁₃)` is a
synchronous 2-cycle of `F R₀` (`ADE2019.tex:1149-1151`). -/
def IsSynchronousTwoCyclePair (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ)
    (Y₂ Y₁₃ : Fin 3 → ℝ) : Prop := 0 ≤ R₀ ∧ IsSynchronousTwoCycle (F R₀) Y₂ Y₁₃

/-- Definitional characterization of `IsSynchronousTwoCyclePair`. -/
theorem isSynchronousTwoCyclePair_def (F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (R₀ : ℝ)
    (Y₂ Y₁₃ : Fin 3 → ℝ) :
    IsSynchronousTwoCyclePair F R₀ Y₂ Y₁₃ = (0 ≤ R₀ ∧ IsSynchronousTwoCycle (F R₀) Y₂ Y₁₃) := by
  rfl

@[simp, grind =] theorem isSynchronousTwoCyclePair_iff {F : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {R₀ : ℝ} {Y₂ Y₁₃ : Fin 3 → ℝ} :
    IsSynchronousTwoCyclePair F R₀ Y₂ Y₁₃ ↔ 0 ≤ R₀ ∧ IsSynchronousTwoCycle (F R₀) Y₂ Y₁₃ := by
  rfl

/-! ### 3. General two-term Beverton–Holt 3-stage bifurcation analysis -/

private structure TwoTermBHParams where
  α₀ : ℝ
  β₀ : ℝ
  α₁ : ℝ
  β₁ : ℝ
  hα₀ : 0 < α₀
  hβ₀ : 0 < β₀
  hα₁ : 0 < α₁
  hβ₁ : 0 < β₁
  hsum : α₀ + α₁ = 1

private def bhFun (q : TwoTermBHParams) (y : ℝ) : ℝ :=
  q.α₀ / (1 + q.β₀ * y) + q.α₁ / (1 + q.β₁ * y)

private def bhDeriv (q : TwoTermBHParams) (y : ℝ) : ℝ :=
  -(q.α₀ * q.β₀ / (1 + q.β₀ * y) ^ 2 + q.α₁ * q.β₁ / (1 + q.β₁ * y) ^ 2)

private def bhDeriv0 (q : TwoTermBHParams) : ℝ := -(q.α₀ * q.β₀ + q.α₁ * q.β₁)
private def bhQuadBound (q : TwoTermBHParams) : ℝ := q.α₀ * q.β₀ ^ 2 + q.α₁ * q.β₁ ^ 2

private lemma bhTerm_mul_deriv (α β y : ℝ) (hd : 1 + β * y ≠ 0) :
    α / (1 + β * y) - y * (α * β / (1 + β * y) ^ 2) = α / (1 + β * y) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hd), sub_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hd),
    sq, ← mul_assoc, div_mul_cancel₀ _ hd]; ring

private lemma bhTerm_quad (α β y : ℝ) (hd : 1 + β * y ≠ 0) :
    α / (1 + β * y) - (α - α * β * y) = α * β ^ 2 * y ^ 2 / (1 + β * y) := by
  rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring

private lemma bhTerm_deriv_err (α β y : ℝ) (hd : 1 + β * y ≠ 0) :
    α * β - α * β / (1 + β * y) ^ 2 = α * β ^ 2 * (2 + β * y) * y / (1 + β * y) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hd), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]; ring

private lemma bhFun_zero (q : TwoTermBHParams) : bhFun q 0 = 1 := by simp [bhFun, q.hsum]
private lemma bhDeriv_zero (q : TwoTermBHParams) : bhDeriv q 0 = bhDeriv0 q := by
  simp [bhDeriv, bhDeriv0]
private lemma bhDeriv0_neg (q : TwoTermBHParams) : bhDeriv0 q < 0 := by
  dsimp only [bhDeriv0]; linarith [mul_pos q.hα₀ q.hβ₀, mul_pos q.hα₁ q.hβ₁]
private lemma bhQuadBound_pos (q : TwoTermBHParams) : 0 < bhQuadBound q :=
  add_pos (mul_pos q.hα₀ (sq_pos_of_pos q.hβ₀)) (mul_pos q.hα₁ (sq_pos_of_pos q.hβ₁))
private lemma bhFun_pos (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) : 0 < bhFun q y :=
  add_pos (div_pos q.hα₀ (by nlinarith [q.hβ₀])) (div_pos q.hα₁ (by nlinarith [q.hβ₁]))

private lemma bhFun_le_one (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) : bhFun q y ≤ 1 := by
  have h0 : q.α₀ / (1 + q.β₀ * y) ≤ q.α₀ := div_le_self q.hα₀.le (by nlinarith [q.hβ₀])
  have h1 : q.α₁ / (1 + q.β₁ * y) ≤ q.α₁ := div_le_self q.hα₁.le (by nlinarith [q.hβ₁])
  dsimp only [bhFun]; linarith [q.hsum]

private lemma bhFun_antitone (q : TwoTermBHParams) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    bhFun q z ≤ bhFun q y :=
  add_le_add (div_le_div_of_nonneg_left q.hα₀.le (by nlinarith [q.hβ₀]) (by nlinarith [q.hβ₀]))
    (div_le_div_of_nonneg_left q.hα₁.le (by nlinarith [q.hβ₁]) (by nlinarith [q.hβ₁]))

private lemma bhDeriv_neg (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) : bhDeriv q y < 0 := by
  have hd₀ : 0 < 1 + q.β₀ * y := by nlinarith [q.hβ₀]
  have hd₁ : 0 < 1 + q.β₁ * y := by nlinarith [q.hβ₁]
  exact neg_lt_zero.mpr (add_pos (div_pos (mul_pos q.hα₀ q.hβ₀) (sq_pos_of_pos hd₀))
    (div_pos (mul_pos q.hα₁ q.hβ₁) (sq_pos_of_pos hd₁)))

private lemma bhFun_add_mul_deriv_pos (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) :
    0 < bhFun q y + y * bhDeriv q y := by
  have hd₀ : 0 < 1 + q.β₀ * y := by nlinarith [q.hβ₀]
  have hd₁ : 0 < 1 + q.β₁ * y := by nlinarith [q.hβ₁]
  rw [show bhFun q y + y * bhDeriv q y =
      q.α₀ / (1 + q.β₀ * y) ^ 2 + q.α₁ / (1 + q.β₁ * y) ^ 2 by
    dsimp only [bhFun, bhDeriv]
    linarith [bhTerm_mul_deriv q.α₀ q.β₀ y hd₀.ne', bhTerm_mul_deriv q.α₁ q.β₁ y hd₁.ne']]
  exact add_pos (div_pos q.hα₀ (sq_pos_of_pos hd₀)) (div_pos q.hα₁ (sq_pos_of_pos hd₁))

private lemma hasDerivAt_bhFun (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (bhFun q) (bhDeriv q y) y := by
  have hd₀ : 1 + q.β₀ * y ≠ 0 := by nlinarith [q.hβ₀]
  have hd₁ : 1 + q.β₁ * y ≠ 0 := by nlinarith [q.hβ₁]
  have hl₀ : HasDerivAt (fun t : ℝ => 1 + q.β₀ * t) q.β₀ y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id y).const_mul q.β₀)
  have hl₁ : HasDerivAt (fun t : ℝ => 1 + q.β₁ * t) q.β₁ y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id y).const_mul q.β₁)
  refine (((hasDerivAt_const y q.α₀).fun_div hl₀ hd₀).fun_add
    ((hasDerivAt_const y q.α₁).fun_div hl₁ hd₁)).congr_deriv (by dsimp only [bhDeriv]; ring)

private lemma continuousOn_bhFun (q : TwoTermBHParams) : ContinuousOn (bhFun q) (Set.Ici 0) :=
  fun _ hy => (hasDerivAt_bhFun q hy).continuousAt.continuousWithinAt

private lemma bhFun_quadratic_err (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) :
    |bhFun q y - (1 + bhDeriv0 q * y)| ≤ bhQuadBound q * y ^ 2 := by
  have hd₀ : 1 ≤ 1 + q.β₀ * y := by nlinarith [q.hβ₀]
  have hd₁ : 1 ≤ 1 + q.β₁ * y := by nlinarith [q.hβ₁]
  rw [show bhFun q y - (1 + bhDeriv0 q * y) =
      q.α₀ * q.β₀ ^ 2 * y ^ 2 / (1 + q.β₀ * y) + q.α₁ * q.β₁ ^ 2 * y ^ 2 / (1 + q.β₁ * y) by
    dsimp only [bhFun, bhDeriv0]
    linarith [bhTerm_quad q.α₀ q.β₀ y (by linarith), bhTerm_quad q.α₁ q.β₁ y (by linarith),
      q.hsum]]
  rw [abs_of_nonneg (by have := q.hα₀; have := q.hα₁; positivity)]
  have h0 := div_le_self (by have := q.hα₀; positivity : 0 ≤ q.α₀ * q.β₀ ^ 2 * y ^ 2) hd₀
  have h1 := div_le_self (by have := q.hα₁; positivity : 0 ≤ q.α₁ * q.β₁ ^ 2 * y ^ 2) hd₁
  dsimp only [bhQuadBound]; linarith

private lemma bhTerm_deriv_err_le {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hy : 0 ≤ y) :
    α * β ^ 2 * (2 + β * y) * y / (1 + β * y) ^ 2 ≤ 2 * (α * β ^ 2) * y := by
  rw [div_le_iff₀ (sq_pos_of_pos (by nlinarith))]
  have hnn : 0 ≤ α * β ^ 3 * y ^ 2 * (3 + 2 * β * y) := by positivity
  linarith [show 2 * (α * β ^ 2) * y * (1 + β * y) ^ 2 =
    α * β ^ 2 * (2 + β * y) * y + α * β ^ 3 * y ^ 2 * (3 + 2 * β * y) by ring]

private lemma bhDeriv_linear_err (q : TwoTermBHParams) {y : ℝ} (hy : 0 ≤ y) :
    |bhDeriv q y - bhDeriv0 q| ≤ 2 * bhQuadBound q * y := by
  have hd₀ : 1 + q.β₀ * y ≠ 0 := by nlinarith [q.hβ₀]
  have hd₁ : 1 + q.β₁ * y ≠ 0 := by nlinarith [q.hβ₁]
  rw [show bhDeriv q y - bhDeriv0 q =
      q.α₀ * q.β₀ ^ 2 * (2 + q.β₀ * y) * y / (1 + q.β₀ * y) ^ 2 +
        q.α₁ * q.β₁ ^ 2 * (2 + q.β₁ * y) * y / (1 + q.β₁ * y) ^ 2 by
    dsimp only [bhDeriv, bhDeriv0]
    linarith [bhTerm_deriv_err q.α₀ q.β₀ y hd₀, bhTerm_deriv_err q.α₁ q.β₁ y hd₁]]
  rw [abs_of_nonneg (by have := q.hα₀; have := q.hβ₀; have := q.hα₁; have := q.hβ₁; positivity)]
  have h0 := bhTerm_deriv_err_le q.hα₀ q.hβ₀ hy
  have h1 := bhTerm_deriv_err_le q.hα₁ q.hβ₁ hy
  dsimp only [bhQuadBound]; linarith

/-! #### Quadratic `O(ε²)` Taylor algebra on `[0, 1]` -/

private def QuadApprox (f : ℝ → ℝ) (c₀ c₁ : ℝ) : Prop :=
  ∃ C > 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1, |f ε - (c₀ + c₁ * ε)| ≤ C * ε ^ 2

private lemma quadApprox_congr {f : ℝ → ℝ} {c₀ c₁ c₀' c₁' : ℝ} (hf : QuadApprox f c₀ c₁)
    (h0 : c₀ = c₀') (h1 : c₁ = c₁') : QuadApprox f c₀' c₁' := h0 ▸ h1 ▸ hf

private lemma quadApprox_congr_fn {f g : ℝ → ℝ} {c₀ c₁ : ℝ} (hfg : ∀ ε, f ε = g ε)
    (hf : QuadApprox f c₀ c₁) : QuadApprox g c₀ c₁ := by rwa [← show f = g from funext hfg]

private lemma quadApprox_const (c : ℝ) : QuadApprox (fun _ => c) c 0 :=
  ⟨1, zero_lt_one, fun ε _ => by simp only [zero_mul, add_zero, sub_self, abs_zero]; positivity⟩

private lemma quadApprox_linear (c : ℝ) : QuadApprox (fun ε => c * ε) 0 c :=
  ⟨1, zero_lt_one, fun ε _ => by simp only [zero_add, sub_self, abs_zero]; positivity⟩

private lemma quadApprox_add {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : QuadApprox f a₀ a₁) (hg : QuadApprox g b₀ b₁) :
    QuadApprox (fun ε => f ε + g ε) (a₀ + b₀) (a₁ + b₁) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun ε hε => ?_⟩
  rw [show f ε + g ε - (a₀ + b₀ + (a₁ + b₁) * ε) =
    (f ε - (a₀ + a₁ * ε)) + (g ε - (b₀ + b₁ * ε)) by ring]
  exact (abs_add_le _ _).trans (by linarith [hf ε hε, hg ε hε])

private lemma quadApprox_neg {f : ℝ → ℝ} {a₀ a₁ : ℝ} (hf : QuadApprox f a₀ a₁) :
    QuadApprox (fun ε => -f ε) (-a₀) (-a₁) := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨C, hC, fun ε hε => ?_⟩
  rw [show -f ε - (-a₀ + -a₁ * ε) = -(f ε - (a₀ + a₁ * ε)) by ring, abs_neg]; exact hf ε hε

private lemma quadApprox_sub {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : QuadApprox f a₀ a₁) (hg : QuadApprox g b₀ b₁) :
    QuadApprox (fun ε => f ε - g ε) (a₀ - b₀) (a₁ - b₁) :=
  quadApprox_congr_fn (fun ε => (sub_eq_add_neg (f ε) (g ε)).symm)
    (quadApprox_congr (quadApprox_add hf (quadApprox_neg hg)) (sub_eq_add_neg _ _).symm
      (sub_eq_add_neg _ _).symm)

private lemma quadApprox_const_mul (k : ℝ) {f : ℝ → ℝ} {a₀ a₁ : ℝ} (hf : QuadApprox f a₀ a₁) :
    QuadApprox (fun ε => k * f ε) (k * a₀) (k * a₁) := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨|k| * C + 1, by positivity, fun ε hε => ?_⟩
  rw [show k * f ε - (k * a₀ + k * a₁ * ε) = k * (f ε - (a₀ + a₁ * ε)) by ring, abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hf ε hε) (abs_nonneg k), sq_nonneg ε]

private lemma quadApprox_mul {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : QuadApprox f a₀ a₁) (hg : QuadApprox g b₀ b₁) :
    QuadApprox (fun ε => f ε * g ε) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  let M₁ := |a₀| + |a₁| + C₁; let M₂ := |b₀| + |b₁|
  refine ⟨|a₁ * b₁| + M₁ * C₂ + M₂ * C₁ + 1, by positivity, fun ε hε => ?_⟩
  let e₁ := f ε - (a₀ + a₁ * ε); let e₂ := g ε - (b₀ + b₁ * ε)
  have he1 : |e₁| ≤ C₁ * ε ^ 2 := hf ε hε; have he2 : |e₂| ≤ C₂ * ε ^ 2 := hg ε hε
  have hf_bd : |f ε| ≤ M₁ := by
    have ha : |a₀ + a₁ * ε| ≤ |a₀| + |a₁| := (abs_add_le _ _).trans
      (by rw [abs_mul, abs_of_nonneg hε.1]; nlinarith [abs_nonneg a₁, hε.2])
    have he1' : |e₁| ≤ C₁ :=
      he1.trans (mul_le_of_le_one_right hC₁.le (by nlinarith [hε.1, hε.2]))
    rw [show f ε = (a₀ + a₁ * ε) + e₁ by dsimp only [e₁]; ring]
    exact (abs_add_le _ _).trans (by dsimp only [M₁]; linarith)
  have hb_bd : |b₀ + b₁ * ε| ≤ M₂ := (abs_add_le _ _).trans
    (by rw [abs_mul, abs_of_nonneg hε.1]; dsimp only [M₂]; nlinarith [abs_nonneg b₁, hε.2])
  rw [show f ε * g ε - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) * ε) =
      a₁ * b₁ * ε ^ 2 + f ε * e₂ + (b₀ + b₁ * ε) * e₁ by
    have hf_eq : f ε = a₀ + a₁ * ε + e₁ := by dsimp only [e₁]; ring
    have hg_eq : g ε = b₀ + b₁ * ε + e₂ := by dsimp only [e₂]; ring
    rw [hg_eq]; linear_combination (b₀ + b₁ * ε) * hf_eq]
  have ht1 : |a₁ * b₁ * ε ^ 2| = |a₁ * b₁| * ε ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
  have ht2 : |f ε * e₂| ≤ M₁ * C₂ * ε ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hf_bd he2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(b₀ + b₁ * ε) * e₁| ≤ M₂ * C₁ * ε ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hb_bd he1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htri := abs_add_le (a₁ * b₁ * ε ^ 2 + f ε * e₂) ((b₀ + b₁ * ε) * e₁)
  have htri' := abs_add_le (a₁ * b₁ * ε ^ 2) (f ε * e₂)
  nlinarith [sq_nonneg ε]

private lemma quadApprox_inv {f : ℝ → ℝ} {a₀ a₁ d_lo : ℝ} (hd : 0 < d_lo) (ha₀ : a₀ ≠ 0)
    (hf_bd : ∀ ε ∈ Set.Icc (0 : ℝ) 1, d_lo ≤ f ε) (hf : QuadApprox f a₀ a₁) :
    QuadApprox (fun ε => (f ε)⁻¹) a₀⁻¹ (-a₁ / a₀ ^ 2) := by
  rcases hf with ⟨C₀, hC₀, hf⟩
  let N := a₁ ^ 2 + (|a₀| + |a₁|) * C₀
  refine ⟨N / (a₀ ^ 2 * d_lo) + 1, by positivity, fun ε hε => ?_⟩
  have hf_ge := hf_bd ε hε; have hf_pos := hd.trans_le hf_ge
  let e := f ε - (a₀ + a₁ * ε); have he : |e| ≤ C₀ * ε ^ 2 := hf ε hε
  have hden_pos : 0 < a₀ ^ 2 * f ε := mul_pos (sq_pos_iff.mpr ha₀) hf_pos
  have hdiv : (f ε)⁻¹ - (a₀⁻¹ + -a₁ / a₀ ^ 2 * ε) =
      (a₁ ^ 2 * ε ^ 2 - (a₀ - a₁ * ε) * e) / (a₀ ^ 2 * f ε) := by
    rw [eq_div_iff hden_pos.ne']; field_simp [hf_pos.ne', ha₀]
    rw [show f ε = a₀ + a₁ * ε + e by dsimp only [e]; ring]; ring
  have hsub_bd : |a₀ - a₁ * ε| ≤ |a₀| + |a₁| := (abs_sub _ _).trans
    (by rw [abs_mul, abs_of_nonneg hε.1]; nlinarith [abs_nonneg a₁, hε.2])
  have hnum_bd : |a₁ ^ 2 * ε ^ 2 - (a₀ - a₁ * ε) * e| ≤ N * ε ^ 2 := by
    have ht1 : |a₁ ^ 2 * ε ^ 2| = a₁ ^ 2 * ε ^ 2 := abs_of_nonneg (by positivity)
    have ht2 : |(a₀ - a₁ * ε) * e| ≤ (|a₀| + |a₁|) * C₀ * ε ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hsub_bd he (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans (by dsimp only [N]; linarith)
  rw [hdiv, abs_div, abs_of_pos hden_pos]
  have h1 : |a₁ ^ 2 * ε ^ 2 - (a₀ - a₁ * ε) * e| / (a₀ ^ 2 * f ε) ≤
      N * ε ^ 2 / (a₀ ^ 2 * d_lo) :=
    div_le_div₀ (by positivity) hnum_bd (mul_pos (sq_pos_iff.mpr ha₀) hd)
      (mul_le_mul_of_nonneg_left hf_ge (sq_nonneg a₀))
  nlinarith [show N * ε ^ 2 / (a₀ ^ 2 * d_lo) = N / (a₀ ^ 2 * d_lo) * ε ^ 2 by ring, sq_nonneg ε]

private lemma quadApprox_bhFun (q : TwoTermBHParams) (s₁ : ℝ) (hs₁ : 0 < s₁) :
    QuadApprox (fun ε => bhFun q (s₁ * ε)) 1 (s₁ * bhDeriv0 q) := by
  refine ⟨bhQuadBound q * s₁ ^ 2 + 1, by have := bhQuadBound_pos q; positivity, fun ε hε => ?_⟩
  rw [show 1 + s₁ * bhDeriv0 q * ε = 1 + bhDeriv0 q * (s₁ * ε) by ring]
  nlinarith [bhFun_quadratic_err q (mul_nonneg hs₁.le hε.1), sq_nonneg ε,
    show bhQuadBound q * (s₁ * ε) ^ 2 = (bhQuadBound q * s₁ ^ 2) * ε ^ 2 by ring]

private lemma quadApprox_mul_bhDeriv (q : TwoTermBHParams) (s₁ : ℝ) (hs₁ : 0 < s₁) :
    QuadApprox (fun ε => ε * bhDeriv q (s₁ * ε)) 0 (bhDeriv0 q) := by
  refine ⟨2 * bhQuadBound q * s₁ + 1, by have := bhQuadBound_pos q; positivity, fun ε hε => ?_⟩
  rw [show ε * bhDeriv q (s₁ * ε) - (0 + bhDeriv0 q * ε) =
    ε * (bhDeriv q (s₁ * ε) - bhDeriv0 q) by ring, abs_mul, abs_of_nonneg hε.1]
  nlinarith [mul_le_mul_of_nonneg_left (bhDeriv_linear_err q (mul_nonneg hs₁.le hε.1)) hε.1,
    sq_nonneg ε]

private lemma exists_pos_of_quadApprox_zero {f : ℝ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf : QuadApprox f 0 c₁) : ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, 0 < f ε := by
  rcases hf with ⟨C, hC, hf⟩
  refine ⟨min 1 (c₁ / (2 * C)), lt_min zero_lt_one (div_pos hc₁ (by positivity)), fun ε hε => ?_⟩
  have hbd := (abs_le.mp (hf ε ⟨hε.1.le, hε.2.le.trans (min_le_left _ _)⟩)).1
  have hCε : C * ε < c₁ / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * C)).mp (hε.2.trans_le (min_le_right _ _))]
  nlinarith [hε.1]

private lemma exists_neg_of_quadApprox_zero {f : ℝ → ℝ} {c₁ : ℝ} (hc₁ : c₁ < 0)
    (hf : QuadApprox f 0 c₁) : ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, f ε < 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_of_quadApprox_zero (neg_pos.mpr hc₁)
    (quadApprox_congr (quadApprox_neg hf) neg_zero rfl)
  exact ⟨δ, hδ, fun ε hε => neg_pos.mp (h ε hε)⟩

private lemma exists_gt_of_quadApprox {f : ℝ → ℝ} {c₀ c₁ a : ℝ} (ha : a < c₀)
    (hf : QuadApprox f c₀ c₁) : ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, a < f ε := by
  rcases hf with ⟨C, hC, hf⟩; let K := |c₁| + C + 1
  refine ⟨min 1 ((c₀ - a) / K), lt_min zero_lt_one (div_pos (sub_pos.mpr ha) (by positivity)),
    fun ε hε => ?_⟩
  have hεI : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2.le.trans (min_le_left _ _)⟩
  have hKε : ε * K < c₀ - a := (lt_div_iff₀ (by positivity : 0 < K)).mp
    (hε.2.trans_le (min_le_right _ _))
  nlinarith [(abs_le.mp (hf ε hεI)).1, mul_le_mul_of_nonneg_right (neg_le_abs c₁) hε.1.le,
    mul_le_mul_of_nonneg_left (by nlinarith [hεI.1, hεI.2] : ε ^ 2 ≤ ε) hC.le,
    show (|c₁| + C) * ε ≤ ε * K by dsimp only [K]; nlinarith [hε.1]]

private lemma exists_abs_lt_one_of_quadApprox_zero {f : ℝ → ℝ} {c₁ : ℝ} (hf : QuadApprox f 0 c₁) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, |f ε| < 1 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_gt_of_quadApprox (a := -1) (by norm_num) hf
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_gt_of_quadApprox (a := -1) (by norm_num)
    (quadApprox_congr (quadApprox_neg hf) neg_zero rfl)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε => abs_lt.mpr ⟨?_, ?_⟩⟩
  · exact h₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  · linarith [h₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩]

/-! #### Model structure, Jacobian, and cubic/2-cycle spectral helpers -/

private structure ThreeStageBHModel where
  s₁ : ℝ
  s₂ : ℝ
  s₃ : ℝ
  hs₁ : 0 < s₁
  hs₂_pos : 0 < s₂
  hs₂_lt : s₂ < 1
  hs₃_pos : 0 < s₃
  hs₃_lt : s₃ < 1
  h₁ : TwoTermBHParams
  h₂ : TwoTermBHParams

namespace ThreeStageBHModel

private def map (M : ThreeStageBHModel) (R₀ : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  reducedThreeStageMapOfR0 M.s₁ M.s₂ M.s₃ (bhFun M.h₁) (bhFun M.h₂) R₀

private def cw (M : ThreeStageBHModel) : ℝ := (1 - M.s₂ * M.s₃) * M.s₁ * bhDeriv0 M.h₁
private def cb (M : ThreeStageBHModel) : ℝ := M.s₁ * M.s₂ * M.s₃ * (1 - M.s₃) * bhDeriv0 M.h₂
private def aplus (M : ThreeStageBHModel) : ℝ := M.cw + M.cb
private def aminus (M : ThreeStageBHModel) : ℝ := M.cw - M.cb

private lemma one_sub_s23_pos (M : ThreeStageBHModel) : 0 < 1 - M.s₂ * M.s₃ := by
  nlinarith [M.hs₂_pos, M.hs₂_lt, M.hs₃_pos, M.hs₃_lt]

private lemma aplus_neg (M : ThreeStageBHModel) : M.aplus < 0 :=
  add_neg (mul_neg_of_pos_of_neg (mul_pos M.one_sub_s23_pos M.hs₁) (bhDeriv0_neg M.h₁))
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos M.hs₁ M.hs₂_pos) M.hs₃_pos)
      (sub_pos.mpr M.hs₃_lt)) (bhDeriv0_neg M.h₂))

private def jacobian (M : ThreeStageBHModel) (b : ℝ) (Y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => b * (bhFun M.h₁ (Y 1) + bhDeriv M.h₁ (Y 1) * Y 1)
    | 1, 0 => M.s₁
    | 1, 1 => M.s₃ * bhDeriv M.h₂ (Y 1) * Y 2
    | 1, 2 => M.s₃ * bhFun M.h₂ (Y 1)
    | 2, 1 => M.s₂ - M.s₃ * bhDeriv M.h₂ (Y 1) * Y 2
    | 2, 2 => M.s₃ * (1 - bhFun M.h₂ (Y 1))
    | _, _ => 0

private lemma mulVecLin_eq_toLin' {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.mulVecLin J = Matrix.toLin' J := by ext v i; simp [Matrix.toLin'_apply]

private lemma mulVecLin_mul_clm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.mulVecLin A).toContinuousLinearMap.comp (Matrix.mulVecLin B).toContinuousLinearMap =
      (Matrix.mulVecLin (A * B)).toContinuousLinearMap := by
  ext v i; simp [Matrix.mulVec_mulVec]

private lemma toLin'_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toLin' (A * B) = (Matrix.toLin' A).comp (Matrix.toLin' B) := by
  ext v i; simp [Matrix.toLin'_apply]

private lemma hasFDerivAt_map (M : ThreeStageBHModel) (R₀ : ℝ) {Y : Fin 3 → ℝ} (hY₁ : 0 ≤ Y 1) :
    HasFDerivAt (M.map R₀)
      (Matrix.mulVecLin (M.jacobian (R₀ * (1 - M.s₂ * M.s₃) / M.s₁) Y)).toContinuousLinearMap
      Y := by
  let b : ℝ := R₀ * (1 - M.s₂ * M.s₃) / M.s₁
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have hp0 : HasFDerivAt (fun X : Fin 3 → ℝ => X 0) p0 Y := hasFDerivAt_apply 0 Y
  have hp1 : HasFDerivAt (fun X : Fin 3 → ℝ => X 1) p1 Y := hasFDerivAt_apply 1 Y
  have hp2 : HasFDerivAt (fun X : Fin 3 → ℝ => X 2) p2 Y := hasFDerivAt_apply 2 Y
  have hh₁c := HasDerivAt.comp_hasFDerivAt Y (hasDerivAt_bhFun M.h₁ hY₁) hp1
  have hh₂c := HasDerivAt.comp_hasFDerivAt Y (hasDerivAt_bhFun M.h₂ hY₁) hp1
  let L0 := (b * bhFun M.h₁ (Y 1)) • p1 + (Y 1) • (b • (bhDeriv M.h₁ (Y 1) • p1))
  let L1 := M.s₁ • p0 + ((M.s₃ * bhFun M.h₂ (Y 1)) • p2 +
    (Y 2) • (M.s₃ • (bhDeriv M.h₂ (Y 1) • p1)))
  let L2 := M.s₂ • p1 + ((M.s₃ * (1 - bhFun M.h₂ (Y 1))) • p2 +
    (Y 2) • (M.s₃ • (-(bhDeriv M.h₂ (Y 1) • p1))))
  have hf0 : HasFDerivAt (fun X : Fin 3 → ℝ => M.map R₀ X 0) L0 Y := by
    have h : HasFDerivAt _ L0 Y := ((hh₁c.const_mul b).mul hp1).congr_fderiv
      (by ext v; dsimp only [L0]; simp [p1])
    convert h using 1; ext X; simp [map, b]
  have hf1 : HasFDerivAt (fun X : Fin 3 → ℝ => M.map R₀ X 1) L1 Y := by
    have h : HasFDerivAt _ L1 Y :=
      ((hp0.const_mul M.s₁).add ((hh₂c.const_mul M.s₃).mul hp2)).congr_fderiv
        (by ext v; dsimp only [L1]; simp [p0, p1, p2])
    convert h using 1; ext X; simp [map]
  have hf2 : HasFDerivAt (fun X : Fin 3 → ℝ => M.map R₀ X 2) L2 Y := by
    have hsub : HasFDerivAt (fun X : Fin 3 → ℝ => 1 - bhFun M.h₂ (X 1))
        (-(bhDeriv M.h₂ (Y 1) • p1)) Y := by
      simpa using (hasFDerivAt_const (1 : ℝ) Y).fun_sub hh₂c
    have h : HasFDerivAt _ L2 Y :=
      ((hp1.const_mul M.s₂).add ((hsub.const_mul M.s₃).mul hp2)).congr_fderiv (by ext v; rfl)
    convert h using 1; ext X; simp [map]
  have hpi : HasFDerivAt (M.map R₀) (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with | 0 => L0 | 1 => L1 | 2 => L2) Y :=
    hasFDerivAt_pi.mpr fun i : Fin 3 => by fin_cases i <;> assumption
  convert hpi using 1
  ext v i; dsimp only [L0, L1, L2]
  fin_cases i <;>
    simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three, p0, p1, p2, b] <;> ring

private lemma charpoly_reducedThreeStageShape (J : Matrix (Fin 3) (Fin 3) ℝ)
    (h00 : J 0 0 = 0) (h02 : J 0 2 = 0) (h20 : J 2 0 = 0) :
    J.charpoly = X ^ 3 + C (-(J 1 1 + J 2 2)) * X ^ 2 +
      C (J 1 1 * J 2 2 - J 1 2 * J 2 1 - J 1 0 * J 0 1) * X + C (J 1 0 * J 0 1 * J 2 2) := by
  refine Polynomial.funext fun t => ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    zero_sub, h00, h02, h20, sub_zero]
  ring

private lemma charpoly_twoCycleShape (J : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : J 0 1 = 0) (h21 : J 2 1 = 0) (hminor : J 0 0 * J 2 2 - J 0 2 * J 2 0 = 0) :
    J.charpoly = (X - C (J 1 1)) * (X - C 0) * (X - C (J 0 0 + J 2 2)) := by
  refine Polynomial.funext fun t => ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [eval_mul, eval_sub, eval_X, eval_C, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1),
    zero_sub, h01, h21, map_zero, sub_zero]
  linear_combination (t - J 1 1) * hminor

private lemma isSchurStable_of_cubic_jury {J : Matrix (Fin 3) (Fin 3) ℝ} {a₂ a₁ a₀ : ℝ}
    (hcp : J.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀)
    (hp1 : 0 < 1 + a₂ + a₁ + a₀) (hpm1 : -1 + a₂ - a₁ + a₀ < 0)
    (ha0 : |a₀| < 1) (hjury : 0 < 1 - a₀ ^ 2 + a₀ * a₂ - a₁) : J.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [← Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hcp] at hμ
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hμ
  exact Dynamics.cubic_roots_norm_lt_one_of_jury hp1 hpm1 ha0 hjury μ hμ

private lemma exists_one_lt_norm_of_cubic_neg_one_pos {J : Matrix (Fin 3) (Fin 3) ℝ}
    {a₂ a₁ a₀ : ℝ} (hcp : J.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀)
    (hpm1 : 0 < -1 + a₂ - a₁ + a₀) :
    ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' J), 1 < ‖μ‖ := by
  obtain ⟨r, hr_lt, hr_root⟩ := Dynamics.exists_real_root_lt_neg_one_of_cubic_eval_neg_one_pos hpm1
  refine ⟨(r : ℂ), ?_,
    by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith⟩
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hcp]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  exact_mod_cast hr_root

private lemma isSchurStable_of_charpoly_three_real {J : Matrix (Fin 3) (Fin 3) ℝ}
    {r₁ r₂ r₃ : ℝ} (hr₁ : |r₁| < 1) (hr₂ : |r₂| < 1) (hr₃ : |r₃| < 1)
    (hcp : J.charpoly = (X - C r₁) * (X - C r₂) * (X - C r₃)) : J.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [← Dynamics.complexifiedSpectrum_toLin'_eq_spectrum_map,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hcp] at hμ
  simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, mul_eq_zero,
    sub_eq_zero] at hμ
  rcases hμ with (rfl | rfl) | rfl <;> rw [Complex.norm_real, Real.norm_eq_abs] <;> assumption

private lemma fin3_fun_ext {f g : Fin 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g := by ext i; fin_cases i <;> assumption

private lemma fin3_pi_norm_le {v : Fin 3 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : ‖v 0‖ ≤ b) (h1 : ‖v 1‖ ≤ b) (h2 : ‖v 2‖ ≤ b) : ‖v‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun i => by fin_cases i <;> assumption

/-! #### 3.1 Positive equilibrium branch `\bar{C}_e` -/

private def eqDenom (M : ThreeStageBHModel) (ε : ℝ) : ℝ := 1 - M.s₃ * (1 - bhFun M.h₂ (M.s₁ * ε))
private def eqNum (M : ThreeStageBHModel) (ε : ℝ) : ℝ :=
  1 - M.s₃ + M.s₃ * (1 - M.s₂) * bhFun M.h₂ (M.s₁ * ε)
private def eqR0 (M : ThreeStageBHModel) (ε : ℝ) : ℝ :=
  M.eqNum ε / ((1 - M.s₂ * M.s₃) * bhFun M.h₁ (M.s₁ * ε) * M.eqDenom ε)
private def eqPt (M : ThreeStageBHModel) (ε : ℝ) : Fin 3 → ℝ :=
  ![ε * M.eqNum ε / M.eqDenom ε, M.s₁ * ε, M.s₂ * (M.s₁ * ε) / M.eqDenom ε]

private lemma eqDenom_ge (M : ThreeStageBHModel) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - M.s₃ < M.eqDenom ε := by
  have h2p := bhFun_pos M.h₂ (mul_nonneg M.hs₁.le hε); dsimp only [eqDenom]; nlinarith [M.hs₃_pos]

private lemma eqDenom_pos (M : ThreeStageBHModel) {ε : ℝ} (hε : 0 ≤ ε) : 0 < M.eqDenom ε :=
  lt_trans (sub_pos.mpr M.hs₃_lt) (M.eqDenom_ge hε)

private lemma eqNum_pos (M : ThreeStageBHModel) {ε : ℝ} (hε : 0 ≤ ε) : 0 < M.eqNum ε := by
  have h2p := bhFun_pos M.h₂ (mul_nonneg M.hs₁.le hε)
  have h2q := mul_pos (mul_pos M.hs₃_pos (sub_pos.mpr M.hs₂_lt)) h2p
  dsimp only [eqNum]; linarith [sub_pos.mpr M.hs₃_lt]

private lemma eqR0_zero (M : ThreeStageBHModel) : M.eqR0 0 = 1 := by
  dsimp only [eqR0, eqNum, eqDenom]
  simp only [mul_zero, bhFun_zero, sub_self, sub_zero, mul_one]
  rw [show 1 - M.s₃ + M.s₃ * (1 - M.s₂) = 1 - M.s₂ * M.s₃ by ring,
    div_self M.one_sub_s23_pos.ne']

private lemma eqPt_zero (M : ThreeStageBHModel) : M.eqPt 0 = 0 := by
  ext i; fin_cases i <;> simp [eqPt, eqDenom, eqNum, bhFun_zero]

private lemma continuousOn_bhFun_mul (q : TwoTermBHParams) {s₁ : ℝ} (hs₁ : 0 < s₁) :
    ContinuousOn (fun ε => bhFun q (s₁ * ε)) (Set.Ici 0) :=
  (continuousOn_bhFun q).comp (continuous_const.mul continuous_id).continuousOn
    fun _ (hε : 0 ≤ _) => mul_nonneg hs₁.le hε

private lemma continuousOn_eqR0 (M : ThreeStageBHModel) : ContinuousOn M.eqR0 (Set.Ici 0) := by
  have hc₁ := continuousOn_bhFun_mul M.h₁ M.hs₁
  have hc₂ := continuousOn_bhFun_mul M.h₂ M.hs₁
  refine (continuousOn_const.add (continuousOn_const.mul hc₂)).div
    ((continuousOn_const.mul hc₁).mul
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub hc₂))))
    fun ε hε => mul_ne_zero (mul_ne_zero M.one_sub_s23_pos.ne'
      (bhFun_pos M.h₁ (mul_nonneg M.hs₁.le hε)).ne') (M.eqDenom_pos hε).ne'

private lemma continuousOn_eqPt (M : ThreeStageBHModel) : ContinuousOn M.eqPt (Set.Ici 0) := by
  have hc₂ := continuousOn_bhFun_mul M.h₂ M.hs₁
  have hnum : ContinuousOn M.eqNum (Set.Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul hc₂)
  have hden : ContinuousOn M.eqDenom (Set.Ici 0) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub hc₂))
  refine continuousOn_pi.mpr fun i => ?_; fin_cases i
  · exact (continuousOn_id.mul hnum).div hden fun _ hε => (M.eqDenom_pos hε).ne'
  · exact continuousOn_const.mul continuousOn_id
  · exact (continuousOn_const.mul (continuousOn_const.mul continuousOn_id)).div hden
      fun _ hε => (M.eqDenom_pos hε).ne'

private lemma isPositiveEquilibriumPair_eqPt (M : ThreeStageBHModel) {ε : ℝ} (hε : 0 < ε) :
    IsPositiveEquilibriumPair M.map (M.eqR0 ε) (M.eqPt ε) := by
  have h1p := bhFun_pos M.h₁ (mul_nonneg M.hs₁.le hε.le)
  have hDp := M.eqDenom_pos hε.le; have hNp := M.eqNum_pos hε.le
  refine ⟨div_pos hNp (mul_pos (mul_pos M.one_sub_s23_pos h1p) hDp), fun i => ?_,
    fin3_fun_ext ?_ ?_ ?_⟩
  · fin_cases i
    · exact div_pos (mul_pos hε hNp) hDp
    · exact mul_pos M.hs₁ hε
    · exact div_pos (mul_pos M.hs₂_pos (mul_pos M.hs₁ hε)) hDp
  · simp only [map, reducedThreeStageMapOfR0_zero, eqPt, Matrix.cons_val_zero,
      Matrix.cons_val_one, eqR0]
    field_simp [M.hs₁.ne', hDp.ne', h1p.ne', M.one_sub_s23_pos.ne']
  · simp only [map, reducedThreeStageMapOfR0_one, eqPt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hND : M.eqNum ε + M.s₃ * M.s₂ * bhFun M.h₂ (M.s₁ * ε) = M.eqDenom ε := by
      dsimp only [eqNum, eqDenom]; ring
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hDp.ne']
    linear_combination (M.s₁ * ε) * hND
  · simp only [map, reducedThreeStageMapOfR0_two, eqPt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hD1 : M.eqDenom ε + M.s₃ * (1 - bhFun M.h₂ (M.s₁ * ε)) = 1 := by
      dsimp only [eqDenom]; ring
    refine eq_div_of_mul_eq hDp.ne' ?_
    rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hDp.ne']
    linear_combination (M.s₂ * (M.s₁ * ε)) * hD1

private lemma quadApprox_eqDenom (M : ThreeStageBHModel) :
    QuadApprox M.eqDenom 1 (M.s₃ * M.s₁ * bhDeriv0 M.h₂) :=
  quadApprox_congr (quadApprox_sub (quadApprox_const 1) (quadApprox_const_mul M.s₃
    (quadApprox_sub (quadApprox_const 1) (quadApprox_bhFun M.h₂ M.s₁ M.hs₁)))) (by ring) (by ring)

private lemma quadApprox_eqDenom_inv (M : ThreeStageBHModel) :
    QuadApprox (fun ε => (M.eqDenom ε)⁻¹) 1 (-(M.s₃ * M.s₁ * bhDeriv0 M.h₂)) :=
  quadApprox_congr (quadApprox_inv (sub_pos.mpr M.hs₃_lt) one_ne_zero
    (fun _ hε => (M.eqDenom_ge hε.1).le) M.quadApprox_eqDenom) (by ring) (by ring)

private lemma quadApprox_eqNum (M : ThreeStageBHModel) :
    QuadApprox M.eqNum (1 - M.s₂ * M.s₃) (M.s₃ * (1 - M.s₂) * M.s₁ * bhDeriv0 M.h₂) :=
  quadApprox_congr (quadApprox_add (quadApprox_const (1 - M.s₃))
    (quadApprox_const_mul (M.s₃ * (1 - M.s₂)) (quadApprox_bhFun M.h₂ M.s₁ M.hs₁)))
    (by ring) (by ring)

private lemma quadApprox_eqR0 (M : ThreeStageBHModel) :
    QuadApprox M.eqR0 1 (-M.aplus / (1 - M.s₂ * M.s₃)) := by
  have hh1_inv : QuadApprox (fun ε => (bhFun M.h₁ (M.s₁ * ε))⁻¹) 1 (-(M.s₁ * bhDeriv0 M.h₁)) :=
    quadApprox_congr (quadApprox_inv (bhFun_pos M.h₁ M.hs₁.le) one_ne_zero
      (fun _ hε => bhFun_antitone M.h₁ (mul_nonneg M.hs₁.le hε.1) (by nlinarith [M.hs₁, hε.2]))
      (quadApprox_bhFun M.h₁ M.s₁ M.hs₁)) (by ring) (by ring)
  have hprod := quadApprox_mul (quadApprox_const_mul (1 - M.s₂ * M.s₃)⁻¹
    (quadApprox_mul M.quadApprox_eqNum M.quadApprox_eqDenom_inv)) hh1_inv
  refine quadApprox_congr (quadApprox_congr_fn
    (fun ε => by simp only [eqR0, div_eq_mul_inv, mul_inv]; ring) hprod) ?_ ?_
  · field_simp [M.one_sub_s23_pos.ne']
  · have hs12 := M.one_sub_s23_pos.ne'; dsimp only [aplus, cw, cb]; field_simp [hs12]; ring

private lemma eqPt_expansion (M : ThreeStageBHModel) :
    ∃ C > 0, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      ‖M.eqPt ε - ε • ![1 - M.s₂ * M.s₃, M.s₁, M.s₁ * M.s₂]‖ ≤ C * ε ^ 2 := by
  have h0 : QuadApprox (fun ε => M.eqPt ε 0 - ε * (1 - M.s₂ * M.s₃)) 0 0 :=
    quadApprox_congr_fn (fun ε => by simp [eqPt, div_eq_mul_inv]; ring)
      (quadApprox_congr (quadApprox_sub (quadApprox_mul (quadApprox_linear 1)
        (quadApprox_mul M.quadApprox_eqNum M.quadApprox_eqDenom_inv))
        (quadApprox_linear (1 - M.s₂ * M.s₃))) (by ring) (by ring))
  have h2 : QuadApprox (fun ε => M.eqPt ε 2 - ε * (M.s₁ * M.s₂)) 0 0 :=
    quadApprox_congr_fn (fun ε => by simp [eqPt, div_eq_mul_inv]; ring)
      (quadApprox_congr (quadApprox_sub (quadApprox_mul (quadApprox_linear (M.s₁ * M.s₂))
        M.quadApprox_eqDenom_inv) (quadApprox_linear (M.s₁ * M.s₂))) (by ring) (by ring))
  rcases h0 with ⟨C₀, hC₀, h0⟩; rcases h2 with ⟨C₂, _, h2⟩
  refine ⟨max C₀ C₂, lt_max_of_lt_left hC₀, fun ε hε => fin3_pi_norm_le
    (mul_nonneg (lt_max_of_lt_left hC₀).le (sq_nonneg ε)) ?_ ?_ ?_⟩
  · simpa using (h0 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
  · rw [show ‖(M.eqPt ε - ε • ![1 - M.s₂ * M.s₃, M.s₁, M.s₁ * M.s₂]) 1‖ = 0 by simp [eqPt]; ring]
    exact mul_nonneg (lt_max_of_lt_left hC₀).le (sq_nonneg ε)
  · simpa using (h2 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))

private lemma eq_stability_dichotomy (M : ThreeStageBHModel) :
    (M.aminus < 0 → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (M.map (M.eqR0 ε)) (M.eqPt ε)) ∧
    (0 < M.aminus → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ¬ Dynamics.IsDiscreteLyapunovStable (M.map (M.eqR0 ε)) (M.eqPt ε)) := by
  let J : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun ε => M.jacobian (M.eqR0 ε * (1 - M.s₂ * M.s₃) / M.s₁) (M.eqPt ε)
  let a₂ : ℝ → ℝ := fun ε => -(J ε 1 1 + J ε 2 2)
  let a₁ : ℝ → ℝ := fun ε => J ε 1 1 * J ε 2 2 - J ε 1 2 * J ε 2 1 - J ε 1 0 * J ε 0 1
  let a₀ : ℝ → ℝ := fun ε => J ε 1 0 * J ε 0 1 * J ε 2 2
  have hcp : ∀ ε : ℝ, (J ε).charpoly = X ^ 3 + C (a₂ ε) * X ^ 2 + C (a₁ ε) * X + C (a₀ ε) :=
    fun ε => charpoly_reducedThreeStageShape (J ε) rfl rfl rfl
  let d₁ := bhDeriv0 M.h₁; let d₂ := bhDeriv0 M.h₂
  have hw : QuadApprox
      (fun ε => bhFun M.h₁ (M.s₁ * ε) + bhDeriv M.h₁ (M.s₁ * ε) * (M.s₁ * ε)) 1 (2 * M.s₁ * d₁) :=
    quadApprox_congr (quadApprox_congr_fn (fun ε => by ring) (quadApprox_add
      (quadApprox_bhFun M.h₁ M.s₁ M.hs₁) (quadApprox_const_mul M.s₁
        (quadApprox_mul_bhDeriv M.h₁ M.s₁ M.hs₁)))) (by ring) (by ring)
  have hs1b : QuadApprox (fun ε => M.eqR0 ε * (1 - M.s₂ * M.s₃)) (1 - M.s₂ * M.s₃) (-M.aplus) :=
    quadApprox_congr_fn (fun ε => mul_comm _ _) (quadApprox_congr
      (quadApprox_const_mul (1 - M.s₂ * M.s₃) M.quadApprox_eqR0) (by ring)
      (by rw [mul_div_cancel₀ _ M.one_sub_s23_pos.ne']))
  have h1001 : QuadApprox (fun ε => J ε 1 0 * J ε 0 1) (1 - M.s₂ * M.s₃) M.aminus :=
    quadApprox_congr_fn (fun ε => by simp [J, jacobian, eqPt]; field_simp [M.hs₁.ne'])
      (quadApprox_congr (quadApprox_mul hs1b hw) (by ring)
        (by dsimp only [aplus, aminus, cw, cb, d₁]; ring))
  have h11 : QuadApprox (fun ε => J ε 1 1) 0 (M.s₁ * M.s₂ * M.s₃ * d₂) :=
    quadApprox_congr_fn (fun ε => by simp [J, jacobian, eqPt]; ring) (quadApprox_congr
      (quadApprox_const_mul (M.s₃ * M.s₂ * M.s₁) (quadApprox_mul
        (quadApprox_mul_bhDeriv M.h₂ M.s₁ M.hs₁) M.quadApprox_eqDenom_inv)) (by ring) (by ring))
  have h12 : QuadApprox (fun ε => J ε 1 2) M.s₃ (M.s₁ * M.s₃ * d₂) :=
    quadApprox_congr_fn (fun ε => by simp [J, jacobian, eqPt]) (quadApprox_congr
      (quadApprox_const_mul M.s₃ (quadApprox_bhFun M.h₂ M.s₁ M.hs₁)) (by ring) (by ring))
  have h21 : QuadApprox (fun ε => J ε 2 1) M.s₂ (-(M.s₁ * M.s₂ * M.s₃ * d₂)) :=
    quadApprox_congr_fn (fun ε => by simp [J, jacobian])
      (quadApprox_congr (quadApprox_sub (quadApprox_const M.s₂) h11) (by ring) (by ring))
  have h22 : QuadApprox (fun ε => J ε 2 2) 0 (-(M.s₁ * M.s₃ * d₂)) :=
    quadApprox_congr_fn (fun ε => by simp [J, jacobian, eqPt]) (quadApprox_congr
      (quadApprox_const_mul M.s₃ (quadApprox_sub (quadApprox_const 1)
        (quadApprox_bhFun M.h₂ M.s₁ M.hs₁))) (by ring) (by ring))
  have ha2 : QuadApprox a₂ 0 (M.s₁ * M.s₃ * (1 - M.s₂) * d₂) :=
    quadApprox_congr (quadApprox_neg (quadApprox_add h11 h22)) (by ring) (by ring)
  have ha1 : QuadApprox a₁ (-1) (-M.cw) :=
    quadApprox_congr (quadApprox_sub (quadApprox_sub (quadApprox_mul h11 h22)
      (quadApprox_mul h12 h21)) h1001) (by ring) (by dsimp only [aminus, cw, cb, d₁, d₂]; ring)
  have ha0 : QuadApprox a₀ 0 (-(1 - M.s₂ * M.s₃) * M.s₁ * M.s₃ * d₂) :=
    quadApprox_congr (quadApprox_mul h1001 h22) (by ring) (by ring)
  have hpm1 : QuadApprox (fun ε => -1 + a₂ ε - a₁ ε + a₀ ε) 0 M.aminus :=
    quadApprox_congr (quadApprox_add (quadApprox_sub (quadApprox_add (quadApprox_const (-1)) ha2)
      ha1) ha0) (by ring) (by dsimp only [aminus, cw, cb, d₂]; ring)
  have hderiv : ∀ {ε : ℝ}, 0 ≤ ε → HasFDerivAt (M.map (M.eqR0 ε))
      (Matrix.mulVecLin (M.jacobian (M.eqR0 ε * (1 - M.s₂ * M.s₃) / M.s₁)
        (M.eqPt ε))).toContinuousLinearMap (M.eqPt ε) := fun {ε} hε =>
    M.hasFDerivAt_map (M.eqR0 ε) (by
      simp only [eqPt, Matrix.cons_val_one]; exact mul_nonneg M.hs₁.le hε)
  refine ⟨fun ham => ?_, fun ham => ?_⟩
  · have hp1 : QuadApprox (fun ε => 1 + a₂ ε + a₁ ε + a₀ ε) 0 (-M.aplus) :=
      quadApprox_congr (quadApprox_add (quadApprox_add (quadApprox_add (quadApprox_const 1) ha2)
        ha1) ha0) (by ring) (by dsimp only [aplus, cw, cb, d₂]; ring)
    have hjury : QuadApprox (fun ε => 1 - a₀ ε ^ 2 + a₀ ε * a₂ ε - a₁ ε) 2 M.cw :=
      quadApprox_congr_fn (fun ε => by ring) (quadApprox_congr (quadApprox_sub (quadApprox_add
        (quadApprox_sub (quadApprox_const 1) (quadApprox_mul ha0 ha0)) (quadApprox_mul ha0 ha2))
        ha1) (by ring) (by ring))
    obtain ⟨δ₁, hδ₁, H₁⟩ := exists_pos_of_quadApprox_zero (neg_pos.mpr M.aplus_neg) hp1
    obtain ⟨δ₂, hδ₂, H₂⟩ := exists_neg_of_quadApprox_zero ham hpm1
    obtain ⟨δ₃, hδ₃, H₃⟩ := exists_abs_lt_one_of_quadApprox_zero ha0
    obtain ⟨δ₄, hδ₄, H₄⟩ := exists_gt_of_quadApprox (a := 0) (by norm_num) hjury
    refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)), fun ε hε => ?_⟩
    have hε' := hε.2; simp only [lt_min_iff] at hε'
    have hschur := isSchurStable_of_cubic_jury (hcp ε) (H₁ ε ⟨hε.1, hε'.1⟩)
      (H₂ ε ⟨hε.1, hε'.2.1⟩) (H₃ ε ⟨hε.1, hε'.2.2.1⟩) (H₄ ε ⟨hε.1, hε'.2.2.2⟩)
    exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
      (M.isPositiveEquilibriumPair_eqPt hε.1).2.2 (hderiv hε.1.le) hschur
  · obtain ⟨δ, hδ, H⟩ := exists_pos_of_quadApprox_zero ham hpm1
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    have hspec := exists_one_lt_norm_of_cubic_neg_one_pos (hcp ε) (H ε hε)
    rw [← mulVecLin_eq_toLin'] at hspec
    exact Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm
      (M.isPositiveEquilibriumPair_eqPt hε.1).2.2 (hderiv hε.1.le) hspec

/-! #### 3.2 Synchronous 2-cycle branch `\bar{C}_2` -/

private def twoCycleR0 (M : ThreeStageBHModel) (ε : ℝ) : ℝ := (bhFun M.h₁ (M.s₁ * ε))⁻¹
private def twoCycleY2 (M : ThreeStageBHModel) (ε : ℝ) : Fin 3 → ℝ := ε • ![0, M.s₁, 0]
private def twoCycleY13 (M : ThreeStageBHModel) (ε : ℝ) : Fin 3 → ℝ :=
  ε • ![1 - M.s₂ * M.s₃, 0, M.s₁ * M.s₂]

private lemma continuousOn_twoCycleR0 (M : ThreeStageBHModel) :
    ContinuousOn M.twoCycleR0 (Set.Ici 0) :=
  (continuousOn_bhFun_mul M.h₁ M.hs₁).inv₀
    fun _ hε => (bhFun_pos M.h₁ (mul_nonneg M.hs₁.le hε)).ne'

private lemma isSynchronousTwoCyclePair_twoCycle (M : ThreeStageBHModel) {ε : ℝ} (hε : 0 < ε) :
    IsSynchronousTwoCyclePair M.map (M.twoCycleR0 ε) (M.twoCycleY2 ε) (M.twoCycleY13 ε) := by
  have h1p := bhFun_pos M.h₁ (mul_nonneg M.hs₁.le hε.le)
  refine ⟨(inv_pos.mpr h1p).le, by simp [twoCycleY2], by simpa [twoCycleY2] using mul_pos hε M.hs₁,
    by simp [twoCycleY2], by simpa [twoCycleY13] using mul_pos hε M.one_sub_s23_pos,
    by simp [twoCycleY13], by simpa [twoCycleY13] using mul_pos hε (mul_pos M.hs₁ M.hs₂_pos),
    fin3_fun_ext ?_ (by simp [map, twoCycleY2, twoCycleY13])
      (by simp [map, twoCycleY2, twoCycleY13]; ring),
    fin3_fun_ext (by simp [map, twoCycleY2, twoCycleY13])
      (by simp [map, twoCycleY2, twoCycleY13, bhFun_zero]; ring)
      (by simp [map, twoCycleY2, twoCycleY13, bhFun_zero])⟩
  simp only [map, reducedThreeStageMapOfR0_zero, twoCycleR0, twoCycleY2, twoCycleY13,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ε * M.s₁ = M.s₁ * ε by ring]; field_simp [M.hs₁.ne', h1p.ne']

private lemma quadApprox_twoCycleR0 (M : ThreeStageBHModel) :
    QuadApprox M.twoCycleR0 1 (-M.cw / (1 - M.s₂ * M.s₃)) := by
  refine quadApprox_congr (quadApprox_inv (bhFun_pos M.h₁ M.hs₁.le) one_ne_zero
    (fun _ hε => bhFun_antitone M.h₁ (mul_nonneg M.hs₁.le hε.1) (by nlinarith [M.hs₁, hε.2]))
    (quadApprox_bhFun M.h₁ M.s₁ M.hs₁)) (by simp) ?_
  dsimp only [cw]; field_simp [M.one_sub_s23_pos.ne']

private lemma twoCycle_stability_dichotomy (M : ThreeStageBHModel) :
    (M.aminus < 0 → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ¬ Dynamics.IsDiscreteLyapunovStable ((M.map (M.twoCycleR0 ε))^[2]) (M.twoCycleY2 ε) ∧
      ¬ Dynamics.IsDiscreteLyapunovStable ((M.map (M.twoCycleR0 ε))^[2]) (M.twoCycleY13 ε)) ∧
    (0 < M.aminus → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        ((M.map (M.twoCycleR0 ε))^[2]) (M.twoCycleY2 ε) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        ((M.map (M.twoCycleR0 ε))^[2]) (M.twoCycleY13 ε)) := by
  let b₂ : ℝ → ℝ := fun ε => M.twoCycleR0 ε * (1 - M.s₂ * M.s₃) / M.s₁
  let Jy2 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε => M.jacobian (b₂ ε) (M.twoCycleY2 ε)
  let Jy13 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε => M.jacobian (b₂ ε) (M.twoCycleY13 ε)
  let J2 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε => Jy13 ε * Jy2 ε
  have hcp : ∀ ε, (J2 ε).charpoly =
      (X - C (J2 ε 1 1)) * (X - C 0) * (X - C (J2 ε 0 0 + J2 ε 2 2)) := fun ε =>
    charpoly_twoCycleShape (J2 ε)
      (by simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, Matrix.mul_apply,
        Fin.sum_univ_three])
      (by simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, bhFun_zero, Matrix.mul_apply,
        Fin.sum_univ_three])
      (by simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, bhFun_zero, Matrix.mul_apply,
        Fin.sum_univ_three]; ring)
  have hj11_abs : ∀ {ε : ℝ}, 0 < ε → |J2 ε 1 1| < 1 := by
    intro ε hε
    have hu : 0 ≤ M.s₁ * ε := mul_nonneg M.hs₁.le hε.le; have h1p := bhFun_pos M.h₁ hu
    let q₁ :=
      (bhFun M.h₁ (M.s₁ * ε) + (M.s₁ * ε) * bhDeriv M.h₁ (M.s₁ * ε)) / bhFun M.h₁ (M.s₁ * ε)
    have hq_pos : 0 < q₁ := div_pos (bhFun_add_mul_deriv_pos M.h₁ hu) h1p
    have hq_lt : q₁ < 1 := by rw [div_lt_one h1p]; nlinarith [mul_pos M.hs₁ hε, bhDeriv_neg M.h₁ hu]
    have hid : J2 ε 1 1 = (1 - M.s₂ * M.s₃) * q₁ + M.s₂ * M.s₃ := by
      have hid0 : J2 ε 1 1 = M.s₁ * (b₂ ε * (bhFun M.h₁ (ε * M.s₁) +
          bhDeriv M.h₁ (ε * M.s₁) * (ε * M.s₁))) + M.s₃ * M.s₂ := by
        simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, bhFun_zero, Matrix.mul_apply,
          Fin.sum_univ_three]
      rw [hid0, show ε * M.s₁ = M.s₁ * ε by ring]; dsimp only [b₂, twoCycleR0, q₁]
      field_simp [M.hs₁.ne', h1p.ne']
    rw [hid]
    have hlo : 0 < (1 - M.s₂ * M.s₃) * q₁ + M.s₂ * M.s₃ :=
      add_pos (mul_pos M.one_sub_s23_pos hq_pos) (mul_pos M.hs₂_pos M.hs₃_pos)
    exact abs_lt.mpr ⟨by linarith, by nlinarith [M.one_sub_s23_pos]⟩
  have hlam2 : QuadApprox (fun ε => J2 ε 0 0 + J2 ε 2 2) 1 (-M.aminus) := by
    have h00 : QuadApprox (fun ε => J2 ε 0 0) (1 - M.s₂ * M.s₃) (-M.cw) :=
      quadApprox_congr_fn (fun ε => by
        simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, b₂, bhFun_zero, Matrix.mul_apply,
          Fin.sum_univ_three]; field_simp [M.hs₁.ne']) (quadApprox_congr
        (quadApprox_const_mul (1 - M.s₂ * M.s₃) M.quadApprox_twoCycleR0) (by ring)
        (by rw [mul_div_cancel₀ _ M.one_sub_s23_pos.ne']))
    have h22 : QuadApprox (fun ε => J2 ε 2 2) (M.s₂ * M.s₃) M.cb :=
      quadApprox_congr_fn (fun ε => by
        have h22_0 : J2 ε 2 2 = (M.s₂ - M.s₃ * bhDeriv0 M.h₂ * (ε * (M.s₁ * M.s₂))) *
            (M.s₃ * bhFun M.h₂ (ε * M.s₁)) := by
          simp [J2, Jy13, Jy2, jacobian, twoCycleY2, twoCycleY13, bhFun_zero, bhDeriv_zero,
            Matrix.mul_apply, Fin.sum_univ_three]
        rw [h22_0, show ε * M.s₁ = M.s₁ * ε by ring]; ring)
        (quadApprox_congr (quadApprox_mul (quadApprox_sub (quadApprox_const M.s₂)
          (quadApprox_linear (M.s₁ * M.s₂ * M.s₃ * bhDeriv0 M.h₂)))
          (quadApprox_const_mul M.s₃ (quadApprox_bhFun M.h₂ M.s₁ M.hs₁)))
          (by ring) (by dsimp only [cb]; ring))
    exact quadApprox_congr (quadApprox_add h00 h22) (by ring) (by dsimp only [aminus]; ring)
  have hlam2_sub : QuadApprox (fun ε => J2 ε 0 0 + J2 ε 2 2 - 1) 0 (-M.aminus) :=
    quadApprox_congr (quadApprox_sub hlam2 (quadApprox_const 1)) (by ring) (by ring)
  have hf_iter : ∀ {ε : ℝ}, 0 < ε →
      HasFDerivAt ((M.map (M.twoCycleR0 ε))^[2])
        (Matrix.mulVecLin (J2 ε)).toContinuousLinearMap (M.twoCycleY2 ε) ∧
      HasFDerivAt ((M.map (M.twoCycleR0 ε))^[2])
        (Matrix.mulVecLin (Jy2 ε * Jy13 ε)).toContinuousLinearMap (M.twoCycleY13 ε) := by
    intro ε hε
    have hcyc := (M.isSynchronousTwoCyclePair_twoCycle hε).2
    have hf2 := M.hasFDerivAt_map (M.twoCycleR0 ε) (Y := M.twoCycleY2 ε) (by
      simp only [twoCycleY2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      exact mul_nonneg hε.le M.hs₁.le)
    have hf13 := M.hasFDerivAt_map (M.twoCycleR0 ε) (Y := M.twoCycleY13 ε) (by simp [twoCycleY13])
    refine ⟨?_, ?_⟩
    · rw [← mulVecLin_mul_clm]
      exact (by rw [hcyc.2.2.2.2.2.2.1]; exact hf13 :
        HasFDerivAt (M.map (M.twoCycleR0 ε)) (Matrix.mulVecLin (Jy13 ε)).toContinuousLinearMap
          (M.map (M.twoCycleR0 ε) (M.twoCycleY2 ε))).comp (M.twoCycleY2 ε) hf2
    · rw [← mulVecLin_mul_clm]
      exact (by rw [hcyc.2.2.2.2.2.2.2]; exact hf2 :
        HasFDerivAt (M.map (M.twoCycleR0 ε)) (Matrix.mulVecLin (Jy2 ε)).toContinuousLinearMap
          (M.map (M.twoCycleR0 ε) (M.twoCycleY13 ε))).comp (M.twoCycleY13 ε) hf13
  refine ⟨fun ham => ?_, fun ham => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := exists_pos_of_quadApprox_zero (neg_pos.mpr ham) hlam2_sub
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    have hcyc := (M.isSynchronousTwoCyclePair_twoCycle hε.1).2
    obtain ⟨hfY2, hfY13⟩ := hf_iter hε.1
    have hspec2 : ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (J2 ε)), 1 < ‖μ‖ :=
      ⟨((J2 ε 0 0 + J2 ε 2 2 : ℝ) : ℂ),
        by rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hcp ε]; simp,
        by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [H ε hε])]
           linarith [H ε hε]⟩
    have hspec13 : ∃ μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (Jy2 ε * Jy13 ε)),
        1 < ‖μ‖ := by
      rw [toLin'_mul, ← Dynamics.exists_one_lt_norm_complexifiedSpectrum_comp_iff, ← toLin'_mul]
      exact hspec2
    rw [← mulVecLin_eq_toLin'] at hspec2 hspec13
    exact ⟨Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm hcyc.iterate_two_left hfY2
        hspec2,
      Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm hcyc.iterate_two_right hfY13
        hspec13⟩
  · obtain ⟨δ₁, hδ₁, H₁⟩ := exists_neg_of_quadApprox_zero (neg_neg_of_pos ham) hlam2_sub
    obtain ⟨δ₂, hδ₂, H₂⟩ := exists_gt_of_quadApprox (a := -1) (by norm_num) hlam2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε => ?_⟩
    have hcyc := (M.isSynchronousTwoCyclePair_twoCycle hε.1).2
    obtain ⟨hfY2, hfY13⟩ := hf_iter hε.1
    have hε' := lt_min_iff.mp hε.2
    have hJ2 : (J2 ε).IsSchurStable := isSchurStable_of_charpoly_three_real (hj11_abs hε.1)
      (by norm_num) (abs_lt.mpr ⟨H₂ ε ⟨hε.1, hε'.2⟩, by linarith [H₁ ε ⟨hε.1, hε'.1⟩]⟩) (hcp ε)
    have hJ13 : (Jy2 ε * Jy13 ε).IsSchurStable := by
      rw [← Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable] at hJ2 ⊢
      rwa [toLin'_mul, Dynamics.isDiscreteAttracting_comp_iff, ← toLin'_mul]
    exact ⟨Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
        hcyc.iterate_two_left hfY2 hJ2,
      Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
        hcyc.iterate_two_right hfY13 hJ13⟩

private lemma combine_dichotomy {α : ℝ} {P Q P' Q' : ℝ → Prop}
    (h1 : (α < 0 → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, P ε) ∧
          (0 < α → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, Q ε))
    (h2 : (α < 0 → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, P' ε) ∧
          (0 < α → ∃ δ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) δ, Q' ε)) :
    ∃ ε₀ > 0, (α < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, P ε ∧ P' ε) ∧
      (0 < α → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, Q ε ∧ Q' ε) := by
  by_cases hn : α < 0
  · obtain ⟨δ₁, hδ₁, H₁⟩ := h1.1 hn; obtain ⟨δ₂, hδ₂, H₂⟩ := h2.1 hn
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun _ ε hε => let hε' := lt_min_iff.mp hε.2
      ⟨H₁ ε ⟨hε.1, hε'.1⟩, H₂ ε ⟨hε.1, hε'.2⟩⟩, fun hp => absurd hn hp.asymm⟩
  · by_cases hp : 0 < α
    · obtain ⟨δ₁, hδ₁, H₁⟩ := h1.2 hp; obtain ⟨δ₂, hδ₂, H₂⟩ := h2.2 hp
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun hn' => absurd hn' hp.asymm, fun _ ε hε =>
        let hε' := lt_min_iff.mp hε.2; ⟨H₁ ε ⟨hε.1, hε'.1⟩, H₂ ε ⟨hε.1, hε'.2⟩⟩⟩
    · exact ⟨1, zero_lt_one, fun hn' => absurd hn' hn, fun hp' => absurd hp' hp⟩

private lemma prop2 (M : ThreeStageBHModel) :
    ∃ (R₀e : ℝ → ℝ) (Ye : ℝ → Fin 3 → ℝ) (R₀₂ : ℝ → ℝ) (Y₂ Y₁₃ : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ),
      0 < ε₀ ∧ 0 < C ∧
      (ContinuousOn R₀e (Set.Ici 0) ∧ ContinuousOn Ye (Set.Ici 0) ∧ R₀e 0 = 1 ∧ Ye 0 = 0 ∧
        (∀ ε, 0 < ε → IsPositiveEquilibriumPair M.map (R₀e ε) (Ye ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀e ε - (1 - M.aplus / (1 - M.s₂ * M.s₃) * ε)| ≤ C * ε ^ 2 ∧
          ‖Ye ε - ε • ![1 - M.s₂ * M.s₃, M.s₁, M.s₁ * M.s₂]‖ ≤ C * ε ^ 2)) ∧
      (ContinuousOn R₀₂ (Set.Ici 0) ∧ ContinuousOn Y₂ (Set.Ici 0) ∧
        ContinuousOn Y₁₃ (Set.Ici 0) ∧ R₀₂ 0 = 1 ∧ Y₂ 0 = 0 ∧ Y₁₃ 0 = 0 ∧
        (∀ ε, 0 < ε → IsSynchronousTwoCyclePair M.map (R₀₂ ε) (Y₂ ε) (Y₁₃ ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀₂ ε - (1 - M.cw / (1 - M.s₂ * M.s₃) * ε)| ≤ C * ε ^ 2 ∧
          Y₂ ε = ε • ![0, M.s₁, 0] ∧ Y₁₃ ε = ε • ![1 - M.s₂ * M.s₃, 0, M.s₁ * M.s₂])) ∧
      (M.aminus < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (M.map (R₀e ε)) (Ye ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((M.map (R₀₂ ε))^[2]) (Y₂ ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((M.map (R₀₂ ε))^[2]) (Y₁₃ ε)) ∧
      (0 < M.aminus → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable (M.map (R₀e ε)) (Ye ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((M.map (R₀₂ ε))^[2]) (Y₂ ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((M.map (R₀₂ ε))^[2]) (Y₁₃ ε)) := by
  obtain ⟨Ce1, hCe1, hRe_bd⟩ := M.quadApprox_eqR0
  obtain ⟨Ce2, _, hYe_bd⟩ := M.eqPt_expansion
  obtain ⟨C2, _, hR2_bd⟩ := M.quadApprox_twoCycleR0
  let C := max Ce1 (max Ce2 C2)
  obtain ⟨ε₀, hε₀_pos, h3a, h3b⟩ :=
    combine_dichotomy M.eq_stability_dichotomy M.twoCycle_stability_dichotomy
  refine ⟨M.eqR0, M.eqPt, M.twoCycleR0, M.twoCycleY2, M.twoCycleY13, ε₀, C, hε₀_pos,
    lt_max_of_lt_left hCe1, ⟨M.continuousOn_eqR0, M.continuousOn_eqPt, M.eqR0_zero, M.eqPt_zero,
      fun _ hε => M.isPositiveEquilibriumPair_eqPt hε, fun ε hε => ⟨?_, ?_⟩⟩,
    ⟨M.continuousOn_twoCycleR0, (continuous_id.smul continuous_const).continuousOn,
      (continuous_id.smul continuous_const).continuousOn, by simp [twoCycleR0, bhFun_zero],
      by simp [twoCycleY2], by simp [twoCycleY13],
      fun _ hε => M.isSynchronousTwoCyclePair_twoCycle hε, fun ε hε => ⟨?_, rfl, rfl⟩⟩,
    h3a, h3b⟩
  · rw [show 1 - M.aplus / (1 - M.s₂ * M.s₃) * ε = 1 + -M.aplus / (1 - M.s₂ * M.s₃) * ε by ring]
    exact (hRe_bd ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε))
  · exact (hYe_bd ε hε).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg ε))
  · rw [show 1 - M.cw / (1 - M.s₂ * M.s₃) * ε = 1 + -M.cw / (1 - M.s₂ * M.s₃) * ε by ring]
    exact (hR2_bd ε hε).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg ε))

end ThreeStageBHModel

/-! ### 4. Proposition 2 for `\eqref{mod41a}` (`slowReducedMapOfR0`) and `\eqref{mod42a}`
(`fastReducedMapOfR0`) -/

private def slowModel (p : ThreeStageTwoPatchRates) : ThreeStageBHModel where
  s₁ := sBar p 0; s₂ := sBar p 1; s₃ := sBar p 2
  hs₁ := sBar_pos p 0; hs₂_pos := sBar_pos p 1; hs₂_lt := sBar_lt_one p 1
  hs₃_pos := sBar_pos p 2; hs₃_lt := sBar_lt_one p 2
  h₁ :=
    { α₀ := p.phi 0 * p.s 1 0 * p.v 1 0 / bBar p, β₀ := p.c 0 * p.v 1 0
      α₁ := p.phi 1 * p.s 1 1 * p.v 1 1 / bBar p, β₁ := p.c 1 * p.v 1 1
      hα₀ := div_pos (mul_pos (mul_pos (p.hphi_pos 0) (p.hs_pos 1 0)) (p.hv_pos 1 0)) (bBar_pos p)
      hβ₀ := mul_pos (p.hc_pos 0) (p.hv_pos 1 0)
      hα₁ := div_pos (mul_pos (mul_pos (p.hphi_pos 1) (p.hs_pos 1 1)) (p.hv_pos 1 1)) (bBar_pos p)
      hβ₁ := mul_pos (p.hc_pos 1) (p.hv_pos 1 1)
      hsum := by rw [← add_div, ← bBar_def, div_self (bBar_pos p).ne'] }
  h₂ :=
    { α₀ := p.s 2 0 * p.v 2 0 / sBar p 2, β₀ := p.d 0 * p.v 1 0
      α₁ := p.s 2 1 * p.v 2 1 / sBar p 2, β₁ := p.d 1 * p.v 1 1
      hα₀ := div_pos (mul_pos (p.hs_pos 2 0) (p.hv_pos 2 0)) (sBar_pos p 2)
      hβ₀ := mul_pos (p.hd_pos 0) (p.hv_pos 1 0)
      hα₁ := div_pos (mul_pos (p.hs_pos 2 1) (p.hv_pos 2 1)) (sBar_pos p 2)
      hβ₁ := mul_pos (p.hd_pos 1) (p.hv_pos 1 1)
      hsum := by rw [← add_div, ← sBar_def, div_self (sBar_pos p 2).ne'] }

private lemma slowModel_map (p : ThreeStageTwoPatchRates) :
    (slowModel p).map = slowReducedMapOfR0 p := by
  have hh1 : bhFun (slowModel p).h₁ = h1Bar p :=
    funext fun y => by simp [slowModel, bhFun, h1Bar_def]
  have hh2 : bhFun (slowModel p).h₂ = h2Bar p :=
    funext fun y => by simp [slowModel, bhFun, h2Bar_def]
  ext R₀ Y i
  change reducedThreeStageMapOfR0 (slowModel p).s₁ (slowModel p).s₂ (slowModel p).s₃
    (bhFun (slowModel p).h₁) (bhFun (slowModel p).h₂) R₀ Y i = _
  rw [hh1, hh2]; rfl

private lemma slowModel_coeffs (p : ThreeStageTwoPatchRates) :
    (slowModel p).cw = cBarW p ∧ (slowModel p).cb = cBarB p ∧
    (slowModel p).aplus = aBarPlus p ∧ (slowModel p).aminus = aBarMinus p := by
  have hcw : (slowModel p).cw = cBarW p := by
    rw [cBarW_eq]; simp [ThreeStageBHModel.cw, slowModel, bhDeriv0]; ring
  have hcb : (slowModel p).cb = cBarB p := by
    rw [cBarB_eq]; simp only [ThreeStageBHModel.cb, slowModel, bhDeriv0]
    field_simp [(sBar_pos p 2).ne']
  exact ⟨hcw, hcb, by rw [ThreeStageBHModel.aplus, aBarPlus_def, hcw, hcb],
    by rw [ThreeStageBHModel.aminus, aBarMinus_def, hcw, hcb]⟩

private def fastModel (p : ThreeStageTwoPatchRates) : ThreeStageBHModel where
  s₁ := sTilde p 0; s₂ := sTilde p 1; s₃ := sTilde p 2
  hs₁ := sTilde_pos p 0; hs₂_pos := sTilde_pos p 1; hs₂_lt := sTilde_lt_one p 1
  hs₃_pos := sTilde_pos p 2; hs₃_lt := sTilde_lt_one p 2
  h₁ :=
    { α₀ := p.phi 0 * sTilde p 1 * p.v 1 0 / bTilde p, β₀ := p.c 0 * sTilde p 1 * p.v 1 0
      α₁ := p.phi 1 * sTilde p 1 * p.v 1 1 / bTilde p, β₁ := p.c 1 * sTilde p 1 * p.v 1 1
      hα₀ := div_pos (mul_pos (mul_pos (p.hphi_pos 0) (sTilde_pos p 1)) (p.hv_pos 1 0))
        (bTilde_pos p)
      hβ₀ := mul_pos (mul_pos (p.hc_pos 0) (sTilde_pos p 1)) (p.hv_pos 1 0)
      hα₁ := div_pos (mul_pos (mul_pos (p.hphi_pos 1) (sTilde_pos p 1)) (p.hv_pos 1 1))
        (bTilde_pos p)
      hβ₁ := mul_pos (mul_pos (p.hc_pos 1) (sTilde_pos p 1)) (p.hv_pos 1 1)
      hsum := by
        rw [← add_div, bTilde_def, show p.phi 0 * sTilde p 1 * p.v 1 0 +
            p.phi 1 * sTilde p 1 * p.v 1 1 = sTilde p 1 * (p.phi 0 * p.v 1 0 +
            p.phi 1 * p.v 1 1) by ring, ← bTilde_def, div_self (bTilde_pos p).ne'] }
  h₂ :=
    { α₀ := p.v 2 0, β₀ := p.d 0 * sTilde p 1 * p.v 1 0
      α₁ := p.v 2 1, β₁ := p.d 1 * sTilde p 1 * p.v 1 1
      hα₀ := p.hv_pos 2 0, hβ₀ := mul_pos (mul_pos (p.hd_pos 0) (sTilde_pos p 1)) (p.hv_pos 1 0)
      hα₁ := p.hv_pos 2 1, hβ₁ := mul_pos (mul_pos (p.hd_pos 1) (sTilde_pos p 1)) (p.hv_pos 1 1)
      hsum := p.hv_sum 2 }

private lemma fastModel_map (p : ThreeStageTwoPatchRates) :
    (fastModel p).map = fastReducedMapOfR0 p := by
  have hh1 : bhFun (fastModel p).h₁ = h1Tilde p :=
    funext fun y => by simp [fastModel, bhFun, h1Tilde_def]
  have hh2 : bhFun (fastModel p).h₂ = h2Tilde p :=
    funext fun y => by simp [fastModel, bhFun, h2Tilde_def]
  ext R₀ Y i
  change reducedThreeStageMapOfR0 (fastModel p).s₁ (fastModel p).s₂ (fastModel p).s₃
    (bhFun (fastModel p).h₁) (bhFun (fastModel p).h₂) R₀ Y i = _
  rw [hh1, hh2]; rfl

private lemma fastModel_coeffs (p : ThreeStageTwoPatchRates) :
    (fastModel p).cw = cTildeW p ∧ (fastModel p).cb = cTildeB p ∧
    (fastModel p).aplus = aTildePlus p ∧ (fastModel p).aminus = aTildeMinus p := by
  have hcw : (fastModel p).cw = cTildeW p := by
    rw [cTildeW_eq]; simp [ThreeStageBHModel.cw, fastModel, bhDeriv0]; ring
  have hcb : (fastModel p).cb = cTildeB p := by
    rw [cTildeB_eq]; simp [ThreeStageBHModel.cb, fastModel, bhDeriv0]; ring
  exact ⟨hcw, hcb, by rw [ThreeStageBHModel.aplus, aTildePlus_def, hcw, hcb],
    by rw [ThreeStageBHModel.aminus, aTildeMinus_def, hcw, hcb]⟩

/-- Complete Proposition 2 for the slow-survival reduced system `\eqref{mod41a}`:
simultaneous bifurcation from `(1, 0)` of a continuum `\bar{C}_e` of positive equilibrium pairs and
a continuum `\bar{C}_2` of synchronous 2-cycle pairs, with `O(\varepsilon^2)` parameterizations
and stability interchange governed by the sign of `\bar{a}_-` (`\eqref{pr2-2}`). -/
theorem slowReducedMapOfR0_prop2 (p : ThreeStageTwoPatchRates) :
    ∃ (R₀e : ℝ → ℝ) (Ye : ℝ → Fin 3 → ℝ) (R₀₂ : ℝ → ℝ) (Y₂ Y₁₃ : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ),
      0 < ε₀ ∧ 0 < C ∧
      (ContinuousOn R₀e (Set.Ici 0) ∧ ContinuousOn Ye (Set.Ici 0) ∧ R₀e 0 = 1 ∧ Ye 0 = 0 ∧
        (∀ ε, 0 < ε → IsPositiveEquilibriumPair (slowReducedMapOfR0 p) (R₀e ε) (Ye ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀e ε - (1 - aBarPlus p / (1 - sBar p 1 * sBar p 2) * ε)| ≤ C * ε ^ 2 ∧
          ‖Ye ε - ε • ![1 - sBar p 1 * sBar p 2, sBar p 0, sBar p 0 * sBar p 1]‖ ≤ C * ε ^ 2)) ∧
      (ContinuousOn R₀₂ (Set.Ici 0) ∧ ContinuousOn Y₂ (Set.Ici 0) ∧
        ContinuousOn Y₁₃ (Set.Ici 0) ∧ R₀₂ 0 = 1 ∧ Y₂ 0 = 0 ∧ Y₁₃ 0 = 0 ∧
        (∀ ε, 0 < ε → IsSynchronousTwoCyclePair (slowReducedMapOfR0 p) (R₀₂ ε) (Y₂ ε) (Y₁₃ ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀₂ ε - (1 - cBarW p / (1 - sBar p 1 * sBar p 2) * ε)| ≤ C * ε ^ 2 ∧
          Y₂ ε = ε • ![0, sBar p 0, 0] ∧
          Y₁₃ ε = ε • ![1 - sBar p 1 * sBar p 2, 0, sBar p 0 * sBar p 1])) ∧
      (aBarMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (slowReducedMapOfR0 p (R₀e ε)) (Ye ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((slowReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₂ ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((slowReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₁₃ ε)) ∧
      (0 < aBarMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable (slowReducedMapOfR0 p (R₀e ε)) (Ye ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((slowReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₂ ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          ((slowReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₁₃ ε)) := by
  obtain ⟨hcw, _, hap, ham⟩ := slowModel_coeffs p
  have h := (slowModel p).prop2; rwa [slowModel_map, hcw, hap, ham] at h

/-- Proposition 2 positive-equilibrium branch `\bar{C}_e` for `\eqref{mod41a}`. -/
theorem slowReducedMapOfR0_eqBranch (p : ThreeStageTwoPatchRates) :
    ∃ (R₀ : ℝ → ℝ) (Y : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ContinuousOn R₀ (Set.Ici 0) ∧ ContinuousOn Y (Set.Ici 0) ∧ R₀ 0 = 1 ∧ Y 0 = 0 ∧
      (∀ ε, 0 < ε → IsPositiveEquilibriumPair (slowReducedMapOfR0 p) (R₀ ε) (Y ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        |R₀ ε - (1 - aBarPlus p / (1 - sBar p 1 * sBar p 2) * ε)| ≤ C * ε ^ 2 ∧
        ‖Y ε - ε • ![1 - sBar p 1 * sBar p 2, sBar p 0, sBar p 0 * sBar p 1]‖ ≤ C * ε ^ 2) ∧
      (aBarMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (slowReducedMapOfR0 p (R₀ ε)) (Y ε)) ∧
      (0 < aBarMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable (slowReducedMapOfR0 p (R₀ ε)) (Y ε)) := by
  obtain ⟨R₀e, Ye, _, _, _, ε₀, C, hε₀, hC, h1, _, h3a, h3b⟩ := slowReducedMapOfR0_prop2 p
  exact ⟨R₀e, Ye, ε₀, C, hε₀, hC, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
    h1.2.2.2.2.2, fun hn ε hε => (h3a hn ε hε).1, fun hp ε hε => (h3b hp ε hε).1⟩

/-- Proposition 2 synchronous 2-cycle branch `\bar{C}_2` for `\eqref{mod41a}`. -/
theorem slowReducedMapOfR0_twoCycleBranch (p : ThreeStageTwoPatchRates) :
    ∃ (R₀ : ℝ → ℝ) (Y₂ Y₁₃ : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ContinuousOn R₀ (Set.Ici 0) ∧ ContinuousOn Y₂ (Set.Ici 0) ∧
      ContinuousOn Y₁₃ (Set.Ici 0) ∧ R₀ 0 = 1 ∧ Y₂ 0 = 0 ∧ Y₁₃ 0 = 0 ∧
      (∀ ε, 0 < ε → IsSynchronousTwoCyclePair (slowReducedMapOfR0 p) (R₀ ε) (Y₂ ε) (Y₁₃ ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        |R₀ ε - (1 - cBarW p / (1 - sBar p 1 * sBar p 2) * ε)| ≤ C * ε ^ 2 ∧
        Y₂ ε = ε • ![0, sBar p 0, 0] ∧
        Y₁₃ ε = ε • ![1 - sBar p 1 * sBar p 2, 0, sBar p 0 * sBar p 1]) ∧
      (aBarMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable ((slowReducedMapOfR0 p (R₀ ε))^[2]) (Y₂ ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((slowReducedMapOfR0 p (R₀ ε))^[2]) (Y₁₃ ε)) ∧
      (0 < aBarMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((slowReducedMapOfR0 p (R₀ ε))^[2]) (Y₂ ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          ((slowReducedMapOfR0 p (R₀ ε))^[2]) (Y₁₃ ε)) := by
  obtain ⟨_, _, R₀₂, Y₂, Y₁₃, ε₀, C, hε₀, hC, _, h2, h3a, h3b⟩ := slowReducedMapOfR0_prop2 p
  exact ⟨R₀₂, Y₂, Y₁₃, ε₀, C, hε₀, hC, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2,
    fun hn ε hε => (h3a hn ε hε).2, fun hp ε hε => (h3b hp ε hε).2⟩

/-- Complete Proposition 2 for the fast-survival reduced system `\eqref{mod42a}`:
simultaneous bifurcation from `(1, 0)` of a continuum `\tilde{C}_e` of positive equilibrium pairs
and a continuum `\tilde{C}_2` of synchronous 2-cycle pairs, with stability interchange governed by
the sign of `\tilde{a}_-` (`\eqref{pr2-3}`). -/
theorem fastReducedMapOfR0_prop2 (p : ThreeStageTwoPatchRates) :
    ∃ (R₀e : ℝ → ℝ) (Ye : ℝ → Fin 3 → ℝ) (R₀₂ : ℝ → ℝ) (Y₂ Y₁₃ : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ),
      0 < ε₀ ∧ 0 < C ∧
      (ContinuousOn R₀e (Set.Ici 0) ∧ ContinuousOn Ye (Set.Ici 0) ∧ R₀e 0 = 1 ∧ Ye 0 = 0 ∧
        (∀ ε, 0 < ε → IsPositiveEquilibriumPair (fastReducedMapOfR0 p) (R₀e ε) (Ye ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀e ε - (1 - aTildePlus p / (1 - sTilde p 1 * sTilde p 2) * ε)| ≤ C * ε ^ 2 ∧
          ‖Ye ε - ε • ![1 - sTilde p 1 * sTilde p 2, sTilde p 0, sTilde p 0 * sTilde p 1]‖ ≤
            C * ε ^ 2)) ∧
      (ContinuousOn R₀₂ (Set.Ici 0) ∧ ContinuousOn Y₂ (Set.Ici 0) ∧
        ContinuousOn Y₁₃ (Set.Ici 0) ∧ R₀₂ 0 = 1 ∧ Y₂ 0 = 0 ∧ Y₁₃ 0 = 0 ∧
        (∀ ε, 0 < ε →
          IsSynchronousTwoCyclePair (fastReducedMapOfR0 p) (R₀₂ ε) (Y₂ ε) (Y₁₃ ε)) ∧
        (∀ ε ∈ Set.Icc (0 : ℝ) 1,
          |R₀₂ ε - (1 - cTildeW p / (1 - sTilde p 1 * sTilde p 2) * ε)| ≤ C * ε ^ 2 ∧
          Y₂ ε = ε • ![0, sTilde p 0, 0] ∧
          Y₁₃ ε = ε • ![1 - sTilde p 1 * sTilde p 2, 0, sTilde p 0 * sTilde p 1])) ∧
      (aTildeMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (fastReducedMapOfR0 p (R₀e ε)) (Ye ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((fastReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₂ ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((fastReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₁₃ ε)) ∧
      (0 < aTildeMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable (fastReducedMapOfR0 p (R₀e ε)) (Ye ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((fastReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₂ ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          ((fastReducedMapOfR0 p (R₀₂ ε))^[2]) (Y₁₃ ε)) := by
  obtain ⟨hcw, _, hap, ham⟩ := fastModel_coeffs p
  have h := (fastModel p).prop2; rwa [fastModel_map, hcw, hap, ham] at h

/-- Proposition 2 positive-equilibrium branch `\tilde{C}_e` for `\eqref{mod42a}`. -/
theorem fastReducedMapOfR0_eqBranch (p : ThreeStageTwoPatchRates) :
    ∃ (R₀ : ℝ → ℝ) (Y : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ContinuousOn R₀ (Set.Ici 0) ∧ ContinuousOn Y (Set.Ici 0) ∧ R₀ 0 = 1 ∧ Y 0 = 0 ∧
      (∀ ε, 0 < ε → IsPositiveEquilibriumPair (fastReducedMapOfR0 p) (R₀ ε) (Y ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        |R₀ ε - (1 - aTildePlus p / (1 - sTilde p 1 * sTilde p 2) * ε)| ≤ C * ε ^ 2 ∧
        ‖Y ε - ε • ![1 - sTilde p 1 * sTilde p 2, sTilde p 0, sTilde p 0 * sTilde p 1]‖ ≤
          C * ε ^ 2) ∧
      (aTildeMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (fastReducedMapOfR0 p (R₀ ε)) (Y ε)) ∧
      (0 < aTildeMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable (fastReducedMapOfR0 p (R₀ ε)) (Y ε)) := by
  obtain ⟨R₀e, Ye, _, _, _, ε₀, C, hε₀, hC, h1, _, h3a, h3b⟩ := fastReducedMapOfR0_prop2 p
  exact ⟨R₀e, Ye, ε₀, C, hε₀, hC, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
    h1.2.2.2.2.2, fun hn ε hε => (h3a hn ε hε).1, fun hp ε hε => (h3b hp ε hε).1⟩

/-- Proposition 2 synchronous 2-cycle branch `\tilde{C}_2` for `\eqref{mod42a}`. -/
theorem fastReducedMapOfR0_twoCycleBranch (p : ThreeStageTwoPatchRates) :
    ∃ (R₀ : ℝ → ℝ) (Y₂ Y₁₃ : ℝ → Fin 3 → ℝ) (ε₀ C : ℝ), 0 < ε₀ ∧ 0 < C ∧
      ContinuousOn R₀ (Set.Ici 0) ∧ ContinuousOn Y₂ (Set.Ici 0) ∧
      ContinuousOn Y₁₃ (Set.Ici 0) ∧ R₀ 0 = 1 ∧ Y₂ 0 = 0 ∧ Y₁₃ 0 = 0 ∧
      (∀ ε, 0 < ε → IsSynchronousTwoCyclePair (fastReducedMapOfR0 p) (R₀ ε) (Y₂ ε) (Y₁₃ ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        |R₀ ε - (1 - cTildeW p / (1 - sTilde p 1 * sTilde p 2) * ε)| ≤ C * ε ^ 2 ∧
        Y₂ ε = ε • ![0, sTilde p 0, 0] ∧
        Y₁₃ ε = ε • ![1 - sTilde p 1 * sTilde p 2, 0, sTilde p 0 * sTilde p 1]) ∧
      (aTildeMinus p < 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ¬ Dynamics.IsDiscreteLyapunovStable ((fastReducedMapOfR0 p (R₀ ε))^[2]) (Y₂ ε) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable ((fastReducedMapOfR0 p (R₀ ε))^[2]) (Y₁₃ ε)) ∧
      (0 < aTildeMinus p → ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        Dynamics.IsDiscreteLocallyAsymptoticallyStable ((fastReducedMapOfR0 p (R₀ ε))^[2]) (Y₂ ε) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          ((fastReducedMapOfR0 p (R₀ ε))^[2]) (Y₁₃ ε)) := by
  obtain ⟨_, _, R₀₂, Y₂, Y₁₃, ε₀, C, hε₀, hC, _, h2, h3a, h3b⟩ := fastReducedMapOfR0_prop2 p
  exact ⟨R₀₂, Y₂, Y₁₃, ε₀, C, hε₀, hC, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
    h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2,
    fun hn ε hε => (h3a hn ε hε).2, fun hp ε hε => (h3b hp ε hε).2⟩

end Papers.arxiv_2402_04803
