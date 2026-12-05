module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi (Naveen Kumar Rajarajan,
Sridhar Babu Mudhangulla, Olugbenga Moses Anubi), "Passive Stability and Adaptive Control of
Teleoperated System using Wave Variables and Predictor Techniques", arXiv:2408.07878 (2024;
version tag unspecified in staged source), https://arxiv.org/abs/2408.07878. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passivity Formalism and Wave Scattering Definitions for Teleoperation (`arXiv:2408.07878`)

This module formalizes the foundational power, passivity, and wave-scattering definitions from
Section 3 of Sridhar B Mudhangulla, Naveen K Rajarajan, and Olugbenga Moses Anubi, *Passive
Stability and Adaptive Control of Teleoperated System using Wave Variables and Predictor
Techniques* (`arXiv:2408.07878`; version tag unspecified in staged source).

## Main declarations

- **Power and passivity predicates (`PowerAndPassivity`)**:
  - `Papers.arxiv_2408_07878.power`, `Papers.arxiv_2408_07878.power_def`,
    `Papers.arxiv_2408_07878.power_apply`: one-port
    instantaneous power $\langle \mathbf{x}(t), \mathbf{y}(t) \rangle$.
  - `Papers.arxiv_2408_07878.twoPortPower`, `Papers.arxiv_2408_07878.twoPortPower_def`,
    `Papers.arxiv_2408_07878.twoPortPower_apply`,
    `Papers.arxiv_2408_07878.twoPortPower_eq_power_sub`: two-port net
    power inflow $\psi_o(t) - \psi_r(t)$.
  - `Papers.arxiv_2408_07878.IsPassiveOn`, `Papers.arxiv_2408_07878.isPassiveOn_def`,
    `Papers.arxiv_2408_07878.isPassiveOn_iff`,
    and projections/constructors `bddBelow`, `dissipation_nonneg`, `hasDerivWithinAt`,
    `continuousOn`, `of_hasDerivAt`, `mono`.
  - `Papers.arxiv_2408_07878.IsLosslessOn`, `Papers.arxiv_2408_07878.isLosslessOn_def`,
    `Papers.arxiv_2408_07878.isLosslessOn_iff`, and projections/constructors.
  - `Papers.arxiv_2408_07878.IsStrictlyPassiveOn`,
    `Papers.arxiv_2408_07878.isStrictlyPassiveOn_def`,
    `Papers.arxiv_2408_07878.isStrictlyPassiveOn_iff`,
    `Papers.arxiv_2408_07878.IsStrictlyPassiveOn.isPassiveOn`, and
    projections/constructors.
  - `Papers.arxiv_2408_07878.IsTwoPortPassiveOn`,
    `Papers.arxiv_2408_07878.isTwoPortPassiveOn_def`,
    `Papers.arxiv_2408_07878.isTwoPortPassiveOn_iff`,
    `Papers.arxiv_2408_07878.IsTwoPortLosslessOn`,
    `Papers.arxiv_2408_07878.isTwoPortLosslessOn_def`,
    `Papers.arxiv_2408_07878.isTwoPortLosslessOn_iff`, and
    projections/constructors.
- **Wave impedance parameters and scattering transforms (`WaveParameters`, `WaveTransforms`,
  `WavePower`)**:
  - `Papers.arxiv_2408_07878.waveAlpha`, `Papers.arxiv_2408_07878.waveBeta`,
    `Papers.arxiv_2408_07878.waveAlpha_pos`,
    `Papers.arxiv_2408_07878.waveBeta_pos`, `Papers.arxiv_2408_07878.waveAlpha_ne_zero`,
    `Papers.arxiv_2408_07878.waveBeta_ne_zero`, `Papers.arxiv_2408_07878.waveAlpha_sq`,
    `Papers.arxiv_2408_07878.waveBeta_sq`,
    `Papers.arxiv_2408_07878.two_mul_waveAlpha_mul_waveBeta`,
    `Papers.arxiv_2408_07878.waveAlpha_mul_waveBeta`,
    `Papers.arxiv_2408_07878.waveBeta_div_waveAlpha`.
  - `Papers.arxiv_2408_07878.operatorWaveForward`,
    `Papers.arxiv_2408_07878.operatorWaveInverse`,
    `Papers.arxiv_2408_07878.operatorWaveEquiv` (operator-side scattering transform and inverse).
  - `Papers.arxiv_2408_07878.remoteWaveForward`, `Papers.arxiv_2408_07878.remoteWaveInverse`,
    `Papers.arxiv_2408_07878.remoteWaveEquiv` (remote-side scattering transform and inverse).
  - `Papers.arxiv_2408_07878.wavePower`, `Papers.arxiv_2408_07878.wavePower_def`,
    `Papers.arxiv_2408_07878.wavePower_apply`.
- **Concrete non-degenerate witnesses (`Witnesses`)**:
  - `Papers.arxiv_2408_07878.strictlyPassive_witness_fin2`,
    `Papers.arxiv_2408_07878.twoPortWave_witness_fin2`,
    `Papers.arxiv_2408_07878.exists_not_isPassiveOn_fin2`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq_1}`, lines 63–83):
  `Papers.arxiv_2408_07878.power`, `Papers.arxiv_2408_07878.twoPortPower`,
  `Papers.arxiv_2408_07878.IsPassiveOn`,
  `Papers.arxiv_2408_07878.IsLosslessOn`, `Papers.arxiv_2408_07878.IsStrictlyPassiveOn`,
  `Papers.arxiv_2408_07878.IsTwoPortPassiveOn`, `Papers.arxiv_2408_07878.IsTwoPortLosslessOn`.
- Section 3.2 (`\label{eq_2}`, lines 86–137):
  `Papers.arxiv_2408_07878.wavePower`, `Papers.arxiv_2408_07878.waveAlpha`,
  `Papers.arxiv_2408_07878.waveBeta`,
  `Papers.arxiv_2408_07878.operatorWaveForward`, `Papers.arxiv_2408_07878.operatorWaveInverse`,
  `Papers.arxiv_2408_07878.operatorWaveEquiv`, `Papers.arxiv_2408_07878.remoteWaveForward`,
  `Papers.arxiv_2408_07878.remoteWaveInverse`, `Papers.arxiv_2408_07878.remoteWaveEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_07878

open scoped InnerProductSpace

/-! ### 1. Power and Passivity Predicates -/

section PowerAndPassivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Instantaneous one-port power `⟪x t, y t⟫_ℝ` entering a system with input signal `x` and
output signal `y` at time `t`. -/
def power (x y : ℝ → E) (t : ℝ) : ℝ := ⟪x t, y t⟫_ℝ

/-- Definitional unfolding of `power`. -/
theorem power_def (x y : ℝ → E) (t : ℝ) : power x y t = ⟪x t, y t⟫_ℝ := rfl

@[simp, grind =] theorem power_apply (x y : ℝ → E) (t : ℝ) : power x y t = ⟪x t, y t⟫_ℝ := rfl

/-- Instantaneous two-port net power flow `⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ` entering at the
operator port `(x_o, y_o)` and leaving at the remote port `(x_r, y_r)` at time `t`. -/
def twoPortPower (x_o y_o x_r y_r : ℝ → E) (t : ℝ) : ℝ :=
  ⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ

/-- Definitional unfolding of `twoPortPower`. -/
theorem twoPortPower_def (x_o y_o x_r y_r : ℝ → E) (t : ℝ) :
    twoPortPower x_o y_o x_r y_r t = ⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ := rfl

@[simp, grind =] theorem twoPortPower_apply (x_o y_o x_r y_r : ℝ → E) (t : ℝ) :
    twoPortPower x_o y_o x_r y_r t = ⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ := rfl

/-- Two-port power flow expressed as the difference between operator-port and remote-port power. -/
theorem twoPortPower_eq_power_sub (x_o y_o x_r y_r : ℝ → E) (t : ℝ) :
    twoPortPower x_o y_o x_r y_r t = power x_o y_o t - power x_r y_r t := rfl

/-- One-port passivity on `[t₀, ∞)` with stored energy `E_stor` and dissipation rate `ζ`:
`E_stor` is bounded below on `Set.Ici t₀`, `ζ t ≥ 0` for `t ≥ t₀`, and
`dE_stor/dt = ⟪x t, y t⟫_ℝ - ζ t` within `Set.Ici t₀`. -/
def IsPassiveOn (x y : ℝ → E) (E_stor ζ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
    (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t)

/-- Definitional characterization of `IsPassiveOn`. -/
theorem isPassiveOn_def (x y : ℝ → E) (E_stor ζ : ℝ → ℝ) (t₀ : ℝ) :
    IsPassiveOn x y E_stor ζ t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t) := Iff.rfl

@[simp, grind =] theorem isPassiveOn_iff {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ} :
    IsPassiveOn x y E_stor ζ t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t) := Iff.rfl

namespace IsPassiveOn

/-- The stored energy of a passive system on `[t₀, ∞)` is bounded below on `Set.Ici t₀`. -/
theorem bddBelow {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsPassiveOn x y E_stor ζ t₀) : BddBelow (E_stor '' Set.Ici t₀) := h.1

/-- The dissipation rate of a passive system on `[t₀, ∞)` is non-negative at every `t ≥ t₀`. -/
theorem dissipation_nonneg {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsPassiveOn x y E_stor ζ t₀) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ ζ t := h.2.1 t ht

/-- Stored energy of a passive system satisfies the power-balance derivative on `Set.Ici t₀`. -/
theorem hasDerivWithinAt {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsPassiveOn x y E_stor ζ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t := h.2.2 t ht

/-- Stored energy of a passive system on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem continuousOn {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsPassiveOn x y E_stor ζ t₀) : ContinuousOn E_stor (Set.Ici t₀) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

/-- Constructs `IsPassiveOn` from a global derivative `HasDerivAt` at every `t ≥ t₀`. -/
theorem of_hasDerivAt {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (hbdd : BddBelow (E_stor '' Set.Ici t₀)) (hζ : ∀ t ≥ t₀, 0 ≤ ζ t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt E_stor (⟪x t, y t⟫_ℝ - ζ t) t) :
    IsPassiveOn x y E_stor ζ t₀ :=
  ⟨hbdd, hζ, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- Passivity on `[t₀, ∞)` restricts monotonically to `[t₁, ∞)` for any `t₁ ≥ t₀`. -/
theorem mono {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsPassiveOn x y E_stor ζ t₀) (ht : t₀ ≤ t₁) : IsPassiveOn x y E_stor ζ t₁ :=
  ⟨h.bddBelow.mono (Set.image_mono (Set.Ici_subset_Ici.mpr ht)),
    fun _ ht₁ ↦ h.dissipation_nonneg (ht.trans ht₁),
    fun _ ht₁ ↦ (h.hasDerivWithinAt (ht.trans ht₁)).mono (Set.Ici_subset_Ici.mpr ht)⟩

end IsPassiveOn

/-- One-port losslessness on `[t₀, ∞)`: passivity with zero power dissipation (`ζ = 0`). -/
def IsLosslessOn (x y : ℝ → E) (E_stor : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsPassiveOn x y E_stor 0 t₀

/-- Definitional characterization of `IsLosslessOn`. -/
theorem isLosslessOn_def (x y : ℝ → E) (E_stor : ℝ → ℝ) (t₀ : ℝ) :
    IsLosslessOn x y E_stor t₀ ↔ IsPassiveOn x y E_stor 0 t₀ := Iff.rfl

@[simp, grind =] theorem isLosslessOn_iff {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ} :
    IsLosslessOn x y E_stor t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧
        ∀ t ≥ t₀, HasDerivWithinAt E_stor ⟪x t, y t⟫_ℝ (Set.Ici t₀) t :=
  ⟨fun h ↦ ⟨h.1, fun t ht ↦ by simpa only [Pi.zero_apply, sub_zero] using h.2.2 t ht⟩,
    fun h ↦ ⟨h.1, fun _ _ ↦ le_rfl, fun t ht ↦ by
      simpa only [Pi.zero_apply, sub_zero] using h.2 t ht⟩⟩

namespace IsLosslessOn

/-- Every lossless system is passive with zero dissipation. -/
theorem isPassiveOn {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsLosslessOn x y E_stor t₀) : IsPassiveOn x y E_stor 0 t₀ := h

/-- Stored energy of a lossless system on `[t₀, ∞)` is bounded below on `Set.Ici t₀`. -/
theorem bddBelow {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsLosslessOn x y E_stor t₀) : BddBelow (E_stor '' Set.Ici t₀) := h.1

/-- Stored energy of a lossless system satisfies `dE_stor/dt = ⟪x t, y t⟫_ℝ` on `Set.Ici t₀`. -/
theorem hasDerivWithinAt {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsLosslessOn x y E_stor t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt E_stor ⟪x t, y t⟫_ℝ (Set.Ici t₀) t := by
  simpa only [Pi.zero_apply, sub_zero] using h.2.2 t ht

/-- Stored energy of a lossless system on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem continuousOn {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsLosslessOn x y E_stor t₀) : ContinuousOn E_stor (Set.Ici t₀) :=
  h.isPassiveOn.continuousOn

/-- Constructs `IsLosslessOn` from a global derivative `HasDerivAt` at every `t ≥ t₀`. -/
theorem of_hasDerivAt {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (hbdd : BddBelow (E_stor '' Set.Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivAt E_stor ⟪x t, y t⟫_ℝ t) :
    IsLosslessOn x y E_stor t₀ :=
  IsPassiveOn.of_hasDerivAt hbdd (fun _ _ ↦ le_rfl) fun t ht ↦ by
    simpa only [Pi.zero_apply, sub_zero] using hderiv t ht

/-- Losslessness on `[t₀, ∞)` restricts monotonically to `[t₁, ∞)` for any `t₁ ≥ t₀`. -/
theorem mono {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsLosslessOn x y E_stor t₀) (ht : t₀ ≤ t₁) : IsLosslessOn x y E_stor t₁ :=
  h.isPassiveOn.mono ht

end IsLosslessOn

/-- Strict one-port passivity on `[t₀, ∞)` with minimum storage threshold `E_min`:
`E_stor t ≥ E_min`, `ζ t ≥ 0`, `ζ t > 0` whenever `E_stor t > E_min`, and
`dE_stor/dt = ⟪x t, y t⟫_ℝ - ζ t` within `Set.Ici t₀`. -/
def IsStrictlyPassiveOn (x y : ℝ → E) (E_stor ζ : ℝ → ℝ) (E_min t₀ : ℝ) : Prop :=
  (∀ t ≥ t₀, E_min ≤ E_stor t) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
    (∀ t ≥ t₀, E_min < E_stor t → 0 < ζ t) ∧
    (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t)

/-- Definitional characterization of `IsStrictlyPassiveOn`. -/
theorem isStrictlyPassiveOn_def (x y : ℝ → E) (E_stor ζ : ℝ → ℝ) (E_min t₀ : ℝ) :
    IsStrictlyPassiveOn x y E_stor ζ E_min t₀ ↔
      (∀ t ≥ t₀, E_min ≤ E_stor t) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀, E_min < E_stor t → 0 < ζ t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t) := Iff.rfl

@[simp, grind =] theorem isStrictlyPassiveOn_iff {x y : ℝ → E} {E_stor ζ : ℝ → ℝ}
    {E_min t₀ : ℝ} :
    IsStrictlyPassiveOn x y E_stor ζ E_min t₀ ↔
      (∀ t ≥ t₀, E_min ≤ E_stor t) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀, E_min < E_stor t → 0 < ζ t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t) := Iff.rfl

namespace IsStrictlyPassiveOn

/-- Every strictly passive system is passive on `Set.Ici t₀`. -/
theorem isPassiveOn {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) : IsPassiveOn x y E_stor ζ t₀ :=
  ⟨⟨E_min, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h.1 t ht⟩, h.2.1, h.2.2.2⟩

/-- Stored energy of a strictly passive system stays at or above `E_min` on `Set.Ici t₀`. -/
theorem le_storage {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) {t : ℝ} (ht : t₀ ≤ t) :
    E_min ≤ E_stor t := h.1 t ht

/-- Dissipation rate of a strictly passive system is non-negative at every `t ≥ t₀`. -/
theorem dissipation_nonneg {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ ζ t := h.2.1 t ht

/-- Dissipation rate of a strictly passive system is strictly positive whenever
`E_stor t > E_min`. -/
theorem dissipation_pos {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) {t : ℝ} (ht : t₀ ≤ t)
    (hlt : E_min < E_stor t) : 0 < ζ t := h.2.2.1 t ht hlt

/-- Stored energy of a strictly passive system satisfies the power-balance derivative on
`Set.Ici t₀`. -/
theorem hasDerivWithinAt {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt E_stor (⟪x t, y t⟫_ℝ - ζ t) (Set.Ici t₀) t := h.2.2.2 t ht

/-- Stored energy of a strictly passive system on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem continuousOn {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) : ContinuousOn E_stor (Set.Ici t₀) :=
  h.isPassiveOn.continuousOn

/-- Constructs `IsStrictlyPassiveOn` from a global derivative `HasDerivAt` at every `t ≥ t₀`. -/
theorem of_hasDerivAt {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ : ℝ}
    (hmin : ∀ t ≥ t₀, E_min ≤ E_stor t) (hζ : ∀ t ≥ t₀, 0 ≤ ζ t)
    (hpos : ∀ t ≥ t₀, E_min < E_stor t → 0 < ζ t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt E_stor (⟪x t, y t⟫_ℝ - ζ t) t) :
    IsStrictlyPassiveOn x y E_stor ζ E_min t₀ :=
  ⟨hmin, hζ, hpos, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- Strict passivity on `[t₀, ∞)` restricts monotonically to `[t₁, ∞)` for any `t₁ ≥ t₀`. -/
theorem mono {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ t₁ : ℝ}
    (h : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) (ht : t₀ ≤ t₁) :
    IsStrictlyPassiveOn x y E_stor ζ E_min t₁ :=
  ⟨fun _ ht₁ ↦ h.le_storage (ht.trans ht₁),
    fun _ ht₁ ↦ h.dissipation_nonneg (ht.trans ht₁),
    fun _ ht₁ hlt ↦ h.dissipation_pos (ht.trans ht₁) hlt,
    fun _ ht₁ ↦ (h.hasDerivWithinAt (ht.trans ht₁)).mono (Set.Ici_subset_Ici.mpr ht)⟩

end IsStrictlyPassiveOn

/-- Two-port passivity on `[t₀, ∞)` with operator port `(x_o, y_o)`, remote port `(x_r, y_r)`,
stored energy `E_stor`, and dissipation rate `ζ`: `E_stor` is bounded below on `Set.Ici t₀`,
`ζ t ≥ 0` for `t ≥ t₀`, and `dE_stor/dt = twoPortPower x_o y_o x_r y_r t - ζ t` within
`Set.Ici t₀`. -/
def IsTwoPortPassiveOn (x_o y_o x_r y_r : ℝ → E) (E_stor ζ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
    (∀ t ≥ t₀, HasDerivWithinAt E_stor (twoPortPower x_o y_o x_r y_r t - ζ t) (Set.Ici t₀) t)

/-- Definitional characterization of `IsTwoPortPassiveOn`. -/
theorem isTwoPortPassiveOn_def (x_o y_o x_r y_r : ℝ → E) (E_stor ζ : ℝ → ℝ) (t₀ : ℝ) :
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀,
          HasDerivWithinAt E_stor (twoPortPower x_o y_o x_r y_r t - ζ t) (Set.Ici t₀) t) :=
  Iff.rfl

@[simp, grind =] theorem isTwoPortPassiveOn_iff {x_o y_o x_r y_r : ℝ → E}
    {E_stor ζ : ℝ → ℝ} {t₀ : ℝ} :
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 ≤ ζ t) ∧
        (∀ t ≥ t₀,
          HasDerivWithinAt E_stor (⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ - ζ t) (Set.Ici t₀) t) :=
  Iff.rfl

namespace IsTwoPortPassiveOn

/-- Stored energy of a two-port passive system on `[t₀, ∞)` is bounded below on `Set.Ici t₀`. -/
theorem bddBelow {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) : BddBelow (E_stor '' Set.Ici t₀) := h.1

/-- Dissipation rate of a two-port passive system on `[t₀, ∞)` is non-negative at every
`t ≥ t₀`. -/
theorem dissipation_nonneg {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ ζ t := h.2.1 t ht

/-- Stored energy of a two-port passive system satisfies the net-power-balance derivative on
`Set.Ici t₀`. -/
theorem hasDerivWithinAt {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt E_stor (twoPortPower x_o y_o x_r y_r t - ζ t) (Set.Ici t₀) t := h.2.2 t ht

/-- Stored energy of a two-port passive system on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem continuousOn {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) : ContinuousOn E_stor (Set.Ici t₀) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

/-- Constructs `IsTwoPortPassiveOn` from a global derivative `HasDerivAt` at every `t ≥ t₀`. -/
theorem of_hasDerivAt {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (hbdd : BddBelow (E_stor '' Set.Ici t₀)) (hζ : ∀ t ≥ t₀, 0 ≤ ζ t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt E_stor (twoPortPower x_o y_o x_r y_r t - ζ t) t) :
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀ :=
  ⟨hbdd, hζ, fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- Two-port passivity on `[t₀, ∞)` restricts monotonically to `[t₁, ∞)` for any `t₁ ≥ t₀`. -/
theorem mono {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) (ht : t₀ ≤ t₁) :
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₁ :=
  ⟨h.bddBelow.mono (Set.image_mono (Set.Ici_subset_Ici.mpr ht)),
    fun _ ht₁ ↦ h.dissipation_nonneg (ht.trans ht₁),
    fun _ ht₁ ↦ (h.hasDerivWithinAt (ht.trans ht₁)).mono (Set.Ici_subset_Ici.mpr ht)⟩

end IsTwoPortPassiveOn

/-- Two-port losslessness on `[t₀, ∞)`: two-port passivity with zero dissipation (`ζ = 0`). -/
def IsTwoPortLosslessOn (x_o y_o x_r y_r : ℝ → E) (E_stor : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsTwoPortPassiveOn x_o y_o x_r y_r E_stor 0 t₀

/-- Definitional characterization of `IsTwoPortLosslessOn`. -/
theorem isTwoPortLosslessOn_def (x_o y_o x_r y_r : ℝ → E) (E_stor : ℝ → ℝ) (t₀ : ℝ) :
    IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀ ↔
      IsTwoPortPassiveOn x_o y_o x_r y_r E_stor 0 t₀ := Iff.rfl

@[simp, grind =] theorem isTwoPortLosslessOn_iff {x_o y_o x_r y_r : ℝ → E}
    {E_stor : ℝ → ℝ} {t₀ : ℝ} :
    IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀ ↔
      BddBelow (E_stor '' Set.Ici t₀) ∧
        ∀ t ≥ t₀,
          HasDerivWithinAt E_stor (⟪x_o t, y_o t⟫_ℝ - ⟪x_r t, y_r t⟫_ℝ) (Set.Ici t₀) t :=
  ⟨fun h ↦ ⟨h.1, fun t ht ↦ by
      simpa only [Pi.zero_apply, sub_zero, twoPortPower_apply] using h.2.2 t ht⟩,
    fun h ↦ ⟨h.1, fun _ _ ↦ le_rfl, fun t ht ↦ by
      simpa only [Pi.zero_apply, sub_zero, twoPortPower_apply] using h.2 t ht⟩⟩

namespace IsTwoPortLosslessOn

/-- Every two-port lossless system is two-port passive with zero dissipation. -/
theorem isTwoPortPassiveOn {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀) :
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor 0 t₀ := h

/-- Stored energy of a two-port lossless system on `[t₀, ∞)` is bounded below on `Set.Ici t₀`. -/
theorem bddBelow {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀) : BddBelow (E_stor '' Set.Ici t₀) := h.1

/-- Stored energy of a two-port lossless system satisfies `dE_stor/dt = twoPortPower` on
`Set.Ici t₀`. -/
theorem hasDerivWithinAt {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt E_stor (twoPortPower x_o y_o x_r y_r t) (Set.Ici t₀) t := by
  simpa only [Pi.zero_apply, sub_zero] using h.2.2 t ht

/-- Stored energy of a two-port lossless system on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem continuousOn {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (h : IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀) : ContinuousOn E_stor (Set.Ici t₀) :=
  h.isTwoPortPassiveOn.continuousOn

/-- Constructs `IsTwoPortLosslessOn` from a global derivative `HasDerivAt` at every `t ≥ t₀`. -/
theorem of_hasDerivAt {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ : ℝ}
    (hbdd : BddBelow (E_stor '' Set.Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivAt E_stor (twoPortPower x_o y_o x_r y_r t) t) :
    IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀ :=
  IsTwoPortPassiveOn.of_hasDerivAt hbdd (fun _ _ ↦ le_rfl) fun t ht ↦ by
    simpa only [Pi.zero_apply, sub_zero] using hderiv t ht

/-- Two-port losslessness on `[t₀, ∞)` restricts monotonically to `[t₁, ∞)` for any `t₁ ≥ t₀`. -/
theorem mono {x_o y_o x_r y_r : ℝ → E} {E_stor : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₀) (ht : t₀ ≤ t₁) :
    IsTwoPortLosslessOn x_o y_o x_r y_r E_stor t₁ :=
  h.isTwoPortPassiveOn.mono ht

end IsTwoPortLosslessOn

end PowerAndPassivity

/-! ### 2. Wave Impedance Parameters and Scattering Transforms -/

section WaveParameters

/-- Wave scattering scaling coefficient `α = 1 / √(2 b)` for characteristic wave impedance `b`
(meaningful for `0 < b`). -/
noncomputable def waveAlpha (b : ℝ) : ℝ := 1 / Real.sqrt (2 * b)

/-- Definitional unfolding of `waveAlpha`. -/
theorem waveAlpha_def (b : ℝ) : waveAlpha b = 1 / Real.sqrt (2 * b) := rfl

/-- Wave scattering scaling coefficient `β = √(b / 2)` for characteristic wave impedance `b`
(meaningful for `0 < b`). -/
noncomputable def waveBeta (b : ℝ) : ℝ := Real.sqrt (b / 2)

/-- Definitional unfolding of `waveBeta`. -/
theorem waveBeta_def (b : ℝ) : waveBeta b = Real.sqrt (b / 2) := rfl

/-- Strict positivity of `waveAlpha b` whenever `0 < b`. -/
theorem waveAlpha_pos {b : ℝ} (hb : 0 < b) : 0 < waveAlpha b :=
  div_pos one_pos (Real.sqrt_pos.mpr (by positivity))

/-- Strict positivity of `waveBeta b` whenever `0 < b`. -/
theorem waveBeta_pos {b : ℝ} (hb : 0 < b) : 0 < waveBeta b :=
  Real.sqrt_pos.mpr (by positivity)

/-- Non-vanishing of `waveAlpha b` whenever `0 < b`. -/
theorem waveAlpha_ne_zero {b : ℝ} (hb : 0 < b) : waveAlpha b ≠ 0 :=
  (waveAlpha_pos hb).ne'

/-- Non-vanishing of `waveBeta b` whenever `0 < b`. -/
theorem waveBeta_ne_zero {b : ℝ} (hb : 0 < b) : waveBeta b ≠ 0 :=
  (waveBeta_pos hb).ne'

/-- Square of `waveAlpha b` equals `1 / (2 * b)` whenever `0 < b`. -/
theorem waveAlpha_sq {b : ℝ} (hb : 0 < b) : waveAlpha b ^ 2 = 1 / (2 * b) := by
  rw [waveAlpha_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- Square of `waveBeta b` equals `b / 2` whenever `0 < b`. -/
theorem waveBeta_sq {b : ℝ} (hb : 0 < b) : waveBeta b ^ 2 = b / 2 := by
  rw [waveBeta_def, Real.sq_sqrt (by positivity)]

/-- Fundamental wave-scattering normalization `2 * waveAlpha b * waveBeta b = 1` for `0 < b`. -/
theorem two_mul_waveAlpha_mul_waveBeta {b : ℝ} (hb : 0 < b) :
    2 * waveAlpha b * waveBeta b = 1 := by
  have hnonneg : 0 ≤ 2 * waveAlpha b * waveBeta b :=
    mul_nonneg (mul_nonneg zero_le_two (waveAlpha_pos hb).le) (waveBeta_pos hb).le
  have hsq : (2 * waveAlpha b * waveBeta b) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, waveAlpha_sq hb, waveBeta_sq hb]
    field_simp
  nlinarith

/-- Product `waveAlpha b * waveBeta b = 1 / 2` for `0 < b`. -/
theorem waveAlpha_mul_waveBeta {b : ℝ} (hb : 0 < b) : waveAlpha b * waveBeta b = 1 / 2 := by
  linarith [two_mul_waveAlpha_mul_waveBeta hb]

/-- Impedance ratio `waveBeta b / waveAlpha b = b` for `0 < b`. -/
theorem waveBeta_div_waveAlpha {b : ℝ} (hb : 0 < b) : waveBeta b / waveAlpha b = b := by
  rw [waveBeta_def, waveAlpha_def, div_div_eq_mul_div, div_one, ← Real.sqrt_mul (by positivity)]
  have hmul : b / 2 * (2 * b) = b * b := by ring
  rw [hmul, Real.sqrt_mul_self hb.le]

end WaveParameters

section WaveTransforms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Operator-end forward wave scattering map `(x_o, y_o) ↦ (β x_o + α y_o, -β x_o + α y_o)`. -/
noncomputable def operatorWaveForward (b : ℝ) : (E × E) →ₗ[ℝ] (E × E) where
  toFun p := (waveBeta b • p.1 + waveAlpha b • p.2, -(waveBeta b • p.1) + waveAlpha b • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> simp only [smul_add, smul_neg, smul_smul, mul_comm c]

/-- Definitional unfolding of `operatorWaveForward`. -/
theorem operatorWaveForward_def (b : ℝ) (p : E × E) :
    operatorWaveForward b p =
      (waveBeta b • p.1 + waveAlpha b • p.2, -(waveBeta b • p.1) + waveAlpha b • p.2) := rfl

@[simp, grind =] theorem operatorWaveForward_apply (b : ℝ) (p : E × E) :
    operatorWaveForward b p =
      (waveBeta b • p.1 + waveAlpha b • p.2, -(waveBeta b • p.1) + waveAlpha b • p.2) := rfl

/-- Operator-end inverse wave scattering map `(u_o, v_o) ↦ (α u_o - α v_o, β u_o + β v_o)`. -/
noncomputable def operatorWaveInverse (b : ℝ) : (E × E) →ₗ[ℝ] (E × E) where
  toFun p := (waveAlpha b • p.1 - waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> simp only [smul_sub, smul_add, smul_smul, mul_comm c]

/-- Definitional unfolding of `operatorWaveInverse`. -/
theorem operatorWaveInverse_def (b : ℝ) (p : E × E) :
    operatorWaveInverse b p =
      (waveAlpha b • p.1 - waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

@[simp, grind =] theorem operatorWaveInverse_apply (b : ℝ) (p : E × E) :
    operatorWaveInverse b p =
      (waveAlpha b • p.1 - waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

/-- `operatorWaveInverse b` is a left inverse to `operatorWaveForward b` when `0 < b`. -/
theorem operatorWaveInverse_comp_operatorWaveForward {b : ℝ} (hb : 0 < b) :
    (operatorWaveInverse b).comp (operatorWaveForward b : (E × E) →ₗ[ℝ] (E × E)) =
      LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, operatorWaveForward_apply,
      operatorWaveInverse_apply, smul_add, smul_neg, smul_smul]
    calc
      (waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveAlpha b) • p.2 -
          (-((waveAlpha b * waveBeta b) • p.1) + (waveAlpha b * waveAlpha b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.1 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.1 := by ring_nf
      _ = p.1 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, operatorWaveForward_apply,
      operatorWaveInverse_apply, smul_add, smul_neg, smul_smul]
    calc
      (waveBeta b * waveBeta b) • p.1 + (waveBeta b * waveAlpha b) • p.2 +
          (-((waveBeta b * waveBeta b) • p.1) + (waveBeta b * waveAlpha b) • p.2)
          = (waveBeta b * waveAlpha b + waveBeta b * waveAlpha b) • p.2 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.2 := by ring_nf
      _ = p.2 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]

/-- `operatorWaveInverse b` is a right inverse to `operatorWaveForward b` when `0 < b`. -/
theorem operatorWaveForward_comp_operatorWaveInverse {b : ℝ} (hb : 0 < b) :
    (operatorWaveForward b).comp (operatorWaveInverse b : (E × E) →ₗ[ℝ] (E × E)) =
      LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, operatorWaveForward_apply,
      operatorWaveInverse_apply, smul_sub, smul_add, smul_smul,
      mul_comm (waveBeta b) (waveAlpha b)]
    calc
      (waveAlpha b * waveBeta b) • p.1 - (waveAlpha b * waveBeta b) • p.2 +
          ((waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveBeta b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.1 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.1 := by ring_nf
      _ = p.1 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, operatorWaveForward_apply,
      operatorWaveInverse_apply, smul_sub, smul_add, smul_smul,
      mul_comm (waveBeta b) (waveAlpha b)]
    calc
      -((waveAlpha b * waveBeta b) • p.1 - (waveAlpha b * waveBeta b) • p.2) +
          ((waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveBeta b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.2 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.2 := by ring_nf
      _ = p.2 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]

/-- Pointwise left-inverse identity `operatorWaveInverse b (operatorWaveForward b p) = p` for
`0 < b`. -/
theorem operatorWaveInverse_operatorWaveForward {b : ℝ} (hb : 0 < b) (p : E × E) :
    operatorWaveInverse b (operatorWaveForward b p) = p :=
  LinearMap.congr_fun (operatorWaveInverse_comp_operatorWaveForward hb) p

/-- Pointwise right-inverse identity `operatorWaveForward b (operatorWaveInverse b p) = p` for
`0 < b`. -/
theorem operatorWaveForward_operatorWaveInverse {b : ℝ} (hb : 0 < b) (p : E × E) :
    operatorWaveForward b (operatorWaveInverse b p) = p :=
  LinearMap.congr_fun (operatorWaveForward_comp_operatorWaveInverse hb) p

/-- Operator-end wave scattering linear equivalence `(x_o, y_o) ≃ₗ[ℝ] (u_o, v_o)` for `0 < b`. -/
noncomputable def operatorWaveEquiv {b : ℝ} (hb : 0 < b) : (E × E) ≃ₗ[ℝ] (E × E) :=
  LinearEquiv.ofLinearMap (operatorWaveForward b) (operatorWaveInverse b)
    (operatorWaveForward_comp_operatorWaveInverse hb)
    (operatorWaveInverse_comp_operatorWaveForward hb)

/-- The underlying linear map of `operatorWaveEquiv hb` is `operatorWaveForward b`. -/
theorem operatorWaveEquiv_toLinearMap {b : ℝ} (hb : 0 < b) :
    (operatorWaveEquiv (E := E) hb).toLinearMap = operatorWaveForward b := rfl

/-- The underlying linear map of `(operatorWaveEquiv hb).symm` is `operatorWaveInverse b`. -/
theorem operatorWaveEquiv_symm_toLinearMap {b : ℝ} (hb : 0 < b) :
    (operatorWaveEquiv (E := E) hb).symm.toLinearMap = operatorWaveInverse b := rfl

@[simp, grind =] theorem operatorWaveEquiv_apply {b : ℝ} (hb : 0 < b) (p : E × E) :
    operatorWaveEquiv hb p =
      (waveBeta b • p.1 + waveAlpha b • p.2, -(waveBeta b • p.1) + waveAlpha b • p.2) := rfl

@[simp, grind =] theorem operatorWaveEquiv_symm_apply {b : ℝ} (hb : 0 < b) (p : E × E) :
    (operatorWaveEquiv hb).symm p =
      (waveAlpha b • p.1 - waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

/-- Remote-end forward wave scattering map `(x_r, y_r) ↦ (-β x_r + α y_r, β x_r + α y_r)`. -/
noncomputable def remoteWaveForward (b : ℝ) : (E × E) →ₗ[ℝ] (E × E) where
  toFun p := (-(waveBeta b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveAlpha b • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> simp only [smul_add, smul_neg, smul_smul, mul_comm c]

/-- Definitional unfolding of `remoteWaveForward`. -/
theorem remoteWaveForward_def (b : ℝ) (p : E × E) :
    remoteWaveForward b p =
      (-(waveBeta b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveAlpha b • p.2) := rfl

@[simp, grind =] theorem remoteWaveForward_apply (b : ℝ) (p : E × E) :
    remoteWaveForward b p =
      (-(waveBeta b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveAlpha b • p.2) := rfl

/-- Remote-end inverse wave scattering map `(u_r, v_r) ↦ (-α u_r + α v_r, β u_r + β v_r)`. -/
noncomputable def remoteWaveInverse (b : ℝ) : (E × E) →ₗ[ℝ] (E × E) where
  toFun p := (-(waveAlpha b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> simp only [smul_add, smul_neg, smul_smul, mul_comm c]

/-- Definitional unfolding of `remoteWaveInverse`. -/
theorem remoteWaveInverse_def (b : ℝ) (p : E × E) :
    remoteWaveInverse b p =
      (-(waveAlpha b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

@[simp, grind =] theorem remoteWaveInverse_apply (b : ℝ) (p : E × E) :
    remoteWaveInverse b p =
      (-(waveAlpha b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

/-- `remoteWaveInverse b` is a left inverse to `remoteWaveForward b` when `0 < b`. -/
theorem remoteWaveInverse_comp_remoteWaveForward {b : ℝ} (hb : 0 < b) :
    (remoteWaveInverse b).comp (remoteWaveForward b : (E × E) →ₗ[ℝ] (E × E)) = LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, remoteWaveForward_apply,
      remoteWaveInverse_apply, smul_add, smul_neg, smul_smul]
    calc
      -(-((waveAlpha b * waveBeta b) • p.1) + (waveAlpha b * waveAlpha b) • p.2) +
          ((waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveAlpha b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.1 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.1 := by ring_nf
      _ = p.1 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, remoteWaveForward_apply,
      remoteWaveInverse_apply, smul_add, smul_neg, smul_smul]
    calc
      (-((waveBeta b * waveBeta b) • p.1) + (waveBeta b * waveAlpha b) • p.2) +
          ((waveBeta b * waveBeta b) • p.1 + (waveBeta b * waveAlpha b) • p.2)
          = (waveBeta b * waveAlpha b + waveBeta b * waveAlpha b) • p.2 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.2 := by ring_nf
      _ = p.2 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]

/-- `remoteWaveInverse b` is a right inverse to `remoteWaveForward b` when `0 < b`. -/
theorem remoteWaveForward_comp_remoteWaveInverse {b : ℝ} (hb : 0 < b) :
    (remoteWaveForward b).comp (remoteWaveInverse b : (E × E) →ₗ[ℝ] (E × E)) = LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, remoteWaveForward_apply,
      remoteWaveInverse_apply, smul_add, smul_neg, smul_smul,
      mul_comm (waveBeta b) (waveAlpha b)]
    calc
      -(-((waveAlpha b * waveBeta b) • p.1) + (waveAlpha b * waveBeta b) • p.2) +
          ((waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveBeta b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.1 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.1 := by ring_nf
      _ = p.1 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, remoteWaveForward_apply,
      remoteWaveInverse_apply, smul_add, smul_neg, smul_smul,
      mul_comm (waveBeta b) (waveAlpha b)]
    calc
      (-((waveAlpha b * waveBeta b) • p.1) + (waveAlpha b * waveBeta b) • p.2) +
          ((waveAlpha b * waveBeta b) • p.1 + (waveAlpha b * waveBeta b) • p.2)
          = (waveAlpha b * waveBeta b + waveAlpha b * waveBeta b) • p.2 := by
            rw [add_smul]; abel
      _ = (2 * waveAlpha b * waveBeta b) • p.2 := by ring_nf
      _ = p.2 := by rw [two_mul_waveAlpha_mul_waveBeta hb, one_smul]

/-- Pointwise left-inverse identity `remoteWaveInverse b (remoteWaveForward b p) = p` for
`0 < b`. -/
theorem remoteWaveInverse_remoteWaveForward {b : ℝ} (hb : 0 < b) (p : E × E) :
    remoteWaveInverse b (remoteWaveForward b p) = p :=
  LinearMap.congr_fun (remoteWaveInverse_comp_remoteWaveForward hb) p

/-- Pointwise right-inverse identity `remoteWaveForward b (remoteWaveInverse b p) = p` for
`0 < b`. -/
theorem remoteWaveForward_remoteWaveInverse {b : ℝ} (hb : 0 < b) (p : E × E) :
    remoteWaveForward b (remoteWaveInverse b p) = p :=
  LinearMap.congr_fun (remoteWaveForward_comp_remoteWaveInverse hb) p

/-- Remote-end wave scattering linear equivalence `(x_r, y_r) ≃ₗ[ℝ] (u_r, v_r)` for `0 < b`. -/
noncomputable def remoteWaveEquiv {b : ℝ} (hb : 0 < b) : (E × E) ≃ₗ[ℝ] (E × E) :=
  LinearEquiv.ofLinearMap (remoteWaveForward b) (remoteWaveInverse b)
    (remoteWaveForward_comp_remoteWaveInverse hb)
    (remoteWaveInverse_comp_remoteWaveForward hb)

/-- The underlying linear map of `remoteWaveEquiv hb` is `remoteWaveForward b`. -/
theorem remoteWaveEquiv_toLinearMap {b : ℝ} (hb : 0 < b) :
    (remoteWaveEquiv (E := E) hb).toLinearMap = remoteWaveForward b := rfl

/-- The underlying linear map of `(remoteWaveEquiv hb).symm` is `remoteWaveInverse b`. -/
theorem remoteWaveEquiv_symm_toLinearMap {b : ℝ} (hb : 0 < b) :
    (remoteWaveEquiv (E := E) hb).symm.toLinearMap = remoteWaveInverse b := rfl

@[simp, grind =] theorem remoteWaveEquiv_apply {b : ℝ} (hb : 0 < b) (p : E × E) :
    remoteWaveEquiv hb p =
      (-(waveBeta b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveAlpha b • p.2) := rfl

@[simp, grind =] theorem remoteWaveEquiv_symm_apply {b : ℝ} (hb : 0 < b) (p : E × E) :
    (remoteWaveEquiv hb).symm p =
      (-(waveAlpha b • p.1) + waveAlpha b • p.2, waveBeta b • p.1 + waveBeta b • p.2) := rfl

end WaveTransforms

section WavePower

variable {E : Type*} [NormedAddCommGroup E]

/-- Instantaneous two-port wave power flow
`(1 / 2) * (‖u_o t‖² - ‖v_o t‖² + ‖u_r t‖² - ‖v_r t‖²)` in terms of incoming waves `u_o, u_r`
and outgoing waves `v_o, v_r`. -/
noncomputable def wavePower (u_o v_o u_r v_r : ℝ → E) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (‖u_o t‖ ^ 2 - ‖v_o t‖ ^ 2 + ‖u_r t‖ ^ 2 - ‖v_r t‖ ^ 2)

/-- Definitional unfolding of `wavePower`. -/
theorem wavePower_def (u_o v_o u_r v_r : ℝ → E) (t : ℝ) :
    wavePower u_o v_o u_r v_r t =
      (1 / 2 : ℝ) * (‖u_o t‖ ^ 2 - ‖v_o t‖ ^ 2 + ‖u_r t‖ ^ 2 - ‖v_r t‖ ^ 2) := rfl

@[simp, grind =] theorem wavePower_apply (u_o v_o u_r v_r : ℝ → E) (t : ℝ) :
    wavePower u_o v_o u_r v_r t =
      (1 / 2 : ℝ) * (‖u_o t‖ ^ 2 - ‖v_o t‖ ^ 2 + ‖u_r t‖ ^ 2 - ‖v_r t‖ ^ 2) := rfl

end WavePower

/-! ### 3. Concrete Non-Degenerate Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma hasDerivAt_exp_neg_two_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (-2 * s)) (-2 * c * Real.exp (-2 * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
    hlin.exp
  convert hexp.const_mul c using 1
  ring

private lemma exp_neg_sq (t : ℝ) : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Concrete non-degenerate strict passivity witness on `EuclideanSpace ℝ (Fin 2)`:
`x t = y t = exp (-t) • !₂[3, 4]`, `E_stor t = (1 / 2) * ‖x t‖²`, and `ζ t = 2 * ‖x t‖²`
satisfy `IsStrictlyPassiveOn x y E_stor ζ 0 0` and `IsPassiveOn x y E_stor ζ 0` with strictly
positive stored energy, dissipation, and instantaneous power at `t = 0`. -/
theorem strictlyPassive_witness_fin2 :
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • v₀
    let E_stor : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x t‖ ^ 2
    let ζ : ℝ → ℝ := fun t ↦ 2 * ‖x t‖ ^ 2
    IsStrictlyPassiveOn x x E_stor ζ 0 0 ∧ IsPassiveOn x x E_stor ζ 0 ∧
      0 < E_stor 0 ∧ 0 < ζ 0 ∧ 0 < power x x 0 := by
  intro v₀ x E_stor ζ
  have hv₀_sq : ‖v₀‖ ^ 2 = 25 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v₀]
    norm_num
  have hx_sq : ∀ t : ℝ, ‖x t‖ ^ 2 = 25 * Real.exp (-2 * t) := fun t ↦ by
    simp only [x, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, exp_neg_sq,
      hv₀_sq]
    ring
  have hE_eq : E_stor = fun t : ℝ ↦ (25 / 2 : ℝ) * Real.exp (-2 * t) := by
    funext t
    simp only [E_stor, hx_sq]
    ring
  have hstrict : IsStrictlyPassiveOn x x E_stor ζ 0 0 := by
    refine IsStrictlyPassiveOn.of_hasDerivAt
      (fun t _ ↦ by positivity) (fun t _ ↦ by positivity) ?_ ?_
    · intro t _ _
      simp only [ζ, hx_sq]
      positivity
    · intro t _
      rw [hE_eq]
      have hderiv := hasDerivAt_exp_neg_two_mul (25 / 2 : ℝ) t
      convert hderiv using 1
      simp only [real_inner_self_eq_norm_sq, ζ, hx_sq]
      ring
  refine ⟨hstrict, hstrict.isPassiveOn, ?_, ?_, ?_⟩
  · simp [E_stor, hx_sq]
  · simp [ζ, hx_sq]
  · simp [power_apply, hx_sq]

/-- Concrete non-degenerate two-port passivity and wave-scattering witness on
`EuclideanSpace ℝ (Fin 2)` with characteristic impedance `b = 15 / 2` (`7.5`):
the operator and remote scattering equivalences `operatorWaveEquiv` and `remoteWaveEquiv` invert
exactly, preserve the positive net power flow `twoPortPower = wavePower`, yield nonzero wave
components, and satisfy `IsTwoPortPassiveOn` with nonzero dissipation `ζ`. -/
theorem twoPortWave_witness_fin2 :
    let b : ℝ := 15 / 2
    let hb : 0 < b := by norm_num
    let x_o : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • !₂[1, 2]
    let y_o : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • !₂[7, 4]
    let x_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • !₂[2, -1]
    let y_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • !₂[3, 4]
    let u_o : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (operatorWaveEquiv hb (x_o t, y_o t)).1
    let v_o : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (operatorWaveEquiv hb (x_o t, y_o t)).2
    let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (remoteWaveEquiv hb (x_r t, y_r t)).1
    let v_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (remoteWaveEquiv hb (x_r t, y_r t)).2
    let E_stor : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x_o t‖ ^ 2
    let ζ : ℝ → ℝ := fun t ↦ 18 * Real.exp (-2 * t)
    IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ 0 ∧
      (∀ t : ℝ, (operatorWaveEquiv hb).symm (u_o t, v_o t) = (x_o t, y_o t)) ∧
      (∀ t : ℝ, (remoteWaveEquiv hb).symm (u_r t, v_r t) = (x_r t, y_r t)) ∧
      (∀ t : ℝ, twoPortPower x_o y_o x_r y_r t = wavePower u_o v_o u_r v_r t) ∧
      twoPortPower x_o y_o x_r y_r 0 = 13 ∧
      u_o 0 ≠ 0 ∧ v_o 0 ≠ 0 ∧ u_r 0 ≠ 0 ∧ v_r 0 ≠ 0 := by
  intro b hb x_o y_o x_r y_r u_o v_o u_r v_r E_stor ζ
  have hinner_o : ∀ t : ℝ, ⟪x_o t, y_o t⟫_ℝ = 15 * Real.exp (-2 * t) := fun t ↦ by
    simp only [x_o, y_o, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      Real.exp (-t) * 7 * (Real.exp (-t) * 1) + Real.exp (-t) * 4 * (Real.exp (-t) * 2)
          = 15 * (Real.exp (-t) * Real.exp (-t)) := by ring
      _ = 15 * Real.exp (-2 * t) := by rw [← sq, exp_neg_sq]
  have hinner_r : ∀ t : ℝ, ⟪x_r t, y_r t⟫_ℝ = 2 * Real.exp (-2 * t) := fun t ↦ by
    simp only [x_r, y_r, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      Real.exp (-t) * 3 * (Real.exp (-t) * 2) + Real.exp (-t) * 4 * (Real.exp (-t) * -1)
          = 2 * (Real.exp (-t) * Real.exp (-t)) := by ring
      _ = 2 * Real.exp (-2 * t) := by rw [← sq, exp_neg_sq]
  have hpow : ∀ t : ℝ, twoPortPower x_o y_o x_r y_r t = 13 * Real.exp (-2 * t) := fun t ↦ by
    rw [twoPortPower_apply, hinner_o t, hinner_r t]
    ring
  have hx_o_sq : ∀ t : ℝ, ‖x_o t‖ ^ 2 = 5 * Real.exp (-2 * t) := fun t ↦ by
    have hv : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
      norm_num
    simp only [x_o, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, exp_neg_sq, hv]
    ring
  have hE_eq : E_stor = fun t : ℝ ↦ (5 / 2 : ℝ) * Real.exp (-2 * t) := by
    funext t
    simp only [E_stor, hx_o_sq]
    ring
  have hpassive : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ 0 := by
    refine IsTwoPortPassiveOn.of_hasDerivAt
      ⟨0, fun _ ⟨t, _, hEq⟩ ↦ hEq ▸ by positivity⟩
      (fun t _ ↦ by positivity) ?_
    intro t _
    rw [hE_eq]
    have hderiv := hasDerivAt_exp_neg_two_mul (5 / 2 : ℝ) t
    convert hderiv using 1
    rw [hpow t]
    simp only [ζ]
    ring
  have hwave : ∀ t : ℝ, wavePower u_o v_o u_r v_r t = 13 * Real.exp (-2 * t) := by
    intro t
    have hαβ := two_mul_waveAlpha_mul_waveBeta hb
    have huo : ‖u_o t‖ ^ 2 - ‖v_o t‖ ^ 2 = 2 * ⟪x_o t, y_o t⟫_ℝ := by
      have hv_eq : v_o t = waveAlpha b • y_o t - waveBeta b • x_o t := by
        simp only [v_o, operatorWaveEquiv_apply, sub_eq_neg_add]
      have h1 : ⟪waveBeta b • x_o t, waveAlpha b • y_o t⟫_ℝ =
          (waveAlpha b * waveBeta b) * ⟪x_o t, y_o t⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      have h2 : ⟪waveAlpha b • y_o t, waveBeta b • x_o t⟫_ℝ =
          (waveAlpha b * waveBeta b) * ⟪x_o t, y_o t⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
        ring
      rw [show u_o t = waveBeta b • x_o t + waveAlpha b • y_o t from rfl, hv_eq,
        norm_add_sq_real, norm_sub_sq_real, h1, h2]
      calc
        (‖waveBeta b • x_o t‖ ^ 2 + 2 * (waveAlpha b * waveBeta b * ⟪x_o t, y_o t⟫_ℝ) +
            ‖waveAlpha b • y_o t‖ ^ 2) -
          (‖waveAlpha b • y_o t‖ ^ 2 - 2 * (waveAlpha b * waveBeta b * ⟪x_o t, y_o t⟫_ℝ) +
            ‖waveBeta b • x_o t‖ ^ 2)
            = 2 * (2 * waveAlpha b * waveBeta b) * ⟪x_o t, y_o t⟫_ℝ := by ring
        _ = 2 * ⟪x_o t, y_o t⟫_ℝ := by rw [hαβ, mul_one]
    have hur : ‖u_r t‖ ^ 2 - ‖v_r t‖ ^ 2 = -(2 * ⟪x_r t, y_r t⟫_ℝ) := by
      have hu_eq : u_r t = waveAlpha b • y_r t - waveBeta b • x_r t := by
        simp only [u_r, remoteWaveEquiv_apply, sub_eq_neg_add]
      have h1 : ⟪waveAlpha b • y_r t, waveBeta b • x_r t⟫_ℝ =
          (waveAlpha b * waveBeta b) * ⟪x_r t, y_r t⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
        ring
      have h2 : ⟪waveBeta b • x_r t, waveAlpha b • y_r t⟫_ℝ =
          (waveAlpha b * waveBeta b) * ⟪x_r t, y_r t⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hu_eq, show v_r t = waveBeta b • x_r t + waveAlpha b • y_r t from rfl,
        norm_sub_sq_real, norm_add_sq_real, h1, h2]
      calc
        (‖waveAlpha b • y_r t‖ ^ 2 - 2 * (waveAlpha b * waveBeta b * ⟪x_r t, y_r t⟫_ℝ) +
            ‖waveBeta b • x_r t‖ ^ 2) -
          (‖waveBeta b • x_r t‖ ^ 2 + 2 * (waveAlpha b * waveBeta b * ⟪x_r t, y_r t⟫_ℝ) +
            ‖waveAlpha b • y_r t‖ ^ 2)
            = -(2 * (2 * waveAlpha b * waveBeta b) * ⟪x_r t, y_r t⟫_ℝ) := by ring
        _ = -(2 * ⟪x_r t, y_r t⟫_ℝ) := by rw [hαβ, mul_one]
    rw [wavePower_apply]
    have hsum : ‖u_o t‖ ^ 2 - ‖v_o t‖ ^ 2 + ‖u_r t‖ ^ 2 - ‖v_r t‖ ^ 2 =
        2 * ⟪x_o t, y_o t⟫_ℝ - 2 * ⟪x_r t, y_r t⟫_ℝ := by
      linarith [huo, hur]
    rw [hsum, hinner_o t, hinner_r t]
    ring
  refine ⟨hpassive, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (operatorWaveEquiv hb).symm_apply_apply (x_o t, y_o t)
  · intro t
    exact (remoteWaveEquiv hb).symm_apply_apply (x_r t, y_r t)
  · intro t
    rw [hpow t, hwave t]
  · simpa using hpow 0
  · intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [u_o, operatorWaveEquiv_apply, x_o, y_o, neg_zero, Real.exp_zero, one_smul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero] at h1
    have hpos : 0 < waveBeta b * 1 + waveAlpha b * 7 := by
      have ha := waveAlpha_pos hb
      have hbt := waveBeta_pos hb
      linarith
    linarith
  · intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp only [v_o, operatorWaveEquiv_apply, x_o, y_o, neg_zero, Real.exp_zero, one_smul,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hdiv := waveBeta_div_waveAlpha hb
    have ha := (waveAlpha_pos hb).ne'
    have hlin : -(waveBeta b * 2) + waveAlpha b * 4 = 0 := by linarith
    have hratio : waveBeta b / waveAlpha b = 2 := by
      field_simp [ha]
      linarith
    rw [hdiv] at hratio
    norm_num [b] at hratio
  · intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [u_r, remoteWaveEquiv_apply, x_r, y_r, neg_zero, Real.exp_zero, one_smul,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero] at h1
    have hdiv := waveBeta_div_waveAlpha hb
    have ha := (waveAlpha_pos hb).ne'
    have hlin : -(waveBeta b * 2) + waveAlpha b * 3 = 0 := by linarith
    have hratio : waveBeta b / waveAlpha b = 3 / 2 := by
      field_simp [ha]
      linarith
    rw [hdiv] at hratio
    norm_num [b] at hratio
  · intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp only [v_r, remoteWaveEquiv_apply, x_r, y_r, neg_zero, Real.exp_zero, one_smul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero] at h1
    have hpos : 0 < waveBeta b * 2 + waveAlpha b * 3 := by
      have ha := waveAlpha_pos hb
      have hbt := waveBeta_pos hb
      linarith
    linarith

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: a constant energy storage `E_stor = 0`
with strictly positive power injection `x t = y t = !₂[1, 0]` and zero dissipation is not
passive on `[0, ∞)`. -/
theorem exists_not_isPassiveOn_fin2 :
    ∃ (x y : ℝ → EuclideanSpace ℝ (Fin 2)) (E_stor ζ : ℝ → ℝ),
      ¬ IsPassiveOn x y E_stor ζ 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  refine ⟨fun _ ↦ e, fun _ ↦ e, fun _ ↦ 0, fun _ ↦ 0, fun hp ↦ ?_⟩
  have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (⟪e, e⟫_ℝ - 0) (Set.Ici 0) 1 :=
    hp.hasDerivWithinAt zero_le_one
  have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Ici 0) 1 :=
    hasDerivWithinAt_const 1 (Set.Ici 0) 0
  have hunique : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 1 :=
    uniqueDiffOn_Ici 0 1 zero_le_one
  have heq : ⟪e, e⟫_ℝ - 0 = 0 :=
    (hd.derivWithin hunique).symm.trans (hd0.derivWithin hunique)
  have h1 : ⟪e, e⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e]
  linarith

end Witnesses

end Papers.arxiv_2408_07878
