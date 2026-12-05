module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Michael Herty, Alexander
   Kurganov, "Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
   Schemes", arXiv:2405.01929, https://arxiv.org/abs/2405.01929. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01929.FluxGlobalization
public import Papers.arxiv_2405_01929.ShallowWaterEigensystem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Concrete 1-D and 2-D Thermal Rotating Shallow Water LCD-PCCU Schemes and Benchmarks

Under standard Lean axioms, this module combines the local characteristic decomposition
central-upwind flux machinery (`CharacteristicDecomposition`), path-conservative flux globalization
(`FluxGlobalization`), and thermal rotating shallow water / Ripa eigensystems
(`ShallowWaterEigensystem`) to formalize the Cao–Kurganov–Liu numerical diffusion switch, the
concrete end-to-end well-balanced 1-D and 2-D TRSW LCD-PCCU schemes, exact preservation of the
discontinuous constant-pressure steady state and nonflat lake-at-rest equilibria, and all five
1-D/2-D TRSW and Ripa benchmark configurations (Examples 6–10) in Section 5.2 of Chu, Herty, and
Kurganov, *Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
Schemes* (`arXiv:2405.01929v1`).

## Main declarations

- **Section 5.2 — Cao–Kurganov–Liu diffusion switch and concrete 1-D TRSW LCD-PCCU scheme**:
  `cklDiffusionSwitch`, `switchedStateMinus`, `switchedStatePlus`, `cklDiffusionSwitch_mem_Icc`,
  `switchedState_eq_of_flux_eq`, `switchedState_eq_of_switch_eq_one`, `trswSourceStep1D`,
  `trswPotential1D`, `trswEquilibriumCell1D`, `trswRecoverState1D`,
  `trswEquilibriumCell1D_trswRecoverState1D`, `trswRecoverState1D_trswEquilibriumCell1D`,
  `trswReconMinus1D`, `trswReconPlus1D`, `trswCellSource1D`, `trswInterfaceSource1D`,
  `trswGlobalFluxMinus1D`, `trswGlobalFluxPlus1D`, `trswLamMinus1D`, `trswLamPlus1D`,
  `trswLcdPccuFlux1D`, `trswLcdPccuSemiDiscrete1D`,
  `wellBalanced_trswLcdPccu1D_of_flat_const_pressure`,
  `wellBalanced_trswLcdPccu1D_of_lakeAtRest`.
- **Section 5.2 — Example 6 discontinuous constant-pressure theorem and Example 7 Ripa dam break**:
  `trswExample6Cell`, `trswExample6_wellBalanced_and_sspRK3`, `trswExample6PerturbedInit`,
  `isAdmissibleTRSW_trswExample6PerturbedInit`, `ripaExample7Topography`, `ripaExample7Init`,
  `ripaExample7Topography_bounds`, `isAdmissibleRipa_ripaExample7Init`.
- **Section 5.2 — Concrete 2-D TRSW LCD-PCCU scheme and Examples 8–10**:
  `trswLamMinusX2D`, `trswLamPlusX2D`, `trswLcdPccuFluxX2D`, `trswLcdPccuFluxY2D`,
  `trswLcdPccuSemiDiscrete2D`, `wellBalanced_trswLcdPccu2D_of_steady`, `trswExample8Topography`,
  `trswExample8SteadyInit`, `trswExample8Init`, `trswExample8Topography_bounds`,
  `isAdmissibleTRSW_trswExample8SteadyInit`, `isAdmissibleTRSW_trswExample8Init`,
  `trswExample9Init`, `isAdmissibleTRSW_trswExample9Init`, `trswExample10Buoyancy`,
  `trswExample10Init`, `trswExample10_coriolis_buoyancy_and_admissible`.

## Source correspondence

- `CHK.tex`, Section 5.2 (lines 726–952): Remark 5.3 (lines
  743–749), Example 6 & Eq. `\label{7.2}` (lines 767–802), Example 7 (lines 804–830), Example 8
  (lines 835–871), Example 9 (lines 873–898), and Example 10 (lines 900–951).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. Cao–Kurganov–Liu Diffusion Switch & Concrete 1-D TRSW Well-Balanced LCD-PCCU Scheme -/

section TRSWScheme1D

/-- Smooth rational numerical diffusion switch $\psi_\delta(s) = \frac{s^4}{s^4 + \delta^4}$
suppressing spurious numerical dissipation at discrete thermo-hydrostatic steady states. -/
noncomputable def cklDiffusionSwitch (δ s : ℝ) : ℝ := s ^ 4 / (s ^ 4 + δ ^ 4)
/-- Left modified interface state $\breve{\bm{U}}^- = \frac{1}{2}(\bm{U}^- + \bm{U}^+) -
\frac{1}{2}\psi(\|\bm{L}^+ - \bm{L}^-\|)(\bm{U}^+ - \bm{U}^-)$. -/
noncomputable def switchedStateMinus {d : ℕ} (ψ : ℝ → ℝ) (fluxM fluxP uM uP : Fin d → ℝ) :
    Fin d → ℝ :=
  (1 / 2 : ℝ) • (uM + uP) - (1 / 2 : ℝ) • (ψ ‖fluxP - fluxM‖ • (uP - uM))
/-- Right modified interface state $\breve{\bm{U}}^+ = \frac{1}{2}(\bm{U}^- + \bm{U}^+) +
\frac{1}{2}\psi(\|\bm{L}^+ - \bm{L}^-\|)(\bm{U}^+ - \bm{U}^-)$. -/
noncomputable def switchedStatePlus {d : ℕ} (ψ : ℝ → ℝ) (fluxM fluxP uM uP : Fin d → ℝ) :
    Fin d → ℝ :=
  (1 / 2 : ℝ) • (uM + uP) + (1 / 2 : ℝ) • (ψ ‖fluxP - fluxM‖ • (uP - uM))

theorem cklDiffusionSwitch_def (δ s : ℝ) : cklDiffusionSwitch δ s = s ^ 4 / (s ^ 4 + δ ^ 4) := rfl
@[simp, grind =] theorem cklDiffusionSwitch_zero (δ : ℝ) : cklDiffusionSwitch δ 0 = 0 := by
  simp [cklDiffusionSwitch_def]
theorem switchedStateMinus_def {d : ℕ} (ψ : ℝ → ℝ) (fluxM fluxP uM uP : Fin d → ℝ) :
    switchedStateMinus ψ fluxM fluxP uM uP =
      (1 / 2 : ℝ) • (uM + uP) - (1 / 2 : ℝ) • (ψ ‖fluxP - fluxM‖ • (uP - uM)) := rfl
theorem switchedStatePlus_def {d : ℕ} (ψ : ℝ → ℝ) (fluxM fluxP uM uP : Fin d → ℝ) :
    switchedStatePlus ψ fluxM fluxP uM uP =
      (1 / 2 : ℝ) • (uM + uP) + (1 / 2 : ℝ) • (ψ ‖fluxP - fluxM‖ • (uP - uM)) := rfl

/-- For $\delta > 0$, `cklDiffusionSwitch δ s` lies in $[0, 1]$ for all $s \in \mathbb{R}$. -/
theorem cklDiffusionSwitch_mem_Icc {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    cklDiffusionSwitch δ s ∈ Set.Icc 0 1 := by
  rw [cklDiffusionSwitch_def, Set.mem_Icc]
  have hden : 0 < s ^ 4 + δ ^ 4 := by positivity
  exact ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr (by linarith [pow_pos hδ 4])⟩

@[simp] theorem switchedStatePlus_sub_switchedStateMinus {d : ℕ} (ψ : ℝ → ℝ)
    (fluxM fluxP uM uP : Fin d → ℝ) :
    switchedStatePlus ψ fluxM fluxP uM uP - switchedStateMinus ψ fluxM fluxP uM uP =
      ψ ‖fluxP - fluxM‖ • (uP - uM) := by
  rw [switchedStatePlus_def, switchedStateMinus_def]; module

/-- Whenever $\psi(0) = 0$ and left/right global fluxes match, `switchedStatePlus` and
`switchedStateMinus` coincide even across discontinuous conservative states. -/
theorem switchedState_eq_of_flux_eq {d : ℕ} {ψ : ℝ → ℝ} (hψ : ψ 0 = 0)
    {fluxM fluxP : Fin d → ℝ} (hflux : fluxP = fluxM) (uM uP : Fin d → ℝ) :
    switchedStatePlus ψ fluxM fluxP uM uP = switchedStateMinus ψ fluxM fluxP uM uP := by
  rw [← sub_eq_zero, switchedStatePlus_sub_switchedStateMinus, hflux, sub_self, norm_zero, hψ,
    zero_smul]

/-- Away from steady state where $\psi(\|\bm{L}^+ - \bm{L}^-\|) = 1$, `switchedStateMinus` and
`switchedStatePlus` recover `uM` and `uP` identically. -/
theorem switchedState_eq_of_switch_eq_one {d : ℕ} {ψ : ℝ → ℝ}
    {fluxM fluxP uM uP : Fin d → ℝ} (h1 : ψ ‖fluxP - fluxM‖ = 1) :
    switchedStateMinus ψ fluxM fluxP uM uP = uM ∧ switchedStatePlus ψ fluxM fluxP uM uP = uP :=
  ⟨by rw [switchedStateMinus_def, h1, one_smul]; module,
    by rw [switchedStatePlus_def, h1, one_smul]; module⟩

/-- Cell-to-cell Coriolis and topographic source step for 1-D ($y$-direction) TRSW. -/
noncomputable def trswSourceStep1D (dy : ℝ) (f Z : ℤ → ℝ) (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) :
    Fin 4 → ℝ :=
  ![0, 0, -((f k * Ubar k 1 + f (k + 1) * Ubar (k + 1) 1) / 2) * dy -
    ((Ubar k 3 + Ubar (k + 1) 3) / 2) * (Z (k + 1) - Z k), 0]
/-- Cumulative cell-centered topographic/Coriolis potential $W^{(3)}_k$ anchored at `k₀`. -/
noncomputable def trswPotential1D (k₀ : ℤ) (dy : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : ℝ :=
  discreteWMinus k₀ (fun _ ↦ 0) (trswSourceStep1D dy f Z Ubar) k 2
/-- Thermo-hydrostatic equilibrium map
$\bm{E}_k(\bm{U}) = (q,\, p,\, \frac{1}{2}h(hb) - W,\, b)^\top$ for 1-D TRSW. -/
noncomputable def trswEquilibriumCell1D (W : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 1, U 2, trswHydroPressure U - W, trswBuoyancy U]
/-- Closed-form conservative-state recovery from equilibrium variables $\bm{E}$ and potential $W$.
-/
noncomputable def trswRecoverState1D (W : ℝ) (E : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let h := Real.sqrt (2 * (E 2 + W) / E 3); ![h, E 0, E 1, h * E 3]

theorem trswEquilibriumCell1D_def (W : ℝ) (U : Fin 4 → ℝ) :
    trswEquilibriumCell1D W U = ![U 1, U 2, trswHydroPressure U - W, trswBuoyancy U] := rfl
theorem trswRecoverState1D_def (W : ℝ) (E : Fin 4 → ℝ) :
    trswRecoverState1D W E = let h := Real.sqrt (2 * (E 2 + W) / E 3); ![h, E 0, E 1, h * E 3] :=
  rfl

/-- Exact right-inverse recovery `trswEquilibriumCell1D W (trswRecoverState1D W E) = E` and
admissibility whenever $E_2 + W > 0$ and $E_3 > 0$. -/
theorem trswEquilibriumCell1D_trswRecoverState1D (W : ℝ) {E : Fin 4 → ℝ}
    (hP : 0 < E 2 + W) (hb : 0 < E 3) :
    IsAdmissibleTRSW (trswRecoverState1D W E) ∧
      trswEquilibriumCell1D W (trswRecoverState1D W E) = E := by
  have harg : 0 < 2 * (E 2 + W) / E 3 := div_pos (by linarith) hb
  have hh : 0 < Real.sqrt (2 * (E 2 + W) / E 3) := Real.sqrt_pos.mpr harg
  have hsq : Real.sqrt (2 * (E 2 + W) / E 3) ^ 2 = 2 * (E 2 + W) / E 3 := Real.sq_sqrt harg.le
  refine ⟨isAdmissibleTRSW_iff_pos.mpr ⟨hh, mul_pos hh hb⟩, ?_⟩
  ext i; rw [trswEquilibriumCell1D_def, trswRecoverState1D_def]; fin_cases i
  · simp
  · simp
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, Fin.reduceFinMk, trswHydroPressure_def]
    calc (1 / 2 : ℝ) * Real.sqrt (2 * (E 2 + W) / E 3) * (Real.sqrt (2 * (E 2 + W) / E 3) * E 3) - W
        = (1 / 2 : ℝ) * ((2 * (E 2 + W) / E 3) * E 3) - W := by
          linear_combination (1 / 2 : ℝ) * E 3 * hsq
      _ = E 2 := by field_simp [hb.ne']; ring
  · simp [trswBuoyancy_def, mul_div_cancel_left₀ _ hh.ne']

/-- Exact left-inverse recovery `trswRecoverState1D W (trswEquilibriumCell1D W U) = U` on every
physically admissible TRSW state `U`. -/
theorem trswRecoverState1D_trswEquilibriumCell1D (W : ℝ) {U : Fin 4 → ℝ}
    (hU : IsAdmissibleTRSW U) :
    trswRecoverState1D W (trswEquilibriumCell1D W U) = U := by
  have h0 : U 0 ≠ 0 := hU.depth_ne_zero
  have hb : U 3 ≠ 0 := hU.hb_pos.ne'
  have hrad : 2 * trswHydroPressure U / trswBuoyancy U = U 0 ^ 2 := by
    rw [trswHydroPressure_def, trswBuoyancy_def]; field_simp [h0, hb]
  ext i; rw [trswRecoverState1D_def, trswEquilibriumCell1D_def]; fin_cases i
  · simp [hrad, Real.sqrt_sq hU.1.le]
  · simp
  · simp
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val, sub_add_cancel,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk]
    rw [hrad, Real.sqrt_sq hU.1.le, trswBuoyancy_def, mul_div_cancel₀ _ h0]

/-- Reconstructed left-of-interface state $\bm{U}^-_{k+1/2}$ for 1-D TRSW. -/
noncomputable def trswReconMinus1D (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  trswRecoverState1D (trswPotential1D k₀ dy f Z Ubar k)
    (reconEqMinus θ (fun m ↦ trswEquilibriumCell1D (trswPotential1D k₀ dy f Z Ubar m)) Ubar k)
/-- Reconstructed right-of-interface state $\bm{U}^+_{k+1/2}$ for 1-D TRSW. -/
noncomputable def trswReconPlus1D (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  trswRecoverState1D (trswPotential1D k₀ dy f Z Ubar (k + 1))
    (reconEqPlus θ (fun m ↦ trswEquilibriumCell1D (trswPotential1D k₀ dy f Z Ubar m)) Ubar k)
/-- In-cell Coriolis source integral across cell $C_k$ for 1-D TRSW. -/
noncomputable def trswCellSource1D (dy : ℝ) (f : ℤ → ℝ) (uM uP : ℤ → Fin 4 → ℝ) (k : ℤ) :
    Fin 4 → ℝ :=
  ![0, 0, -f k * ((uP (k - 1) 1 + uM k 1) / 2) * dy, 0]
/-- Interface topographic source integral across $y_{k+1/2}$ for 1-D TRSW. -/
noncomputable def trswInterfaceSource1D (Z : ℤ → ℝ) (uM uP : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  ![0, 0, -((uM k 3 + uP k 3) / 2) * (Z (k + 1) - Z k), 0]
/-- Left-of-interface 1-D TRSW discrete global flux $\bm{L}^-_{k+1/2}$ anchored at `k₀`. -/
noncomputable def trswGlobalFluxMinus1D (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  let uM := trswReconMinus1D k₀ dy θ f Z Ubar; let uP := trswReconPlus1D k₀ dy θ f Z Ubar
  discreteGlobalFluxMinus k₀ trswFluxY uM
    (trswCellSource1D dy f uM uP) (trswInterfaceSource1D Z uM uP) k
/-- Right-of-interface 1-D TRSW discrete global flux $\bm{L}^+_{k+1/2}$ anchored at `k₀`. -/
noncomputable def trswGlobalFluxPlus1D (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  let uM := trswReconMinus1D k₀ dy θ f Z Ubar; let uP := trswReconPlus1D k₀ dy θ f Z Ubar
  discreteGlobalFluxPlus k₀ trswFluxY uP
    (trswCellSource1D dy f uM uP) (trswInterfaceSource1D Z uM uP) k
/-- Nonpositive left-going characteristic speeds $(\lambda^-_i)_{k+1/2}$ for 1-D TRSW. -/
noncomputable def trswLamMinus1D (uM uP : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  charSpeedMinus (trswEigenvaluesY (trswDepth uM) (trswVelY uM) (trswBuoyancy uM) i)
    (trswEigenvaluesY (trswDepth uP) (trswVelY uP) (trswBuoyancy uP) i)
/-- Nonnegative right-going characteristic speeds $(\lambda^+_i)_{k+1/2}$ for 1-D TRSW. -/
noncomputable def trswLamPlus1D (uM uP : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  charSpeedPlus (trswEigenvaluesY (trswDepth uM) (trswVelY uM) (trswBuoyancy uM) i)
    (trswEigenvaluesY (trswDepth uP) (trswVelY uP) (trswBuoyancy uP) i)

theorem trswGlobalFluxMinus1D_def (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k =
      let uM := trswReconMinus1D k₀ dy θ f Z Ubar; let uP := trswReconPlus1D k₀ dy θ f Z Ubar
      discreteGlobalFluxMinus k₀ trswFluxY uM
        (trswCellSource1D dy f uM uP) (trswInterfaceSource1D Z uM uP) k := rfl
theorem trswGlobalFluxPlus1D_def (k₀ : ℤ) (dy θ : ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k =
      let uM := trswReconMinus1D k₀ dy θ f Z Ubar; let uP := trswReconPlus1D k₀ dy θ f Z Ubar
      discreteGlobalFluxPlus k₀ trswFluxY uP
        (trswCellSource1D dy f uM uP) (trswInterfaceSource1D Z uM uP) k := rfl

/-- Concrete end-to-end 1-D TRSW LCD-PCCU interface numerical flux
$\bm{\mathcal{L}}^{\mathrm{LCD}}_{k+1/2}$. -/
noncomputable def trswLcdPccuFlux1D (k₀ : ℤ) (dy θ eps0 : ℝ) (ψ : ℝ → ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  let uM := trswReconMinus1D k₀ dy θ f Z Ubar k; let uP := trswReconPlus1D k₀ dy θ f Z Ubar k
  let Lm := trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k
  let Lp := trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k
  let ubM := switchedStateMinus ψ Lm Lp uM uP; let ubP := switchedStatePlus ψ Lm Lp uM uP
  let hHat := trswAvgDepth (Ubar k) (Ubar (k + 1)); let uHat := trswAvgVelX (Ubar k) (Ubar (k + 1))
  let vHat := trswAvgVelY (Ubar k) (Ubar (k + 1))
  let bHat := trswAvgBuoyancy (Ubar k) (Ubar (k + 1))
  let lamM := trswLamMinus1D uM uP; let lamP := trswLamPlus1D uM uP
  lcdPccuFlux1D (trswR1D hHat uHat vHat bHat) (trswRInv1D hHat uHat vHat bHat)
    (lcdDiagP eps0 (lamM 0) (lamP 3) lamM lamP) (lcdDiagM eps0 (lamM 0) (lamP 3) lamM lamP)
    (lcdDiagQ eps0 (lamM 0) (lamP 3) lamM lamP) Lm Lp ubM ubP

/-- Concrete end-to-end semi-discrete 1-D TRSW LCD-PCCU finite-volume operator. -/
noncomputable def trswLcdPccuSemiDiscrete1D (dy : ℝ) (k₀ : ℤ) (θ eps0 : ℝ) (ψ : ℝ → ℝ)
    (f Z : ℤ → ℝ) (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : Fin 4 → ℝ :=
  lcdPccuSemiDiscrete1D dy (trswLcdPccuFlux1D k₀ dy θ eps0 ψ f Z Ubar) k

theorem trswLcdPccuFlux1D_def (k₀ : ℤ) (dy θ eps0 : ℝ) (ψ : ℝ → ℝ) (f Z : ℤ → ℝ)
    (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) : trswLcdPccuFlux1D k₀ dy θ eps0 ψ f Z Ubar k =
      let uM := trswReconMinus1D k₀ dy θ f Z Ubar k; let uP := trswReconPlus1D k₀ dy θ f Z Ubar k
      let Lm := trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k
      let Lp := trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k
      let ubM := switchedStateMinus ψ Lm Lp uM uP; let ubP := switchedStatePlus ψ Lm Lp uM uP
      let hHat := trswAvgDepth (Ubar k) (Ubar (k + 1))
      let uHat := trswAvgVelX (Ubar k) (Ubar (k + 1))
      let vHat := trswAvgVelY (Ubar k) (Ubar (k + 1))
      let bHat := trswAvgBuoyancy (Ubar k) (Ubar (k + 1))
      let lamM := trswLamMinus1D uM uP; let lamP := trswLamPlus1D uM uP
      lcdPccuFlux1D (trswR1D hHat uHat vHat bHat) (trswRInv1D hHat uHat vHat bHat)
        (lcdDiagP eps0 (lamM 0) (lamP 3) lamM lamP) (lcdDiagM eps0 (lamM 0) (lamP 3) lamM lamP)
        (lcdDiagQ eps0 (lamM 0) (lamP 3) lamM lamP) Lm Lp ubM ubP := rfl
theorem trswLcdPccuSemiDiscrete1D_def (dy : ℝ) (k₀ : ℤ) (θ eps0 : ℝ) (ψ : ℝ → ℝ)
    (f Z : ℤ → ℝ) (Ubar : ℤ → Fin 4 → ℝ) (k : ℤ) :
    trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z Ubar k =
      lcdPccuSemiDiscrete1D dy (trswLcdPccuFlux1D k₀ dy θ eps0 ψ f Z Ubar) k := rfl

private lemma trswRecoverState1D_zero_flux {p₀ : ℝ} (hp₀ : 0 < p₀) {E : Fin 4 → ℝ}
    (h0 : E 0 = 0) (h1 : E 1 = 0) (h2 : E 2 = p₀) (h3 : 0 < E 3) :
    trswRecoverState1D 0 E 1 = 0 ∧ trswFluxY (trswRecoverState1D 0 E) = ![0, 0, p₀, 0] := by
  have hRec := trswEquilibriumCell1D_trswRecoverState1D 0
    (E := E) (by rw [h2, add_zero]; exact hp₀) h3
  have hPr : trswHydroPressure (trswRecoverState1D 0 E) = p₀ := by
    simpa [trswEquilibriumCell1D_def, h2] using congrFun hRec.2 2
  refine ⟨by simp [trswRecoverState1D_def, h0], ?_⟩
  ext i; fin_cases i <;> simp [trswRecoverState1D_def, h0, h1]
  simpa [trswHydroPressure_def, trswRecoverState1D_def] using hPr

/-- End-to-end well-balancedness of `trswLcdPccuSemiDiscrete1D` on any quiescent flat-bottom
($Z \equiv 0$) profile with spatially constant hydrostatic pressure $p_0 > 0$ and arbitrary
discontinuous depth and buoyancy jumps, whenever $0 \le \varepsilon_0$, $0 \le \theta \le 2$, and
$\psi(0) = 0$. -/
theorem wellBalanced_trswLcdPccu1D_of_flat_const_pressure (dy dt : ℝ) (k₀ : ℤ)
    {θ eps0 p₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (heps : 0 ≤ eps0) (hp₀ : 0 < p₀)
    {ψ : ℝ → ℝ} (hψ : ψ 0 = 0) (f : ℤ → ℝ) {Ubar : ℤ → Fin 4 → ℝ}
    (hAdm : ∀ k : ℤ, IsAdmissibleTRSW (Ubar k))
    (hq : ∀ k : ℤ, Ubar k 1 = 0) (hp : ∀ k : ℤ, Ubar k 2 = 0)
    (hPress : ∀ k : ℤ, trswHydroPressure (Ubar k) = p₀) :
    let Z0 : ℤ → ℝ := fun _ ↦ 0
    (∀ k : ℤ, trswLcdPccuFlux1D k₀ dy θ eps0 ψ f Z0 Ubar k = ![0, 0, p₀, 0]) ∧
      (∀ k : ℤ, trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z0 Ubar k = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z0) dt Ubar 3 = Ubar := by
  intro Z0
  have hStep0 : trswSourceStep1D dy f Z0 Ubar = fun _ ↦ 0 := by
    ext k i; fin_cases i <;> simp [trswSourceStep1D, Z0, hq]
  have hW0 : ∀ k : ℤ, trswPotential1D k₀ dy f Z0 Ubar k = 0 := fun k ↦ by
    simp [trswPotential1D, hStep0, discreteWMinus_def]
  let Eseq := cellEquilibrium
    (fun m ↦ trswEquilibriumCell1D (trswPotential1D k₀ dy f Z0 Ubar m)) Ubar
  have hE3 : ∀ m : ℤ, 0 < Eseq m 3 := fun m ↦ (hAdm m).buoyancy_pos
  have huM_flux : ∀ k : ℤ, trswReconMinus1D k₀ dy θ f Z0 Ubar k 1 = 0 ∧
      trswFluxY (trswReconMinus1D k₀ dy θ f Z0 Ubar k) = ![0, 0, p₀, 0] := fun k ↦ by
    rw [show trswReconMinus1D k₀ dy θ f Z0 Ubar k = trswRecoverState1D 0
      (reconEqMinus θ (fun m ↦ trswEquilibriumCell1D (trswPotential1D k₀ dy f Z0 Ubar m)) Ubar k)
      by simp [trswReconMinus1D, hW0]]
    exact trswRecoverState1D_zero_flux hp₀
      (by simp [trswEquilibriumCell1D_def, hq])
      (by simp [trswEquilibriumCell1D_def, hp])
      (by simp [trswEquilibriumCell1D_def, hW0, hPress])
      (lt_of_lt_of_le (lt_min (hE3 k) (hE3 (k + 1))) (reconMinus_apply_mem_Icc hθ0 hθ2 Eseq k 3).1)
  have huP_flux : ∀ k : ℤ, trswReconPlus1D k₀ dy θ f Z0 Ubar k 1 = 0 ∧
      trswFluxY (trswReconPlus1D k₀ dy θ f Z0 Ubar k) = ![0, 0, p₀, 0] := fun k ↦ by
    rw [show trswReconPlus1D k₀ dy θ f Z0 Ubar k = trswRecoverState1D 0
      (reconEqPlus θ (fun m ↦ trswEquilibriumCell1D (trswPotential1D k₀ dy f Z0 Ubar m)) Ubar k)
      by simp [trswReconPlus1D, hW0]]
    exact trswRecoverState1D_zero_flux hp₀
      (by simp [trswEquilibriumCell1D_def, hq])
      (by simp [trswEquilibriumCell1D_def, hp])
      (by simp [trswEquilibriumCell1D_def, hW0, hPress])
      (lt_of_lt_of_le (lt_min (hE3 k) (hE3 (k + 1))) (reconPlus_apply_mem_Icc hθ0 hθ2 Eseq k 3).1)
  let uM := trswReconMinus1D k₀ dy θ f Z0 Ubar; let uP := trswReconPlus1D k₀ dy θ f Z0 Ubar
  have hCell0 : ∀ k : ℤ, trswCellSource1D dy f uM uP k = 0 := fun k ↦ by
    ext i; fin_cases i
    · rfl
    · rfl
    · change -f k * ((trswReconPlus1D k₀ dy θ f Z0 Ubar (k - 1) 1 +
          trswReconMinus1D k₀ dy θ f Z0 Ubar k 1) / 2) * dy = 0
      rw [(huP_flux (k - 1)).1, (huM_flux k).1]; ring
    · rfl
  have hInt0 : ∀ k : ℤ, trswInterfaceSource1D Z0 uM uP k = 0 := fun k ↦ by
    ext i; fin_cases i <;> simp [trswInterfaceSource1D, Z0]
  have hLm : ∀ k : ℤ, trswGlobalFluxMinus1D k₀ dy θ f Z0 Ubar k = ![0, 0, p₀, 0] := fun k ↦ by
    rw [trswGlobalFluxMinus1D_def]; dsimp only
    exact (discreteGlobalFluxMinus_eq_base k₀ trswFluxY (Uminus := uM) (Uplus := uP)
      (fun m ↦ by rw [hInt0 m, (huP_flux m).2, (huM_flux m).2, sub_self])
      (fun m ↦ by rw [hCell0 (m + 1), (huM_flux (m + 1)).2, (huP_flux m).2, sub_self]) k).trans
      (huM_flux k₀).2
  have hLp : ∀ k : ℤ, trswGlobalFluxPlus1D k₀ dy θ f Z0 Ubar k = ![0, 0, p₀, 0] := fun k ↦ by
    rw [trswGlobalFluxPlus1D_def]; dsimp only
    exact (discreteGlobalFluxPlus_eq_base k₀ trswFluxY (Uminus := uM) (Uplus := uP)
      (fun m ↦ by rw [hInt0 m, (huP_flux m).2, (huM_flux m).2, sub_self])
      (fun m ↦ by rw [hCell0 (m + 1), (huM_flux (m + 1)).2, (huP_flux m).2, sub_self]) k).trans
      (huM_flux k₀).2
  have hR : ∀ k : ℤ, trswR1D (trswAvgDepth (Ubar k) (Ubar (k + 1)))
      (trswAvgVelX (Ubar k) (Ubar (k + 1))) (trswAvgVelY (Ubar k) (Ubar (k + 1)))
      (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) *
      trswRInv1D (trswAvgDepth (Ubar k) (Ubar (k + 1)))
      (trswAvgVelX (Ubar k) (Ubar (k + 1))) (trswAvgVelY (Ubar k) (Ubar (k + 1)))
      (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) = 1 := fun k ↦ by
    obtain ⟨hh, hb⟩ := (hAdm k).avg_depth_and_buoyancy_pos (hAdm (k + 1))
    exact trswR1D_mul_trswRInv1D hh hb _ _
  have hUb : ∀ k : ℤ, switchedStatePlus ψ (trswGlobalFluxMinus1D k₀ dy θ f Z0 Ubar k)
      (trswGlobalFluxPlus1D k₀ dy θ f Z0 Ubar k) (uM k) (uP k) =
      switchedStateMinus ψ (trswGlobalFluxMinus1D k₀ dy θ f Z0 Ubar k)
      (trswGlobalFluxPlus1D k₀ dy θ f Z0 Ubar k) (uM k) (uP k) :=
    fun k ↦ switchedState_eq_of_flux_eq hψ (by rw [hLm k, hLp k]) (uM k) (uP k)
  have hRes := fun k ↦ lcdPccuSemiDiscrete1D_eq_zero_of_steady dy heps hR
    (fun m ↦ trswLamMinus1D (uM m) (uP m) 0) (fun m ↦ trswLamPlus1D (uM m) (uP m) 3)
    (fun m ↦ trswLamMinus1D (uM m) (uP m)) (fun m ↦ trswLamPlus1D (uM m) (uP m)) hLm hLp hUb k
  have hrhs0 : trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z0 Ubar = 0 :=
    funext fun k ↦ (hRes k).2
  exact ⟨fun k ↦ (hRes k).1, fun k ↦ (hRes k).2,
    (shuOsherRK3_eq_of_apply_eq_zero hrhs0 dt).2.1⟩

/-- End-to-end well-balancedness of `trswLcdPccuSemiDiscrete1D` on any quiescent lake-at-rest
profile $(w_0 - Z_k, 0, 0, b_0)$ over arbitrary nonflat discrete bottom topography $Z : \mathbb{Z}
\to \mathbb{R}$ with $Z_k < w_0$ and $b_0 > 0$. -/
theorem wellBalanced_trswLcdPccu1D_of_lakeAtRest (dy dt : ℝ) (k₀ : ℤ) (θ : ℝ)
    {eps0 w₀ b₀ : ℝ} (heps : 0 ≤ eps0) (hb₀ : 0 < b₀)
    {ψ : ℝ → ℝ} (hψ : ψ 0 = 0) (f Z : ℤ → ℝ) (hZ : ∀ k : ℤ, Z k < w₀) :
    let Ubar : ℤ → Fin 4 → ℝ := fun k ↦ trswState (w₀ - Z k) 0 0 b₀
    let pBase : ℝ := (b₀ / 2) * (w₀ - Z k₀) ^ 2
    (∀ k : ℤ, trswLcdPccuFlux1D k₀ dy θ eps0 ψ f Z Ubar k = ![0, 0, pBase, 0]) ∧
      (∀ k : ℤ, trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z Ubar k = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z) dt Ubar 3 = Ubar := by
  intro Ubar pBase
  have hAdm : ∀ k : ℤ, IsAdmissibleTRSW (Ubar k) := fun k ↦
    isAdmissibleTRSW_trswState_iff.mpr ⟨sub_pos.mpr (hZ k), hb₀⟩
  have hStep : ∀ k : ℤ, trswSourceStep1D dy f Z Ubar k =
      trswFluxY (Ubar (k + 1)) - trswFluxY (Ubar k) := by
    intro k; ext i; fin_cases i <;> simp [Ubar, trswSourceStep1D]; ring
  have hPot : ∀ k : ℤ, trswHydroPressure (Ubar k) - trswPotential1D k₀ dy f Z Ubar k = pBase := by
    intro k
    have hK := congrFun (discreteGlobalFluxMinus_eq_base k₀ trswFluxY
      (Uminus := Ubar) (Uplus := fun m ↦ Ubar (m + 1))
      (Bcell := fun _ ↦ 0) (Bpsi := trswSourceStep1D dy f Z Ubar)
      hStep (fun _ ↦ (sub_self _).symm) k) 2
    simp only [discreteGlobalFluxMinus_def, Pi.sub_apply, Ubar, trswFluxY_quiescent,
      Matrix.cons_val_two] at hK
    simpa [trswPotential1D, Ubar, pBase] using hK
  have hEqConst : ∀ m : ℤ,
      trswEquilibriumCell1D (trswPotential1D k₀ dy f Z Ubar m) (Ubar m) = ![0, 0, pBase, b₀] := by
    intro m; ext i; rw [trswEquilibriumCell1D_def]; fin_cases i
    · simp [Ubar]
    · simp [Ubar]
    · simpa using hPot m
    · simp [Ubar, (sub_pos.mpr (hZ m)).ne']
  have huM : trswReconMinus1D k₀ dy θ f Z Ubar = Ubar := funext fun k ↦ by
    rw [trswReconMinus1D, (reconEq_eq_of_steady θ hEqConst k).1, ← hEqConst k,
      trswRecoverState1D_trswEquilibriumCell1D _ (hAdm k)]
  have huP : trswReconPlus1D k₀ dy θ f Z Ubar = fun k ↦ Ubar (k + 1) := funext fun k ↦ by
    rw [trswReconPlus1D, (reconEq_eq_of_steady θ hEqConst k).2, ← hEqConst (k + 1),
      trswRecoverState1D_trswEquilibriumCell1D _ (hAdm (k + 1))]
  have hCell0 : trswCellSource1D dy f Ubar (fun k ↦ Ubar (k + 1)) = 0 := by
    ext k i; fin_cases i <;> simp [trswCellSource1D, Ubar]
  have hInt : ∀ k : ℤ, trswInterfaceSource1D Z Ubar (fun m ↦ Ubar (m + 1)) k =
      trswFluxY (Ubar (k + 1)) - trswFluxY (Ubar k) := fun k ↦ by
    ext i; fin_cases i <;> simp [trswInterfaceSource1D, Ubar]; ring
  have hBase : trswFluxY (Ubar k₀) = ![0, 0, pBase, 0] := by simp [Ubar, pBase]
  have hLm : ∀ k : ℤ, trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k = ![0, 0, pBase, 0] := fun k ↦ by
    rw [trswGlobalFluxMinus1D_def, huM, huP]
    exact (discreteGlobalFluxMinus_eq_base k₀ trswFluxY hInt (fun m ↦ by simp [hCell0]) k).trans
      hBase
  have hLp : ∀ k : ℤ, trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k = ![0, 0, pBase, 0] := fun k ↦ by
    rw [trswGlobalFluxPlus1D_def, huM, huP]
    exact (discreteGlobalFluxPlus_eq_base k₀ trswFluxY hInt (fun m ↦ by simp [hCell0]) k).trans
      hBase
  have hR : ∀ k : ℤ, trswR1D (trswAvgDepth (Ubar k) (Ubar (k + 1)))
      (trswAvgVelX (Ubar k) (Ubar (k + 1))) (trswAvgVelY (Ubar k) (Ubar (k + 1)))
      (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) *
      trswRInv1D (trswAvgDepth (Ubar k) (Ubar (k + 1)))
      (trswAvgVelX (Ubar k) (Ubar (k + 1))) (trswAvgVelY (Ubar k) (Ubar (k + 1)))
      (trswAvgBuoyancy (Ubar k) (Ubar (k + 1))) = 1 := fun k ↦ by
    obtain ⟨hh, hb⟩ := (hAdm k).avg_depth_and_buoyancy_pos (hAdm (k + 1))
    exact trswR1D_mul_trswRInv1D hh hb _ _
  have hUb : ∀ k : ℤ, switchedStatePlus ψ (trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k)
      (trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k)
      (trswReconMinus1D k₀ dy θ f Z Ubar k) (trswReconPlus1D k₀ dy θ f Z Ubar k) =
      switchedStateMinus ψ (trswGlobalFluxMinus1D k₀ dy θ f Z Ubar k)
      (trswGlobalFluxPlus1D k₀ dy θ f Z Ubar k)
      (trswReconMinus1D k₀ dy θ f Z Ubar k) (trswReconPlus1D k₀ dy θ f Z Ubar k) :=
    fun k ↦ switchedState_eq_of_flux_eq hψ (by rw [hLm k, hLp k]) _ _
  have hRes := fun k ↦ lcdPccuSemiDiscrete1D_eq_zero_of_steady dy heps hR
    (fun m ↦ trswLamMinus1D (trswReconMinus1D k₀ dy θ f Z Ubar m)
      (trswReconPlus1D k₀ dy θ f Z Ubar m) 0)
    (fun m ↦ trswLamPlus1D (trswReconMinus1D k₀ dy θ f Z Ubar m)
      (trswReconPlus1D k₀ dy θ f Z Ubar m) 3)
    (fun m ↦ trswLamMinus1D (trswReconMinus1D k₀ dy θ f Z Ubar m)
      (trswReconPlus1D k₀ dy θ f Z Ubar m))
    (fun m ↦ trswLamPlus1D (trswReconMinus1D k₀ dy θ f Z Ubar m)
      (trswReconPlus1D k₀ dy θ f Z Ubar m)) hLm hLp hUb k
  have hrhs0 : trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 ψ f Z Ubar = 0 := funext fun k ↦ (hRes k).2
  exact ⟨fun k ↦ (hRes k).1, fun k ↦ (hRes k).2,
    (shuOsherRK3_eq_of_apply_eq_zero hrhs0 dt).2.1⟩

end TRSWScheme1D

/-! ### 2. Discontinuous Constant-Pressure Steady-State Theorem & 1-D Ripa Benchmark -/

section TRSWBenchmarks1D

/-- Discrete cell-average profile for the discontinuous constant-pressure steady state over flat
bottom: $(h, u, v, b) = (2, 0, 0, 1)$ for $y_k < 0$ and $(1, 0, 0, 4)$ for $y_k \ge 0$. -/
noncomputable def trswExample6Cell (dy : ℝ) (k : ℤ) : Fin 4 → ℝ :=
  if NumericalAnalysis.FiniteVolume.cellCenter dy k < 0 then trswState 2 0 0 1
  else trswState 1 0 0 4

theorem trswExample6Cell_def (dy : ℝ) (k : ℤ) : trswExample6Cell dy k =
    if NumericalAnalysis.FiniteVolume.cellCenter dy k < 0 then trswState 2 0 0 1
    else trswState 1 0 0 4 := rfl

/-- Full end-to-end well-balanced and SSP-RK3 preservation theorem on `trswExample6Cell dy` for
all $\Delta y > 0$, $0 \le \varepsilon_0$, and $1 \le \theta \le 2$. -/
theorem trswExample6_wellBalanced_and_sspRK3 {dy : ℝ} (hdy : 0 < dy) (dt : ℝ) (k₀ : ℤ)
    {θ eps0 : ℝ} (hθ1 : 1 ≤ θ) (hθ2 : θ ≤ 2) (heps : 0 ≤ eps0) (δ : ℝ) (f : ℤ → ℝ) :
    (∀ k : ℤ, IsAdmissibleTRSW (trswExample6Cell dy k)) ∧
      trswExample6Cell dy (-1) ≠ trswExample6Cell dy 0 ∧
      trswDepth (trswExample6Cell dy (-1)) ≠ trswDepth (trswExample6Cell dy 0) ∧
      trswBuoyancy (trswExample6Cell dy (-1)) ≠ trswBuoyancy (trswExample6Cell dy 0) ∧
      (∀ k : ℤ, trswHydroPressure (trswExample6Cell dy k) = 2) ∧
      (∀ k : ℤ, trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 (cklDiffusionSwitch δ)
        f (fun _ ↦ 0) (trswExample6Cell dy) k = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (trswLcdPccuSemiDiscrete1D dy k₀ θ eps0 (cklDiffusionSwitch δ) f (fun _ ↦ 0))
        dt (trswExample6Cell dy) 3 = trswExample6Cell dy := by
  have hAdm : ∀ k : ℤ, IsAdmissibleTRSW (trswExample6Cell dy k) := fun k ↦ by
    rw [trswExample6Cell_def]; split_ifs <;> exact isAdmissibleTRSW_trswState_iff.mpr (by norm_num)
  have hm1 : trswExample6Cell dy (-1) = trswState 2 0 0 1 := by
    have hlt : NumericalAnalysis.FiniteVolume.cellCenter dy (-1) < 0 := by
      rw [NumericalAnalysis.FiniteVolume.cellCenter_def]; simpa using hdy
    rw [trswExample6Cell_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  have h0 : trswExample6Cell dy 0 = trswState 1 0 0 4 := by
    rw [trswExample6Cell_def, NumericalAnalysis.FiniteVolume.cellCenter_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
  have hPress : ∀ k : ℤ, trswHydroPressure (trswExample6Cell dy k) = 2 := fun k ↦ by
    rw [trswExample6Cell_def]; split_ifs <;> norm_num
  have hWB := wellBalanced_trswLcdPccu1D_of_flat_const_pressure dy dt k₀ (zero_le_one.trans hθ1)
    hθ2 heps zero_lt_two (cklDiffusionSwitch_zero δ) f hAdm
    (fun k ↦ by rw [trswExample6Cell_def]; split_ifs <;> simp)
    (fun k ↦ by rw [trswExample6Cell_def]; split_ifs <;> simp) hPress
  refine ⟨hAdm, ?_, by rw [hm1, h0]; norm_num, by rw [hm1, h0]; norm_num, hPress, hWB.2.1, hWB.2.2⟩
  intro heq; have hc := congrFun heq 0; rw [hm1, h0] at hc; norm_num at hc

/-- Perturbed initial data adding a localized depth pulse $+0.1$ on $[-1.8, -1.7]$. -/
noncomputable def trswExample6PerturbedInit (y : ℝ) : Fin 4 → ℝ :=
  trswState ((if y < 0 then 2 else 1) + (if -1.8 ≤ y ∧ y ≤ -1.7 then 0.1 else 0))
    0 0 (if y < 0 then 1 else 4)

/-- Global physical admissibility of `trswExample6PerturbedInit` across all $y \in \mathbb{R}$. -/
theorem isAdmissibleTRSW_trswExample6PerturbedInit (y : ℝ) :
    IsAdmissibleTRSW (trswExample6PerturbedInit y) := by
  dsimp only [trswExample6PerturbedInit]; rw [isAdmissibleTRSW_trswState_iff]
  split_ifs <;> constructor <;> norm_num

/-- Nonflat two-cosine-hump bottom topography $Z(y)$ for the 1-D Ripa dam-break benchmark. -/
noncomputable def ripaExample7Topography (y : ℝ) : ℝ :=
  if -0.4 ≤ y ∧ y ≤ -0.2 then Real.cos (10 * Real.pi * (y + 0.3)) + 1
  else if 0.2 ≤ y ∧ y ≤ 0.4 then (1 / 2 : ℝ) * (Real.cos (10 * Real.pi * (y - 0.3)) + 1)
  else 0
/-- Initial conservative state $(h, hv, hb)^\top$ for the 1-D Ripa dam-break benchmark. -/
noncomputable def ripaExample7Init (y : ℝ) : Fin 3 → ℝ :=
  if y < 0 then ripaState (5 - ripaExample7Topography y) 0 1
  else ripaState (2 - ripaExample7Topography y) 0 5

theorem ripaExample7Topography_def (y : ℝ) : ripaExample7Topography y =
    if -0.4 ≤ y ∧ y ≤ -0.2 then Real.cos (10 * Real.pi * (y + 0.3)) + 1
    else if 0.2 ≤ y ∧ y ≤ 0.4 then (1 / 2 : ℝ) * (Real.cos (10 * Real.pi * (y - 0.3)) + 1)
    else 0 := rfl
theorem ripaExample7Init_def (y : ℝ) : ripaExample7Init y =
    if y < 0 then ripaState (5 - ripaExample7Topography y) 0 1
    else ripaState (2 - ripaExample7Topography y) 0 5 := rfl

/-- Sharp topography bounds $0 \le Z(y) \le 2$ across $\mathbb{R}$ and $Z(y) \le 1$ on $y \ge 0$. -/
theorem ripaExample7Topography_bounds (y : ℝ) :
    0 ≤ ripaExample7Topography y ∧ ripaExample7Topography y ≤ 2 ∧
      (0 ≤ y → ripaExample7Topography y ≤ 1) := by
  have hc1 := Real.neg_one_le_cos (10 * Real.pi * (y + 0.3))
  have hc2 := Real.cos_le_one (10 * Real.pi * (y + 0.3))
  have hc3 := Real.neg_one_le_cos (10 * Real.pi * (y - 0.3))
  have hc4 := Real.cos_le_one (10 * Real.pi * (y - 0.3))
  rw [ripaExample7Topography_def]; split_ifs with h1
  · exact ⟨by linarith, by linarith, fun hy ↦ absurd hy (by linarith [h1.2])⟩
  · exact ⟨by linarith, by linarith, fun _ ↦ by linarith⟩
  · exact ⟨le_rfl, by norm_num, fun _ ↦ zero_le_one⟩

/-- Global physical admissibility of `ripaExample7Init` across all $y \in \mathbb{R}$. -/
theorem isAdmissibleRipa_ripaExample7Init (y : ℝ) : IsAdmissibleRipa (ripaExample7Init y) := by
  obtain ⟨_, hle2, hge0⟩ := ripaExample7Topography_bounds y
  rw [ripaExample7Init_def]; split_ifs with hy <;> rw [isAdmissibleRipa_ripaState_iff]
  · exact ⟨by linarith, zero_lt_one⟩
  · exact ⟨by linarith [hge0 (not_lt.mp hy)], by norm_num⟩

end TRSWBenchmarks1D

/-! ### 3. Concrete 2-D TRSW Well-Balanced LCD-PCCU Operator & 2-D Benchmarks -/

section TRSWSchemeAndBenchmarks2D

/-- Nonpositive left-going $x$-direction characteristic speeds $(\lambda^-_i)_{j+1/2,k}$. -/
noncomputable def trswLamMinusX2D (uM uP : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  charSpeedMinus (trswEigenvaluesX (trswDepth uM) (trswVelX uM) (trswBuoyancy uM) i)
    (trswEigenvaluesX (trswDepth uP) (trswVelX uP) (trswBuoyancy uP) i)
/-- Nonnegative right-going $x$-direction characteristic speeds $(\lambda^+_i)_{j+1/2,k}$. -/
noncomputable def trswLamPlusX2D (uM uP : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  charSpeedPlus (trswEigenvaluesX (trswDepth uM) (trswVelX uM) (trswBuoyancy uM) i)
    (trswEigenvaluesX (trswDepth uP) (trswVelX uP) (trswBuoyancy uP) i)

/-- Concrete $x$-direction 2-D TRSW LCD-PCCU numerical flux
$\bm{\mathcal{K}}^{\mathrm{LCD}}_{j+1/2,k}$ built from `trswR2DX` and `trswRInv2DX`. -/
noncomputable def trswLcdPccuFluxX2D (eps0 : ℝ) (ψ : ℝ → ℝ)
    (Km Kp uMx uPx : ℤ → ℤ → Fin 4 → ℝ) (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  let hHat := trswAvgDepth (Ubar j k) (Ubar (j + 1) k)
  let uHat := trswAvgVelX (Ubar j k) (Ubar (j + 1) k)
  let vHat := trswAvgVelY (Ubar j k) (Ubar (j + 1) k)
  let bHat := trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k)
  let lamM := trswLamMinusX2D (uMx j k) (uPx j k); let lamP := trswLamPlusX2D (uMx j k) (uPx j k)
  let ubM := switchedStateMinus ψ (Km j k) (Kp j k) (uMx j k) (uPx j k)
  let ubP := switchedStatePlus ψ (Km j k) (Kp j k) (uMx j k) (uPx j k)
  lcdPccuFluxX2D (trswR2DX hHat uHat vHat bHat) (trswRInv2DX hHat uHat vHat bHat)
    (lcdDiagP eps0 (lamM 0) (lamP 3) lamM lamP) (lcdDiagM eps0 (lamM 0) (lamP 3) lamM lamP)
    (lcdDiagQ eps0 (lamM 0) (lamP 3) lamM lamP) (Km j k) (Kp j k) ubM ubP

/-- Concrete $y$-direction 2-D TRSW LCD-PCCU numerical flux
$\bm{\mathcal{L}}^{\mathrm{LCD}}_{j,k+1/2}$ built from `trswR1D` and `trswRInv1D`. -/
noncomputable def trswLcdPccuFluxY2D (eps0 : ℝ) (ψ : ℝ → ℝ)
    (Lm Lp uMy uPy : ℤ → ℤ → Fin 4 → ℝ) (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  let hHat := trswAvgDepth (Ubar j k) (Ubar j (k + 1))
  let uHat := trswAvgVelX (Ubar j k) (Ubar j (k + 1))
  let vHat := trswAvgVelY (Ubar j k) (Ubar j (k + 1))
  let bHat := trswAvgBuoyancy (Ubar j k) (Ubar j (k + 1))
  let lamM := trswLamMinus1D (uMy j k) (uPy j k); let lamP := trswLamPlus1D (uMy j k) (uPy j k)
  let ubM := switchedStateMinus ψ (Lm j k) (Lp j k) (uMy j k) (uPy j k)
  let ubP := switchedStatePlus ψ (Lm j k) (Lp j k) (uMy j k) (uPy j k)
  lcdPccuFluxY2D (trswR1D hHat uHat vHat bHat) (trswRInv1D hHat uHat vHat bHat)
    (lcdDiagP eps0 (lamM 0) (lamP 3) lamM lamP) (lcdDiagM eps0 (lamM 0) (lamP 3) lamM lamP)
    (lcdDiagQ eps0 (lamM 0) (lamP 3) lamM lamP) (Lm j k) (Lp j k) ubM ubP

/-- Concrete dimension-by-dimension semi-discrete 2-D TRSW LCD-PCCU finite-volume operator. -/
noncomputable def trswLcdPccuSemiDiscrete2D (dx dy eps0 : ℝ) (ψ : ℝ → ℝ)
    (Km Kp uMx uPx Lm Lp uMy uPy : (ℤ → ℤ → Fin 4 → ℝ) → ℤ → ℤ → Fin 4 → ℝ)
    (Ubar : ℤ → ℤ → Fin 4 → ℝ) (j k : ℤ) : Fin 4 → ℝ :=
  lcdPccuSemiDiscrete2D dx dy
    (trswLcdPccuFluxX2D eps0 ψ (Km Ubar) (Kp Ubar) (uMx Ubar) (uPx Ubar) Ubar)
    (trswLcdPccuFluxY2D eps0 ψ (Lm Ubar) (Lp Ubar) (uMy Ubar) (uPy Ubar) Ubar) j k

/-- End-to-end 2-D TRSW well-balancedness and 3-stage SSP-RK3 preservation on any physically
admissible 2-D discrete steady state whose directional global fluxes are constant along rows ($x$)
and columns ($y$). -/
theorem wellBalanced_trswLcdPccu2D_of_steady (dx dy dt : ℝ) {eps0 : ℝ} (heps : 0 ≤ eps0)
    {ψ : ℝ → ℝ} (hψ : ψ 0 = 0)
    (Km Kp uMx uPx Lm Lp uMy uPy : (ℤ → ℤ → Fin 4 → ℝ) → ℤ → ℤ → Fin 4 → ℝ)
    {Ubar : ℤ → ℤ → Fin 4 → ℝ} {Khat Lhat : ℤ → Fin 4 → ℝ}
    (hAdm : ∀ j k : ℤ, IsAdmissibleTRSW (Ubar j k))
    (hKm : ∀ j k : ℤ, Km Ubar j k = Khat k) (hKp : ∀ j k : ℤ, Kp Ubar j k = Khat k)
    (hLm : ∀ j k : ℤ, Lm Ubar j k = Lhat j) (hLp : ∀ j k : ℤ, Lp Ubar j k = Lhat j) :
    (∀ j k : ℤ, trswLcdPccuFluxX2D eps0 ψ (Km Ubar) (Kp Ubar) (uMx Ubar) (uPx Ubar) Ubar j k =
        Khat k) ∧
      (∀ j k : ℤ, trswLcdPccuFluxY2D eps0 ψ (Lm Ubar) (Lp Ubar) (uMy Ubar) (uPy Ubar) Ubar j k =
        Lhat j) ∧
      (∀ j k : ℤ, trswLcdPccuSemiDiscrete2D dx dy eps0 ψ Km Kp uMx uPx Lm Lp uMy uPy Ubar j k =
        0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (trswLcdPccuSemiDiscrete2D dx dy eps0 ψ Km Kp uMx uPx Lm Lp uMy uPy) dt Ubar 3 = Ubar := by
  have hRx : ∀ j k : ℤ, trswR2DX (trswAvgDepth (Ubar j k) (Ubar (j + 1) k))
      (trswAvgVelX (Ubar j k) (Ubar (j + 1) k)) (trswAvgVelY (Ubar j k) (Ubar (j + 1) k))
      (trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k)) *
      trswRInv2DX (trswAvgDepth (Ubar j k) (Ubar (j + 1) k))
      (trswAvgVelX (Ubar j k) (Ubar (j + 1) k)) (trswAvgVelY (Ubar j k) (Ubar (j + 1) k))
      (trswAvgBuoyancy (Ubar j k) (Ubar (j + 1) k)) = 1 := fun j k ↦ by
    obtain ⟨hh, hb⟩ := (hAdm j k).avg_depth_and_buoyancy_pos (hAdm (j + 1) k)
    exact trswR2DX_mul_trswRInv2DX hh hb _ _
  have hRy : ∀ j k : ℤ, trswR1D (trswAvgDepth (Ubar j k) (Ubar j (k + 1)))
      (trswAvgVelX (Ubar j k) (Ubar j (k + 1))) (trswAvgVelY (Ubar j k) (Ubar j (k + 1)))
      (trswAvgBuoyancy (Ubar j k) (Ubar j (k + 1))) *
      trswRInv1D (trswAvgDepth (Ubar j k) (Ubar j (k + 1)))
      (trswAvgVelX (Ubar j k) (Ubar j (k + 1))) (trswAvgVelY (Ubar j k) (Ubar j (k + 1)))
      (trswAvgBuoyancy (Ubar j k) (Ubar j (k + 1))) = 1 := fun j k ↦ by
    obtain ⟨hh, hb⟩ := (hAdm j k).avg_depth_and_buoyancy_pos (hAdm j (k + 1))
    exact trswR1D_mul_trswRInv1D hh hb _ _
  exact wellBalanced_lcdPccu2D_of_steady dx dy dt heps
    (fun u j k ↦ trswR2DX (trswAvgDepth (u j k) (u (j + 1) k))
      (trswAvgVelX (u j k) (u (j + 1) k)) (trswAvgVelY (u j k) (u (j + 1) k))
      (trswAvgBuoyancy (u j k) (u (j + 1) k)))
    (fun u j k ↦ trswRInv2DX (trswAvgDepth (u j k) (u (j + 1) k))
      (trswAvgVelX (u j k) (u (j + 1) k)) (trswAvgVelY (u j k) (u (j + 1) k))
      (trswAvgBuoyancy (u j k) (u (j + 1) k)))
    (fun u j k ↦ trswR1D (trswAvgDepth (u j k) (u j (k + 1)))
      (trswAvgVelX (u j k) (u j (k + 1))) (trswAvgVelY (u j k) (u j (k + 1)))
      (trswAvgBuoyancy (u j k) (u j (k + 1))))
    (fun u j k ↦ trswRInv1D (trswAvgDepth (u j k) (u j (k + 1)))
      (trswAvgVelX (u j k) (u j (k + 1))) (trswAvgVelY (u j k) (u j (k + 1)))
      (trswAvgBuoyancy (u j k) (u j (k + 1))))
    (fun u j k ↦ trswLamMinusX2D (uMx u j k) (uPx u j k) 0)
    (fun u j k ↦ trswLamPlusX2D (uMx u j k) (uPx u j k) 3)
    (fun u j k ↦ trswLamMinus1D (uMy u j k) (uPy u j k) 0)
    (fun u j k ↦ trswLamPlus1D (uMy u j k) (uPy u j k) 3)
    (fun u j k ↦ trswLamMinusX2D (uMx u j k) (uPx u j k))
    (fun u j k ↦ trswLamPlusX2D (uMx u j k) (uPx u j k))
    (fun u j k ↦ trswLamMinus1D (uMy u j k) (uPy u j k))
    (fun u j k ↦ trswLamPlus1D (uMy u j k) (uPy u j k))
    Km Kp
    (fun u j k ↦ switchedStateMinus ψ (Km u j k) (Kp u j k) (uMx u j k) (uPx u j k))
    (fun u j k ↦ switchedStatePlus ψ (Km u j k) (Kp u j k) (uMx u j k) (uPx u j k))
    Lm Lp
    (fun u j k ↦ switchedStateMinus ψ (Lm u j k) (Lp u j k) (uMy u j k) (uPy u j k))
    (fun u j k ↦ switchedStatePlus ψ (Lm u j k) (Lp u j k) (uMy u j k) (uPy u j k))
    hKm hKp (fun j k ↦ switchedState_eq_of_flux_eq hψ (by rw [hKm j k, hKp j k]) _ _) hRx
    hLm hLp (fun j k ↦ switchedState_eq_of_flux_eq hψ (by rw [hLm j k, hLp j k]) _ _) hRy

/-- Two-Gaussian-hump 2-D bottom topography $Z(x, y)$ with amplitude $0.5$ on $x < 0$ and $0.6$ on
$x \ge 0$. -/
noncomputable def trswExample8Topography (x y : ℝ) : ℝ :=
  if x < 0 then 0.5 * Real.exp (-100 * ((x + 0.5) ^ 2 + (y + 0.5) ^ 2))
  else 0.6 * Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.5) ^ 2))
/-- Unperturbed background state $(h, u, v, b)$ over `trswExample8Topography`. -/
noncomputable def trswExample8SteadyInit (x y : ℝ) : Fin 4 → ℝ :=
  if x ^ 2 + y ^ 2 < 0.25 then trswState (3 - trswExample8Topography x y) 0 0 (4 / 3)
  else trswState (2 - trswExample8Topography x y) 0 0 3
/-- Perturbed initial conservative state for the 2-D small-perturbation benchmark. -/
noncomputable def trswExample8Init (x y : ℝ) : Fin 4 → ℝ :=
  if 0.01 < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < 0.09 then
    trswState (3.1 - trswExample8Topography x y) 0 0 (4 / 3)
  else if (0.09 < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < 0.25) ∨ x ^ 2 + y ^ 2 < 0.01 then
    trswState (3 - trswExample8Topography x y) 0 0 (4 / 3)
  else trswState (2 - trswExample8Topography x y) 0 0 3

/-- Sharp bounds $0 \le Z(x, y) \le 3 / 5$ for `trswExample8Topography` across $\mathbb{R}^2$. -/
theorem trswExample8Topography_bounds (x y : ℝ) :
    0 ≤ trswExample8Topography x y ∧ trswExample8Topography x y ≤ 3 / 5 := by
  dsimp only [trswExample8Topography]; split_ifs
  · have hexp : Real.exp (-100 * ((x + 0.5) ^ 2 + (y + 0.5) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x + 0.5), sq_nonneg (y + 0.5)])
    exact ⟨by positivity, by linarith⟩
  · have hexp : Real.exp (-100 * ((x - 0.5) ^ 2 + (y - 0.5) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0.5), sq_nonneg (y - 0.5)])
    exact ⟨by positivity, by linarith⟩

/-- Global physical admissibility of `trswExample8SteadyInit` across all $(x, y) \in \mathbb{R}^2$.
-/
theorem isAdmissibleTRSW_trswExample8SteadyInit (x y : ℝ) :
    IsAdmissibleTRSW (trswExample8SteadyInit x y) := by
  have hZ := (trswExample8Topography_bounds x y).2
  dsimp only [trswExample8SteadyInit]
  split_ifs <;> rw [isAdmissibleTRSW_trswState_iff] <;> exact ⟨by linarith, by norm_num⟩

/-- Global physical admissibility of `trswExample8Init` across all $(x, y) \in \mathbb{R}^2$. -/
theorem isAdmissibleTRSW_trswExample8Init (x y : ℝ) :
    IsAdmissibleTRSW (trswExample8Init x y) := by
  have hZ := (trswExample8Topography_bounds x y).2
  dsimp only [trswExample8Init]
  split_ifs <;> rw [isAdmissibleTRSW_trswState_iff] <;> exact ⟨by linarith, by norm_num⟩

/-- Initial conservative state for the 2-D circular radial dam-break benchmark over flat bottom. -/
noncomputable def trswExample9Init (x y : ℝ) : Fin 4 → ℝ :=
  if x ^ 2 + y ^ 2 < 0.25 then trswState 1.5 0 0 1 else trswState 1.2 0 0 1.5

/-- Global physical admissibility of `trswExample9Init` across all $(x, y) \in \mathbb{R}^2$. -/
theorem isAdmissibleTRSW_trswExample9Init (x y : ℝ) :
    IsAdmissibleTRSW (trswExample9Init x y) := by
  dsimp only [trswExample9Init]
  split_ifs <;> exact isAdmissibleTRSW_trswState_iff.mpr (by norm_num)

/-- Localized Gaussian buoyancy anomaly $b(x, y, 0) = 1 + \frac{1}{2}\exp(-(\frac{1}{50}x^2 +
\frac{1}{2}y^2))$ on the equatorial $\beta$-plane. -/
noncomputable def trswExample10Buoyancy (x y : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.exp (-((1 / 50 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))
/-- Initial conservative state $(1, 0, 0, b(x, y, 0))^\top$ on the equatorial $\beta$-plane. -/
noncomputable def trswExample10Init (x y : ℝ) : Fin 4 → ℝ :=
  trswState 1 0 0 (trswExample10Buoyancy x y)

/-- Equatorial $\beta$-plane Coriolis identity $f(y) = y$, sharp buoyancy bounds
$1 < b(x, y, 0) \le 3 / 2$, and global physical admissibility of `trswExample10Init`. -/
theorem trswExample10_coriolis_buoyancy_and_admissible (x y : ℝ) :
    trswCoriolis 0 1 y = y ∧
      1 < trswExample10Buoyancy x y ∧ trswExample10Buoyancy x y ≤ 3 / 2 ∧
      IsAdmissibleTRSW (trswExample10Init x y) := by
  have hgt : 1 < trswExample10Buoyancy x y := by
    dsimp only [trswExample10Buoyancy]
    linarith [Real.exp_pos (-((1 / 50 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))]
  have hle : trswExample10Buoyancy x y ≤ 3 / 2 := by
    dsimp only [trswExample10Buoyancy]
    have hexp : Real.exp (-((1 / 50 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])
    linarith
  exact ⟨by rw [trswCoriolis_def]; ring, hgt, hle,
    isAdmissibleTRSW_trswState_iff.mpr ⟨zero_lt_one, by linarith⟩⟩

end TRSWSchemeAndBenchmarks2D

end Papers.arxiv_2405_01929
