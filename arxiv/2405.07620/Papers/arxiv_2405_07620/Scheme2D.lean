module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Alexander Kurganov, Ruixiao
   Xin, "New Low-Dissipation Central-Upwind Schemes. Part II", arXiv:2405.07620 (v1),
   https://arxiv.org/abs/2405.07620, DOI: https://doi.org/10.1007/s10915-025-02845-w.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07620.Projection2D
public import Papers.arxiv_2405_07620.Scheme1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Semi-Discrete New LDCU Scheme and Contact-Vortex Resolution

Formalization of Sections 2.3–2.3.1 (Eqs. (2.17)–(2.19), 2-D built-in anti-diffusion
`L501–549`, and Remark 2.2 `L550–566`) of S. Chu, A. Kurganov, and R. Xin, *New Low-Dissipation
Central-Upwind Schemes. Part II* (`CKX_Ustar.tex`):

1. **2-D HLL star states, interface star velocities, and directional weights (`L506–549`)**:
   intermediate states `starState2DX` / `starState2DY`, interface velocities `uStar2DX` /
   `vStar2DY`, directional weights `alphaStar2DX` / `alphaStar2DY`, exact $x \leftrightarrow y$
   transpose symmetries via `eulerSwapXY`, and exact 1-D reduction via `embedEuler1Dto2D`.
2. **2-D built-in anti-diffusion (`L502–543`), subcell derivation, and energy index-order
   analysis**:
   repaired anti-diffusion amplitudes `qRho2DX`, `qMomY2DX`, `qEnergy2DX`, `qVec2DX` and
   $y$-directional `qRho2DY`, `qMomX2DY`, `qEnergy2DY`, `qVec2DY`, exact vector identity
   `qVec2DX_eq_subcell_diff` connecting `qVec2DX` to `subcellState2DL - subcellState2DR` at
   `UInt = starState2DX`, and formal discrepancy identities / counterexamples for the printed
   $q^E$ index swap (`L513–517`, `L538–542`) in `qEnergy2DXPrinted_sub_repaired`,
   `qEnergy2DYPrinted_sub_repaired`, and `erratum2_air_printed_qEnergy_counterexample`.
3. **2-D LDCU numerical fluxes (Eqs. (2.18)–(2.19)) and exact contact-vortex resolution**:
   modified fluxes `ldcuFlux2DX` / `ldcuFlux2DY`, collapse to `hllStarFlux` / `hllFlux` when
   anti-diffusion amplitudes vanish, diagonal consistency `ldcuFlux2DX_self` / `ldcuFlux2DY_self`,
   exact 1-D reduction `ldcuFlux2DX_embedEuler1Dto2D`, and exact resolution of isolated 2-D
   contact-vortex discontinuities with arbitrary jumps in both $\rho$ and transverse velocity
   (`ldcuFlux2DX_contact_exact`, `ldcuFlux2DY_contact_exact`).
4. **2-D semi-discrete scheme (Eq. (2.17)), conservation, Remark 2.2 desingularization, and
   sheared-air witness**:
   interface fluxes `ldcuSemiDiscreteFlux2DX` / `ldcuSemiDiscreteFlux2DY`, semi-discrete RHS
   `ldcuSemiDiscreteRHS2D` built on `conservativeDiv2D`, discrete and continuous-time rectangular
   conservation (`sum_Icc_ldcuSemiDiscreteRHS2D`, `sum_Icc_conservativeUpdate_ldcu2D`,
   `hasDerivAt_sum_Icc_ldcuSemiDiscrete2D`), Remark 2.2 desingularized fluxes `ldcuFlux2DXDesing` /
   `ldcuFlux2DYDesing`, and a $\gamma = 7 / 5$ sheared-air witness `air_2d_scheme_witness`.

## Main declarations

- `Papers.arxiv_2405_07620`: `starState2DX`, `starState2DY`, `uStar2DX`, `vStar2DY`,
  `alphaStar2DX`, `alphaStar2DY`, `qRho2DX`, `qMomY2DX`, `qEnergy2DX`, `qEnergy2DXPrinted`,
  `qVec2DX`, `qVec2DXPrinted`, `qRho2DY`, `qMomX2DY`, `qEnergy2DY`, `qEnergy2DYPrinted`,
  `qVec2DY`, `qVec2DYPrinted`, `qVec2DX_eq_subcell_diff`, `qEnergy2DXPrinted_sub_repaired`,
  `qEnergy2DYPrinted_sub_repaired`, `erratum2_air_printed_qEnergy_counterexample`,
  `ldcuFlux2DX`, `ldcuFlux2DY`, `ldcuFlux2DX_self`, `ldcuFlux2DY_self`,
  `ldcuFlux2DX_embedEuler1Dto2D`, `ldcuFlux2DX_contact_exact`, `ldcuFlux2DY_contact_exact`,
  `ldcuSemiDiscreteFlux2DX`, `ldcuSemiDiscreteFlux2DY`, `ldcuSemiDiscreteRHS2D`,
  `sum_Icc_ldcuSemiDiscreteRHS2D`, `sum_Icc_conservativeUpdate_ldcu2D`,
  `hasDerivAt_sum_Icc_ldcuSemiDiscrete2D`, `ldcuFlux2DXDesing`, `ldcuFlux2DYDesing`,
  `air_2d_scheme_witness`.

## Source correspondence

- `CKX_Ustar.tex`:
  - Eqs. (2.17)–(2.19) (Section 2.3, `L408–430`): `ldcuFlux2DX`,
    `ldcuFlux2DY`, `ldcuSemiDiscreteFlux2DX`, `ldcuSemiDiscreteFlux2DY`,
    `ldcuSemiDiscreteRHS2D`, `sum_Icc_ldcuSemiDiscreteRHS2D`,
    `hasDerivAt_sum_Icc_ldcuSemiDiscrete2D`.
  - Section 2.3.1 (`L501–549`): `starState2DX`, `starState2DY`, `uStar2DX`, `vStar2DY`,
    `alphaStar2DX`, `alphaStar2DY`, `qRho2DX`, `qMomY2DX`, `qEnergy2DX`, `qVec2DX`,
    `qRho2DY`, `qMomX2DY`, `qEnergy2DY`, `qVec2DY`, `qVec2DX_eq_subcell_diff`,
    `ldcuFlux2DX_contact_exact`, `ldcuFlux2DY_contact_exact`.
  - Remark 2.2 (`L550–566`): `ldcuFlux2DXDesing`, `ldcuFlux2DYDesing`.

## Formalization notes

- **Wave-speed index order in 2-D energy anti-diffusion (Section 2.3.1, `L513–517` and
  `L538–542`)**: in $q^E_{j+1/2,k}$ and $q^E_{j,k+1/2}$, the printed formulas place $a^{*,+}$
  ($b^{*,+}$) in the first denominator and $a^{*,-}$ ($b^{*,-}$) in the second denominator,
  reversing the sign of the transverse kinetic-energy jump from the subcell difference
  $\bar E^{\mathrm{int},L} - \bar E^{\mathrm{int},R}$ (`L476–483`). Formal discrepancy identities
  and counterexamples are provided in `qEnergy2DXPrinted_sub_repaired`,
  `qEnergy2DYPrinted_sub_repaired`, and `erratum2_air_printed_qEnergy_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler

/-! ### 1. 2-D HLL Star States, Interface Velocities, and Swap Symmetries (`L506–549`) -/

section StarStates2D

/-- Intermediate $x$-directional HLL star state $\mathbf{U}^*_{j+1/2,k}$ (`L507–508`). -/
@[expose] def starState2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllState aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR)

/-- Definitional unfolding of `starState2DX`. -/
theorem starState2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    starState2DX γ aMinus aPlus UL UR =
      hllState aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) := rfl

/-- Intermediate $y$-directional HLL star state $\mathbf{U}^*_{j,k+1/2}$ (`L532–533`). -/
@[expose] def starState2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllState bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR)

/-- Definitional unfolding of `starState2DY`. -/
theorem starState2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    starState2DY γ bMinus bPlus UL UR =
      hllState bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) := rfl

/-- Exact $x \leftrightarrow y$ transpose relation for `starState2DY`. -/
theorem starState2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    starState2DY γ bMinus bPlus UL UR =
      eulerSwapXY (starState2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [starState2DY_def, starState2DX_def, hllState_def, hllState_def,
    eulerFlux2DY_eq_swap γ UL, eulerFlux2DY_eq_swap γ UR]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]

/-- Dual $x \leftrightarrow y$ transpose relation for `starState2DX`. -/
theorem starState2DX_eq_swap (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    starState2DX γ aMinus aPlus UL UR =
      eulerSwapXY (starState2DY γ aMinus aPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [starState2DY_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive, eulerSwapXY_involutive]

/-- Exact 1-D reduction of `starState2DX` under `embedEuler1Dto2D`. -/
theorem starState2DX_embedEuler1Dto2D (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    starState2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      embedEuler1Dto2D (starState1D γ aMinus aPlus UL UR) := by
  rw [starState2DX_def, starState1D_def, hllState_def, hllState_def,
    eulerFlux2DX_embedEuler1Dto2D, eulerFlux2DX_embedEuler1Dto2D]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]

/-- Intermediate $x$-interface velocity $u^*_{j+1/2,k} = (\rho u)^*_{j+1/2,k} / \rho^*_{j+1/2,k}$
(`L508`). -/
@[expose] def uStar2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (starState2DX γ aMinus aPlus UL UR).2.1 0 / (starState2DX γ aMinus aPlus UL UR).1

theorem uStar2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    uStar2DX γ aMinus aPlus UL UR =
      (starState2DX γ aMinus aPlus UL UR).2.1 0 / (starState2DX γ aMinus aPlus UL UR).1 := rfl

/-- Intermediate $y$-interface velocity $v^*_{j,k+1/2} = (\rho v)^*_{j,k+1/2} / \rho^*_{j,k+1/2}$
(`L533`). -/
@[expose] def vStar2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (starState2DY γ bMinus bPlus UL UR).2.1 1 / (starState2DY γ bMinus bPlus UL UR).1

theorem vStar2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    vStar2DY γ bMinus bPlus UL UR =
      (starState2DY γ bMinus bPlus UL UR).2.1 1 / (starState2DY γ bMinus bPlus UL UR).1 := rfl

/-- Exact $x \leftrightarrow y$ transpose identity `vStar2DY = uStar2DX ∘ swap`. -/
theorem vStar2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    vStar2DY γ bMinus bPlus UL UR =
      uStar2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [vStar2DY_def, uStar2DX_def, starState2DY_eq_swap, eulerSwapXY_momentum_one, eulerSwapXY_fst]

/-- Dual $x \leftrightarrow y$ transpose identity `uStar2DX = vStar2DY ∘ swap`. -/
theorem uStar2DX_eq_swap (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    uStar2DX γ aMinus aPlus UL UR =
      vStar2DY γ aMinus aPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [vStar2DY_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive]

/-- Exact 1-D reduction of `uStar2DX` under `embedEuler1Dto2D`. -/
theorem uStar2DX_embedEuler1Dto2D (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    uStar2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      uStar1D γ aMinus aPlus UL UR := by
  rw [uStar2DX_def, uStar1D_def, starState2DX_embedEuler1Dto2D,
    embedEuler1Dto2D_momentum_zero, embedEuler1Dto2D_fst]

/-- Directional $x$-interface anti-diffusion coefficient $\alpha^*_{j+1/2,k}$ (`L522–523`). -/
@[expose] def alphaStar2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  alphaInt1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR)

theorem alphaStar2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    alphaStar2DX γ aMinus aPlus UL UR =
      alphaInt1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR) := rfl

/-- Directional $y$-interface anti-diffusion coefficient $\alpha^*_{j,k+1/2}$ (`L547–548`). -/
@[expose] def alphaStar2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  alphaInt1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR)

theorem alphaStar2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    alphaStar2DY γ bMinus bPlus UL UR =
      alphaInt1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR) := rfl

theorem alphaStar2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    alphaStar2DY γ bMinus bPlus UL UR =
      alphaStar2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [alphaStar2DY_def, alphaStar2DX_def, vStar2DY_eq_swap]

theorem alphaStar2DX_eq_swap (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    alphaStar2DX γ aMinus aPlus UL UR =
      alphaStar2DY γ aMinus aPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [alphaStar2DY_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive]

theorem alphaStar2DX_embedEuler1Dto2D (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    alphaStar2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      alphaStar1D γ aMinus aPlus UL UR := by
  rw [alphaStar2DX_def, alphaStar1D_def, uStar2DX_embedEuler1Dto2D]

end StarStates2D

/-! ### 2. 2-D Built-In Anti-Diffusion Terms, Subcell Derivation, and Erratum 2 (`L502–549`) -/

section AntiDiffusion2D

/-- Minmod-limited $x$-interface density anti-diffusion amplitude $q^\rho_{j+1/2,k}$
(`L509–510`). -/
@[expose] def qRho2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  subcellDelta1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR) UL.1
    (starState2DX γ aMinus aPlus UL UR).1 UR.1

theorem qRho2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qRho2DX γ aMinus aPlus UL UR =
      subcellDelta1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR) UL.1
        (starState2DX γ aMinus aPlus UL UR).1 UR.1 := rfl

theorem qRho2DX_eq_minmod (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qRho2DX γ aMinus aPlus UL UR =
      minmod (-(aMinus - uStar2DX γ aMinus aPlus UL UR) *
          ((starState2DX γ aMinus aPlus UL UR).1 - UL.1))
        ((aPlus - uStar2DX γ aMinus aPlus UL UR) *
          (UR.1 - (starState2DX γ aMinus aPlus UL UR).1)) := by
  rw [qRho2DX_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
  congr 1; ring

/-- Minmod-limited $x$-interface transverse momentum anti-diffusion amplitude $q^{\rho v}_{j+1/2,k}$
(`L511–512`). -/
@[expose] def qMomY2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  subcellDelta1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR) (UL.2.1 1)
    ((starState2DX γ aMinus aPlus UL UR).2.1 1) (UR.2.1 1)

theorem qMomY2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qMomY2DX γ aMinus aPlus UL UR =
      subcellDelta1D aMinus aPlus (uStar2DX γ aMinus aPlus UL UR) (UL.2.1 1)
        ((starState2DX γ aMinus aPlus UL UR).2.1 1) (UR.2.1 1) := rfl

theorem qMomY2DX_eq_minmod (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qMomY2DX γ aMinus aPlus UL UR =
      minmod (-(aMinus - uStar2DX γ aMinus aPlus UL UR) *
          ((starState2DX γ aMinus aPlus UL UR).2.1 1 - UL.2.1 1))
        ((aPlus - uStar2DX γ aMinus aPlus UL UR) *
          (UR.2.1 1 - (starState2DX γ aMinus aPlus UL UR).2.1 1)) := by
  rw [qMomY2DX_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
  congr 1; ring

/-- Repaired $x$-interface energy anti-diffusion amplitude $q^E_{j+1/2,k}$ (`L513–517`), placing
$a^{*,-}_{j+1/2,k}$ in the first denominator and $a^{*,+}_{j+1/2,k}$ in the second denominator to
match $\bar E^{\mathrm{int},L}_{j+1/2,k} - \bar E^{\mathrm{int},R}_{j+1/2,k}$. -/
@[expose] def qEnergy2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uStar := uStar2DX γ aMinus aPlus UL UR
  let aStarMinus := aMinus - uStar
  let aStarPlus := aPlus - uStar
  let ρStar := (starState2DX γ aMinus aPlus UL UR).1
  let myStar := (starState2DX γ aMinus aPlus UL UR).2.1 1
  let qρ := qRho2DX γ aMinus aPlus UL UR
  let qmy := qMomY2DX γ aMinus aPlus UL UR
  (aStarPlus * aStarMinus / (aPlus - aMinus)) *
    ((myStar + qmy / aStarMinus) ^ 2 / (2 * (ρStar + qρ / aStarMinus)) -
      (myStar + qmy / aStarPlus) ^ 2 / (2 * (ρStar + qρ / aStarPlus))) +
    uStar ^ 2 / 2 * qρ

theorem qEnergy2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DX γ aMinus aPlus UL UR =
      ((aPlus - uStar2DX γ aMinus aPlus UL UR) * (aMinus - uStar2DX γ aMinus aPlus UL UR) /
          (aPlus - aMinus)) *
        (((starState2DX γ aMinus aPlus UL UR).2.1 1 +
            qMomY2DX γ aMinus aPlus UL UR / (aMinus - uStar2DX γ aMinus aPlus UL UR)) ^ 2 /
          (2 * ((starState2DX γ aMinus aPlus UL UR).1 +
            qRho2DX γ aMinus aPlus UL UR / (aMinus - uStar2DX γ aMinus aPlus UL UR))) -
          ((starState2DX γ aMinus aPlus UL UR).2.1 1 +
            qMomY2DX γ aMinus aPlus UL UR / (aPlus - uStar2DX γ aMinus aPlus UL UR)) ^ 2 /
          (2 * ((starState2DX γ aMinus aPlus UL UR).1 +
            qRho2DX γ aMinus aPlus UL UR / (aPlus - uStar2DX γ aMinus aPlus UL UR)))) +
        uStar2DX γ aMinus aPlus UL UR ^ 2 / 2 * qRho2DX γ aMinus aPlus UL UR := rfl

/-- Verbatim printed $x$-interface energy anti-diffusion amplitude (`L513–517`) with $a^{*,+}$ in
the first fraction and $a^{*,-}$ in the second fraction (Erratum 2). -/
@[expose] def qEnergy2DXPrinted (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uStar := uStar2DX γ aMinus aPlus UL UR
  let aStarMinus := aMinus - uStar
  let aStarPlus := aPlus - uStar
  let ρStar := (starState2DX γ aMinus aPlus UL UR).1
  let myStar := (starState2DX γ aMinus aPlus UL UR).2.1 1
  let qρ := qRho2DX γ aMinus aPlus UL UR
  let qmy := qMomY2DX γ aMinus aPlus UL UR
  (aStarPlus * aStarMinus / (aPlus - aMinus)) *
    ((myStar + qmy / aStarPlus) ^ 2 / (2 * (ρStar + qρ / aStarPlus)) -
      (myStar + qmy / aStarMinus) ^ 2 / (2 * (ρStar + qρ / aStarMinus))) +
    uStar ^ 2 / 2 * qρ

theorem qEnergy2DXPrinted_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DXPrinted γ aMinus aPlus UL UR =
      ((aPlus - uStar2DX γ aMinus aPlus UL UR) * (aMinus - uStar2DX γ aMinus aPlus UL UR) /
          (aPlus - aMinus)) *
        (((starState2DX γ aMinus aPlus UL UR).2.1 1 +
            qMomY2DX γ aMinus aPlus UL UR / (aPlus - uStar2DX γ aMinus aPlus UL UR)) ^ 2 /
          (2 * ((starState2DX γ aMinus aPlus UL UR).1 +
            qRho2DX γ aMinus aPlus UL UR / (aPlus - uStar2DX γ aMinus aPlus UL UR))) -
          ((starState2DX γ aMinus aPlus UL UR).2.1 1 +
            qMomY2DX γ aMinus aPlus UL UR / (aMinus - uStar2DX γ aMinus aPlus UL UR)) ^ 2 /
          (2 * ((starState2DX γ aMinus aPlus UL UR).1 +
            qRho2DX γ aMinus aPlus UL UR / (aMinus - uStar2DX γ aMinus aPlus UL UR)))) +
        uStar2DX γ aMinus aPlus UL UR ^ 2 / 2 * qRho2DX γ aMinus aPlus UL UR := rfl

/-- Repaired $x$-directional built-in anti-diffusion vector $\mathbf{q}_{j+1/2,k}$ (`L502`). -/
@[expose] def qVec2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  alphaStar2DX γ aMinus aPlus UL UR •
    mkEuler2D
      (qRho2DX γ aMinus aPlus UL UR)
      (uStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR)
      (qMomY2DX γ aMinus aPlus UL UR)
      (qEnergy2DX γ aMinus aPlus UL UR)

theorem qVec2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DX γ aMinus aPlus UL UR =
      alphaStar2DX γ aMinus aPlus UL UR •
        mkEuler2D
          (qRho2DX γ aMinus aPlus UL UR)
          (uStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR)
          (qMomY2DX γ aMinus aPlus UL UR)
          (qEnergy2DX γ aMinus aPlus UL UR) := rfl

@[simp, grind =]
theorem qVec2DX_fst (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DX γ aMinus aPlus UL UR).1 =
      alphaStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR := rfl

@[simp, grind =]
theorem qVec2DX_momentum_zero (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DX γ aMinus aPlus UL UR).2.1 0 =
      alphaStar2DX γ aMinus aPlus UL UR *
        (uStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR) := rfl

@[simp, grind =]
theorem qVec2DX_momentum_one (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DX γ aMinus aPlus UL UR).2.1 1 =
      alphaStar2DX γ aMinus aPlus UL UR * qMomY2DX γ aMinus aPlus UL UR := rfl

@[simp, grind =]
theorem qVec2DX_energy (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DX γ aMinus aPlus UL UR).2.2 =
      alphaStar2DX γ aMinus aPlus UL UR * qEnergy2DX γ aMinus aPlus UL UR := rfl

/-- Printed $x$-directional anti-diffusion vector using `qEnergy2DXPrinted` (`L513–517`). -/
@[expose] def qVec2DXPrinted (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  alphaStar2DX γ aMinus aPlus UL UR •
    mkEuler2D
      (qRho2DX γ aMinus aPlus UL UR)
      (uStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR)
      (qMomY2DX γ aMinus aPlus UL UR)
      (qEnergy2DXPrinted γ aMinus aPlus UL UR)

theorem qVec2DXPrinted_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DXPrinted γ aMinus aPlus UL UR =
      alphaStar2DX γ aMinus aPlus UL UR •
        mkEuler2D
          (qRho2DX γ aMinus aPlus UL UR)
          (uStar2DX γ aMinus aPlus UL UR * qRho2DX γ aMinus aPlus UL UR)
          (qMomY2DX γ aMinus aPlus UL UR)
          (qEnergy2DXPrinted γ aMinus aPlus UL UR) := rfl

/-- Minmod-limited $y$-interface density anti-diffusion amplitude $q^\rho_{j,k+1/2}$
(`L534–535`). -/
@[expose] def qRho2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  subcellDelta1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR) UL.1
    (starState2DY γ bMinus bPlus UL UR).1 UR.1

theorem qRho2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qRho2DY γ bMinus bPlus UL UR =
      subcellDelta1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR) UL.1
        (starState2DY γ bMinus bPlus UL UR).1 UR.1 := rfl

/-- Minmod-limited $y$-interface transverse momentum anti-diffusion amplitude $q^{\rho u}_{j,k+1/2}$
(`L536–537`). -/
@[expose] def qMomX2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  subcellDelta1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR) (UL.2.1 0)
    ((starState2DY γ bMinus bPlus UL UR).2.1 0) (UR.2.1 0)

theorem qMomX2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qMomX2DY γ bMinus bPlus UL UR =
      subcellDelta1D bMinus bPlus (vStar2DY γ bMinus bPlus UL UR) (UL.2.1 0)
        ((starState2DY γ bMinus bPlus UL UR).2.1 0) (UR.2.1 0) := rfl

/-- Repaired $y$-interface energy anti-diffusion amplitude $q^E_{j,k+1/2}$ (`L538–542`), placing
$b^{*,-}_{j,k+1/2}$ in the first denominator and $b^{*,+}_{j,k+1/2}$ in the second denominator. -/
@[expose] def qEnergy2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let vStar := vStar2DY γ bMinus bPlus UL UR
  let bStarMinus := bMinus - vStar
  let bStarPlus := bPlus - vStar
  let ρStar := (starState2DY γ bMinus bPlus UL UR).1
  let mxStar := (starState2DY γ bMinus bPlus UL UR).2.1 0
  let qρ := qRho2DY γ bMinus bPlus UL UR
  let qmx := qMomX2DY γ bMinus bPlus UL UR
  (bStarPlus * bStarMinus / (bPlus - bMinus)) *
    ((mxStar + qmx / bStarMinus) ^ 2 / (2 * (ρStar + qρ / bStarMinus)) -
      (mxStar + qmx / bStarPlus) ^ 2 / (2 * (ρStar + qρ / bStarPlus))) +
    vStar ^ 2 / 2 * qρ

theorem qEnergy2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DY γ bMinus bPlus UL UR =
      ((bPlus - vStar2DY γ bMinus bPlus UL UR) * (bMinus - vStar2DY γ bMinus bPlus UL UR) /
          (bPlus - bMinus)) *
        (((starState2DY γ bMinus bPlus UL UR).2.1 0 +
            qMomX2DY γ bMinus bPlus UL UR / (bMinus - vStar2DY γ bMinus bPlus UL UR)) ^ 2 /
          (2 * ((starState2DY γ bMinus bPlus UL UR).1 +
            qRho2DY γ bMinus bPlus UL UR / (bMinus - vStar2DY γ bMinus bPlus UL UR))) -
          ((starState2DY γ bMinus bPlus UL UR).2.1 0 +
            qMomX2DY γ bMinus bPlus UL UR / (bPlus - vStar2DY γ bMinus bPlus UL UR)) ^ 2 /
          (2 * ((starState2DY γ bMinus bPlus UL UR).1 +
            qRho2DY γ bMinus bPlus UL UR / (bPlus - vStar2DY γ bMinus bPlus UL UR)))) +
        vStar2DY γ bMinus bPlus UL UR ^ 2 / 2 * qRho2DY γ bMinus bPlus UL UR := rfl

/-- Verbatim printed $y$-interface energy anti-diffusion amplitude (`L538–542`) with $b^{*,+}$ in
the first fraction and $b^{*,-}$ in the second fraction (Erratum 2). -/
@[expose] def qEnergy2DYPrinted (γ bMinus bPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let vStar := vStar2DY γ bMinus bPlus UL UR
  let bStarMinus := bMinus - vStar
  let bStarPlus := bPlus - vStar
  let ρStar := (starState2DY γ bMinus bPlus UL UR).1
  let mxStar := (starState2DY γ bMinus bPlus UL UR).2.1 0
  let qρ := qRho2DY γ bMinus bPlus UL UR
  let qmx := qMomX2DY γ bMinus bPlus UL UR
  (bStarPlus * bStarMinus / (bPlus - bMinus)) *
    ((mxStar + qmx / bStarPlus) ^ 2 / (2 * (ρStar + qρ / bStarPlus)) -
      (mxStar + qmx / bStarMinus) ^ 2 / (2 * (ρStar + qρ / bStarMinus))) +
    vStar ^ 2 / 2 * qρ

theorem qEnergy2DYPrinted_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DYPrinted γ bMinus bPlus UL UR =
      ((bPlus - vStar2DY γ bMinus bPlus UL UR) * (bMinus - vStar2DY γ bMinus bPlus UL UR) /
          (bPlus - bMinus)) *
        (((starState2DY γ bMinus bPlus UL UR).2.1 0 +
            qMomX2DY γ bMinus bPlus UL UR / (bPlus - vStar2DY γ bMinus bPlus UL UR)) ^ 2 /
          (2 * ((starState2DY γ bMinus bPlus UL UR).1 +
            qRho2DY γ bMinus bPlus UL UR / (bPlus - vStar2DY γ bMinus bPlus UL UR))) -
          ((starState2DY γ bMinus bPlus UL UR).2.1 0 +
            qMomX2DY γ bMinus bPlus UL UR / (bMinus - vStar2DY γ bMinus bPlus UL UR)) ^ 2 /
          (2 * ((starState2DY γ bMinus bPlus UL UR).1 +
            qRho2DY γ bMinus bPlus UL UR / (bMinus - vStar2DY γ bMinus bPlus UL UR)))) +
        vStar2DY γ bMinus bPlus UL UR ^ 2 / 2 * qRho2DY γ bMinus bPlus UL UR := rfl

/-- Repaired $y$-directional built-in anti-diffusion vector $\mathbf{q}_{j,k+1/2}$ (`L527`). -/
@[expose] def qVec2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  alphaStar2DY γ bMinus bPlus UL UR •
    mkEuler2D
      (qRho2DY γ bMinus bPlus UL UR)
      (qMomX2DY γ bMinus bPlus UL UR)
      (vStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR)
      (qEnergy2DY γ bMinus bPlus UL UR)

theorem qVec2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DY γ bMinus bPlus UL UR =
      alphaStar2DY γ bMinus bPlus UL UR •
        mkEuler2D
          (qRho2DY γ bMinus bPlus UL UR)
          (qMomX2DY γ bMinus bPlus UL UR)
          (vStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR)
          (qEnergy2DY γ bMinus bPlus UL UR) := rfl

@[simp, grind =]
theorem qVec2DY_fst (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DY γ bMinus bPlus UL UR).1 =
      alphaStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR := rfl

@[simp, grind =]
theorem qVec2DY_momentum_zero (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DY γ bMinus bPlus UL UR).2.1 0 =
      alphaStar2DY γ bMinus bPlus UL UR * qMomX2DY γ bMinus bPlus UL UR := rfl

@[simp, grind =]
theorem qVec2DY_momentum_one (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DY γ bMinus bPlus UL UR).2.1 1 =
      alphaStar2DY γ bMinus bPlus UL UR *
        (vStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR) := rfl

@[simp, grind =]
theorem qVec2DY_energy (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (qVec2DY γ bMinus bPlus UL UR).2.2 =
      alphaStar2DY γ bMinus bPlus UL UR * qEnergy2DY γ bMinus bPlus UL UR := rfl

/-- Printed $y$-directional anti-diffusion vector using `qEnergy2DYPrinted` (`L538–542`). -/
@[expose] def qVec2DYPrinted (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  alphaStar2DY γ bMinus bPlus UL UR •
    mkEuler2D
      (qRho2DY γ bMinus bPlus UL UR)
      (qMomX2DY γ bMinus bPlus UL UR)
      (vStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR)
      (qEnergy2DYPrinted γ bMinus bPlus UL UR)

theorem qVec2DYPrinted_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DYPrinted γ bMinus bPlus UL UR =
      alphaStar2DY γ bMinus bPlus UL UR •
        mkEuler2D
          (qRho2DY γ bMinus bPlus UL UR)
          (qMomX2DY γ bMinus bPlus UL UR)
          (vStar2DY γ bMinus bPlus UL UR * qRho2DY γ bMinus bPlus UL UR)
          (qEnergy2DYPrinted γ bMinus bPlus UL UR) := rfl

theorem qRho2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qRho2DY γ bMinus bPlus UL UR =
      qRho2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [qRho2DY_def, qRho2DX_def, vStar2DY_eq_swap, starState2DY_eq_swap, eulerSwapXY_fst]
  rfl

theorem qMomX2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qMomX2DY γ bMinus bPlus UL UR =
      qMomY2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [qMomX2DY_def, qMomY2DX_def, vStar2DY_eq_swap, starState2DY_eq_swap, eulerSwapXY_momentum_one]
  rfl

theorem qEnergy2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DY γ bMinus bPlus UL UR =
      qEnergy2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [qEnergy2DY_def, qEnergy2DX_def, vStar2DY_eq_swap, starState2DY_eq_swap, eulerSwapXY_fst,
    eulerSwapXY_momentum_zero, qRho2DY_eq_swap, qMomX2DY_eq_swap]

theorem qEnergy2DYPrinted_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qEnergy2DYPrinted γ bMinus bPlus UL UR =
      qEnergy2DXPrinted γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR) := by
  rw [qEnergy2DYPrinted_def, qEnergy2DXPrinted_def, vStar2DY_eq_swap, starState2DY_eq_swap,
    eulerSwapXY_fst, eulerSwapXY_momentum_zero, qRho2DY_eq_swap, qMomX2DY_eq_swap]

/-- Exact $x \leftrightarrow y$ transpose symmetry `qVec2DY = swap ∘ qVec2DX ∘ swap`. -/
theorem qVec2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DY γ bMinus bPlus UL UR =
      eulerSwapXY (qVec2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_
  · rw [qVec2DY_fst, eulerSwapXY_fst, qVec2DX_fst, alphaStar2DY_eq_swap, qRho2DY_eq_swap]
  · rw [qVec2DY_momentum_zero, eulerSwapXY_momentum_zero, qVec2DX_momentum_one,
      alphaStar2DY_eq_swap, qMomX2DY_eq_swap]
  · rw [qVec2DY_momentum_one, eulerSwapXY_momentum_one, qVec2DX_momentum_zero,
      alphaStar2DY_eq_swap, vStar2DY_eq_swap, qRho2DY_eq_swap]
  · rw [qVec2DY_energy, eulerSwapXY_energy, qVec2DX_energy, alphaStar2DY_eq_swap,
      qEnergy2DY_eq_swap]

/-- Dual $x \leftrightarrow y$ transpose symmetry `qVec2DX = swap ∘ qVec2DY ∘ swap`. -/
theorem qVec2DX_eq_swap (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DX γ aMinus aPlus UL UR =
      eulerSwapXY (qVec2DY γ aMinus aPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [qVec2DY_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive, eulerSwapXY_involutive]

theorem qVec2DYPrinted_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    qVec2DYPrinted γ bMinus bPlus UL UR =
      eulerSwapXY (qVec2DXPrinted γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [qVec2DYPrinted_def, qVec2DXPrinted_def, eulerSwapXY_smul]
  congr 1
  · exact alphaStar2DY_eq_swap γ bMinus bPlus UL UR
  · refine eulerState2D_ext ?_ ?_ ?_ ?_
    · simp [qRho2DY_eq_swap]
    · simp [qMomX2DY_eq_swap]
    · simp [vStar2DY_eq_swap, qRho2DY_eq_swap]
    · simp [qEnergy2DYPrinted_eq_swap]

/-- **Subcell derivation identity (`L476–518`)**: at `UInt = starState2DX γ aMinus aPlus UL UR`,
the built-in anti-diffusion vector `qVec2DX` equals the shifted subcell jump
$\alpha^* \frac{a^{*,+} a^{*,-}}{a^+ - a^-} (\bar{\mathbf{U}}^{\mathrm{int},L} -
\bar{\mathbf{U}}^{\mathrm{int},R})$ across all four conservative components. -/
theorem qVec2DX_eq_subcell_diff {γ aMinus aPlus : ℝ}
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (ha : aMinus ≠ aPlus)
    (haL : aMinus ≠ uStar2DX γ aMinus aPlus UL UR)
    (haR : aPlus ≠ uStar2DX γ aMinus aPlus UL UR) :
    qVec2DX γ aMinus aPlus UL UR =
      (alphaStar2DX γ aMinus aPlus UL UR *
        ((aPlus - uStar2DX γ aMinus aPlus UL UR) *
          (aMinus - uStar2DX γ aMinus aPlus UL UR) / (aPlus - aMinus))) •
        (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1)
            (starState2DX γ aMinus aPlus UL UR) -
          subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1)
            (starState2DX γ aMinus aPlus UL UR)) := by
  set UStar := starState2DX γ aMinus aPlus UL UR
  set uStar := uStar2DX γ aMinus aPlus UL UR
  have huStar_eq : UStar.2.1 0 / UStar.1 = uStar := rfl
  have ha0 : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr ha.symm
  have hcL : aMinus - uStar ≠ 0 := sub_ne_zero.mpr haL
  have hcR : aPlus - uStar ≠ 0 := sub_ne_zero.mpr haR
  have hρ_diff :
      (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
        subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).1 =
      qRho2DX γ aMinus aPlus UL UR * (aPlus - aMinus) /
        ((aPlus - uStar) * (aMinus - uStar)) := by
    rw [Prod.fst_sub, subcellState2DL_fst, subcellState2DR_fst, huStar_eq,
      subcellRhoL1D_def, subcellRhoR1D_def, ← qRho2DX_def]
    field_simp [ha0, hcL, hcR]; ring
  have hmx_diff :
      (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
        subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).2.1 0 =
      uStar * qRho2DX γ aMinus aPlus UL UR * (aPlus - aMinus) /
        ((aPlus - uStar) * (aMinus - uStar)) := by
    rw [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply, subcellState2DL_momentum_zero,
      subcellState2DR_momentum_zero, subcellMomX2DL_def, subcellMomX2DR_def, huStar_eq,
      ← qRho2DX_def]
    field_simp [ha0, hcL, hcR]; ring
  have hmy_diff :
      (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
        subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).2.1 1 =
      qMomY2DX γ aMinus aPlus UL UR * (aPlus - aMinus) /
        ((aPlus - uStar) * (aMinus - uStar)) := by
    rw [Prod.snd_sub, Prod.fst_sub, PiLp.sub_apply, subcellState2DL_momentum_one,
      subcellState2DR_momentum_one, subcellMomY2DL_def, subcellMomY2DR_def, huStar_eq,
      ← qMomY2DX_def]
    field_simp [ha0, hcL, hcR]; ring
  have hE_diff :
      (aPlus - uStar) * (aMinus - uStar) / (aPlus - aMinus) *
        (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
          subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).2.2 =
      qEnergy2DX γ aMinus aPlus UL UR := by
    rw [Prod.snd_sub, Prod.snd_sub, subcellState2DL_energy, subcellState2DR_energy,
      subcellEnergy2DL_def, subcellEnergy2DR_def, qEnergy2DX_def]
    dsimp only
    rw [huStar_eq]
    have hρL_eq : subcellRhoL1D aMinus aPlus uStar UL.1 UStar.1 UR.1 =
        UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aMinus - uStar) := by
      rw [subcellRhoL1D_def, ← qRho2DX_def]
    have hρR_eq : subcellRhoR1D aMinus aPlus uStar UL.1 UStar.1 UR.1 =
        UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aPlus - uStar) := by
      rw [subcellRhoR1D_def, ← qRho2DX_def]
    have hmyL_eq : subcellMomY2DL aMinus aPlus (UL.2.1 1) (UR.2.1 1) UStar =
        UStar.2.1 1 + qMomY2DX γ aMinus aPlus UL UR / (aMinus - uStar) := by
      rw [subcellMomY2DL_def, huStar_eq, ← qMomY2DX_def]
    have hmyR_eq : subcellMomY2DR aMinus aPlus (UL.2.1 1) (UR.2.1 1) UStar =
        UStar.2.1 1 + qMomY2DX γ aMinus aPlus UL UR / (aPlus - uStar) := by
      rw [subcellMomY2DR_def, huStar_eq, ← qMomY2DX_def]
    rw [hρL_eq, hρR_eq, hmyL_eq, hmyR_eq]
    set KL := (UStar.2.1 1 + qMomY2DX γ aMinus aPlus UL UR / (aMinus - uStar)) ^ 2 /
      (2 * (UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aMinus - uStar)))
    set KR := (UStar.2.1 1 + qMomY2DX γ aMinus aPlus UL UR / (aPlus - uStar)) ^ 2 /
      (2 * (UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aPlus - uStar)))
    have hsub_E :
        UStar.2.2 + (aPlus - uStar) / (aPlus - aMinus) * (KL - KR) +
          (UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aMinus - uStar) - UStar.1) / 2 * uStar ^ 2 -
        (UStar.2.2 + (uStar - aMinus) / (aPlus - aMinus) * (KR - KL) +
          (UStar.1 + qRho2DX γ aMinus aPlus UL UR / (aPlus - uStar) - UStar.1) / 2 * uStar ^ 2) =
        (KL - KR) +
          qRho2DX γ aMinus aPlus UL UR * (aPlus - aMinus) /
            ((aPlus - uStar) * (aMinus - uStar)) / 2 * uStar ^ 2 := by
      field_simp [ha0, hcL, hcR]; ring
    rw [hsub_E]
    field_simp [ha0, hcL, hcR]; ring
  refine eulerState2D_ext ?_ ?_ ?_ ?_
  · rw [qVec2DX_fst, Prod.smul_fst, smul_eq_mul, hρ_diff]
    field_simp [ha0, hcL, hcR]
  · change alphaStar2DX γ aMinus aPlus UL UR * (uStar * qRho2DX γ aMinus aPlus UL UR) =
      alphaStar2DX γ aMinus aPlus UL UR * ((aPlus - uStar) * (aMinus - uStar) / (aPlus - aMinus)) *
        (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
          subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).2.1 0
    rw [hmx_diff]
    field_simp [ha0, hcL, hcR]
  · change alphaStar2DX γ aMinus aPlus UL UR * qMomY2DX γ aMinus aPlus UL UR =
      alphaStar2DX γ aMinus aPlus UL UR * ((aPlus - uStar) * (aMinus - uStar) / (aPlus - aMinus)) *
        (subcellState2DL aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar -
          subcellState2DR aMinus aPlus UL.1 UR.1 (UL.2.1 1) (UR.2.1 1) UStar).2.1 1
    rw [hmy_diff]
    field_simp [ha0, hcL, hcR]
  · rw [qVec2DX_energy, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_assoc]
    congr 1
    exact hE_diff.symm

/-- **Source Erratum 2 ($x$-direction, `L513–517`)**: exact algebraic discrepancy between the
printed formula `qEnergy2DXPrinted` and the subcell-consistent formula `qEnergy2DX`. -/
theorem qEnergy2DXPrinted_sub_repaired (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    let uStar := uStar2DX γ aMinus aPlus UL UR
    let aStarMinus := aMinus - uStar
    let aStarPlus := aPlus - uStar
    let ρStar := (starState2DX γ aMinus aPlus UL UR).1
    let myStar := (starState2DX γ aMinus aPlus UL UR).2.1 1
    let qρ := qRho2DX γ aMinus aPlus UL UR
    let qmy := qMomY2DX γ aMinus aPlus UL UR
    qEnergy2DXPrinted γ aMinus aPlus UL UR - qEnergy2DX γ aMinus aPlus UL UR =
      (aStarPlus * aStarMinus / (aPlus - aMinus)) *
        ((myStar + qmy / aStarPlus) ^ 2 / (ρStar + qρ / aStarPlus) -
          (myStar + qmy / aStarMinus) ^ 2 / (ρStar + qρ / aStarMinus)) := by
  rw [qEnergy2DXPrinted_def, qEnergy2DX_def]
  dsimp only
  simp only [div_mul_eq_div_div]
  ring

/-- **Source Erratum 2 ($y$-direction, `L538–542`)**: exact algebraic discrepancy between the
printed formula `qEnergy2DYPrinted` and the subcell-consistent formula `qEnergy2DY`. -/
theorem qEnergy2DYPrinted_sub_repaired (γ bMinus bPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    let vStar := vStar2DY γ bMinus bPlus UL UR
    let bStarMinus := bMinus - vStar
    let bStarPlus := bPlus - vStar
    let ρStar := (starState2DY γ bMinus bPlus UL UR).1
    let mxStar := (starState2DY γ bMinus bPlus UL UR).2.1 0
    let qρ := qRho2DY γ bMinus bPlus UL UR
    let qmx := qMomX2DY γ bMinus bPlus UL UR
    qEnergy2DYPrinted γ bMinus bPlus UL UR - qEnergy2DY γ bMinus bPlus UL UR =
      (bStarPlus * bStarMinus / (bPlus - bMinus)) *
        ((mxStar + qmx / bStarPlus) ^ 2 / (ρStar + qρ / bStarPlus) -
          (mxStar + qmx / bStarMinus) ^ 2 / (ρStar + qρ / bStarMinus)) := by
  rw [qEnergy2DYPrinted_def, qEnergy2DY_def]
  dsimp only
  simp only [div_mul_eq_div_div]
  ring

end AntiDiffusion2D

/-! ### 3. 2-D LDCU Numerical Fluxes (`\label{4.4}`, `\label{4.5}`) and Contact Resolution -/

section Fluxes2D

/-- Repaired $x$-directional 2-D LDCU numerical flux $\bm{\mathcal{F}}_{j+1/2,k}$
(`\label{4.4}`). -/
@[expose] def ldcuFlux2DX (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) +
    qVec2DX γ aMinus aPlus UL UR

theorem ldcuFlux2DX_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DX γ aMinus aPlus UL UR =
      hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) +
        qVec2DX γ aMinus aPlus UL UR := rfl

/-- Printed $x$-directional 2-D LDCU numerical flux using `qVec2DXPrinted` (`L513–517`). -/
@[expose] def ldcuFlux2DXPrinted (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) +
    qVec2DXPrinted γ aMinus aPlus UL UR

theorem ldcuFlux2DXPrinted_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DXPrinted γ aMinus aPlus UL UR =
      hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) +
        qVec2DXPrinted γ aMinus aPlus UL UR := rfl

/-- Verbatim central-upwind + anti-diffusion expression of `\label{4.4}` (`L420–422`). -/
theorem ldcuFlux2DX_eq_central_upwind (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DX γ aMinus aPlus UL UR =
      (aPlus - aMinus)⁻¹ • (aPlus • eulerFlux2DX γ UL - aMinus • eulerFlux2DX γ UR) +
        ((aPlus * aMinus) / (aPlus - aMinus)) • (UR - UL) +
        qVec2DX γ aMinus aPlus UL UR := by
  rw [ldcuFlux2DX_def, hllStarFlux_def, div_eq_inv_mul]
  module

/-- Repaired $y$-directional 2-D LDCU numerical flux $\bm{\mathcal{G}}_{j,k+1/2}$
(`\label{4.5}`). -/
@[expose] def ldcuFlux2DY (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllStarFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) +
    qVec2DY γ bMinus bPlus UL UR

theorem ldcuFlux2DY_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DY γ bMinus bPlus UL UR =
      hllStarFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) +
        qVec2DY γ bMinus bPlus UL UR := rfl

/-- Printed $y$-directional 2-D LDCU numerical flux using `qVec2DYPrinted` (`L538–542`). -/
@[expose] def ldcuFlux2DYPrinted (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  hllStarFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) +
    qVec2DYPrinted γ bMinus bPlus UL UR

theorem ldcuFlux2DYPrinted_def (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYPrinted γ bMinus bPlus UL UR =
      hllStarFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) +
        qVec2DYPrinted γ bMinus bPlus UL UR := rfl

/-- Verbatim central-upwind + anti-diffusion expression of `\label{4.5}` (`L425–427`). -/
theorem ldcuFlux2DY_eq_central_upwind (γ bMinus bPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DY γ bMinus bPlus UL UR =
      (bPlus - bMinus)⁻¹ • (bPlus • eulerFlux2DY γ UL - bMinus • eulerFlux2DY γ UR) +
        ((bPlus * bMinus) / (bPlus - bMinus)) • (UR - UL) +
        qVec2DY γ bMinus bPlus UL UR := by
  rw [ldcuFlux2DY_def, hllStarFlux_def, div_eq_inv_mul]
  module

/-- Exact $x \leftrightarrow y$ transpose symmetry `ldcuFlux2DY = swap ∘ ldcuFlux2DX ∘ swap`. -/
theorem ldcuFlux2DY_eq_swap (γ bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DY γ bMinus bPlus UL UR =
      eulerSwapXY (ldcuFlux2DX γ bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [ldcuFlux2DY_def, ldcuFlux2DX_def, eulerSwapXY_add, qVec2DY_eq_swap, hllStarFlux_def,
    hllStarFlux_def, eulerFlux2DY_eq_swap γ UL, eulerFlux2DY_eq_swap γ UR]
  congr 1
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]

/-- Dual $x \leftrightarrow y$ transpose symmetry `ldcuFlux2DX = swap ∘ ldcuFlux2DY ∘ swap`. -/
theorem ldcuFlux2DX_eq_swap (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DX γ aMinus aPlus UL UR =
      eulerSwapXY (ldcuFlux2DY γ aMinus aPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [ldcuFlux2DY_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive, eulerSwapXY_involutive]

/-- When both $q^\rho_{j+1/2,k} = 0$ and $q^{\rho v}_{j+1/2,k} = 0$, `ldcuFlux2DX` collapses to
the HLL star flux `hllStarFlux`. -/
theorem ldcuFlux2DX_eq_hllStarFlux_of_q_zero {γ aMinus aPlus : ℝ}
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hqρ : qRho2DX γ aMinus aPlus UL UR = 0)
    (hqmy : qMomY2DX γ aMinus aPlus UL UR = 0) :
    ldcuFlux2DX γ aMinus aPlus UL UR =
      hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) := by
  have hE0 : qEnergy2DX γ aMinus aPlus UL UR = 0 := by
    rw [qEnergy2DX_def, hqρ, hqmy]; simp
  have hvec : qVec2DX γ aMinus aPlus UL UR = 0 := by
    refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [hqρ, hqmy, hE0]
  rw [ldcuFlux2DX_def, hvec, add_zero]

/-- Subsonic collapse of `ldcuFlux2DX` to `hllFlux` when $a^- < 0 < a^+$ and
$q^\rho_{j+1/2,k} = q^{\rho v}_{j+1/2,k} = 0$. -/
theorem ldcuFlux2DX_eq_hllFlux_of_q_zero {γ aMinus aPlus : ℝ}
    (haM : aMinus < 0) (haP : 0 < aPlus)
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hqρ : qRho2DX γ aMinus aPlus UL UR = 0)
    (hqmy : qMomY2DX γ aMinus aPlus UL UR = 0) :
    ldcuFlux2DX γ aMinus aPlus UL UR =
      hllFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) := by
  rw [hllFlux_of_neg_of_pos haM haP, ldcuFlux2DX_eq_hllStarFlux_of_q_zero hqρ hqmy]

/-- When both $q^\rho_{j,k+1/2} = 0$ and $q^{\rho u}_{j,k+1/2} = 0$, `ldcuFlux2DY` collapses to
the HLL star flux `hllStarFlux`. -/
theorem ldcuFlux2DY_eq_hllStarFlux_of_q_zero {γ bMinus bPlus : ℝ}
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hqρ : qRho2DY γ bMinus bPlus UL UR = 0)
    (hqmx : qMomX2DY γ bMinus bPlus UL UR = 0) :
    ldcuFlux2DY γ bMinus bPlus UL UR =
      hllStarFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) := by
  have hE0 : qEnergy2DY γ bMinus bPlus UL UR = 0 := by
    rw [qEnergy2DY_def, hqρ, hqmx]; simp
  have hvec : qVec2DY γ bMinus bPlus UL UR = 0 := by
    refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [hqρ, hqmx, hE0]
  rw [ldcuFlux2DY_def, hvec, add_zero]

/-- Subsonic collapse of `ldcuFlux2DY` to `hllFlux` when $b^- < 0 < b^+$ and
$q^\rho_{j,k+1/2} = q^{\rho u}_{j,k+1/2} = 0$. -/
theorem ldcuFlux2DY_eq_hllFlux_of_q_zero {γ bMinus bPlus : ℝ}
    (hbM : bMinus < 0) (hbP : 0 < bPlus)
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hqρ : qRho2DY γ bMinus bPlus UL UR = 0)
    (hqmx : qMomX2DY γ bMinus bPlus UL UR = 0) :
    ldcuFlux2DY γ bMinus bPlus UL UR =
      hllFlux bMinus bPlus UL UR (eulerFlux2DY γ UL) (eulerFlux2DY γ UR) := by
  rw [hllFlux_of_neg_of_pos hbM hbP, ldcuFlux2DY_eq_hllStarFlux_of_q_zero hqρ hqmx]

/-- Consistency of `ldcuFlux2DX`: for $a^- \ne a^+$,
`ldcuFlux2DX γ aMinus aPlus U U = eulerFlux2DX γ U`. -/
theorem ldcuFlux2DX_self (γ : ℝ) {aMinus aPlus : ℝ} (ha : aMinus ≠ aPlus)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DX γ aMinus aPlus U U = eulerFlux2DX γ U := by
  have hstar : starState2DX γ aMinus aPlus U U = U := by
    rw [starState2DX_def, hllState_self ha]
  have hqρ : qRho2DX γ aMinus aPlus U U = 0 := by
    rw [qRho2DX_def, hstar, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
    simp only [sub_self, mul_zero, minmod_self]
  have hqmy : qMomY2DX γ aMinus aPlus U U = 0 := by
    rw [qMomY2DX_def, hstar, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
    simp only [sub_self, mul_zero, minmod_self]
  rw [ldcuFlux2DX_eq_hllStarFlux_of_q_zero hqρ hqmy, hllStarFlux_self ha]

/-- Consistency of `ldcuFlux2DY`: for $b^- \ne b^+$,
`ldcuFlux2DY γ bMinus bPlus U U = eulerFlux2DY γ U`. -/
theorem ldcuFlux2DY_self (γ : ℝ) {bMinus bPlus : ℝ} (hb : bMinus ≠ bPlus)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DY γ bMinus bPlus U U = eulerFlux2DY γ U := by
  rw [ldcuFlux2DY_eq_swap, ldcuFlux2DX_self γ hb, ← eulerFlux2DY_eq_swap]

/-- Exact 1-D reduction of `qVec2DX` under `embedEuler1Dto2D`. -/
theorem qVec2DX_embedEuler1Dto2D (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    qVec2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      embedEuler1Dto2D (qVec1D γ aMinus aPlus UL UR) := by
  have hqρ : qRho2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      qRho1D γ aMinus aPlus UL UR := by
    rw [qRho2DX_def, qRho1D_def, uStar2DX_embedEuler1Dto2D, starState2DX_embedEuler1Dto2D,
      embedEuler1Dto2D_fst, embedEuler1Dto2D_fst, embedEuler1Dto2D_fst]
  have hqmy : qMomY2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) = 0 := by
    rw [qMomY2DX_def, starState2DX_embedEuler1Dto2D, embedEuler1Dto2D_momentum_one,
      embedEuler1Dto2D_momentum_one, embedEuler1Dto2D_momentum_one, subcellDelta1D_def,
      subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
    simp
  have hqE : qEnergy2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      uStar1D γ aMinus aPlus UL UR ^ 2 / 2 * qRho1D γ aMinus aPlus UL UR := by
    rw [qEnergy2DX_def, uStar2DX_embedEuler1Dto2D, starState2DX_embedEuler1Dto2D,
      embedEuler1Dto2D_momentum_one, hqρ, hqmy]
    simp
  refine eulerState2D_ext ?_ ?_ ?_ ?_
  · rw [qVec2DX_fst, embedEuler1Dto2D_fst, qVec1D_fst, alphaStar2DX_embedEuler1Dto2D, hqρ]
  · rw [qVec2DX_momentum_zero, embedEuler1Dto2D_momentum_zero, qVec1D_momentum_apply,
      alphaStar2DX_embedEuler1Dto2D, uStar2DX_embedEuler1Dto2D, hqρ, mul_comm _ (qRho1D _ _ _ _ _),
      mul_assoc]
  · rw [qVec2DX_momentum_one, embedEuler1Dto2D_momentum_one, hqmy, mul_zero]
  · rw [qVec2DX_energy, embedEuler1Dto2D_energy, qVec1D_energy, alphaStar2DX_embedEuler1Dto2D,
      hqE]
    ring

/-- Exact 1-D reduction of `ldcuFlux2DX` under `embedEuler1Dto2D`. -/
theorem ldcuFlux2DX_embedEuler1Dto2D (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux2DX γ aMinus aPlus (embedEuler1Dto2D UL) (embedEuler1Dto2D UR) =
      embedEuler1Dto2D (ldcuFlux1D γ aMinus aPlus UL UR) := by
  rw [ldcuFlux2DX_def, ldcuFlux1D_def, embedEuler1Dto2D_add, qVec2DX_embedEuler1Dto2D,
    hllStarFlux_def, hllStarFlux_def, eulerFlux2DX_embedEuler1Dto2D,
    eulerFlux2DX_embedEuler1Dto2D]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]

private lemma starState2DX_contact_components {γ aMinus aPlus ρL ρR u vL vR EL ER : ℝ}
    (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (hp : eulerPressureOfCons γ (mkEuler2D ρL (ρL * u) (ρL * vL) EL) =
      eulerPressureOfCons γ (mkEuler2D ρR (ρR * u) (ρR * vR) ER)) :
    let UL := mkEuler2D ρL (ρL * u) (ρL * vL) EL
    let UR := mkEuler2D ρR (ρR * u) (ρR * vR) ER
    (starState2DX γ aMinus aPlus UL UR).1 =
        ((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus) ∧
      (starState2DX γ aMinus aPlus UL UR).2.1 0 =
        (((aPlus - u) * ρR + (u - aMinus) * ρL) * u) / (aPlus - aMinus) ∧
      (starState2DX γ aMinus aPlus UL UR).2.1 1 =
        ((aPlus - u) * (ρR * vR) + (u - aMinus) * (ρL * vL)) / (aPlus - aMinus) := by
  dsimp only
  set UL := mkEuler2D ρL (ρL * u) (ρL * vL) EL
  set UR := mkEuler2D ρR (ρR * u) (ρR * vR) ER
  have hFL : eulerFlux2DX γ UL =
      mkEuler2D (ρL * u)
        (ρL * u ^ 2 + eulerPressureOfCons γ UL)
        (ρL * u * vL)
        (u * (EL + eulerPressureOfCons γ UL)) :=
    eulerFlux2DX_mkEuler2D_primitive γ hρL
  have hFR : eulerFlux2DX γ UR =
      mkEuler2D (ρR * u)
        (ρR * u ^ 2 + eulerPressureOfCons γ UL)
        (ρR * u * vR)
        (u * (ER + eulerPressureOfCons γ UL)) := by
    have h := eulerFlux2DX_mkEuler2D_primitive γ (ρ := ρR) (u := u) (v := vR) (E := ER) hρR
    rwa [← hp] at h
  rw [starState2DX_def, hllState_def, hFL, hFR]
  dsimp [UL, UR]
  refine ⟨?_, ?_, ?_⟩
  · change (aPlus - aMinus)⁻¹ * (aPlus * ρR - aMinus * ρL - (ρR * u - ρL * u)) = _
    rw [div_eq_inv_mul]; congr 1; ring
  · change (aPlus - aMinus)⁻¹ * (aPlus * (ρR * u) - aMinus * (ρL * u) -
      (ρR * u ^ 2 + eulerPressureOfCons γ UL - (ρL * u ^ 2 + eulerPressureOfCons γ UL))) = _
    rw [div_eq_inv_mul]; congr 1; ring
  · change (aPlus - aMinus)⁻¹ * (aPlus * (ρR * vR) - aMinus * (ρL * vL) -
      (ρR * u * vR - ρL * u * vL)) = _
    rw [div_eq_inv_mul]; congr 1; ring

/-- **Exact resolution of isolated 2-D $x$-contact-vortex discontinuities**: across any
pressure-matched, normal-velocity-matched 2-D discontinuity $(\rho_L, u, v_L, p)$ /
$(\rho_R, u, v_R, p)$ with simultaneous jumps in **both** density $\rho$ and transverse shear
velocity $v$ ($a^- < u < a^+$), `ldcuFlux2DX` reproduces the exact upwind Euler flux without any
numerical smearing. -/
theorem ldcuFlux2DX_contact_exact {γ aMinus aPlus ρL ρR u vL vR EL ER : ℝ}
    (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (huL : aMinus < u) (huR : u < aPlus)
    (hden : (aPlus - u) * ρR + (u - aMinus) * ρL ≠ 0)
    (hp : eulerPressureOfCons γ (mkEuler2D ρL (ρL * u) (ρL * vL) EL) =
      eulerPressureOfCons γ (mkEuler2D ρR (ρR * u) (ρR * vR) ER)) :
    ldcuFlux2DX γ aMinus aPlus
        (mkEuler2D ρL (ρL * u) (ρL * vL) EL)
        (mkEuler2D ρR (ρR * u) (ρR * vR) ER) =
      if u < 0 then eulerFlux2DX γ (mkEuler2D ρR (ρR * u) (ρR * vR) ER)
      else eulerFlux2DX γ (mkEuler2D ρL (ρL * u) (ρL * vL) EL) := by
  have hER_sub : ER - EL = ρR / 2 * (u ^ 2 + vR ^ 2) - ρL / 2 * (u ^ 2 + vL ^ 2) := by
    have hL := eulerPressureOfCons_2d_primitive γ (u := u) (v := vL) (E := EL) hρL
    have hR := eulerPressureOfCons_2d_primitive γ (u := u) (v := vR) (E := ER) hρR
    have hγ0 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
    have hmul : (γ - 1) * (EL - ρL / 2 * (u ^ 2 + vL ^ 2)) =
        (γ - 1) * (ER - ρR / 2 * (u ^ 2 + vR ^ 2)) := by
      rw [← hL, ← hR, hp]
    have hin : EL - ρL / 2 * (u ^ 2 + vL ^ 2) = ER - ρR / 2 * (u ^ 2 + vR ^ 2) :=
      mul_left_cancel₀ hγ0 hmul
    linarith
  set UL := mkEuler2D ρL (ρL * u) (ρL * vL) EL
  set UR := mkEuler2D ρR (ρR * u) (ρR * vR) ER
  set p := eulerPressureOfCons γ UL
  have hpR : eulerPressureOfCons γ UR = p := hp.symm
  have ha0 : aPlus - aMinus ≠ 0 := by linarith
  have hcL : aMinus - u ≠ 0 := by linarith
  have hcR : aPlus - u ≠ 0 := by linarith
  have hstar := starState2DX_contact_components (γ := γ) (aMinus := aMinus) (aPlus := aPlus)
    hρL hρR hp
  dsimp only at hstar
  have huStar : uStar2DX γ aMinus aPlus UL UR = u := by
    rw [uStar2DX_def, hstar.2.1, hstar.1]; field_simp [ha0, hden]
  have hqρ : qRho2DX γ aMinus aPlus UL UR =
      (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
    rw [qRho2DX_eq_minmod, huStar, hstar.1]
    dsimp [UL, UR]
    have ha1 : -(aMinus - u) *
        (((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus) - ρL) =
        (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
      field_simp [ha0]; ring
    have ha2 : (aPlus - u) *
        (ρR - ((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus)) =
        (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
      field_simp [ha0]; ring
    rw [ha1, ha2, minmod_self]
  have hqmy : qMomY2DX γ aMinus aPlus UL UR =
      (u - aMinus) * (aPlus - u) * (ρR * vR - ρL * vL) / (aPlus - aMinus) := by
    rw [qMomY2DX_eq_minmod, huStar, hstar.2.2]
    dsimp [UL, UR]
    have ha1 : -(aMinus - u) *
        (((aPlus - u) * (ρR * vR) + (u - aMinus) * (ρL * vL)) / (aPlus - aMinus) - ρL * vL) =
        (u - aMinus) * (aPlus - u) * (ρR * vR - ρL * vL) / (aPlus - aMinus) := by
      field_simp [ha0]; ring
    have ha2 : (aPlus - u) *
        (ρR * vR - ((aPlus - u) * (ρR * vR) + (u - aMinus) * (ρL * vL)) / (aPlus - aMinus)) =
        (u - aMinus) * (aPlus - u) * (ρR * vR - ρL * vL) / (aPlus - aMinus) := by
      field_simp [ha0]; ring
    rw [ha1, ha2, minmod_self]
  have hqE : qEnergy2DX γ aMinus aPlus UL UR =
      (u - aMinus) * (aPlus - u) * (ER - EL) / (aPlus - aMinus) := by
    rw [qEnergy2DX_def, huStar, hstar.1, hstar.2.2, hqρ, hqmy]
    have hρ_minus : ((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus) +
        (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) / (aMinus - u) = ρL := by
      field_simp [ha0, hcL]; ring
    have hρ_plus : ((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus) +
        (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) / (aPlus - u) = ρR := by
      field_simp [ha0, hcR]; ring
    have hmy_minus : ((aPlus - u) * (ρR * vR) + (u - aMinus) * (ρL * vL)) / (aPlus - aMinus) +
        (u - aMinus) * (aPlus - u) * (ρR * vR - ρL * vL) / (aPlus - aMinus) / (aMinus - u) =
        ρL * vL := by
      field_simp [ha0, hcL]; ring
    have hmy_plus : ((aPlus - u) * (ρR * vR) + (u - aMinus) * (ρL * vL)) / (aPlus - aMinus) +
        (u - aMinus) * (aPlus - u) * (ρR * vR - ρL * vL) / (aPlus - aMinus) / (aPlus - u) =
        ρR * vR := by
      field_simp [ha0, hcR]; ring
    rw [hρ_minus, hρ_plus, hmy_minus, hmy_plus, hER_sub]
    field_simp [ha0, hρL, hρR]; ring
  have hFL : eulerFlux2DX γ UL =
      mkEuler2D (ρL * u) (ρL * u ^ 2 + p) (ρL * u * vL) (u * (EL + p)) :=
    eulerFlux2DX_mkEuler2D_primitive γ hρL
  have hFR : eulerFlux2DX γ UR =
      mkEuler2D (ρR * u) (ρR * u ^ 2 + p) (ρR * u * vR) (u * (ER + p)) := by
    have h := eulerFlux2DX_mkEuler2D_primitive γ (ρ := ρR) (u := u) (v := vR) (E := ER) hρR
    rwa [hpR] at h
  have hHLL : hllStarFlux aMinus aPlus UL UR (eulerFlux2DX γ UL) (eulerFlux2DX γ UR) =
      mkEuler2D
        ((aPlus * (ρL * u) - aMinus * (ρR * u) + aMinus * aPlus * (ρR - ρL)) /
          (aPlus - aMinus))
        ((aPlus * (ρL * u ^ 2 + p) - aMinus * (ρR * u ^ 2 + p) +
          aMinus * aPlus * (ρR * u - ρL * u)) / (aPlus - aMinus))
        ((aPlus * (ρL * u * vL) - aMinus * (ρR * u * vR) +
          aMinus * aPlus * (ρR * vR - ρL * vL)) / (aPlus - aMinus))
        ((aPlus * (u * (EL + p)) - aMinus * (u * (ER + p)) +
          aMinus * aPlus * (ER - EL)) / (aPlus - aMinus)) := by
    rw [hllStarFlux_def, hFL, hFR]
    dsimp [UL, UR]
    rw [show mkEuler2D ρR (ρR * u) (ρR * vR) ER - mkEuler2D ρL (ρL * u) (ρL * vL) EL =
        mkEuler2D (ρR - ρL) (ρR * u - ρL * u) (ρR * vR - ρL * vL) (ER - EL) by
      refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp]
    simp only [mkEuler2D_smul]
    rw [show mkEuler2D (aPlus * (ρL * u)) (aPlus * (ρL * u ^ 2 + p))
          (aPlus * (ρL * u * vL)) (aPlus * (u * (EL + p))) -
        mkEuler2D (aMinus * (ρR * u)) (aMinus * (ρR * u ^ 2 + p))
          (aMinus * (ρR * u * vR)) (aMinus * (u * (ER + p))) =
        mkEuler2D (aPlus * (ρL * u) - aMinus * (ρR * u))
          (aPlus * (ρL * u ^ 2 + p) - aMinus * (ρR * u ^ 2 + p))
          (aPlus * (ρL * u * vL) - aMinus * (ρR * u * vR))
          (aPlus * (u * (EL + p)) - aMinus * (u * (ER + p))) by
      refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [sub_eq_add_neg]]
    rw [mkEuler2D_add, mkEuler2D_smul]
    refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [div_eq_inv_mul]
  rcases lt_or_ge u 0 with hlt | hge
  · rw [ite_eq_left hlt, ldcuFlux2DX_def, hHLL, hFR]
    have hα : alphaStar2DX γ aMinus aPlus UL UR = aPlus / (aPlus - u) := by
      rw [alphaStar2DX_def, huStar, alphaInt1D_of_neg hlt]
    refine eulerState2D_ext ?_ ?_ ?_ ?_
    · rw [Prod.fst_add, qVec2DX_fst, mkEuler2D_fst, mkEuler2D_fst, hα, hqρ]
      field_simp [hcR, ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec2DX_momentum_zero,
        mkEuler2D_momentum_zero, mkEuler2D_momentum_zero, hα, huStar, hqρ]
      field_simp [hcR, ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec2DX_momentum_one,
        mkEuler2D_momentum_one, mkEuler2D_momentum_one, hα, hqmy]
      field_simp [hcR, ha0]; ring
    · rw [Prod.snd_add, Prod.snd_add, qVec2DX_energy, mkEuler2D_energy, mkEuler2D_energy, hα, hqE]
      field_simp [hcR, ha0]; ring
  · rw [ite_eq_right (not_lt.mpr hge), ldcuFlux2DX_def, hHLL, hFL]
    have hα : alphaStar2DX γ aMinus aPlus UL UR = aMinus / (aMinus - u) := by
      rw [alphaStar2DX_def, huStar, alphaInt1D_of_nonneg hge]
    refine eulerState2D_ext ?_ ?_ ?_ ?_
    · rw [Prod.fst_add, qVec2DX_fst, mkEuler2D_fst, mkEuler2D_fst, hα, hqρ]
      field_simp [hcL, ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec2DX_momentum_zero,
        mkEuler2D_momentum_zero, mkEuler2D_momentum_zero, hα, huStar, hqρ]
      field_simp [hcL, ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec2DX_momentum_one,
        mkEuler2D_momentum_one, mkEuler2D_momentum_one, hα, hqmy]
      field_simp [hcL, ha0]; ring
    · rw [Prod.snd_add, Prod.snd_add, qVec2DX_energy, mkEuler2D_energy, mkEuler2D_energy, hα, hqE]
      field_simp [hcL, ha0]; ring

/-- **Exact resolution of isolated 2-D $y$-contact-vortex discontinuities**: across any
pressure-matched, normal-velocity-matched 2-D discontinuity $(\rho_L, u_L, v, p)$ /
$(\rho_R, u_R, v, p)$ with simultaneous jumps in **both** density $\rho$ and transverse shear
velocity $u$ ($b^- < v < b^+$), `ldcuFlux2DY` reproduces the exact upwind Euler flux without any
numerical smearing. -/
theorem ldcuFlux2DY_contact_exact {γ bMinus bPlus ρL ρR uL uR v EL ER : ℝ}
    (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (hvL : bMinus < v) (hvR : v < bPlus)
    (hden : (bPlus - v) * ρR + (v - bMinus) * ρL ≠ 0)
    (hp : eulerPressureOfCons γ (mkEuler2D ρL (ρL * uL) (ρL * v) EL) =
      eulerPressureOfCons γ (mkEuler2D ρR (ρR * uR) (ρR * v) ER)) :
    ldcuFlux2DY γ bMinus bPlus
        (mkEuler2D ρL (ρL * uL) (ρL * v) EL)
        (mkEuler2D ρR (ρR * uR) (ρR * v) ER) =
      if v < 0 then eulerFlux2DY γ (mkEuler2D ρR (ρR * uR) (ρR * v) ER)
      else eulerFlux2DY γ (mkEuler2D ρL (ρL * uL) (ρL * v) EL) := by
  have hswapL : eulerSwapXY (mkEuler2D ρL (ρL * uL) (ρL * v) EL) =
      mkEuler2D ρL (ρL * v) (ρL * uL) EL := rfl
  have hswapR : eulerSwapXY (mkEuler2D ρR (ρR * uR) (ρR * v) ER) =
      mkEuler2D ρR (ρR * v) (ρR * uR) ER := rfl
  have hp' : eulerPressureOfCons γ (mkEuler2D ρL (ρL * v) (ρL * uL) EL) =
      eulerPressureOfCons γ (mkEuler2D ρR (ρR * v) (ρR * uR) ER) := by
    rw [← hswapL, ← hswapR, eulerPressureOfCons_eulerSwapXY, eulerPressureOfCons_eulerSwapXY, hp]
  rw [ldcuFlux2DY_eq_swap, hswapL, hswapR,
    ldcuFlux2DX_contact_exact hγ hρL hρR hvL hvR hden hp']
  split_ifs
  · rw [← hswapR, ← eulerFlux2DY_eq_swap]
  · rw [← hswapL, ← eulerFlux2DY_eq_swap]

/-- **Source Erratum 2 concrete counterexample on sheared air ($\gamma = 7 / 5$)**:
on an admissible pressure-balanced, normal-velocity-matched air shear layer with
$(\rho_L, u, v_L, p_L) = (1, 1, 0, 1)$ and $(\rho_R, u, v_R, p_R) = (1, 1, 2, 1)$ and wave speeds
$(a^-, a^+) = (-1, 3)$, `qEnergy2DXPrinted` differs from `qEnergy2DX` by $-4 \ne 0$, causing
`ldcuFlux2DXPrinted` to violate exact 2-D contact-shear resolution while `ldcuFlux2DX` recovers the
exact upwind flux `eulerFlux2DX (7/5) UL`. -/
theorem erratum2_air_printed_qEnergy_counterexample :
    let UL := mkEuler2D (1 : ℝ) 1 0 3
    let UR := mkEuler2D (1 : ℝ) 1 2 5
    UL ∈ eulerAdmissibleSet 2 ∧
      UR ∈ eulerAdmissibleSet 2 ∧
      qEnergy2DXPrinted (7 / 5 : ℝ) (-1) 3 UL UR -
        qEnergy2DX (7 / 5 : ℝ) (-1) 3 UL UR = -4 ∧
      ldcuFlux2DX (7 / 5 : ℝ) (-1) 3 UL UR = eulerFlux2DX (7 / 5 : ℝ) UL ∧
      ldcuFlux2DXPrinted (7 / 5 : ℝ) (-1) 3 UL UR ≠ eulerFlux2DX (7 / 5 : ℝ) UL := by
  dsimp only
  set UL := mkEuler2D (1 : ℝ) 1 0 3
  set UR := mkEuler2D (1 : ℝ) 1 2 5
  have hUL : UL ∈ eulerAdmissibleSet 2 := by
    dsimp [UL]; rw [mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hUR : UR ∈ eulerAdmissibleSet 2 := by
    dsimp [UR]; rw [mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hp : eulerPressureOfCons (7 / 5 : ℝ) (mkEuler2D (1 : ℝ) (1 * 1) (1 * 0) 3) =
      eulerPressureOfCons (7 / 5 : ℝ) (mkEuler2D (1 : ℝ) (1 * 1) (1 * 2) 5) := by
    rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
  have hflux : ldcuFlux2DX (7 / 5 : ℝ) (-1) 3 UL UR = eulerFlux2DX (7 / 5 : ℝ) UL := by
    have hex := ldcuFlux2DX_contact_exact (γ := (7 / 5 : ℝ)) (aMinus := -1) (aPlus := 3)
      (ρL := 1) (ρR := 1) (u := 1) (vL := 0) (vR := 2) (EL := 3) (ER := 5)
      (by norm_num) one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by norm_num) hp
    have hUL' : mkEuler2D (1 : ℝ) (1 * 1) (1 * 0) 3 = UL := by norm_num [UL]
    have hUR' : mkEuler2D (1 : ℝ) (1 * 1) (1 * 2) 5 = UR := by norm_num [UR]
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) < 0), hUL', hUR'] at hex
    exact hex
  have hstar_eq : starState2DX (7 / 5 : ℝ) (-1) 3 UL UR = mkEuler2D (1 : ℝ) 1 1 4 := by
    refine eulerState2D_ext ?_ ?_ ?_ ?_
    · rw [starState2DX_def, hllState_def]
      change (3 - (-1 : ℝ))⁻¹ * (3 * 1 - (-1) * 1 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).1 - (eulerFlux2DX (7 / 5 : ℝ) UL).1)) = 1
      rw [eulerFlux2DX_fst, eulerFlux2DX_fst]; dsimp [UL, UR]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (3 - (-1 : ℝ))⁻¹ * (3 * 1 - (-1) * 1 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.1 0 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.1 0)) = 1
      rw [eulerFlux2DX_momentum_zero, eulerFlux2DX_momentum_zero]; dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (3 - (-1 : ℝ))⁻¹ * (3 * 2 - (-1) * 0 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.1 1 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.1 1)) = 1
      rw [eulerFlux2DX_momentum_one, eulerFlux2DX_momentum_one]; dsimp [UL, UR]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (3 - (-1 : ℝ))⁻¹ * (3 * 5 - (-1) * 3 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.2 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.2)) = 4
      rw [eulerFlux2DX_energy, eulerFlux2DX_energy]; dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
  have hu : uStar2DX (7 / 5 : ℝ) (-1) 3 UL UR = 1 := by
    rw [uStar2DX_def, hstar_eq]; simp only [mkEuler2D_fst, mkEuler2D_momentum_zero]; norm_num
  have hqρ : qRho2DX (7 / 5 : ℝ) (-1) 3 UL UR = 0 := by
    rw [qRho2DX_eq_minmod, hu, hstar_eq]; dsimp [UL, UR]; simp
  have hqmy : qMomY2DX (7 / 5 : ℝ) (-1) 3 UL UR = 2 := by
    rw [qMomY2DX_eq_minmod, hu, hstar_eq]; dsimp [UL, UR]; simp [minmod_def]; norm_num
  have hdiff : qEnergy2DXPrinted (7 / 5 : ℝ) (-1) 3 UL UR -
      qEnergy2DX (7 / 5 : ℝ) (-1) 3 UL UR = -4 := by
    rw [qEnergy2DXPrinted_sub_repaired]; dsimp only
    rw [hu, hstar_eq, hqρ, hqmy]; norm_num
  have hne : ldcuFlux2DXPrinted (7 / 5 : ℝ) (-1) 3 UL UR ≠ eulerFlux2DX (7 / 5 : ℝ) UL := by
    intro heq
    have hE := congrArg (fun z ↦ z.2.2) (heq.trans hflux.symm)
    simp only [ldcuFlux2DXPrinted_def, ldcuFlux2DX_def, Prod.snd_add, qVec2DXPrinted_def,
      qVec2DX_def, Prod.smul_snd, smul_eq_mul, mkEuler2D_energy, alphaStar2DX_def, hu,
      alphaInt1D_of_nonneg zero_le_one] at hE
    linarith
  exact ⟨hUL, hUR, hdiff, hflux, hne⟩

end Fluxes2D

/-! ### 4. 2-D Semi-Discrete Scheme (`\label{4.3}`), Conservation, Desingularization, and Witness -/

section SemiDiscrete2D

/-- Cell-interface $x$-directional semi-discrete 2-D LDCU numerical flux
$\bm{\mathcal{F}}_{j+1/2,k}$ using generalized $\theta$-minmod reconstructed edge states
`ldcuLeftX2D` and `ldcuRightX2D`. -/
@[expose] def ldcuSemiDiscreteFlux2DX (γ θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (aMinus aPlus : ℤ → ℤ → ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  ldcuFlux2DX γ (aMinus j k) (aPlus j k) (ldcuLeftX2D θ U j k) (ldcuRightX2D θ U j k)

theorem ldcuSemiDiscreteFlux2DX_def (γ θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (aMinus aPlus : ℤ → ℤ → ℝ) (j k : ℤ) :
    ldcuSemiDiscreteFlux2DX γ θ U aMinus aPlus j k =
      ldcuFlux2DX γ (aMinus j k) (aPlus j k) (ldcuLeftX2D θ U j k) (ldcuRightX2D θ U j k) := rfl

/-- Cell-interface $y$-directional semi-discrete 2-D LDCU numerical flux
$\bm{\mathcal{G}}_{j,k+1/2}$ using generalized $\theta$-minmod reconstructed edge states
`ldcuLeftY2D` and `ldcuRightY2D`. -/
@[expose] def ldcuSemiDiscreteFlux2DY (γ θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (bMinus bPlus : ℤ → ℤ → ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  ldcuFlux2DY γ (bMinus j k) (bPlus j k) (ldcuLeftY2D θ U j k) (ldcuRightY2D θ U j k)

theorem ldcuSemiDiscreteFlux2DY_def (γ θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (bMinus bPlus : ℤ → ℤ → ℝ) (j k : ℤ) :
    ldcuSemiDiscreteFlux2DY γ θ U bMinus bPlus j k =
      ldcuFlux2DY γ (bMinus j k) (bPlus j k) (ldcuLeftY2D θ U j k) (ldcuRightY2D θ U j k) := rfl

theorem ldcuSemiDiscreteFlux2DY_eq_swap (γ θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (bMinus bPlus : ℤ → ℤ → ℝ) (j k : ℤ) :
    ldcuSemiDiscreteFlux2DY γ θ U bMinus bPlus j k =
      eulerSwapXY (ldcuSemiDiscreteFlux2DX γ θ (fun k' j' ↦ eulerSwapXY (U j' k'))
        (fun k' j' ↦ bMinus j' k') (fun k' j' ↦ bPlus j' k') k j) := by
  rw [ldcuSemiDiscreteFlux2DY_def, ldcuSemiDiscreteFlux2DX_def, ldcuFlux2DY_eq_swap,
    ldcuLeftY2D_eq_swap, ldcuRightY2D_eq_swap, eulerSwapXY_involutive, eulerSwapXY_involutive]

/-- Right-hand side of the 2-D semi-discrete LDCU system (`\label{4.3}`):
$-\Delta x^{-1}(\bm{\mathcal{F}}_{j+1/2,k} - \bm{\mathcal{F}}_{j-1/2,k}) -
\Delta y^{-1}(\bm{\mathcal{G}}_{j,k+1/2} - \bm{\mathcal{G}}_{j,k-1/2})$, built directly on
`conservativeDiv2D`. -/
@[expose] def ldcuSemiDiscreteRHS2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) : E :=
  conservativeDiv2D dx dy F G j k

theorem ldcuSemiDiscreteRHS2D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) :
    ldcuSemiDiscreteRHS2D dx dy F G j k = conservativeDiv2D dx dy F G j k := rfl

/-- Verbatim finite-difference form of the right-hand side of `\label{4.3}` (`L413–414`). -/
theorem ldcuSemiDiscreteRHS2D_eq_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) :
    ldcuSemiDiscreteRHS2D dx dy F G j k =
      -(dx⁻¹ • (F j k - F (j - 1) k) + dy⁻¹ • (G j k - G j (k - 1))) := rfl

theorem ldcuSemiDiscreteRHS2D_swap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) :
    ldcuSemiDiscreteRHS2D dy dx (fun k' j' ↦ G j' k') (fun k' j' ↦ F j' k') k j =
      ldcuSemiDiscreteRHS2D dx dy F G j k :=
  conservativeDiv2D_swap dx dy F G j k

theorem ldcuSemiDiscreteRHS2D_zero_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F : ℤ → ℤ → E) (j k : ℤ) :
    ldcuSemiDiscreteRHS2D dx dy F 0 j k = ldcuSemiDiscreteRHS1D dx (fun j' ↦ F j' k) j := by
  rw [ldcuSemiDiscreteRHS2D_def, conservativeDiv2D_zero_right, ldcuSemiDiscreteRHS1D_def]

/-- Exact 2-D discrete rectangular telescoping conservation of the semi-discrete LDCU operator
`\label{4.3}` across any rectangle $[j_-, j_+] \times [k_-, k_+]$. -/
theorem sum_Icc_ldcuSemiDiscreteRHS2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        ldcuSemiDiscreteRHS2D dx dy F G j k =
      -(dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
        dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) :=
  sum_Icc_conservativeDiv2D dx dy F G hj hk

/-- Total 2-D discrete mass conservation on $[j_-, j_+] \times [k_-, k_+]$ under matching
opposite-face boundary fluxes across both coordinate directions. -/
theorem sum_Icc_ldcuSemiDiscreteRHS2D_eq_zero_of_flux_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx dy : ℝ) (F G : ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hF : ∀ k ∈ Finset.Icc kMin kMax, F jMax k = F (jMin - 1) k)
    (hG : ∀ j ∈ Finset.Icc jMin jMax, G j kMax = G j (kMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        ldcuSemiDiscreteRHS2D dx dy F G j k = 0 := by
  rw [sum_Icc_ldcuSemiDiscreteRHS2D dx dy F G hj hk]
  have hFx : ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) = 0 :=
    Finset.sum_eq_zero fun k hk' ↦ sub_eq_zero.mpr (hF k hk')
  have hGy : ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1)) = 0 :=
    Finset.sum_eq_zero fun j hj' ↦ sub_eq_zero.mpr (hG j hj')
  rw [hFx, hGy, smul_zero, smul_zero, add_zero, neg_zero]

/-- Explicit forward-Euler step using `ldcuSemiDiscreteRHS2D` equals `conservativeUpdate2D`, and
therefore conserves the rectangular cell sum cleanly modulo boundary fluxes. -/
theorem sum_Icc_conservativeUpdate_ldcu2D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx dy : ℝ) (U F G : ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        (U j k + dt • ldcuSemiDiscreteRHS2D dx dy F G j k) =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, U j k) -
        ((dt / dx) • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
          (dt / dy) • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) :=
  sum_Icc_conservativeUpdate2D dt dx dy U F G hj hk

/-- Continuous-time rectangular conservation for any trajectory solving the 2-D semi-discrete LDCU
ODE system `\label{4.3}` on $[j_-, j_+] \times [k_-, k_+]$. -/
theorem hasDerivAt_sum_Icc_ldcuSemiDiscrete2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dx dy : ℝ) (UBar : ℝ → ℤ → ℤ → E) (F G : ℝ → ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) (t : ℝ)
    (hode : ∀ j ∈ Finset.Icc jMin jMax, ∀ k ∈ Finset.Icc kMin kMax,
      HasDerivAt (fun τ ↦ UBar τ j k) (ldcuSemiDiscreteRHS2D dx dy (F t) (G t) j k) t) :
    HasDerivAt (fun τ ↦ ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, UBar τ j k)
      (-(dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (F t jMax k - F t (jMin - 1) k) +
        dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (G t j kMax - G t j (kMin - 1)))) t := by
  rw [← sum_Icc_ldcuSemiDiscreteRHS2D dx dy (F t) (G t) hj hk]
  exact HasDerivAt.fun_sum fun j hj' ↦ HasDerivAt.fun_sum fun k hk' ↦ hode j hj' k hk'

/-- Desingularized $x$-directional 2-D LDCU numerical flux (Remark 2.2, `L555–559`): when
$a^+ < \varepsilon$ and $a^- > -\varepsilon$, falls back to
$\frac{1}{2}(\mathbf{F}(\mathbf{U}^-) + \mathbf{F}(\mathbf{U}^+))$. -/
@[expose] def ldcuFlux2DXDesing (γ ε aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if aPlus < ε ∧ -ε < aMinus then
    (1 / 2 : ℝ) • (eulerFlux2DX γ UL + eulerFlux2DX γ UR)
  else ldcuFlux2DX γ aMinus aPlus UL UR

theorem ldcuFlux2DXDesing_def (γ ε aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DXDesing γ ε aMinus aPlus UL UR =
      if aPlus < ε ∧ -ε < aMinus then
        (1 / 2 : ℝ) • (eulerFlux2DX γ UL + eulerFlux2DX γ UR)
      else ldcuFlux2DX γ aMinus aPlus UL UR := rfl

theorem ldcuFlux2DXDesing_of_small {γ ε aMinus aPlus : ℝ}
    (hP : aPlus < ε) (hM : -ε < aMinus) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DXDesing γ ε aMinus aPlus UL UR =
      (1 / 2 : ℝ) • (eulerFlux2DX γ UL + eulerFlux2DX γ UR) := by
  rw [ldcuFlux2DXDesing_def, ite_eq_left ⟨hP, hM⟩]

theorem ldcuFlux2DXDesing_eq_ldcuFlux2DX_of_not_small {γ ε aMinus aPlus : ℝ}
    (h : ¬ (aPlus < ε ∧ -ε < aMinus)) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DXDesing γ ε aMinus aPlus UL UR = ldcuFlux2DX γ aMinus aPlus UL UR := by
  rw [ldcuFlux2DXDesing_def, ite_eq_right h]

/-- Consistency of the desingularized $x$-directional flux `ldcuFlux2DXDesing` for every
$\varepsilon > 0$ whenever $a^- \le 0 \le a^+$, including $a^- = a^+ = 0$. -/
theorem ldcuFlux2DXDesing_self (γ : ℝ) {ε aMinus aPlus : ℝ} (hε : 0 < ε)
    (haM : aMinus ≤ 0) (haP : 0 ≤ aPlus) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DXDesing γ ε aMinus aPlus U U = eulerFlux2DX γ U := by
  by_cases hsm : aPlus < ε ∧ -ε < aMinus
  · rw [ldcuFlux2DXDesing_of_small hsm.1 hsm.2, ← two_smul ℝ (eulerFlux2DX γ U), smul_smul]
    norm_num
  · have hne : aMinus ≠ aPlus := fun heq ↦ by
      rw [heq] at haM
      have h0 : aPlus = 0 := le_antisymm haM haP
      exact hsm ⟨by linarith, by linarith⟩
    rw [ldcuFlux2DXDesing_eq_ldcuFlux2DX_of_not_small hsm, ldcuFlux2DX_self γ hne]

/-- Desingularized $y$-directional 2-D LDCU numerical flux (Remark 2.2, `L562–565`): when
$b^+ < \varepsilon$ and $b^- > -\varepsilon$, falls back to
$\frac{1}{2}(\mathbf{G}(\mathbf{U}^-) + \mathbf{G}(\mathbf{U}^+))$. -/
@[expose] def ldcuFlux2DYDesing (γ ε bMinus bPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if bPlus < ε ∧ -ε < bMinus then
    (1 / 2 : ℝ) • (eulerFlux2DY γ UL + eulerFlux2DY γ UR)
  else ldcuFlux2DY γ bMinus bPlus UL UR

theorem ldcuFlux2DYDesing_def (γ ε bMinus bPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYDesing γ ε bMinus bPlus UL UR =
      if bPlus < ε ∧ -ε < bMinus then
        (1 / 2 : ℝ) • (eulerFlux2DY γ UL + eulerFlux2DY γ UR)
      else ldcuFlux2DY γ bMinus bPlus UL UR := rfl

theorem ldcuFlux2DYDesing_of_small {γ ε bMinus bPlus : ℝ}
    (hP : bPlus < ε) (hM : -ε < bMinus) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYDesing γ ε bMinus bPlus UL UR =
      (1 / 2 : ℝ) • (eulerFlux2DY γ UL + eulerFlux2DY γ UR) := by
  rw [ldcuFlux2DYDesing_def, ite_eq_left ⟨hP, hM⟩]

theorem ldcuFlux2DYDesing_eq_ldcuFlux2DY_of_not_small {γ ε bMinus bPlus : ℝ}
    (h : ¬ (bPlus < ε ∧ -ε < bMinus)) (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYDesing γ ε bMinus bPlus UL UR = ldcuFlux2DY γ bMinus bPlus UL UR := by
  rw [ldcuFlux2DYDesing_def, ite_eq_right h]

theorem ldcuFlux2DYDesing_eq_swap (γ ε bMinus bPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYDesing γ ε bMinus bPlus UL UR =
      eulerSwapXY (ldcuFlux2DXDesing γ ε bMinus bPlus (eulerSwapXY UL) (eulerSwapXY UR)) := by
  rw [ldcuFlux2DYDesing_def, ldcuFlux2DXDesing_def]
  split_ifs
  · rw [eulerSwapXY_smul, eulerSwapXY_add, eulerFlux2DY_eq_swap γ UL, eulerFlux2DY_eq_swap γ UR]
  · exact ldcuFlux2DY_eq_swap γ bMinus bPlus UL UR

/-- Consistency of the desingularized $y$-directional flux `ldcuFlux2DYDesing` for every
$\varepsilon > 0$ whenever $b^- \le 0 \le b^+$, including $b^- = b^+ = 0$. -/
theorem ldcuFlux2DYDesing_self (γ : ℝ) {ε bMinus bPlus : ℝ} (hε : 0 < ε)
    (hbM : bMinus ≤ 0) (hbP : 0 ≤ bPlus) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ldcuFlux2DYDesing γ ε bMinus bPlus U U = eulerFlux2DY γ U := by
  rw [ldcuFlux2DYDesing_eq_swap, ldcuFlux2DXDesing_self γ hε hbM hbP, ← eulerFlux2DY_eq_swap]

/-- **Intended-domain non-vacuity and 2-D contact-vortex sharpness witness on sheared air
($\gamma = 7 / 5$)**: on an admissible moving 2-D contact-vortex discontinuity with simultaneous
jumps in both density and transverse velocity, $(\rho_L, u, v_L, p_L) = (1, 2, 0, 2)$ and
$(\rho_R, u, v_R, p_R) = (3, 2, 2, 2)$ and wave speeds $(a^-, a^+) = (-1, 5)$, both `ldcuFlux2DX`
and `ldcuFlux2DXDesing` ($\varepsilon = 10^{-12}$) reproduce the exact upwind flux
`eulerFlux2DX (7/5) UL` while `qVec2DX` is nonzero (strictly improving on HLL). -/
theorem air_2d_scheme_witness :
    let UL := mkEuler2D (1 : ℝ) 2 0 7
    let UR := mkEuler2D (3 : ℝ) 6 6 17
    UL ∈ eulerAdmissibleSet 2 ∧
      UR ∈ eulerAdmissibleSet 2 ∧
      starState2DX (7 / 5 : ℝ) (-1) 5 UL UR ∈ eulerAdmissibleSet 2 ∧
      uStar2DX (7 / 5 : ℝ) (-1) 5 UL UR = 2 ∧
      ldcuFlux2DX (7 / 5 : ℝ) (-1) 5 UL UR = eulerFlux2DX (7 / 5 : ℝ) UL ∧
      ldcuFlux2DXDesing (7 / 5 : ℝ) ((10 : ℝ)⁻¹ ^ 12) (-1) 5 UL UR = eulerFlux2DX (7 / 5 : ℝ) UL ∧
      qVec2DX (7 / 5 : ℝ) (-1) 5 UL UR ≠ 0 := by
  dsimp only
  set UL := mkEuler2D (1 : ℝ) 2 0 7
  set UR := mkEuler2D (3 : ℝ) 6 6 17
  have hUL : UL ∈ eulerAdmissibleSet 2 := by
    dsimp [UL]; rw [mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hUR : UR ∈ eulerAdmissibleSet 2 := by
    dsimp [UR]; rw [mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hp : eulerPressureOfCons (7 / 5 : ℝ) (mkEuler2D (1 : ℝ) (1 * 2) (1 * 0) 7) =
      eulerPressureOfCons (7 / 5 : ℝ) (mkEuler2D (3 : ℝ) (3 * 2) (3 * 2) 17) := by
    rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
  have hex := ldcuFlux2DX_contact_exact (γ := (7 / 5 : ℝ)) (aMinus := -1) (aPlus := 5)
    (ρL := 1) (ρR := 3) (u := 2) (vL := 0) (vR := 2) (EL := 7) (ER := 17)
    (by norm_num) one_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  have hflux : ldcuFlux2DX (7 / 5 : ℝ) (-1) 5 UL UR = eulerFlux2DX (7 / 5 : ℝ) UL := by
    have hUL' : mkEuler2D (1 : ℝ) (1 * 2) (1 * 0) 7 = UL := by norm_num [UL]
    have hUR' : mkEuler2D (3 : ℝ) (3 * 2) (3 * 2) 17 = UR := by norm_num [UR]
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) < 0), hUL', hUR'] at hex
    exact hex
  have hdes : ldcuFlux2DXDesing (7 / 5 : ℝ) ((10 : ℝ)⁻¹ ^ 12) (-1) 5 UL UR =
      eulerFlux2DX (7 / 5 : ℝ) UL := by
    rw [ldcuFlux2DXDesing_eq_ldcuFlux2DX_of_not_small, hflux]
    rintro ⟨h1, _⟩; norm_num at h1
  have hstar_eq : starState2DX (7 / 5 : ℝ) (-1) 5 UL UR = mkEuler2D (2 : ℝ) 4 3 12 := by
    refine eulerState2D_ext ?_ ?_ ?_ ?_
    · rw [starState2DX_def, hllState_def]
      change (5 - (-1 : ℝ))⁻¹ * (5 * 3 - (-1) * 1 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).1 - (eulerFlux2DX (7 / 5 : ℝ) UL).1)) = 2
      rw [eulerFlux2DX_fst, eulerFlux2DX_fst]; dsimp [UL, UR]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (5 - (-1 : ℝ))⁻¹ * (5 * 6 - (-1) * 2 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.1 0 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.1 0)) = 4
      rw [eulerFlux2DX_momentum_zero, eulerFlux2DX_momentum_zero]; dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (5 - (-1 : ℝ))⁻¹ * (5 * 6 - (-1) * 0 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.1 1 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.1 1)) = 3
      rw [eulerFlux2DX_momentum_one, eulerFlux2DX_momentum_one]; dsimp [UL, UR]; norm_num
    · rw [starState2DX_def, hllState_def]
      change (5 - (-1 : ℝ))⁻¹ * (5 * 17 - (-1) * 7 -
        ((eulerFlux2DX (7 / 5 : ℝ) UR).2.2 - (eulerFlux2DX (7 / 5 : ℝ) UL).2.2)) = 12
      rw [eulerFlux2DX_energy, eulerFlux2DX_energy]; dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D]; norm_num
  have hstar_adm : starState2DX (7 / 5 : ℝ) (-1) 5 UL UR ∈ eulerAdmissibleSet 2 := by
    rw [hstar_eq, mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hu : uStar2DX (7 / 5 : ℝ) (-1) 5 UL UR = 2 := by
    rw [uStar2DX_def, hstar_eq]; simp only [mkEuler2D_fst, mkEuler2D_momentum_zero]; norm_num
  have hq : qVec2DX (7 / 5 : ℝ) (-1) 5 UL UR ≠ 0 := by
    intro hz
    have h1 := congrArg Prod.fst hz
    rw [qVec2DX_fst, Prod.fst_zero, alphaStar2DX_def, qRho2DX_eq_minmod, hu, hstar_eq] at h1
    dsimp [UL, UR] at h1
    rw [alphaInt1D_of_nonneg (by norm_num), minmod_def] at h1
    norm_num at h1
  exact ⟨hUL, hUR, hstar_adm, hu, hflux, hdes, hq⟩

end SemiDiscrete2D

end Papers.arxiv_2405_07620
