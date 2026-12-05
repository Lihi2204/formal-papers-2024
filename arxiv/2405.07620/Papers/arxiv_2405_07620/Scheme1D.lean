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

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Papers.arxiv_2405_07620.FullyDiscrete1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Semi-Discrete New LDCU Scheme and Contact Resolution

Formalization of Section 2.2.2 (Eqs. (2.13)–(2.16) and Remark 2.1, `L358–400`) of
S. Chu, A. Kurganov, and R. Xin, *New Low-Dissipation Central-Upwind Schemes. Part II*
(`CKX_Ustar.tex`):

1. **Modified 1-D semi-discrete LDCU operators (Eqs. (2.13)–(2.16))**:
   HLL star intermediate state `starState1D` (with exact component formulas `starState1D_fst_eq`,
   `starState1D_momentum_eq`, `starState1D_momentum_primitive`), interface star velocity `uStar1D`,
   directional coefficient `alphaStar1D`, minmod anti-diffusion density amplitude `qRho1D`,
   built-in anti-diffusion vector `qVec1D`, modified numerical flux `ldcuFlux1D` (Eq. (2.14)),
   generalized $\theta$-minmod interface flux `ldcuSemiDiscreteFlux1D`, and semi-discrete RHS
   `ldcuSemiDiscreteRHS1D` (Eq. (2.13)).
2. **Rigorous $\Delta t \to 0^+$ semi-discrete limit (Eq. (2.11) $\to$ Eqs. (2.13)–(2.16))**:
   joint continuity of `minmod` (`continuous_minmod`), continuity of `eulerFlux1D`
   (`continuousAt_eulerFlux1D`), convergence `tendsto_fullyDiscrete_semiDiscreteRHS1D` under
   `𝓝[>] 0`, and full instantiation directly on `piecewiseLinear1D` space-time averages
   (`smoothIntAvg1D`, `nonsmoothIntAvg1D`,
   `tendsto_fullyDiscrete_semiDiscreteRHS1D_piecewiseLinear`).
3. **Flux properties, discrete & continuous-time conservation, and desingularization**:
   collapse to `hllStarFlux` / `hllFlux` when $q^\rho = 0$, diagonal consistency `ldcuFlux1D_self`,
   exact resolution of isolated stationary and moving 1-D contact discontinuities
   (`ldcuFlux1D_contact_exact`, `ldcuFlux1D_stationary_contact_exact`), telescoping discrete
   conservation (`sum_Icc_ldcuSemiDiscreteRHS1D`, `sum_Icc_conservativeUpdate_ldcu1D`),
   continuous-time ODE conservation (`hasDerivAt_sum_Icc_ldcuSemiDiscrete1D`), Remark 2.1
   desingularization (`ldcuFlux1DDesing`, `ldcuFlux1DDesing_self`), and a $\gamma = 7 / 5$ moving
   air contact-discontinuity witness (`air_1d_scheme_witness`).

## Main declarations

- `Papers.arxiv_2405_07620`: `starState1D`, `starState1D_def`, `starState1D_fst_eq`,
  `starState1D_momentum_eq`, `starState1D_momentum_primitive`, `uStar1D`, `uStar1D_def`,
  `alphaStar1D`, `alphaStar1D_def`, `qRho1D`, `qRho1D_def`, `qRho1D_eq_minmod`, `qVec1D`,
  `qVec1D_def`, `qVec1D_fst`, `qVec1D_momentum_apply`, `qVec1D_energy`, `ldcuFlux1D`,
  `ldcuFlux1D_def`, `ldcuFlux1D_eq_central_upwind`, `ldcuSemiDiscreteFlux1D`,
  `ldcuSemiDiscreteFlux1D_def`, `ldcuSemiDiscreteRHS1D`, `ldcuSemiDiscreteRHS1D_def`,
  `ldcuSemiDiscreteRHS1D_eq_neg_backwardDiff`, `minmod_eq_add_minmax`, `continuous_minmod`,
  `continuousAt_eulerFlux1D`, `tendsto_fullyDiscrete_semiDiscreteRHS1D`, `smoothIntAvg1D`,
  `smoothIntAvg1D_def`, `nonsmoothIntAvg1D`, `nonsmoothIntAvg1D_def`,
  `tendsto_fullyDiscrete_semiDiscreteRHS1D_piecewiseLinear`,
  `ldcuFlux1D_eq_hllStarFlux_of_qRho_zero`, `ldcuFlux1D_eq_hllFlux_of_qRho_zero`,
  `ldcuFlux1D_self`, `ldcuFlux1D_contact_exact`,
  `ldcuFlux1D_stationary_contact_exact`, `sum_Icc_ldcuSemiDiscreteRHS1D`,
  `sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq`, `sum_Icc_conservativeUpdate_ldcu1D`,
  `hasDerivAt_sum_Icc_ldcuSemiDiscrete1D`, `ldcuFlux1DDesing`, `ldcuFlux1DDesing_def`,
  `ldcuFlux1DDesing_self`, `air_1d_scheme_witness`.

## Source correspondence

- `CKX_Ustar.tex`:
  - Eqs. (2.13)–(2.16) (Section 2.2.2): `starState1D`,
    `uStar1D`, `alphaStar1D`, `qRho1D`, `qVec1D`, `ldcuFlux1D`, `ldcuSemiDiscreteFlux1D`,
    `ldcuSemiDiscreteRHS1D`, `tendsto_fullyDiscrete_semiDiscreteRHS1D`,
    `tendsto_fullyDiscrete_semiDiscreteRHS1D_piecewiseLinear`, `ldcuFlux1D_contact_exact`,
    `sum_Icc_ldcuSemiDiscreteRHS1D`, `hasDerivAt_sum_Icc_ldcuSemiDiscrete1D`.
  - Remark 2.1 (`L392–399`): `ldcuFlux1DDesing`, `ldcuFlux1DDesing_self`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler
open scoped Topology

/-! ### 1. Semi-Discrete 1-D New LDCU Operators (`\label{2.17}`–`\label{2.20}`) -/

section SemiDiscrete1D

/-- Intermediate HLL star state $\mathbf{U}^*_{j+1/2}$ (`\label{2.20}`). -/
def starState1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  hllState aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR)

/-- Definitional unfolding of `starState1D`. -/
theorem starState1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    starState1D γ aMinus aPlus UL UR =
      hllState aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) := rfl

/-- Explicit density component $\rho^*_{j+1/2}$ of `starState1D` matching `\label{2.20}`. -/
theorem starState1D_fst_eq (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (starState1D γ aMinus aPlus UL UR).1 =
      (aPlus * UR.1 - aMinus * UL.1 - (UR.2.1 0 - UL.2.1 0)) / (aPlus - aMinus) := by
  rw [starState1D_def, hllState_def, div_eq_inv_mul]
  change (aPlus - aMinus)⁻¹ * (aPlus * UR.1 - aMinus * UL.1 -
    ((eulerFlux1D γ UR).1 - (eulerFlux1D γ UL).1)) = _
  rw [eulerFlux1D_fst, eulerFlux1D_fst]

/-- Explicit $x$-momentum component $(\rho u)^*_{j+1/2}$ of `starState1D` matching `\label{2.20}`.
-/
theorem starState1D_momentum_eq (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (starState1D γ aMinus aPlus UL UR).2.1 0 =
      (aPlus * UR.2.1 0 - aMinus * UL.2.1 0 -
        ((UR.2.1 0 ^ 2 / UR.1 + eulerPressureOfCons γ UR) -
          (UL.2.1 0 ^ 2 / UL.1 + eulerPressureOfCons γ UL))) / (aPlus - aMinus) := by
  rw [starState1D_def, hllState_def, div_eq_inv_mul]
  change (aPlus - aMinus)⁻¹ * (aPlus * UR.2.1 0 - aMinus * UL.2.1 0 -
    ((eulerFlux1D γ UR).2.1 0 - (eulerFlux1D γ UL).2.1 0)) = _
  rw [eulerFlux1D_momentum_apply, eulerFlux1D_momentum_apply]

/-- Primitive-variable form of $(\rho u)^*_{j+1/2}$ matching Eq. `\label{2.20}` (`L381`–`L382`)
when $\rho^- \ne 0$ and $\rho^+ \ne 0$. -/
theorem starState1D_momentum_primitive (γ aMinus aPlus : ℝ)
    {ρL uL EL ρR uR ER : ℝ} (hρL : ρL ≠ 0) (hρR : ρR ≠ 0) :
    let UL := mkEuler1D ρL (ρL * uL) EL
    let UR := mkEuler1D ρR (ρR * uR) ER
    (starState1D γ aMinus aPlus UL UR).2.1 0 =
      (aPlus * (ρR * uR) - aMinus * (ρL * uL) -
        (ρR * uR ^ 2 + eulerPressureOfCons γ UR - ρL * uL ^ 2 - eulerPressureOfCons γ UL)) /
        (aPlus - aMinus) := by
  dsimp only
  rw [starState1D_momentum_eq]
  simp only [mkEuler1D_fst, mkEuler1D_momentum_apply]
  rw [show (ρR * uR) ^ 2 / ρR = ρR * uR ^ 2 by field_simp [hρR],
    show (ρL * uL) ^ 2 / ρL = ρL * uL ^ 2 by field_simp [hρL]]
  ring_nf

/-- Intermediate interface velocity $u^*_{j+1/2} = (\rho u)^*_{j+1/2} / \rho^*_{j+1/2}$
(`\label{2.20}`). -/
def uStar1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  (starState1D γ aMinus aPlus UL UR).2.1 0 / (starState1D γ aMinus aPlus UL UR).1

theorem uStar1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    uStar1D γ aMinus aPlus UL UR =
      (starState1D γ aMinus aPlus UL UR).2.1 0 / (starState1D γ aMinus aPlus UL UR).1 := rfl

/-- Directional anti-diffusion coefficient $\alpha^*_{j+1/2}$ (`\label{2.20}`). -/
def alphaStar1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  alphaInt1D aMinus aPlus (uStar1D γ aMinus aPlus UL UR)

theorem alphaStar1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    alphaStar1D γ aMinus aPlus UL UR =
      alphaInt1D aMinus aPlus (uStar1D γ aMinus aPlus UL UR) := rfl

/-- Minmod-limited anti-diffusion density amplitude $q^\rho_{j+1/2}$ (`\label{2.20}`). -/
def qRho1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  subcellDelta1D aMinus aPlus (uStar1D γ aMinus aPlus UL UR) UL.1
    (starState1D γ aMinus aPlus UL UR).1 UR.1

theorem qRho1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    qRho1D γ aMinus aPlus UL UR =
      subcellDelta1D aMinus aPlus (uStar1D γ aMinus aPlus UL UR) UL.1
        (starState1D γ aMinus aPlus UL UR).1 UR.1 := rfl

/-- Explicit `minmod` expansion of `qRho1D` matching `\label{2.20}` (`L386`–`L387`). -/
theorem qRho1D_eq_minmod (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    qRho1D γ aMinus aPlus UL UR =
      minmod ((uStar1D γ aMinus aPlus UL UR - aMinus) *
          ((starState1D γ aMinus aPlus UL UR).1 - UL.1))
        ((aPlus - uStar1D γ aMinus aPlus UL UR) *
          (UR.1 - (starState1D γ aMinus aPlus UL UR).1)) := by
  rw [qRho1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]

/-- Built-in anti-diffusion term $\mathbf{q}_{j+1/2} = \alpha^*_{j+1/2} q^\rho_{j+1/2}
(1, u^*_{j+1/2}, \frac{1}{2}(u^*_{j+1/2})^2)^\top$ (`\label{2.19}`). -/
def qVec1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  alphaStar1D γ aMinus aPlus UL UR •
    deltaVec1D (qRho1D γ aMinus aPlus UL UR) (uStar1D γ aMinus aPlus UL UR)

theorem qVec1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    qVec1D γ aMinus aPlus UL UR =
      alphaStar1D γ aMinus aPlus UL UR •
        deltaVec1D (qRho1D γ aMinus aPlus UL UR) (uStar1D γ aMinus aPlus UL UR) := rfl

@[simp, grind =]
theorem qVec1D_fst (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (qVec1D γ aMinus aPlus UL UR).1 =
      alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR := by
  rw [qVec1D_def, Prod.smul_fst, smul_eq_mul, deltaVec1D_fst]

@[simp, grind =]
theorem qVec1D_momentum_apply (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (i : Fin 1) :
    (qVec1D γ aMinus aPlus UL UR).2.1 i =
      alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR *
        uStar1D γ aMinus aPlus UL UR := by
  rw [qVec1D_def, Prod.smul_snd, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
    deltaVec1D_momentum_apply, mul_assoc]

@[simp, grind =]
theorem qVec1D_energy (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (qVec1D γ aMinus aPlus UL UR).2.2 =
      alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR *
        (uStar1D γ aMinus aPlus UL UR ^ 2 / 2) := by
  rw [qVec1D_def, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, deltaVec1D_energy, mul_assoc]

/-- Modified 1-D LDCU numerical flux $\bm{\mathcal{F}}_{j+1/2}$ (`\label{2.18}`). -/
def ldcuFlux1D (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  hllStarFlux aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) +
    qVec1D γ aMinus aPlus UL UR

theorem ldcuFlux1D_def (γ aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1D γ aMinus aPlus UL UR =
      hllStarFlux aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) +
        qVec1D γ aMinus aPlus UL UR := rfl

/-- Verbatim central-upwind + anti-diffusion expression of `\label{2.18}` (`L367`–`L369`). -/
theorem ldcuFlux1D_eq_central_upwind (γ aMinus aPlus : ℝ)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1D γ aMinus aPlus UL UR =
      (aPlus - aMinus)⁻¹ • (aPlus • eulerFlux1D γ UL - aMinus • eulerFlux1D γ UR) +
        ((aPlus * aMinus) / (aPlus - aMinus)) • (UR - UL) +
        qVec1D γ aMinus aPlus UL UR := by
  rw [ldcuFlux1D_def, hllStarFlux_def, div_eq_inv_mul]
  module

/-- Cell-interface 1-D semi-discrete LDCU numerical flux $\bm{\mathcal{F}}_{j+1/2}$ using
generalized $\theta$-minmod reconstructed edge states `ldcuLeft1D` and `ldcuRight1D`. -/
def ldcuSemiDiscreteFlux1D (γ θ : ℝ)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (aMinus aPlus : ℤ → ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  ldcuFlux1D γ (aMinus j) (aPlus j) (ldcuLeft1D θ U j) (ldcuRight1D θ U j)

theorem ldcuSemiDiscreteFlux1D_def (γ θ : ℝ)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (aMinus aPlus : ℤ → ℝ) (j : ℤ) :
    ldcuSemiDiscreteFlux1D γ θ U aMinus aPlus j =
      ldcuFlux1D γ (aMinus j) (aPlus j) (ldcuLeft1D θ U j) (ldcuRight1D θ U j) := rfl

/-- Right-hand side of the 1-D semi-discrete LDCU system (`\label{2.17}`):
$-\Delta x^{-1}(\mathcal{F}_j - \mathcal{F}_{j-1})$. -/
def ldcuSemiDiscreteRHS1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F : ℤ → E) (j : ℤ) : E :=
  -(dx⁻¹ • (F j - F (j - 1)))

theorem ldcuSemiDiscreteRHS1D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F : ℤ → E) (j : ℤ) :
    ldcuSemiDiscreteRHS1D dx F j = -(dx⁻¹ • (F j - F (j - 1))) := rfl

theorem ldcuSemiDiscreteRHS1D_eq_neg_backwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F : ℤ → E) (j : ℤ) :
    ldcuSemiDiscreteRHS1D dx F j = -backwardDiff dx F j := by
  rw [ldcuSemiDiscreteRHS1D_def, backwardDiff_def]

theorem ldcuSemiDiscreteRHS1D_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F₀ : E) (j : ℤ) :
    ldcuSemiDiscreteRHS1D dx (fun _ ↦ F₀) j = 0 := by
  rw [ldcuSemiDiscreteRHS1D_def, sub_self, smul_zero, neg_zero]

section SemiDiscreteLimit1D

/-- Exact continuous reformulation `minmod a b = min (max a 0) (max b 0) + max (min a 0) (min b 0)`.
-/
theorem minmod_eq_add_minmax (a b : ℝ) :
    minmod a b = min (max a 0) (max b 0) + max (min a 0) (min b 0) := by
  rw [minmod_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [ite_eq_right (by rintro ⟨h, _⟩; linarith), ite_eq_left ⟨ha, hb⟩,
      max_eq_right ha.le, max_eq_right hb.le, min_eq_left ha.le, min_eq_left hb.le,
      min_self, zero_add]
  · simp [max_eq_right ha.le, min_eq_left ha.le]
  · rw [ite_eq_right (by rintro ⟨h, _⟩; linarith), ite_eq_right (by rintro ⟨_, h⟩; linarith),
      max_eq_right ha.le, max_eq_left hb.le, min_eq_left ha.le, min_eq_right hb.le,
      min_eq_left hb.le, max_eq_right ha.le, add_zero]
  · simp
  · simp
  · simp
  · split_ifs with h1 h2
    · linarith [h1.2]
    · linarith [h2.1]
    · rw [max_eq_left ha.le, max_eq_right hb.le, min_eq_right ha.le, min_eq_left hb.le,
        max_eq_left hb.le, add_zero]
  · simp [max_eq_left ha.le, min_eq_right ha.le]
  · rw [ite_eq_left ⟨ha, hb⟩, max_eq_left ha.le, max_eq_left hb.le,
      min_eq_right ha.le, min_eq_right hb.le, max_self, add_zero]

/-- Joint continuity of `minmod` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_minmod : Continuous (fun p : ℝ × ℝ ↦ minmod p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ minmod p.1 p.2) =
      fun p : ℝ × ℝ ↦ min (max p.1 0) (max p.2 0) + max (min p.1 0) (min p.2 0) := by
    funext p; exact minmod_eq_add_minmax p.1 p.2
  rw [hfun]
  exact ((continuous_fst.max continuous_const).min (continuous_snd.max continuous_const)).add
    ((continuous_fst.min continuous_const).max (continuous_snd.min continuous_const))

private lemma continuous_mkEuler1D_triple :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ mkEuler1D q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : ℝ × ℝ × ℝ ↦ mkEuler1D q.1 q.2.1 q.2.2) =
      fun q ↦ q.1 • mkEuler1D 1 0 0 + q.2.1 • mkEuler1D 0 1 0 + q.2.2 • mkEuler1D 0 0 1 := by
    funext q
    refine eulerState1D_ext ?_ ?_ ?_ <;> simp
  rw [hfun]
  exact ((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    ((continuous_snd.comp continuous_snd).smul continuous_const)

/-- Continuity of the 1-D Euler flux `eulerFlux1D γ` at every state with nonzero density. -/
theorem continuousAt_eulerFlux1D (γ : ℝ) {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρ : U.1 ≠ 0) :
    ContinuousAt (eulerFlux1D γ) U := by
  have hfn : eulerFlux1D γ = fun V ↦
      mkEuler1D (V.2.1 0) ((V.2.1 0) ^ 2 / V.1 + eulerPressureOfCons γ V)
        ((V.2.2 + eulerPressureOfCons γ V) * (V.2.1 0 / V.1)) := by
    funext V
    exact eulerState1D_ext (eulerFlux1D_fst γ V) (eulerFlux1D_momentum_apply γ V)
      (eulerFlux1D_energy γ V)
  rw [hfn]
  have hm : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ V.2.1 0) U :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_snd)).continuousAt
  have hp : ContinuousAt (fun V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      eulerPressureOfCons γ V) U := by
    have hpeq : (fun V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ eulerPressureOfCons γ V) =
        fun V ↦ (γ - 1) * (V.2.2 - (V.2.1 0) ^ 2 / (2 * V.1)) := by
      funext V
      rw [eulerPressureOfCons_def, norm_sq_euclideanSpace_fin_one]
    rw [hpeq]
    exact continuousAt_const.mul ((continuous_snd.comp continuous_snd).continuousAt.sub
      ((hm.pow 2).div (continuousAt_const.mul continuous_fst.continuousAt)
        (mul_ne_zero two_ne_zero hρ)))
  exact continuous_mkEuler1D_triple.continuousAt.comp (hm.prodMk
    ((((hm.pow 2).div continuous_fst.continuousAt hρ).add hp).prodMk
      (((continuous_snd.comp continuous_snd).continuousAt.add hp).mul
        (hm.div continuous_fst.continuousAt hρ))))

private lemma tendsto_antiDiff_face {γ aMinus aPlus : ℝ}
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {UInt : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {ρℓ ρr : ℝ → ℝ}
    (haM : aMinus ≠ 0) (haP : aPlus ≠ 0)
    (hρ : (starState1D γ aMinus aPlus UL UR).1 ≠ 0)
    (huL : aMinus < uStar1D γ aMinus aPlus UL UR)
    (huR : uStar1D γ aMinus aPlus UL UR < aPlus)
    (hUInt : Filter.Tendsto UInt (𝓝[>] (0 : ℝ)) (𝓝 (starState1D γ aMinus aPlus UL UR)))
    (hρℓ : Filter.Tendsto ρℓ (𝓝[>] (0 : ℝ)) (𝓝 UL.1))
    (hρr : Filter.Tendsto ρr (𝓝[>] (0 : ℝ)) (𝓝 UR.1)) :
    Filter.Tendsto
      (fun dt ↦ alphaInt1D aMinus aPlus ((UInt dt).2.1 0 / (UInt dt).1) •
        deltaVec1D (subcellDelta1D aMinus aPlus ((UInt dt).2.1 0 / (UInt dt).1)
          (ρℓ dt) (UInt dt).1 (ρr dt)) ((UInt dt).2.1 0 / (UInt dt).1))
      (𝓝[>] (0 : ℝ)) (𝓝 (qVec1D γ aMinus aPlus UL UR)) := by
  have hfst : Filter.Tendsto (fun dt ↦ (UInt dt).1) (𝓝[>] (0 : ℝ))
      (𝓝 (starState1D γ aMinus aPlus UL UR).1) := continuous_fst.continuousAt.tendsto.comp hUInt
  have hmom : Filter.Tendsto (fun dt ↦ (UInt dt).2.1 0) (𝓝[>] (0 : ℝ))
      (𝓝 ((starState1D γ aMinus aPlus UL UR).2.1 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hUInt
  have hu : Filter.Tendsto (fun dt ↦ (UInt dt).2.1 0 / (UInt dt).1) (𝓝[>] (0 : ℝ))
      (𝓝 (uStar1D γ aMinus aPlus UL UR)) := hmom.div hfst hρ
  have hα : Filter.Tendsto (fun dt ↦ alphaInt1D aMinus aPlus ((UInt dt).2.1 0 / (UInt dt).1))
      (𝓝[>] (0 : ℝ)) (𝓝 (alphaStar1D γ aMinus aPlus UL UR)) :=
    (alphaInt1D_continuousAt haM haP huL huR).tendsto.comp hu
  have hSm : Filter.Tendsto
      (fun dt ↦ subcellSlopeMinus1D aMinus ((UInt dt).2.1 0 / (UInt dt).1) (ρℓ dt) (UInt dt).1)
      (𝓝[>] (0 : ℝ))
      (𝓝 (subcellSlopeMinus1D aMinus (uStar1D γ aMinus aPlus UL UR) UL.1
        (starState1D γ aMinus aPlus UL UR).1)) :=
    (hu.sub tendsto_const_nhds).mul (hfst.sub hρℓ)
  have hSp : Filter.Tendsto
      (fun dt ↦ subcellSlopePlus1D aPlus ((UInt dt).2.1 0 / (UInt dt).1) (UInt dt).1 (ρr dt))
      (𝓝[>] (0 : ℝ))
      (𝓝 (subcellSlopePlus1D aPlus (uStar1D γ aMinus aPlus UL UR)
        (starState1D γ aMinus aPlus UL UR).1 UR.1)) :=
    (tendsto_const_nhds.sub hu).mul (hρr.sub hfst)
  have hδ : Filter.Tendsto
      (fun dt ↦ subcellDelta1D aMinus aPlus ((UInt dt).2.1 0 / (UInt dt).1)
        (ρℓ dt) (UInt dt).1 (ρr dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (qRho1D γ aMinus aPlus UL UR)) := by
    simp_rw [subcellDelta1D_def]
    exact continuous_minmod.continuousAt.tendsto.comp (hSm.prodMk_nhds hSp)
  have hvec : Continuous (fun p : ℝ × ℝ ↦ deltaVec1D p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ deltaVec1D p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.1 • mkEuler1D 1 p.2 (p.2 ^ 2 / 2) := by
      funext p; exact deltaVec1D_def p.1 p.2
    rw [hfun]
    exact continuous_fst.smul (continuous_mkEuler1D_triple.comp (continuous_const.prodMk
      (continuous_snd.prodMk ((continuous_snd.pow 2).div_const 2))))
  have hd : Filter.Tendsto
      (fun dt ↦ deltaVec1D (subcellDelta1D aMinus aPlus ((UInt dt).2.1 0 / (UInt dt).1)
        (ρℓ dt) (UInt dt).1 (ρr dt)) ((UInt dt).2.1 0 / (UInt dt).1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (deltaVec1D (qRho1D γ aMinus aPlus UL UR) (uStar1D γ aMinus aPlus UL UR))) :=
    hvec.continuousAt.tendsto.comp (hδ.prodMk_nhds hu)
  exact hα.smul hd

/-- **Genuine $\Delta t \to 0^+$ semi-discrete limit theorem (`\label{3.15}` $\to$
`\label{2.17}`–`\label{2.20}`)**: under the smooth space-time average balance and nonsmooth
wave-fan convergence to `starState1D`, the forward difference quotient
$\Delta t^{-1}(\bar{\mathbf{U}}^{n+1}_j(\Delta t) - \bar{\mathbf{U}}^n_j)$ converges in
`𝓝[>] 0` to `ldcuSemiDiscreteRHS1D dx (fun i ↦ ldcuFlux1D γ (aMinus i) (aPlus i) (UL i) (UR i)) j`.
-/
theorem tendsto_fullyDiscrete_semiDiscreteRHS1D {γ : ℝ} (dx : ℝ)
    (aMinus aPlus : ℤ → ℝ) (U0 UL UR : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
    (UIntC UInt : ℝ → ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ρℓ ρr : ℝ → ℤ → ℝ) (j : ℤ)
    (haM_jm : aMinus (j - 1) ≠ 0) (haP_jm : aPlus (j - 1) ≠ 0)
    (haM_j : aMinus j ≠ 0) (haP_j : aPlus j ≠ 0)
    (ha_jm : aMinus (j - 1) ≠ aPlus (j - 1)) (ha_j : aMinus j ≠ aPlus j)
    (hρ_jm : (starState1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1))).1 ≠ 0)
    (hρ_j : (starState1D γ (aMinus j) (aPlus j) (UL j) (UR j)).1 ≠ 0)
    (huL_jm : aMinus (j - 1) <
      uStar1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)))
    (huR_jm : uStar1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)) <
      aPlus (j - 1))
    (huL_j : aMinus j < uStar1D γ (aMinus j) (aPlus j) (UL j) (UR j))
    (huR_j : uStar1D γ (aMinus j) (aPlus j) (UL j) (UR j) < aPlus j)
    (hsmooth : Filter.Tendsto (fun dt ↦ dt⁻¹ • (UIntC dt j - U0 j)) (𝓝[>] (0 : ℝ))
      (𝓝 (dx⁻¹ • ((aPlus (j - 1) - aMinus j) • U0 j -
        (aPlus (j - 1) • UR (j - 1) - aMinus j • UL j +
          (eulerFlux1D γ (UL j) - eulerFlux1D γ (UR (j - 1))))))))
    (hUInt_jm : Filter.Tendsto (fun dt ↦ UInt dt (j - 1)) (𝓝[>] (0 : ℝ))
      (𝓝 (starState1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)))))
    (hUInt_j : Filter.Tendsto (fun dt ↦ UInt dt j) (𝓝[>] (0 : ℝ))
      (𝓝 (starState1D γ (aMinus j) (aPlus j) (UL j) (UR j))))
    (hρℓ_jm : Filter.Tendsto (fun dt ↦ ρℓ dt (j - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (UL (j - 1)).1))
    (hρr_jm : Filter.Tendsto (fun dt ↦ ρr dt (j - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (UR (j - 1)).1))
    (hρℓ_j : Filter.Tendsto (fun dt ↦ ρℓ dt j) (𝓝[>] (0 : ℝ)) (𝓝 (UL j).1))
    (hρr_j : Filter.Tendsto (fun dt ↦ ρr dt j) (𝓝[>] (0 : ℝ)) (𝓝 (UR j).1)) :
    let uInt dt i := (UInt dt i).2.1 0 / (UInt dt i).1
    let δ dt i := subcellDelta1D (aMinus i) (aPlus i) (uInt dt i) (ρℓ dt i) (UInt dt i).1
      (ρr dt i)
    let F i := ldcuFlux1D γ (aMinus i) (aPlus i) (UL i) (UR i)
    Filter.Tendsto
      (fun dt ↦ dt⁻¹ •
        (fullyDiscreteUpdate1D dt dx aMinus aPlus (uInt dt) (UIntC dt) (UInt dt) (δ dt) j -
          U0 j))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuSemiDiscreteRHS1D dx F j)) := by
  dsimp only
  have hdt0 : Filter.Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuousWithinAt_id
  have hUIntC_diff : Filter.Tendsto (fun dt ↦ UIntC dt j - U0 j) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul := hdt0.smul hsmooth
    rw [zero_smul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    rw [smul_smul, mul_inv_cancel₀ hdt.ne', one_smul]
  have hUIntC : Filter.Tendsto (fun dt ↦ UIntC dt j) (𝓝[>] (0 : ℝ)) (𝓝 (U0 j)) := by
    have ha := hUIntC_diff.add_const (U0 j)
    simpa [sub_add_cancel, zero_add] using ha
  have hq_jm := tendsto_antiDiff_face haM_jm haP_jm hρ_jm huL_jm huR_jm hUInt_jm hρℓ_jm hρr_jm
  have hq_j := tendsto_antiDiff_face haM_j haP_j hρ_j huL_j huR_j hUInt_j hρℓ_j hρr_j
  have hL2 : Filter.Tendsto
      (fun dt ↦ fullyDiscreteLine2RHS1D aMinus aPlus
        (fun i ↦ (UInt dt i).2.1 0 / (UInt dt i).1) (UIntC dt) (UInt dt)
        (fun i ↦ subcellDelta1D (aMinus i) (aPlus i)
          ((UInt dt i).2.1 0 / (UInt dt i).1) (ρℓ dt i) (UInt dt i).1 (ρr dt i)) j)
      (𝓝[>] (0 : ℝ))
      (𝓝 (aPlus (j - 1) • (starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
          (UL (j - 1)) (UR (j - 1)) - U0 j) -
        aMinus j • (starState1D γ (aMinus j) (aPlus j) (UL j) (UR j) - U0 j) +
        qVec1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)) -
        qVec1D γ (aMinus j) (aPlus j) (UL j) (UR j))) := by
    simp only [fullyDiscreteLine2RHS1D_def]
    exact (((tendsto_const_nhds.smul (hUInt_jm.sub hUIntC)).sub
      (tendsto_const_nhds.smul (hUInt_j.sub hUIntC))).add hq_jm).sub hq_j
  have hsum := hsmooth.add ((tendsto_const_nhds (x := dx⁻¹)).smul hL2)
  have hrhs_eq :
      dx⁻¹ • ((aPlus (j - 1) - aMinus j) • U0 j -
          (aPlus (j - 1) • UR (j - 1) - aMinus j • UL j +
            (eulerFlux1D γ (UL j) - eulerFlux1D γ (UR (j - 1))))) +
        dx⁻¹ • (aPlus (j - 1) • (starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
            (UL (j - 1)) (UR (j - 1)) - U0 j) -
          aMinus j • (starState1D γ (aMinus j) (aPlus j) (UL j) (UR j) - U0 j) +
          qVec1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)) -
          qVec1D γ (aMinus j) (aPlus j) (UL j) (UR j)) =
      ldcuSemiDiscreteRHS1D dx (fun i ↦ ldcuFlux1D γ (aMinus i) (aPlus i) (UL i) (UR i)) j := by
    have hL := hllStarFlux_sub_left ha_j (UL j) (UR j) (eulerFlux1D γ (UL j))
      (eulerFlux1D γ (UR j))
    have hR := hllStarFlux_sub_right ha_jm (UL (j - 1)) (UR (j - 1))
      (eulerFlux1D γ (UL (j - 1))) (eulerFlux1D γ (UR (j - 1)))
    rw [← starState1D_def] at hL hR
    have hF_j : aMinus j • starState1D γ (aMinus j) (aPlus j) (UL j) (UR j) -
        aMinus j • UL j + eulerFlux1D γ (UL j) =
        hllStarFlux (aMinus j) (aPlus j) (UL j) (UR j) (eulerFlux1D γ (UL j))
          (eulerFlux1D γ (UR j)) := by
      rw [← smul_sub, ← hL]; abel
    have hF_jm : aPlus (j - 1) • starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
          (UL (j - 1)) (UR (j - 1)) -
        aPlus (j - 1) • UR (j - 1) + eulerFlux1D γ (UR (j - 1)) =
        hllStarFlux (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1))
          (eulerFlux1D γ (UL (j - 1))) (eulerFlux1D γ (UR (j - 1))) := by
      rw [← smul_sub, ← hR]; abel
    rw [ldcuSemiDiscreteRHS1D_def, ldcuFlux1D_def, ldcuFlux1D_def, ← smul_add, ← smul_neg]
    congr 1
    calc (aPlus (j - 1) - aMinus j) • U0 j -
          (aPlus (j - 1) • UR (j - 1) - aMinus j • UL j +
            (eulerFlux1D γ (UL j) - eulerFlux1D γ (UR (j - 1)))) +
          (aPlus (j - 1) • (starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
              (UL (j - 1)) (UR (j - 1)) - U0 j) -
            aMinus j • (starState1D γ (aMinus j) (aPlus j) (UL j) (UR j) - U0 j) +
            qVec1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)) -
            qVec1D γ (aMinus j) (aPlus j) (UL j) (UR j))
        = -((aMinus j • starState1D γ (aMinus j) (aPlus j) (UL j) (UR j) -
              aMinus j • UL j + eulerFlux1D γ (UL j) + qVec1D γ (aMinus j) (aPlus j) (UL j)
                (UR j)) -
            (aPlus (j - 1) • starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
                (UL (j - 1)) (UR (j - 1)) -
              aPlus (j - 1) • UR (j - 1) + eulerFlux1D γ (UR (j - 1)) +
              qVec1D γ (aMinus (j - 1)) (aPlus (j - 1)) (UL (j - 1)) (UR (j - 1)))) := by
          module
      _ = _ := by rw [hF_j, hF_jm]
  rw [hrhs_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  rw [fullyDiscreteUpdate1D_def]
  simp only [div_eq_mul_inv, smul_sub, smul_add, smul_smul, inv_mul_cancel_left₀ hdt.ne']
  abel

end SemiDiscreteLimit1D

section PiecewiseLinearLimit1D

private lemma ae_mem_Ioo_of_le_sc1 {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
  have hae : ∀ᵐ x : ℝ, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private lemma integral_centered_affine_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a b c : ℝ) (u s : E) :
    ∫ x in a..b, (u + (x - c) • s) =
      (b - a) • u + (((b - c) ^ 2 - (a - c) ^ 2) / 2) • s := by
  let F : ℝ → E := fun x ↦ x • u + ((x - c) ^ 2 / 2) • s
  have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (u + (x - c) • s) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • u) u x := by
      simpa using (hasDerivAt_id x).smul_const u
    have h2 : HasDerivAt (fun t : ℝ ↦ ((t - c) ^ 2 / 2) • s) ((x - c) • s) x := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ (t - c) * (t - c) / 2)
          ((1 * (x - c) + (x - c) * 1) / 2) x :=
        (((hasDerivAt_id x).sub_const c).mul ((hasDerivAt_id x).sub_const c)).div_const 2
      have hd : HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2 / 2) (x - c) x :=
        (hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
          (by ring)
      exact hd.smul_const s
    exact h1.add h2
  have hi : IntervalIntegrable (fun x ↦ u + (x - c) • s) MeasureTheory.volume a b :=
    (continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  dsimp [F]
  rw [show b • u + ((b - c) ^ 2 / 2) • s - (a • u + ((a - c) ^ 2 / 2) • s) =
      (b - a) • u + ((b - c) ^ 2 / 2 - (a - c) ^ 2 / 2) • s by module, sub_div]

/-- Smooth space-time cell average $\bar{\mathbf{U}}^{\mathrm{int}}_j(\Delta t)$ obtained by
integrating `piecewiseLinear1D dx θ U0` over $[x_{j-1/2} + a^+_{j-1/2}\Delta t,
x_{j+1/2} + a^-_{j+1/2}\Delta t]$ and subtracting the physical Euler flux balance. -/
def smoothIntAvg1D (γ θ dx dt : ℝ) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let p1 := rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt
  let p2 := leftWavePt (cellRightEdge dx j) (aMinus j) dt
  (p2 - p1)⁻¹ •
    ((∫ x in p1..p2, piecewiseLinear1D dx θ U0 x) -
      dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0 p2) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 p1)))

theorem smoothIntAvg1D_def (γ θ dx dt : ℝ) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    smoothIntAvg1D γ θ dx dt aMinus aPlus U0 j =
      (leftWavePt (cellRightEdge dx j) (aMinus j) dt -
        rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt)⁻¹ •
        ((∫ x in rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt..
            leftWavePt (cellRightEdge dx j) (aMinus j) dt, piecewiseLinear1D dx θ U0 x) -
          dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0
              (leftWavePt (cellRightEdge dx j) (aMinus j) dt)) -
            eulerFlux1D γ (piecewiseLinear1D dx θ U0
              (rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt)))) := rfl

/-- Nonsmooth wave-fan cell average $\bar{\mathbf{U}}^{\mathrm{int}}_{j+1/2}(\Delta t)$
obtained by integrating `piecewiseLinear1D dx θ U0` over $[x_{j+1/2,\ell}, x_{j+1/2,r}]$ and
subtracting the physical Euler flux balance. -/
def nonsmoothIntAvg1D (γ θ dx dt : ℝ) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let qL := leftWavePt (cellRightEdge dx j) (aMinus j) dt
  let qR := rightWavePt (cellRightEdge dx j) (aPlus j) dt
  (qR - qL)⁻¹ •
    ((∫ x in qL..qR, piecewiseLinear1D dx θ U0 x) -
      dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0 qR) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 qL)))

theorem nonsmoothIntAvg1D_def (γ θ dx dt : ℝ) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    nonsmoothIntAvg1D γ θ dx dt aMinus aPlus U0 j =
      (rightWavePt (cellRightEdge dx j) (aPlus j) dt -
        leftWavePt (cellRightEdge dx j) (aMinus j) dt)⁻¹ •
        ((∫ x in leftWavePt (cellRightEdge dx j) (aMinus j) dt..
            rightWavePt (cellRightEdge dx j) (aPlus j) dt, piecewiseLinear1D dx θ U0 x) -
          dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0
              (rightWavePt (cellRightEdge dx j) (aPlus j) dt)) -
            eulerFlux1D γ (piecewiseLinear1D dx θ U0
              (leftWavePt (cellRightEdge dx j) (aMinus j) dt)))) := rfl

private lemma piecewiseLinear1D_eq_on_cell {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ico (cellLeftEdge dx k) (cellRightEdge dx k)) :
    piecewiseLinear1D dx θ U0 x =
      U0 k + (x - cellCenter dx k) • eulerSlope1D θ dx U0 k := by
  have hidx : cellIndex dx x = k :=
    (eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff dx x k).mpr hx)).symm
  rw [piecewiseLinear1D_def, hidx]

private lemma piecewiseLinear1D_rightWave_tendsto {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (k : ℤ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun dt ↦ piecewiseLinear1D dx θ U0 (rightWavePt (cellLeftEdge dx (k + 1)) a dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuRight1D θ U0 k)) := by
  have hid : Filter.Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have hev : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ),
      piecewiseLinear1D dx θ U0 (rightWavePt (cellLeftEdge dx (k + 1)) a dt) =
        U0 (k + 1) + (-(dx / 2) + a * dt) • eulerSlope1D θ dx U0 (k + 1) := by
    have hlt : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ), dt * a < dx :=
      (hid.mul_const a).eventually (Iio_mem_nhds (by simpa using hdx))
    filter_upwards [self_mem_nhdsWithin, hlt] with dt (hdt : 0 < dt) hta
    have hmem : rightWavePt (cellLeftEdge dx (k + 1)) a dt ∈
        Set.Ico (cellLeftEdge dx (k + 1)) (cellRightEdge dx (k + 1)) := by
      rw [rightWavePt_def, Set.mem_Ico]
      have hsub := cellRightEdge_sub_cellLeftEdge dx (k + 1)
      refine ⟨by nlinarith, by linarith⟩
    rw [piecewiseLinear1D_eq_on_cell hdx θ U0 (k + 1) hmem]
    have hdiff : rightWavePt (cellLeftEdge dx (k + 1)) a dt - cellCenter dx (k + 1) =
        -(dx / 2) + a * dt := by
      rw [rightWavePt_def, cellLeftEdge_def, cellCenter_def]; ring
    rw [hdiff]
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hdt : Filter.Tendsto (fun dt : ℝ ↦ -(dx / 2) + a * dt) (𝓝[>] (0 : ℝ))
      (𝓝 (-(dx / 2))) := by
    simpa using (tendsto_const_nhds (x := -(dx / 2))).add (hid.const_mul a)
  have hlim : Filter.Tendsto
      (fun dt ↦ U0 (k + 1) + (-(dx / 2) + a * dt) • eulerSlope1D θ dx U0 (k + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (U0 (k + 1) + (-(dx / 2)) • eulerSlope1D θ dx U0 (k + 1))) :=
    tendsto_const_nhds.add (hdt.smul tendsto_const_nhds)
  rwa [neg_smul, ← sub_eq_add_neg, ← ldcuRight1D_eq_linear hdx θ U0 k] at hlim

private lemma piecewiseLinear1D_leftWave_tendsto {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (k : ℤ) {a : ℝ} (ha : a < 0) :
    Filter.Tendsto
      (fun dt ↦ piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx k) a dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuLeft1D θ U0 k)) := by
  have hid : Filter.Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have hev : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ),
      piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx k) a dt) =
        U0 k + (dx / 2 + a * dt) • eulerSlope1D θ dx U0 k := by
    have hlt : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ), dt * (-a) < dx :=
      (hid.mul_const (-a)).eventually (Iio_mem_nhds (by simpa using hdx))
    filter_upwards [self_mem_nhdsWithin, hlt] with dt (hdt : 0 < dt) hta
    have hmem : leftWavePt (cellRightEdge dx k) a dt ∈
        Set.Ico (cellLeftEdge dx k) (cellRightEdge dx k) := by
      rw [leftWavePt_def, Set.mem_Ico]
      have hsub := cellRightEdge_sub_cellLeftEdge dx k
      refine ⟨by nlinarith, by nlinarith⟩
    rw [piecewiseLinear1D_eq_on_cell hdx θ U0 k hmem]
    have hdiff : leftWavePt (cellRightEdge dx k) a dt - cellCenter dx k = dx / 2 + a * dt := by
      rw [leftWavePt_def, cellRightEdge_def, cellCenter_def]; ring
    rw [hdiff]
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hdt : Filter.Tendsto (fun dt : ℝ ↦ dx / 2 + a * dt) (𝓝[>] (0 : ℝ)) (𝓝 (dx / 2)) := by
    simpa using (tendsto_const_nhds (x := dx / 2)).add (hid.const_mul a)
  have hlim : Filter.Tendsto
      (fun dt ↦ U0 k + (dx / 2 + a * dt) • eulerSlope1D θ dx U0 k)
      (𝓝[>] (0 : ℝ)) (𝓝 (U0 k + (dx / 2) • eulerSlope1D θ dx U0 k)) :=
    tendsto_const_nhds.add (hdt.smul tendsto_const_nhds)
  rwa [← ldcuLeft1D_eq_linear hdx θ U0 k] at hlim

private lemma smoothIntAvg1D_tendsto {γ θ dx : ℝ} (hdx : 0 < dx) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ)
    (haP_jm : 0 < aPlus (j - 1)) (haM_j : aMinus j < 0)
    (hρR : (ldcuRight1D θ U0 (j - 1)).1 ≠ 0) (hρL : (ldcuLeft1D θ U0 j).1 ≠ 0) :
    let UR := ldcuRight1D θ U0 (j - 1)
    let UL := ldcuLeft1D θ U0 j
    Filter.Tendsto (fun dt ↦ dt⁻¹ • (smoothIntAvg1D γ θ dx dt aMinus aPlus U0 j - U0 j))
      (𝓝[>] (0 : ℝ))
      (𝓝 (dx⁻¹ • ((aPlus (j - 1) - aMinus j) • U0 j -
        (aPlus (j - 1) • UR - aMinus j • UL + (eulerFlux1D γ UL - eulerFlux1D γ UR))))) := by
  dsimp only
  set s := eulerSlope1D θ dx U0 j
  set aL := aPlus (j - 1)
  set aR := aMinus j
  have hid : Filter.Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have hcell_sub : cellLeftEdge dx j = cellLeftEdge dx ((j - 1) + 1) := by congr 1; ring
  have hp1 : Filter.Tendsto
      (fun dt ↦ piecewiseLinear1D dx θ U0 (rightWavePt (cellLeftEdge dx j) aL dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuRight1D θ U0 (j - 1))) := by
    rw [hcell_sub]; exact piecewiseLinear1D_rightWave_tendsto hdx θ U0 (j - 1) haP_jm
  have hp2 : Filter.Tendsto
      (fun dt ↦ piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx j) aR dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuLeft1D θ U0 j)) :=
    piecewiseLinear1D_leftWave_tendsto hdx θ U0 j haM_j
  have hf1 : Filter.Tendsto
      (fun dt ↦ eulerFlux1D γ (piecewiseLinear1D dx θ U0
        (rightWavePt (cellLeftEdge dx j) aL dt)))
      (𝓝[>] (0 : ℝ)) (𝓝 (eulerFlux1D γ (ldcuRight1D θ U0 (j - 1)))) :=
    (continuousAt_eulerFlux1D γ hρR).tendsto.comp hp1
  have hf2 : Filter.Tendsto
      (fun dt ↦ eulerFlux1D γ (piecewiseLinear1D dx θ U0
        (leftWavePt (cellRightEdge dx j) aR dt)))
      (𝓝[>] (0 : ℝ)) (𝓝 (eulerFlux1D γ (ldcuLeft1D θ U0 j))) :=
    (continuousAt_eulerFlux1D γ hρL).tendsto.comp hp2
  have hw_lim : Filter.Tendsto (fun dt : ℝ ↦ (dx - dt * (aL - aR))⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 dx⁻¹) := by
    have ht : Filter.Tendsto (fun dt : ℝ ↦ dx - dt * (aL - aR)) (𝓝[>] (0 : ℝ)) (𝓝 dx) := by
      simpa using (tendsto_const_nhds (x := dx)).sub (hid.mul_const (aL - aR))
    exact ht.inv₀ hdx.ne'
  have hlin_id : (aL - aR) • U0 j - (aL • ldcuRight1D θ U0 (j - 1) - aR • ldcuLeft1D θ U0 j) =
      ((dx / 2) * (aL + aR)) • s := by
    rw [show ldcuRight1D θ U0 (j - 1) = U0 j - (dx / 2) • s by
        have h := ldcuRight1D_eq_linear hdx θ U0 (j - 1)
        rwa [sub_add_cancel] at h,
      ldcuLeft1D_eq_linear hdx θ U0 j]
    module
  have hmain : Filter.Tendsto
      (fun dt : ℝ ↦ (dx - dt * (aL - aR))⁻¹ •
        (((dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2)) • s -
          (eulerFlux1D γ (piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx j) aR dt)) -
            eulerFlux1D γ (piecewiseLinear1D dx θ U0
              (rightWavePt (cellLeftEdge dx j) aL dt)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (dx⁻¹ • ((aL - aR) • U0 j -
        (aL • ldcuRight1D θ U0 (j - 1) - aR • ldcuLeft1D θ U0 j +
          (eulerFlux1D γ (ldcuLeft1D θ U0 j) - eulerFlux1D γ (ldcuRight1D θ U0 (j - 1))))))) := by
    have hcoeff : Filter.Tendsto
        (fun dt : ℝ ↦ (dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ((dx / 2) * (aL + aR))) := by
      simpa using (tendsto_const_nhds (x := (dx / 2) * (aL + aR))).add
        ((hid.div_const 2).mul_const (aR ^ 2 - aL ^ 2))
    have htot := hw_lim.smul ((hcoeff.smul (tendsto_const_nhds (x := s))).sub (hf2.sub hf1))
    rwa [← hlin_id, show (aL - aR) • U0 j -
        (aL • ldcuRight1D θ U0 (j - 1) - aR • ldcuLeft1D θ U0 j) -
        (eulerFlux1D γ (ldcuLeft1D θ U0 j) - eulerFlux1D γ (ldcuRight1D θ U0 (j - 1))) =
      (aL - aR) • U0 j -
        (aL • ldcuRight1D θ U0 (j - 1) - aR • ldcuLeft1D θ U0 j +
          (eulerFlux1D γ (ldcuLeft1D θ U0 j) - eulerFlux1D γ (ldcuRight1D θ U0 (j - 1)))) by abel]
      at htot
  refine hmain.congr' ?_
  have hdt_small : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ), dt * (aL - aR) < dx :=
    (hid.mul_const (aL - aR)).eventually (Iio_mem_nhds (by simpa using hdx))
  filter_upwards [self_mem_nhdsWithin, hdt_small] with dt (hdt : 0 < dt) hcfl
  symm
  set p1 := rightWavePt (cellLeftEdge dx j) aL dt
  set p2 := leftWavePt (cellRightEdge dx j) aR dt
  have hp1_le : p1 ≤ p2 := by
    have hsub := cellRightEdge_sub_cellLeftEdge dx j
    dsimp [p1, p2]; rw [rightWavePt_def, leftWavePt_def]; nlinarith
  have hw_eq : p2 - p1 = dx - dt * (aL - aR) := by
    have hsub := cellRightEdge_sub_cellLeftEdge dx j
    dsimp [p1, p2]; rw [rightWavePt_def, leftWavePt_def]; linarith
  have hw_pos : 0 < p2 - p1 := by rw [hw_eq]; linarith
  have hint_eq : ∫ x in p1..p2, piecewiseLinear1D dx θ U0 x =
      ∫ x in p1..p2, (U0 j + (x - cellCenter dx j) • s) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hp1_le, Set.mem_Icc] at hx
    have hsub := cellRightEdge_sub_cellLeftEdge dx j
    have hmem : x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) := by
      dsimp [p1, p2] at hx; rw [rightWavePt_def, leftWavePt_def] at hx
      exact ⟨le_trans (by nlinarith) hx.1, lt_of_le_of_lt hx.2 (by nlinarith)⟩
    exact piecewiseLinear1D_eq_on_cell hdx θ U0 j hmem
  rw [smoothIntAvg1D_def]
  change dt⁻¹ • ((p2 - p1)⁻¹ • ((∫ x in p1..p2, piecewiseLinear1D dx θ U0 x) -
      dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0 p2) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 p1))) - U0 j) =
    (dx - dt * (aL - aR))⁻¹ • (((dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2)) • s -
      (eulerFlux1D γ (piecewiseLinear1D dx θ U0 p2) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 p1)))
  rw [hint_eq, integral_centered_affine_interval]
  have hsq : ((p2 - cellCenter dx j) ^ 2 - (p1 - cellCenter dx j) ^ 2) / 2 =
      dt * ((dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2)) := by
    have hp1c : p1 - cellCenter dx j = -(dx / 2) + dt * aL := by
      dsimp [p1]; rw [rightWavePt_def, cellLeftEdge_def, cellCenter_def]; ring
    have hp2c : p2 - cellCenter dx j = dx / 2 + dt * aR := by
      dsimp [p2]; rw [leftWavePt_def, cellRightEdge_def, cellCenter_def]; ring
    rw [hp1c, hp2c]; ring
  rw [hsq, show (p2 - p1)⁻¹ • ((p2 - p1) • U0 j +
      (dt * ((dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2))) • s -
      dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0 p2) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 p1))) - U0 j =
    (p2 - p1)⁻¹ • (dt • (((dx / 2) * (aL + aR) + dt / 2 * (aR ^ 2 - aL ^ 2)) • s -
      (eulerFlux1D γ (piecewiseLinear1D dx θ U0 p2) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 p1)))) by
    rw [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
    module]
  rw [smul_smul, smul_smul,
    show dt⁻¹ * (p2 - p1)⁻¹ * dt = (p2 - p1)⁻¹ by field_simp [hdt.ne'], hw_eq]

private lemma nonsmoothIntAvg1D_tendsto {γ θ dx : ℝ} (hdx : 0 < dx) (aMinus aPlus : ℤ → ℝ)
    (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (i : ℤ)
    (haM : aMinus i < 0) (haP : 0 < aPlus i)
    (hρL : (ldcuLeft1D θ U0 i).1 ≠ 0) (hρR : (ldcuRight1D θ U0 i).1 ≠ 0) :
    Filter.Tendsto (fun dt ↦ nonsmoothIntAvg1D γ θ dx dt aMinus aPlus U0 i) (𝓝[>] (0 : ℝ))
      (𝓝 (starState1D γ (aMinus i) (aPlus i) (ldcuLeft1D θ U0 i) (ldcuRight1D θ U0 i))) := by
  set sL := eulerSlope1D θ dx U0 i
  set sR := eulerSlope1D θ dx U0 (i + 1)
  set xF := cellRightEdge dx i
  have hxF : xF = cellLeftEdge dx (i + 1) := cellRightEdge_eq_succ_cellLeftEdge dx i
  have hid : Filter.Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] (0 : ℝ)) (𝓝 0) := continuousWithinAt_id
  have hqL : Filter.Tendsto (fun dt ↦ piecewiseLinear1D dx θ U0 (leftWavePt xF (aMinus i) dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuLeft1D θ U0 i)) :=
    piecewiseLinear1D_leftWave_tendsto hdx θ U0 i haM
  have hqR : Filter.Tendsto (fun dt ↦ piecewiseLinear1D dx θ U0 (rightWavePt xF (aPlus i) dt))
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuRight1D θ U0 i)) := by
    have hfun : (fun dt ↦ piecewiseLinear1D dx θ U0 (rightWavePt xF (aPlus i) dt)) =
        fun dt ↦ piecewiseLinear1D dx θ U0
          (rightWavePt (cellLeftEdge dx (i + 1)) (aPlus i) dt) := by
      funext dt; rw [hxF]
    rw [hfun]
    exact piecewiseLinear1D_rightWave_tendsto hdx θ U0 i haP
  have hfL : Filter.Tendsto
      (fun dt ↦ eulerFlux1D γ (piecewiseLinear1D dx θ U0 (leftWavePt xF (aMinus i) dt)))
      (𝓝[>] (0 : ℝ)) (𝓝 (eulerFlux1D γ (ldcuLeft1D θ U0 i))) :=
    (continuousAt_eulerFlux1D γ hρL).tendsto.comp hqL
  have hfR : Filter.Tendsto
      (fun dt ↦ eulerFlux1D γ (piecewiseLinear1D dx θ U0 (rightWavePt xF (aPlus i) dt)))
      (𝓝[>] (0 : ℝ)) (𝓝 (eulerFlux1D γ (ldcuRight1D θ U0 i))) :=
    (continuousAt_eulerFlux1D γ hρR).tendsto.comp hqR
  have hquad : Filter.Tendsto
      (fun dt : ℝ ↦ (dt * (aPlus i ^ 2 / 2)) • sR - (dt * (aMinus i ^ 2 / 2)) • sL)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun dt : ℝ ↦ (dt * (aPlus i ^ 2 / 2)) • sR)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid.mul_const (aPlus i ^ 2 / 2)).smul (tendsto_const_nhds (x := sR))
    have h2 : Filter.Tendsto (fun dt : ℝ ↦ (dt * (aMinus i ^ 2 / 2)) • sL)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hid.mul_const (aMinus i ^ 2 / 2)).smul (tendsto_const_nhds (x := sL))
    simpa using h1.sub h2
  have hmain : Filter.Tendsto
      (fun dt : ℝ ↦ (aPlus i - aMinus i)⁻¹ •
        ((aPlus i • ldcuRight1D θ U0 i - aMinus i • ldcuLeft1D θ U0 i +
          ((dt * (aPlus i ^ 2 / 2)) • sR - (dt * (aMinus i ^ 2 / 2)) • sL)) -
          (eulerFlux1D γ (piecewiseLinear1D dx θ U0 (rightWavePt xF (aPlus i) dt)) -
            eulerFlux1D γ (piecewiseLinear1D dx θ U0 (leftWavePt xF (aMinus i) dt)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (starState1D γ (aMinus i) (aPlus i) (ldcuLeft1D θ U0 i) (ldcuRight1D θ U0 i))) := by
    have hlim := (tendsto_const_nhds (x := (aPlus i - aMinus i)⁻¹)).smul
      (((tendsto_const_nhds (x := aPlus i • ldcuRight1D θ U0 i -
        aMinus i • ldcuLeft1D θ U0 i)).add hquad).sub (hfR.sub hfL))
    simpa [starState1D_def, hllStarFlux_def, hllState_def] using hlim
  refine hmain.congr' ?_
  have hdt_small : ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ), dt * (aPlus i - aMinus i) < dx :=
    (hid.mul_const (aPlus i - aMinus i)).eventually (Iio_mem_nhds (by simpa using hdx))
  filter_upwards [self_mem_nhdsWithin, hdt_small] with dt (hdt : 0 < dt) hcfl
  symm
  set qL := leftWavePt xF (aMinus i) dt
  set qR := rightWavePt xF (aPlus i) dt
  have hqLxF : qL ≤ xF := by dsimp [qL]; rw [leftWavePt_def]; nlinarith
  have hxFqR : xF ≤ qR := by dsimp [qR]; rw [rightWavePt_def]; nlinarith
  have hcL_ae : ∀ᵐ x : ℝ, x ∈ Set.uIoc qL xF →
      piecewiseLinear1D dx θ U0 x = U0 i + (x - cellCenter dx i) • sL := by
    filter_upwards [ae_mem_Ioo_of_le_sc1 hqLxF] with x hx hmem
    have hI := hx hmem
    have hsub := cellRightEdge_sub_cellLeftEdge dx i
    have hmemC : x ∈ Set.Ico (cellLeftEdge dx i) (cellRightEdge dx i) := by
      dsimp [qL, xF] at hI; rw [leftWavePt_def] at hI
      exact ⟨le_trans (by nlinarith) hI.1.le, hI.2⟩
    exact piecewiseLinear1D_eq_on_cell hdx θ U0 i hmemC
  have hcR : ∀ x ∈ Set.uIcc xF qR,
      piecewiseLinear1D dx θ U0 x = U0 (i + 1) + (x - cellCenter dx (i + 1)) • sR := by
    intro x hx
    rw [Set.uIcc_of_le hxFqR, Set.mem_Icc] at hx
    have hsub := cellRightEdge_sub_cellLeftEdge dx (i + 1)
    have hmem : x ∈ Set.Ico (cellLeftEdge dx (i + 1)) (cellRightEdge dx (i + 1)) := by
      have hlo : cellLeftEdge dx (i + 1) ≤ x := hxF ▸ hx.1
      dsimp [qR] at hx; rw [rightWavePt_def, hxF] at hx
      exact ⟨hlo, lt_of_le_of_lt hx.2 (by nlinarith)⟩
    exact piecewiseLinear1D_eq_on_cell hdx θ U0 (i + 1) hmem
  have hiL : IntervalIntegrable (piecewiseLinear1D dx θ U0) MeasureTheory.volume qL xF :=
    ((continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).intervalIntegrable qL xF).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hcL_ae] with x hx hm; exact (hx hm).symm))
  have hiR : IntervalIntegrable (piecewiseLinear1D dx θ U0) MeasureTheory.volume xF qR :=
    ((continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).intervalIntegrable xF qR).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun x hx ↦ by
          rw [Set.uIoc_of_le hxFqR] at hx
          exact (hcR x (by rw [Set.uIcc_of_le hxFqR]; exact Set.Ioc_subset_Icc_self hx)).symm))
  have hintL : ∫ x in qL..xF, piecewiseLinear1D dx θ U0 x =
      (-(dt * aMinus i)) • ldcuLeft1D θ U0 i - (dt ^ 2 * (aMinus i ^ 2 / 2)) • sL := by
    rw [intervalIntegral.integral_congr_ae hcL_ae, integral_centered_affine_interval]
    have h1 : xF - qL = -(dt * aMinus i) := by dsimp [qL]; rw [leftWavePt_def]; ring
    have h2 : ((xF - cellCenter dx i) ^ 2 - (qL - cellCenter dx i) ^ 2) / 2 =
        -(dt * aMinus i) * (dx / 2) - dt ^ 2 * (aMinus i ^ 2 / 2) := by
      have hxc : xF - cellCenter dx i = dx / 2 := by
        dsimp [xF]; rw [cellRightEdge_def, cellCenter_def]; ring
      have hqc : qL - cellCenter dx i = dx / 2 + dt * aMinus i := by
        dsimp [qL, xF]; rw [leftWavePt_def, cellRightEdge_def, cellCenter_def]; ring
      rw [hxc, hqc]; ring
    rw [h1, h2, ldcuLeft1D_eq_linear hdx θ U0 i]
    module
  have hintR : ∫ x in xF..qR, piecewiseLinear1D dx θ U0 x =
      (dt * aPlus i) • ldcuRight1D θ U0 i + (dt ^ 2 * (aPlus i ^ 2 / 2)) • sR := by
    rw [intervalIntegral.integral_congr hcR, integral_centered_affine_interval]
    have h1 : qR - xF = dt * aPlus i := by dsimp [qR]; rw [rightWavePt_def]; ring
    have h2 : ((qR - cellCenter dx (i + 1)) ^ 2 - (xF - cellCenter dx (i + 1)) ^ 2) / 2 =
        (dt * aPlus i) * (-(dx / 2)) + dt ^ 2 * (aPlus i ^ 2 / 2) := by
      have hxc : xF - cellCenter dx (i + 1) = -(dx / 2) := by
        rw [hxF, cellLeftEdge_def, cellCenter_def]; ring
      have hqc : qR - cellCenter dx (i + 1) = -(dx / 2) + dt * aPlus i := by
        dsimp [qR]; rw [rightWavePt_def, hxF, cellLeftEdge_def, cellCenter_def]; ring
      rw [hxc, hqc]; ring
    rw [h1, h2, ldcuRight1D_eq_linear hdx θ U0 i]
    module
  have hint : ∫ x in qL..qR, piecewiseLinear1D dx θ U0 x =
      dt • (aPlus i • ldcuRight1D θ U0 i - aMinus i • ldcuLeft1D θ U0 i +
        ((dt * (aPlus i ^ 2 / 2)) • sR - (dt * (aMinus i ^ 2 / 2)) • sL)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hintL, hintR]
    simp only [smul_add, smul_sub, smul_smul, neg_smul]
    rw [show dt * (dt * (aPlus i ^ 2 / 2)) = dt ^ 2 * (aPlus i ^ 2 / 2) by ring,
      show dt * (dt * (aMinus i ^ 2 / 2)) = dt ^ 2 * (aMinus i ^ 2 / 2) by ring]
    module
  rw [nonsmoothIntAvg1D_def]
  change (qR - qL)⁻¹ • ((∫ x in qL..qR, piecewiseLinear1D dx θ U0 x) -
      dt • (eulerFlux1D γ (piecewiseLinear1D dx θ U0 qR) -
        eulerFlux1D γ (piecewiseLinear1D dx θ U0 qL))) =
    (aPlus i - aMinus i)⁻¹ •
      ((aPlus i • ldcuRight1D θ U0 i - aMinus i • ldcuLeft1D θ U0 i +
        ((dt * (aPlus i ^ 2 / 2)) • sR - (dt * (aMinus i ^ 2 / 2)) • sL)) -
        (eulerFlux1D γ (piecewiseLinear1D dx θ U0 qR) -
          eulerFlux1D γ (piecewiseLinear1D dx θ U0 qL)))
  rw [hint, show qR - qL = dt * (aPlus i - aMinus i) by
      dsimp [qR, qL]; rw [rightWavePt_def, leftWavePt_def]; ring,
    ← smul_sub, smul_smul,
    show (dt * (aPlus i - aMinus i))⁻¹ * dt = (aPlus i - aMinus i)⁻¹ by field_simp [hdt.ne']]

/-- **Instantiated $\Delta t \to 0^+$ semi-discrete limit from `piecewiseLinear1D`**
(`\label{3.15}` $\to$ `\label{2.17}`–`\label{2.20}`): evaluating `smoothIntAvg1D`,
`nonsmoothIntAvg1D`, and the boundary densities of `piecewiseLinear1D dx θ U0` directly produces
`Filter.Tendsto` to `ldcuSemiDiscreteRHS1D`. -/
theorem tendsto_fullyDiscrete_semiDiscreteRHS1D_piecewiseLinear {γ θ dx : ℝ} (hdx : 0 < dx)
    (aMinus aPlus : ℤ → ℝ) (U0 : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ)
    (haM_jm : aMinus (j - 1) < 0) (haP_jm : 0 < aPlus (j - 1))
    (haM_j : aMinus j < 0) (haP_j : 0 < aPlus j)
    (hρUL_jm : (ldcuLeft1D θ U0 (j - 1)).1 ≠ 0)
    (hρUR_jm : (ldcuRight1D θ U0 (j - 1)).1 ≠ 0)
    (hρUL_j : (ldcuLeft1D θ U0 j).1 ≠ 0) (hρUR_j : (ldcuRight1D θ U0 j).1 ≠ 0)
    (hρS_jm : (starState1D γ (aMinus (j - 1)) (aPlus (j - 1))
      (ldcuLeft1D θ U0 (j - 1)) (ldcuRight1D θ U0 (j - 1))).1 ≠ 0)
    (hρS_j : (starState1D γ (aMinus j) (aPlus j) (ldcuLeft1D θ U0 j) (ldcuRight1D θ U0 j)).1 ≠ 0)
    (huL_jm : aMinus (j - 1) < uStar1D γ (aMinus (j - 1)) (aPlus (j - 1))
      (ldcuLeft1D θ U0 (j - 1)) (ldcuRight1D θ U0 (j - 1)))
    (huR_jm : uStar1D γ (aMinus (j - 1)) (aPlus (j - 1))
      (ldcuLeft1D θ U0 (j - 1)) (ldcuRight1D θ U0 (j - 1)) < aPlus (j - 1))
    (huL_j : aMinus j < uStar1D γ (aMinus j) (aPlus j)
      (ldcuLeft1D θ U0 j) (ldcuRight1D θ U0 j))
    (huR_j : uStar1D γ (aMinus j) (aPlus j)
      (ldcuLeft1D θ U0 j) (ldcuRight1D θ U0 j) < aPlus j) :
    let UIntC dt i := smoothIntAvg1D γ θ dx dt aMinus aPlus U0 i
    let UInt dt i := nonsmoothIntAvg1D γ θ dx dt aMinus aPlus U0 i
    let ρℓ dt i :=
      (piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx i) (aMinus i) dt)).1
    let ρr dt i :=
      (piecewiseLinear1D dx θ U0 (rightWavePt (cellRightEdge dx i) (aPlus i) dt)).1
    let uInt dt i := (UInt dt i).2.1 0 / (UInt dt i).1
    let δ dt i :=
      subcellDelta1D (aMinus i) (aPlus i) (uInt dt i) (ρℓ dt i) (UInt dt i).1 (ρr dt i)
    Filter.Tendsto
      (fun dt ↦ dt⁻¹ •
        (fullyDiscreteUpdate1D dt dx aMinus aPlus (uInt dt) (UIntC dt) (UInt dt) (δ dt) j -
          U0 j))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ldcuSemiDiscreteRHS1D dx (ldcuSemiDiscreteFlux1D γ θ U0 aMinus aPlus) j)) := by
  dsimp only [ldcuSemiDiscreteFlux1D]
  have hρℓ_jm : Filter.Tendsto (fun dt ↦ (piecewiseLinear1D dx θ U0
      (leftWavePt (cellRightEdge dx (j - 1)) (aMinus (j - 1)) dt)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuLeft1D θ U0 (j - 1)).1) :=
    continuous_fst.continuousAt.tendsto.comp
      (piecewiseLinear1D_leftWave_tendsto hdx θ U0 (j - 1) haM_jm)
  have hρr_jm : Filter.Tendsto (fun dt ↦ (piecewiseLinear1D dx θ U0
      (rightWavePt (cellRightEdge dx (j - 1)) (aPlus (j - 1)) dt)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuRight1D θ U0 (j - 1)).1) :=
    continuous_fst.continuousAt.tendsto.comp (by
      rw [cellRightEdge_eq_succ_cellLeftEdge]
      exact piecewiseLinear1D_rightWave_tendsto hdx θ U0 (j - 1) haP_jm)
  have hρℓ_j : Filter.Tendsto (fun dt ↦ (piecewiseLinear1D dx θ U0
      (leftWavePt (cellRightEdge dx j) (aMinus j) dt)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuLeft1D θ U0 j).1) :=
    continuous_fst.continuousAt.tendsto.comp
      (piecewiseLinear1D_leftWave_tendsto hdx θ U0 j haM_j)
  have hρr_j : Filter.Tendsto (fun dt ↦ (piecewiseLinear1D dx θ U0
      (rightWavePt (cellRightEdge dx j) (aPlus j) dt)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (ldcuRight1D θ U0 j).1) :=
    continuous_fst.continuousAt.tendsto.comp (by
      rw [cellRightEdge_eq_succ_cellLeftEdge]
      exact piecewiseLinear1D_rightWave_tendsto hdx θ U0 j haP_j)
  exact tendsto_fullyDiscrete_semiDiscreteRHS1D dx aMinus aPlus U0
    (ldcuLeft1D θ U0) (ldcuRight1D θ U0)
    (fun dt ↦ smoothIntAvg1D γ θ dx dt aMinus aPlus U0)
    (fun dt ↦ nonsmoothIntAvg1D γ θ dx dt aMinus aPlus U0)
    (fun dt i ↦ (piecewiseLinear1D dx θ U0 (leftWavePt (cellRightEdge dx i) (aMinus i) dt)).1)
    (fun dt i ↦ (piecewiseLinear1D dx θ U0 (rightWavePt (cellRightEdge dx i) (aPlus i) dt)).1)
    j haM_jm.ne haP_jm.ne' haM_j.ne haP_j.ne' (by linarith) (by linarith) hρS_jm hρS_j
    huL_jm huR_jm huL_j huR_j
    (smoothIntAvg1D_tendsto hdx aMinus aPlus U0 j haP_jm haM_j hρUR_jm hρUL_j)
    (nonsmoothIntAvg1D_tendsto hdx aMinus aPlus U0 (j - 1) haM_jm haP_jm hρUL_jm hρUR_jm)
    (nonsmoothIntAvg1D_tendsto hdx aMinus aPlus U0 j haM_j haP_j hρUL_j hρUR_j)
    hρℓ_jm hρr_jm hρℓ_j hρr_j

end PiecewiseLinearLimit1D

section FluxProperties1D

/-- When the minmod density amplitude $q^\rho_{j+1/2} = 0$, `ldcuFlux1D` collapses to the HLL star
flux `hllStarFlux`. -/
theorem ldcuFlux1D_eq_hllStarFlux_of_qRho_zero {γ aMinus aPlus : ℝ}
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hq : qRho1D γ aMinus aPlus UL UR = 0) :
    ldcuFlux1D γ aMinus aPlus UL UR =
      hllStarFlux aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) := by
  have hvec : qVec1D γ aMinus aPlus UL UR = 0 := by
    rw [qVec1D_def, hq, deltaVec1D_def, zero_smul, smul_zero]
  rw [ldcuFlux1D_def, hvec, add_zero]

/-- When $a^- < 0 < a^+$ and $q^\rho_{j+1/2} = 0$, `ldcuFlux1D` reduces to the full two-wave HLL
numerical flux `hllFlux`. -/
theorem ldcuFlux1D_eq_hllFlux_of_qRho_zero {γ aMinus aPlus : ℝ}
    (haM : aMinus < 0) (haP : 0 < aPlus)
    {UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hq : qRho1D γ aMinus aPlus UL UR = 0) :
    ldcuFlux1D γ aMinus aPlus UL UR =
      hllFlux aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) := by
  rw [hllFlux_of_neg_of_pos haM haP, ldcuFlux1D_eq_hllStarFlux_of_qRho_zero hq]

/-- Consistency of `ldcuFlux1D`: when left and right states agree and $a^- \ne a^+$,
`ldcuFlux1D γ aMinus aPlus U U = eulerFlux1D γ U`. -/
theorem ldcuFlux1D_self (γ : ℝ) {aMinus aPlus : ℝ} (ha : aMinus ≠ aPlus)
    (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1D γ aMinus aPlus U U = eulerFlux1D γ U := by
  have hstar : starState1D γ aMinus aPlus U U = U := by
    rw [starState1D_def, hllState_self ha]
  have hq : qRho1D γ aMinus aPlus U U = 0 := by
    rw [qRho1D_def, hstar, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
    simp only [sub_self, mul_zero, minmod_self]
  rw [ldcuFlux1D_eq_hllStarFlux_of_qRho_zero hq, hllStarFlux_self ha]

/-- **Exact resolution of isolated 1-D moving contact discontinuities**: across any
pressure-matched, velocity-matched discontinuity $(\rho_L, u, p)$ / $(\rho_R, u, p)$ with
$a^- < u < a^+$ and non-vanishing intermediate density, `ldcuFlux1D` reproduces the exact upwind
Euler flux without any numerical smearing. -/
theorem ldcuFlux1D_contact_exact {γ aMinus aPlus ρL ρR u EL ER : ℝ}
    (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (huL : aMinus < u) (huR : u < aPlus)
    (hden : (aPlus - u) * ρR + (u - aMinus) * ρL ≠ 0)
    (hp : eulerPressureOfCons γ (mkEuler1D ρL (ρL * u) EL) =
      eulerPressureOfCons γ (mkEuler1D ρR (ρR * u) ER)) :
    ldcuFlux1D γ aMinus aPlus (mkEuler1D ρL (ρL * u) EL) (mkEuler1D ρR (ρR * u) ER) =
      if u < 0 then eulerFlux1D γ (mkEuler1D ρR (ρR * u) ER)
      else eulerFlux1D γ (mkEuler1D ρL (ρL * u) EL) := by
  have hER_sub : ER - EL = (ρR - ρL) * u ^ 2 / 2 := by
    have hL := eulerPressureOfCons_1d_primitive γ (u := u) (E := EL) hρL
    have hR := eulerPressureOfCons_1d_primitive γ (u := u) (E := ER) hρR
    have hγ0 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
    have hmul : (γ - 1) * (EL - (1 / 2 : ℝ) * ρL * u ^ 2) =
        (γ - 1) * (ER - (1 / 2 : ℝ) * ρR * u ^ 2) := by
      rw [← hL, ← hR, hp]
    have hin : EL - (1 / 2 : ℝ) * ρL * u ^ 2 = ER - (1 / 2 : ℝ) * ρR * u ^ 2 :=
      mul_left_cancel₀ hγ0 hmul
    linarith
  set UL := mkEuler1D ρL (ρL * u) EL
  set UR := mkEuler1D ρR (ρR * u) ER
  set p := eulerPressureOfCons γ UL
  have hpR : eulerPressureOfCons γ UR = p := hp.symm
  have ha0 : aPlus - aMinus ≠ 0 := by linarith
  have hρs : (starState1D γ aMinus aPlus UL UR).1 =
      ((aPlus - u) * ρR + (u - aMinus) * ρL) / (aPlus - aMinus) := by
    rw [starState1D_fst_eq]; dsimp [UL, UR]; ring
  have hms : (starState1D γ aMinus aPlus UL UR).2.1 0 =
      (((aPlus - u) * ρR + (u - aMinus) * ρL) * u) / (aPlus - aMinus) := by
    rw [starState1D_momentum_primitive γ aMinus aPlus hρL hρR,
      show mkEuler1D ρL (ρL * u) EL = UL from rfl,
      show mkEuler1D ρR (ρR * u) ER = UR from rfl, hpR]
    ring
  have huStar : uStar1D γ aMinus aPlus UL UR = u := by
    rw [uStar1D_def, hms, hρs]; field_simp [ha0, hden]
  have harg1 : (uStar1D γ aMinus aPlus UL UR - aMinus) *
      ((starState1D γ aMinus aPlus UL UR).1 - UL.1) =
      (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
    rw [huStar, hρs]; dsimp [UL]; field_simp [ha0]; ring
  have harg2 : (aPlus - uStar1D γ aMinus aPlus UL UR) *
      (UR.1 - (starState1D γ aMinus aPlus UL UR).1) =
      (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
    rw [huStar, hρs]; dsimp [UR]; field_simp [ha0]; ring
  have hq : qRho1D γ aMinus aPlus UL UR =
      (u - aMinus) * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus) := by
    rw [qRho1D_eq_minmod, harg1, harg2, minmod_self]
  have hFL : eulerFlux1D γ UL = mkEuler1D (ρL * u) (ρL * u ^ 2 + p) (u * (EL + p)) :=
    eulerFlux1D_mkEuler1D_primitive γ hρL
  have hFR : eulerFlux1D γ UR = mkEuler1D (ρR * u) (ρR * u ^ 2 + p) (u * (ER + p)) := by
    have h := eulerFlux1D_mkEuler1D_primitive γ (ρ := ρR) (u := u) (E := ER) hρR
    rwa [hpR] at h
  have hHLL : hllStarFlux aMinus aPlus UL UR (eulerFlux1D γ UL) (eulerFlux1D γ UR) =
      mkEuler1D
        ((aPlus * (ρL * u) - aMinus * (ρR * u) + aMinus * aPlus * (ρR - ρL)) /
          (aPlus - aMinus))
        ((aPlus * (ρL * u ^ 2 + p) - aMinus * (ρR * u ^ 2 + p) +
          aMinus * aPlus * (ρR * u - ρL * u)) / (aPlus - aMinus))
        ((aPlus * (u * (EL + p)) - aMinus * (u * (ER + p)) +
          aMinus * aPlus * (ER - EL)) / (aPlus - aMinus)) := by
    rw [hllStarFlux_def, hFL, hFR]
    dsimp [UL, UR]
    rw [show mkEuler1D ρR (ρR * u) ER - mkEuler1D ρL (ρL * u) EL =
        mkEuler1D (ρR - ρL) (ρR * u - ρL * u) (ER - EL) by
      refine eulerState1D_ext ?_ ?_ ?_ <;> simp]
    simp only [mkEuler1D_smul]
    rw [show mkEuler1D (aPlus * (ρL * u)) (aPlus * (ρL * u ^ 2 + p)) (aPlus * (u * (EL + p))) -
        mkEuler1D (aMinus * (ρR * u)) (aMinus * (ρR * u ^ 2 + p)) (aMinus * (u * (ER + p))) =
        mkEuler1D (aPlus * (ρL * u) - aMinus * (ρR * u))
          (aPlus * (ρL * u ^ 2 + p) - aMinus * (ρR * u ^ 2 + p))
          (aPlus * (u * (EL + p)) - aMinus * (u * (ER + p))) by
      refine eulerState1D_ext ?_ ?_ ?_ <;> simp [sub_eq_add_neg]]
    rw [mkEuler1D_add, mkEuler1D_smul]
    refine eulerState1D_ext ?_ ?_ ?_ <;> simp [div_eq_inv_mul]
  rcases lt_or_ge u 0 with hlt | hge
  · rw [ite_eq_left hlt, ldcuFlux1D_def, hHLL, hFR]
    have hα : alphaStar1D γ aMinus aPlus UL UR = aPlus / (aPlus - u) := by
      rw [alphaStar1D_def, huStar, alphaInt1D_of_neg hlt]
    have hαq : alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR =
        aPlus * (u - aMinus) * (ρR - ρL) / (aPlus - aMinus) := by
      rw [hα, hq]
      have hne : aPlus - u ≠ 0 := sub_ne_zero.mpr huR.ne'
      field_simp [hne, ha0]
    refine eulerState1D_ext ?_ ?_ ?_
    · rw [Prod.fst_add, qVec1D_fst, mkEuler1D_fst, mkEuler1D_fst, hαq]
      field_simp [ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec1D_momentum_apply,
        mkEuler1D_momentum_apply, mkEuler1D_momentum_apply, huStar, hαq]
      field_simp [ha0]; ring
    · rw [Prod.snd_add, Prod.snd_add, qVec1D_energy, mkEuler1D_energy, mkEuler1D_energy, huStar]
      rw [show alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR * (u ^ 2 / 2) =
          aPlus * (u - aMinus) * ((ρR - ρL) * u ^ 2 / 2) / (aPlus - aMinus) by
        rw [hαq]; ring]
      rw [← hER_sub]; field_simp [ha0]; ring
  · rw [ite_eq_right (not_lt.mpr hge), ldcuFlux1D_def, hHLL, hFL]
    have hα : alphaStar1D γ aMinus aPlus UL UR = aMinus / (aMinus - u) := by
      rw [alphaStar1D_def, huStar, alphaInt1D_of_nonneg hge]
    have hαq : alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR =
        -(aMinus * (aPlus - u) * (ρR - ρL) / (aPlus - aMinus)) := by
      rw [hα, hq]
      have hne : aMinus - u ≠ 0 := sub_ne_zero.mpr huL.ne
      field_simp [hne, ha0]; ring
    refine eulerState1D_ext ?_ ?_ ?_
    · rw [Prod.fst_add, qVec1D_fst, mkEuler1D_fst, mkEuler1D_fst, hαq]
      field_simp [ha0]; ring
    · rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, qVec1D_momentum_apply,
        mkEuler1D_momentum_apply, mkEuler1D_momentum_apply, huStar, hαq]
      field_simp [ha0]; ring
    · rw [Prod.snd_add, Prod.snd_add, qVec1D_energy, mkEuler1D_energy, mkEuler1D_energy, huStar]
      rw [show alphaStar1D γ aMinus aPlus UL UR * qRho1D γ aMinus aPlus UL UR * (u ^ 2 / 2) =
          -(aMinus * (aPlus - u) * ((ρR - ρL) * u ^ 2 / 2) / (aPlus - aMinus)) by
        rw [hαq]; ring]
      rw [← hER_sub]; field_simp [ha0]; ring

/-- Stationary contact discontinuity corollary ($u = 0$): `ldcuFlux1D` resolves any stationary
pressure-balanced density jump with zero numerical viscosity, returning `(0, p, 0)`. -/
theorem ldcuFlux1D_stationary_contact_exact {γ aMinus aPlus ρL ρR EL ER : ℝ}
    (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (haM : aMinus < 0) (haP : 0 < aPlus)
    (hden : aPlus * ρR - aMinus * ρL ≠ 0)
    (hp : eulerPressureOfCons γ (mkEuler1D ρL 0 EL) =
      eulerPressureOfCons γ (mkEuler1D ρR 0 ER)) :
    ldcuFlux1D γ aMinus aPlus (mkEuler1D ρL 0 EL) (mkEuler1D ρR 0 ER) =
      mkEuler1D 0 (eulerPressureOfCons γ (mkEuler1D ρL 0 EL)) 0 := by
  have hden' : (aPlus - 0) * ρR + (0 - aMinus) * ρL ≠ 0 := by simpa [sub_eq_add_neg] using hden
  have hp' : eulerPressureOfCons γ (mkEuler1D ρL (ρL * 0) EL) =
      eulerPressureOfCons γ (mkEuler1D ρR (ρR * 0) ER) := by simpa using hp
  have h := ldcuFlux1D_contact_exact hγ hρL hρR haM haP hden' hp'
  rw [ite_eq_right (not_lt.mpr le_rfl), eulerFlux1D_mkEuler1D_primitive γ hρL] at h
  simpa using h

/-- Exact discrete telescoping conservation of the 1-D semi-discrete LDCU operator across any cell
interval $[j_-, j_+]$. -/
theorem sum_Icc_ldcuSemiDiscreteRHS1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F : ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ldcuSemiDiscreteRHS1D dx F j =
      -(dx⁻¹ • (F jMax - F (jMin - 1))) := by
  simp_rw [ldcuSemiDiscreteRHS1D_def, Finset.sum_neg_distrib, ← Finset.smul_sum,
    sum_Icc_sub_pred_int F h]

/-- Total discrete mass conservation for matching boundary fluxes $F_{j_+} = F_{j_- - 1}$. -/
theorem sum_Icc_ldcuSemiDiscreteRHS1D_eq_zero_of_flux_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (F : ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax) (hF : F jMax = F (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ldcuSemiDiscreteRHS1D dx F j = 0 := by
  rw [sum_Icc_ldcuSemiDiscreteRHS1D dx F h, hF, sub_self, smul_zero, neg_zero]

/-- Explicit forward-Euler step using `ldcuSemiDiscreteRHS1D` equals `conservativeUpdate`, and
therefore conserves the total cell sum cleanly modulo boundary fluxes. -/
theorem sum_Icc_conservativeUpdate_ldcu1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (U F : ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, (U j + dt • ldcuSemiDiscreteRHS1D dx F j) =
      (∑ j ∈ Finset.Icc jMin jMax, U j) - (dt / dx) • (F jMax - F (jMin - 1)) := by
  have heq : ∀ j : ℤ,
      U j + dt • ldcuSemiDiscreteRHS1D dx F j = conservativeUpdate dt dx U F j := fun j ↦ by
    rw [ldcuSemiDiscreteRHS1D_def, conservativeUpdate_def, div_eq_mul_inv]
    module
  simp_rw [heq]
  exact sum_Icc_conservativeUpdate dt dx U F h

/-- Continuous-time total conservation for any trajectory solving the 1-D semi-discrete LDCU
ODE system `\label{2.17}` on $[j_-, j_+]$. -/
theorem hasDerivAt_sum_Icc_ldcuSemiDiscrete1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dx : ℝ) (UBar : ℝ → ℤ → E) (F : ℝ → ℤ → E) {jMin jMax : ℤ} (h : jMin ≤ jMax) (t : ℝ)
    (hode : ∀ j ∈ Finset.Icc jMin jMax,
      HasDerivAt (fun τ ↦ UBar τ j) (ldcuSemiDiscreteRHS1D dx (F t) j) t) :
    HasDerivAt (fun τ ↦ ∑ j ∈ Finset.Icc jMin jMax, UBar τ j)
      (-(dx⁻¹ • (F t jMax - F t (jMin - 1)))) t := by
  rw [← sum_Icc_ldcuSemiDiscreteRHS1D dx (F t) h]
  exact HasDerivAt.fun_sum hode

/-- Desingularized 1-D LDCU numerical flux (Remark 2.1, `L392`–`L399`): when $a^+ < \varepsilon$
and $a^- > -\varepsilon$, falls back to the centered flux average
$\frac{1}{2}(\mathbf{F}(\mathbf{U}^-) + \mathbf{F}(\mathbf{U}^+))$. -/
def ldcuFlux1DDesing (γ ε aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  if aPlus < ε ∧ -ε < aMinus then
    (1 / 2 : ℝ) • (eulerFlux1D γ UL + eulerFlux1D γ UR)
  else ldcuFlux1D γ aMinus aPlus UL UR

theorem ldcuFlux1DDesing_def (γ ε aMinus aPlus : ℝ) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1DDesing γ ε aMinus aPlus UL UR =
      if aPlus < ε ∧ -ε < aMinus then
        (1 / 2 : ℝ) • (eulerFlux1D γ UL + eulerFlux1D γ UR)
      else ldcuFlux1D γ aMinus aPlus UL UR := rfl

theorem ldcuFlux1DDesing_of_small {γ ε aMinus aPlus : ℝ}
    (hP : aPlus < ε) (hM : -ε < aMinus) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1DDesing γ ε aMinus aPlus UL UR =
      (1 / 2 : ℝ) • (eulerFlux1D γ UL + eulerFlux1D γ UR) := by
  rw [ldcuFlux1DDesing_def, ite_eq_left ⟨hP, hM⟩]

theorem ldcuFlux1DDesing_eq_ldcuFlux1D_of_not_small {γ ε aMinus aPlus : ℝ}
    (h : ¬ (aPlus < ε ∧ -ε < aMinus)) (UL UR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1DDesing γ ε aMinus aPlus UL UR = ldcuFlux1D γ aMinus aPlus UL UR := by
  rw [ldcuFlux1DDesing_def, ite_eq_right h]

/-- Consistency of the desingularized 1-D flux `ldcuFlux1DDesing` for every $\varepsilon > 0$
whenever $a^- \le 0 \le a^+$, including the degenerate point $a^- = a^+ = 0$. -/
theorem ldcuFlux1DDesing_self (γ : ℝ) {ε aMinus aPlus : ℝ} (hε : 0 < ε)
    (haM : aMinus ≤ 0) (haP : 0 ≤ aPlus) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ldcuFlux1DDesing γ ε aMinus aPlus U U = eulerFlux1D γ U := by
  by_cases hsm : aPlus < ε ∧ -ε < aMinus
  · rw [ldcuFlux1DDesing_of_small hsm.1 hsm.2, ← two_smul ℝ (eulerFlux1D γ U), smul_smul]
    norm_num
  · have hne : aMinus ≠ aPlus := fun heq ↦ by
      rw [heq] at haM
      have h0 : aPlus = 0 := le_antisymm haM haP
      exact hsm ⟨by linarith, by linarith⟩
    rw [ldcuFlux1DDesing_eq_ldcuFlux1D_of_not_small hsm, ldcuFlux1D_self γ hne]

/-- **Intended-domain non-vacuity and anti-diffusion sharpness witness on air ($\gamma = 7 / 5$)**:
on an admissible moving air contact discontinuity with $(\rho_L, u, p_L) = (1, 2, 2)$ and
$(\rho_R, u, p_R) = (3, 2, 2)$ and wave speeds $(a^-, a^+) = (-1, 5)$, `ldcuFlux1D` and
`ldcuFlux1DDesing` ($\varepsilon = 10^{-12}$) both reproduce the exact upwind flux
`eulerFlux1D (7/5) UL` while `qVec1D` is nonzero (strictly improving on HLL). -/
theorem air_1d_scheme_witness :
    let UL := mkEuler1D (1 : ℝ) 2 7
    let UR := mkEuler1D (3 : ℝ) 6 11
    UL ∈ eulerAdmissibleSet 1 ∧
      UR ∈ eulerAdmissibleSet 1 ∧
      starState1D (7 / 5 : ℝ) (-1) 5 UL UR ∈ eulerAdmissibleSet 1 ∧
      uStar1D (7 / 5 : ℝ) (-1) 5 UL UR = 2 ∧
      ldcuFlux1D (7 / 5 : ℝ) (-1) 5 UL UR = eulerFlux1D (7 / 5 : ℝ) UL ∧
      ldcuFlux1DDesing (7 / 5 : ℝ) ((10 : ℝ)⁻¹ ^ 12) (-1) 5 UL UR = eulerFlux1D (7 / 5 : ℝ) UL ∧
      qVec1D (7 / 5 : ℝ) (-1) 5 UL UR ≠ 0 := by
  dsimp only
  set UL := mkEuler1D (1 : ℝ) 2 7
  set UR := mkEuler1D (3 : ℝ) 6 11
  have hUL : UL ∈ eulerAdmissibleSet 1 := by
    dsimp [UL]; rw [mem_eulerAdmissibleSet_1d_iff]; norm_num
  have hUR : UR ∈ eulerAdmissibleSet 1 := by
    dsimp [UR]; rw [mem_eulerAdmissibleSet_1d_iff]; norm_num
  have hp : eulerPressureOfCons (7 / 5 : ℝ) (mkEuler1D (1 : ℝ) (1 * 2) 7) =
      eulerPressureOfCons (7 / 5 : ℝ) (mkEuler1D (3 : ℝ) (3 * 2) 11) := by
    rw [eulerPressureOfCons_mkEuler1D, eulerPressureOfCons_mkEuler1D]; norm_num
  have hex := ldcuFlux1D_contact_exact (γ := (7 / 5 : ℝ)) (aMinus := -1) (aPlus := 5)
    (ρL := 1) (ρR := 3) (u := 2) (EL := 7) (ER := 11) (by norm_num) one_ne_zero (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hp
  have hflux : ldcuFlux1D (7 / 5 : ℝ) (-1) 5 UL UR = eulerFlux1D (7 / 5 : ℝ) UL := by
    have hUL' : mkEuler1D (1 : ℝ) (1 * 2) 7 = UL := by rw [one_mul]
    have hUR' : mkEuler1D (3 : ℝ) (3 * 2) 11 = UR := by norm_num [UR]
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) < 0), hUL', hUR'] at hex
    exact hex
  have hdes : ldcuFlux1DDesing (7 / 5 : ℝ) ((10 : ℝ)⁻¹ ^ 12) (-1) 5 UL UR =
      eulerFlux1D (7 / 5 : ℝ) UL := by
    rw [ldcuFlux1DDesing_eq_ldcuFlux1D_of_not_small, hflux]
    rintro ⟨h1, _⟩; norm_num at h1
  have hstar_eq : starState1D (7 / 5 : ℝ) (-1) 5 UL UR = mkEuler1D (2 : ℝ) 4 9 := by
    refine eulerState1D_ext ?_ ?_ ?_
    · rw [starState1D_fst_eq]; dsimp [UL, UR]; norm_num
    · rw [starState1D_momentum_eq]; dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler1D, eulerPressureOfCons_mkEuler1D]; norm_num
    · rw [starState1D_def, hllState_def]
      change (5 - (-1 : ℝ))⁻¹ * (5 * (11 : ℝ) - (-1 : ℝ) * (7 : ℝ) -
        ((eulerFlux1D (7 / 5 : ℝ) UR).2.2 - (eulerFlux1D (7 / 5 : ℝ) UL).2.2)) = 9
      rw [eulerFlux1D_energy, eulerFlux1D_energy]
      dsimp [UL, UR]
      rw [eulerPressureOfCons_mkEuler1D, eulerPressureOfCons_mkEuler1D]
      norm_num
  have hstar_adm : starState1D (7 / 5 : ℝ) (-1) 5 UL UR ∈ eulerAdmissibleSet 1 := by
    rw [hstar_eq, mem_eulerAdmissibleSet_1d_iff]; norm_num
  have hu : uStar1D (7 / 5 : ℝ) (-1) 5 UL UR = 2 := by
    rw [uStar1D_def, hstar_eq]; simp only [mkEuler1D_fst, mkEuler1D_momentum_apply]; norm_num
  have hq : qVec1D (7 / 5 : ℝ) (-1) 5 UL UR ≠ 0 := by
    intro hz
    have h1 := congrArg Prod.fst hz
    rw [qVec1D_fst, Prod.fst_zero, alphaStar1D_def, qRho1D_eq_minmod, hu, hstar_eq] at h1
    dsimp [UL, UR] at h1
    rw [alphaInt1D_of_nonneg (by norm_num), minmod_def] at h1
    norm_num at h1
  exact ⟨hUL, hUR, hstar_adm, hu, hflux, hdes, hq⟩

end FluxProperties1D

end SemiDiscrete1D

end Papers.arxiv_2405_07620
