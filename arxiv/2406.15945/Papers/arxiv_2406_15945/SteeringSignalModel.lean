module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_15945.CodebookChannel

/-!
# Multi-Sector Intelligent Surface Self-Sensing: Steering Vectors and Echo Signal Model

This module formalizes the Section II.C and Section III.A steering vectors, angular derivative
calculus, two-way echo path-loss coefficient `targetPathLoss`, pattern-weighted steering vectors
`patternWeightedRxSector` and `patternWeightedTxSector`, echoed signal matrix and vectorized
Kronecker entries `echoSignalMeanEntry` and `vecSignalMeanEntry`, canonical stacked/matrix
representations `patternDiagMatrix`, `rxSteeringStack`, `txSteeringStack`, `codebookMatrix`,
and `unitEchoMeanMatrix`, and the Cramér-Rao bound (CRB) components `probingPowerExact`,
`probingPowerDiag`, and `angleRateSqExact`.

## Main declarations

* `Papers.arxiv_2406_15945.rxSteeringSector`, `txSteeringSector`,
  `rxSteeringSector_eq_exp_local`, `txSteeringSector_eq_exp_local`,
  `hasDerivAt_rxSteeringSector`, `deriv_rxSteeringSector`:
  Receive/transmit steering vectors, local coordinate expansions, and angular derivatives.
* `Papers.arxiv_2406_15945.targetPathLoss`, `targetPathLoss_ne_zero`,
  `patternWeightedRxSector`, `patternWeightedTxSector`, `echoSignalMeanEntry`,
  `vecSignalMeanEntry`, `vecSignalMeanEntry_eq_echoSignalMeanEntry`:
  Two-way path loss, pattern-weighted steering vectors, and vectorized echoed signal model.
* `Papers.arxiv_2406_15945.patternDiagMatrix`, `patternDiagMatrix_def`,
  `patternDiagMatrix_apply`, `patternDiagMatrix_transpose`, `rxSteeringStack`,
  `rxSteeringStack_def`, `rxSteeringStack_apply`, `patternDiagMatrix_mulVec_rxSteeringStack`,
  `txSteeringStack`, `txSteeringStack_def`, `txSteeringStack_apply`,
  `patternDiagMatrix_mulVec_txSteeringStack`, `codebookMatrix`, `codebookMatrix_def`,
  `codebookMatrix_apply`, `unitEchoMeanMatrix`, `unitEchoMeanMatrix_def`,
  `unitEchoMeanMatrix_apply`, `unitEchoMeanMatrix_apply_eq_kronecker`,
  `unitEchoMeanMatrix_eq_kronecker`:
  Canonical Kronecker-diagonal antenna pattern matrices, stacked multi-sector steering vectors
  and codebook matrix, unit-path-loss echoed signal matrix, and entrywise/Kronecker bridges.
* `Papers.arxiv_2406_15945.probingPowerExact`, `probingPowerDiag`, `probingPowerDiag_eq`,
  `angleRateSqExact`: Fundamental CRB components $e(\theta)$ and $r^2(\theta)$.

## Source correspondence

* Section II.C,
  `\label{eq_y_vec}`: receive/transmit steering vectors and vectorized echoed signal model.
* Section III.A and Appendix A.1: steering
  expansion, derivative, and CRB components $e(\theta)$ and $r^2(\theta)$.

## Formalization Notes

* In Section II.C `\label{eq_re_signal2}` (arXiv:2406.15945v2, line 236), the column list for
  $\mathbf{X}_l \in \mathbb{C}^{M_{\mathrm{I}} \times Q}$ writes $\mathbf{x}_{l, 0},
  \mathbf{x}_{l, 2}, \dots, \mathbf{x}_{l, Q-1}$, omitting $\mathbf{x}_{l, 1}$ in the ellipsis
  (whereas line 201 and the dimension $M_{\mathrm{I}} \times Q$ span all $q = 0, \dots, Q - 1$).
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open scoped Matrix Kronecker

/-! ### Section II.C: Steering Vectors and Echoed Signal Model -/

/-- Receive steering vector entry
$[\mathbf{a}_l(\theta)]_m = \exp(j \pi [\mathbf{P}_{\mathrm{S}, l}^T \mathbf{u}(\theta)]_m)$
at sensor $m$ of sector $l$ for target angle $\theta$. -/
noncomputable def rxSteeringSector (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m))

/-- Definitional expansion of `rxSteeringSector`. -/
theorem rxSteeringSector_def (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    rxSteeringSector L M_S l θ m =
      Complex.exp (Complex.I * Real.pi * ((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m)) :=
  rfl

/-- Transmit steering vector entry
$[\mathbf{b}_l(\theta)]_m = \exp(-j \pi [\mathbf{P}_{\mathrm{I}, l}^T \mathbf{u}(\theta)]_m)$
at intelligent surface element $m$ of sector $l$ for target angle $\theta$. -/
noncomputable def txSteeringSector (L M_I l : ℕ) (θ : ℝ) (m : Fin M_I) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * ((globalElemPos L M_I l)ᵀ.mulVec (unitDir θ) m))

/-- Definitional expansion of `txSteeringSector`. -/
theorem txSteeringSector_def (L M_I l : ℕ) (θ : ℝ) (m : Fin M_I) :
    txSteeringSector L M_I l θ m =
      Complex.exp (-Complex.I * Real.pi * ((globalElemPos L M_I l)ᵀ.mulVec (unitDir θ) m)) :=
  rfl

/-- Local coordinate expansion of the receive steering vector at sector $l$:
$[\mathbf{a}_l(\theta)]_m = \exp\left(j \pi [\mathbf{p}^{\mathrm{L}}_{\mathrm{S}, y}]_m
\sin(\theta - \phi_l) +
j \pi M_{\mathrm{S}} \frac{\cot(\pi / L)}{2} \cos(\theta - \phi_l)\right)$. -/
theorem rxSteeringSector_eq_exp_local (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    rxSteeringSector L M_S l θ m =
      Complex.exp (Complex.I * Real.pi *
        (localElemY M_S m * Real.sin (θ - sectorAngle L l) +
          (M_S : ℝ) * sectorInradiusFactor L * Real.cos (θ - sectorAngle L l))) := by
  unfold rxSteeringSector; rw [globalElemPos_transpose_mulVec_unitDir]; push_cast; rfl

/-- For $L \ge 3$, `rxSteeringSector_eq_exp_local` matches the $\frac{M_{\mathrm{S}}
\cos(\theta - \phi_l)}{2 \tan(\pi / L)}$ form with strictly positive $\tan(\pi / L)$. -/
theorem rxSteeringSector_eq_exp_local_tan {L : ℕ} (hL : 3 ≤ L) (M_S l : ℕ) (θ : ℝ)
    (m : Fin M_S) :
    rxSteeringSector L M_S l θ m =
      Complex.exp (Complex.I * Real.pi *
        (localElemY M_S m * Real.sin (θ - sectorAngle L l) +
          (M_S : ℝ) * Real.cos (θ - sectorAngle L l) /
            (2 * Real.tan (Real.pi / (L : ℝ))))) := by
  rw [rxSteeringSector_eq_exp_local, sectorInradiusFactor_eq_one_div_two_tan hL]
  congr 1
  push_cast
  ring

/-- Local coordinate expansion of the transmit steering vector at sector $l$:
$[\mathbf{b}_l(\theta)]_m = \exp\left(-j \pi [\mathbf{p}^{\mathrm{L}}_{\mathrm{I}, y}]_m
\sin(\theta - \phi_l) -
j \pi M_{\mathrm{I}} \frac{\cot(\pi / L)}{2} \cos(\theta - \phi_l)\right)$. -/
theorem txSteeringSector_eq_exp_local (L M_I l : ℕ) (θ : ℝ) (m : Fin M_I) :
    txSteeringSector L M_I l θ m =
      Complex.exp (-Complex.I * Real.pi *
        (localElemY M_I m * Real.sin (θ - sectorAngle L l) +
          (M_I : ℝ) * sectorInradiusFactor L * Real.cos (θ - sectorAngle L l))) := by
  unfold txSteeringSector; rw [globalElemPos_transpose_mulVec_unitDir]; push_cast; rfl

/-- Conjugation symmetry between transmit and receive steering vectors of the same array
size: $\mathbf{b}_l(\theta) = \mathbf{a}_l(\theta)^*$. -/
theorem txSteeringSector_eq_star_rxSteeringSector (L M l : ℕ) (θ : ℝ) (m : Fin M) :
    txSteeringSector L M l θ m = star (rxSteeringSector L M l θ m) := by
  unfold txSteeringSector rxSteeringSector
  set x : ℝ := Real.pi * ((globalElemPos L M l)ᵀ.mulVec (unitDir θ) m)
  have h1 :
      Complex.I * (Real.pi : ℂ) * (((globalElemPos L M l)ᵀ.mulVec (unitDir θ) m : ℝ) : ℂ) =
        Complex.I * (x : ℂ) := by
    simp [x, mul_assoc]
  have h2 :
      -Complex.I * (Real.pi : ℂ) * (((globalElemPos L M l)ᵀ.mulVec (unitDir θ) m : ℝ) : ℂ) =
        -Complex.I * (x : ℂ) := by
    simp [x, mul_assoc]
  rw [h1, h2, star_exp_I_mul_ofReal]

/-- Conjugation symmetry $\mathbf{a}_l(\theta) = \mathbf{b}_l(\theta)^*$. -/
theorem rxSteeringSector_eq_star_txSteeringSector (L M l : ℕ) (θ : ℝ) (m : Fin M) :
    rxSteeringSector L M l θ m = star (txSteeringSector L M l θ m) := by
  rw [txSteeringSector_eq_star_rxSteeringSector, star_star]

/-- Every entry of the receive steering vector `rxSteeringSector` has unit modulus. -/
@[simp] theorem norm_rxSteeringSector (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    ‖rxSteeringSector L M_S l θ m‖ = 1 := by
  unfold rxSteeringSector
  have h : Complex.I * (Real.pi : ℂ) *
      (((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m : ℝ) : ℂ) =
      Complex.I * ((Real.pi * ((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, norm_exp_I_mul_ofReal]

/-- Every entry of the transmit steering vector `txSteeringSector` has unit modulus. -/
@[simp] theorem norm_txSteeringSector (L M_I l : ℕ) (θ : ℝ) (m : Fin M_I) :
    ‖txSteeringSector L M_I l θ m‖ = 1 := by
  rw [txSteeringSector_eq_star_rxSteeringSector, norm_star, norm_rxSteeringSector]

/-- Unit-modulus product identity
$\overline{[\mathbf{a}_l(\theta)]_m} [\mathbf{a}_l(\theta)]_m = 1$. -/
theorem star_rxSteeringSector_mul_self (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    star (rxSteeringSector L M_S l θ m) * rxSteeringSector L M_S l θ m = 1 := by
  unfold rxSteeringSector
  have h : Complex.I * (Real.pi : ℂ) *
      (((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m : ℝ) : ℂ) =
      Complex.I * ((Real.pi * ((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, star_exp_I_mul_ofReal, exp_neg_I_mul_exp_I]

/-- Unit-modulus product identity
$\overline{[\mathbf{b}_l(\theta)]_m} [\mathbf{b}_l(\theta)]_m = 1$. -/
theorem star_txSteeringSector_mul_self (L M_I l : ℕ) (θ : ℝ) (m : Fin M_I) :
    star (txSteeringSector L M_I l θ m) * txSteeringSector L M_I l θ m = 1 := by
  rw [txSteeringSector_eq_star_rxSteeringSector, star_star, mul_comm,
    star_rxSteeringSector_mul_self]

/-- Fréchet/scalar derivative `HasDerivAt` of the receive steering vector entry
$[\mathbf{a}_l(\theta)]_m$ with respect to target angle $\theta$. -/
theorem hasDerivAt_rxSteeringSector (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    HasDerivAt (fun t ↦ rxSteeringSector L M_S l t m)
      (Complex.I * Real.pi *
        (localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) *
        rxSteeringSector L M_S l θ m) θ := by
  have h_sub : HasDerivAt (fun t : ℝ ↦ t - sectorAngle L l) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const (sectorAngle L l)
  have h_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (t - sectorAngle L l))
      (Real.cos (θ - sectorAngle L l)) θ := by simpa using h_sub.sin
  have h_cos : HasDerivAt (fun t : ℝ ↦ Real.cos (t - sectorAngle L l))
      (-Real.sin (θ - sectorAngle L l)) θ := by simpa using h_sub.cos
  have h_phase_real : HasDerivAt
      (fun t : ℝ ↦ ((globalElemPos L M_S l)ᵀ.mulVec (unitDir t)) m)
      (localElemY M_S m * Real.cos (θ - sectorAngle L l) -
        (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) θ := by
    have h_eq : (fun t : ℝ ↦ ((globalElemPos L M_S l)ᵀ.mulVec (unitDir t)) m) =
        fun t : ℝ ↦ localElemY M_S m * Real.sin (t - sectorAngle L l) +
          ((M_S : ℝ) * sectorInradiusFactor L) * Real.cos (t - sectorAngle L l) := by
      ext t; rw [globalElemPos_transpose_mulVec_unitDir]
    rw [h_eq]
    convert (h_sin.const_mul (localElemY M_S m)).add
      (h_cos.const_mul ((M_S : ℝ) * sectorInradiusFactor L)) using 1; ring
  have h_phase_complex : HasDerivAt
      (fun t : ℝ ↦ Complex.I * (Real.pi : ℂ) *
        (((globalElemPos L M_S l)ᵀ.mulVec (unitDir t) m : ℝ) : ℂ))
      (Complex.I * (Real.pi : ℂ) *
        ((localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l) : ℝ) : ℂ))
      θ :=
    h_phase_real.ofReal_comp.const_mul (Complex.I * (Real.pi : ℂ))
  have h_deriv_eq :
      Complex.I * (Real.pi : ℂ) *
        (localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          ((M_S : ℝ) : ℂ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) *
        rxSteeringSector L M_S l θ m =
      Complex.exp (Complex.I * (Real.pi : ℂ) *
        (((globalElemPos L M_S l)ᵀ.mulVec (unitDir θ) m : ℝ) : ℂ)) *
        (Complex.I * (Real.pi : ℂ) *
          ((localElemY M_S m * Real.cos (θ - sectorAngle L l) -
            (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l) : ℝ) : ℂ)) :=
    by unfold rxSteeringSector; push_cast; ring
  rw [h_deriv_eq]; exact h_phase_complex.cexp

/-- Angular derivative $[\dot{\mathbf{a}}_l(\theta)]_m = \frac{\partial [\mathbf{a}_l(\theta)]_m}
{\partial \theta} = j \pi \left([\mathbf{p}^{\mathrm{L}}_{\mathrm{S}, y}]_m \cos(\theta - \phi_l) -
M_{\mathrm{S}} \frac{\cot(\pi / L)}{2} \sin(\theta - \phi_l)\right) [\mathbf{a}_l(\theta)]_m$. -/
theorem deriv_rxSteeringSector (L M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    deriv (fun t ↦ rxSteeringSector L M_S l t m) θ =
      Complex.I * Real.pi *
        (localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * sectorInradiusFactor L * Real.sin (θ - sectorAngle L l)) *
        rxSteeringSector L M_S l θ m :=
  (hasDerivAt_rxSteeringSector L M_S l θ m).deriv

/-- For $L \ge 3$, `deriv_rxSteeringSector` matches the
$\frac{M_{\mathrm{S}} \sin(\theta - \phi_l)}{2 \tan(\pi / L)}$ form with strictly positive
$\tan(\pi / L)$. -/
theorem deriv_rxSteeringSector_tan {L : ℕ} (hL : 3 ≤ L) (M_S l : ℕ) (θ : ℝ) (m : Fin M_S) :
    deriv (fun t ↦ rxSteeringSector L M_S l t m) θ =
      Complex.I * Real.pi *
        (localElemY M_S m * Real.cos (θ - sectorAngle L l) -
          (M_S : ℝ) * Real.sin (θ - sectorAngle L l) /
            (2 * Real.tan (Real.pi / (L : ℝ)))) *
        rxSteeringSector L M_S l θ m := by
  rw [deriv_rxSteeringSector, sectorInradiusFactor_eq_one_div_two_tan hL]
  congr 2
  push_cast
  ring

/-- Two-way target echo path-loss coefficient
$\alpha = \sqrt{\frac{64 \lambda^2}{\pi^3 \rho^4}} \alpha_{\mathrm{T}}$ normalized by the
isotropic antenna pattern at target distance $\rho = \|\mathbf{p}_{\mathrm{T}}\|$. -/
noncomputable def targetPathLoss (lam ρ : ℝ) (α_T : ℂ) : ℂ :=
  (Real.sqrt (64 * lam ^ 2 / (Real.pi ^ 3 * ρ ^ 4)) : ℂ) * α_T

/-- Definitional expansion of `targetPathLoss`. -/
theorem targetPathLoss_def (lam ρ : ℝ) (α_T : ℂ) :
    targetPathLoss lam ρ α_T =
      (Real.sqrt (64 * lam ^ 2 / (Real.pi ^ 3 * ρ ^ 4)) : ℂ) * α_T := rfl

/-- When the carrier wavelength $\lambda \neq 0$, target range $\rho \neq 0$, and complex
scattering coefficient $\alpha_{\mathrm{T}} \neq 0$, the echo path-loss coefficient
`targetPathLoss lam ρ α_T` is nonzero. -/
theorem targetPathLoss_ne_zero {lam ρ : ℝ} {α_T : ℂ}
    (hlam : lam ≠ 0) (hρ : ρ ≠ 0) (hα : α_T ≠ 0) :
    targetPathLoss lam ρ α_T ≠ 0 := by
  rw [targetPathLoss_def]
  have h_pos : 0 < 64 * lam ^ 2 / (Real.pi ^ 3 * ρ ^ 4) := by
    have hlam_sq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
    have hρ_sq : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
    have hρ_pow : 0 < ρ ^ 4 := by nlinarith
    have hpi_pow : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
    positivity
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h_pos).ne') hα

/-- Pattern-weighted receive steering vector entry
$[\mathbf{a}^{\mathrm{p}}_l(\theta)]_m = F_{\mathrm{S}}(\theta, l) [\mathbf{a}_l(\theta)]_m$
at sensor $m$ of sector $l$. -/
noncomputable def patternWeightedRxSector (L M_S l : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (m : Fin M_S) : ℂ :=
  (F_S θ l : ℂ) * rxSteeringSector L M_S l θ m

/-- Definitional expansion of `patternWeightedRxSector`. -/
theorem patternWeightedRxSector_def (L M_S l : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ) (m : Fin M_S) :
    patternWeightedRxSector L M_S l F_S θ m =
      (F_S θ l : ℂ) * rxSteeringSector L M_S l θ m := rfl

/-- Squared norm of a pattern-weighted receive steering vector entry:
$\|[\mathbf{a}^{\mathrm{p}}_l(\theta)]_m\|^2 = F_{\mathrm{S}}(\theta, l)^2$. -/
@[simp] theorem norm_patternWeightedRxSector_sq (L M_S l : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (m : Fin M_S) : ‖patternWeightedRxSector L M_S l F_S θ m‖ ^ 2 = (F_S θ l) ^ 2 := by
  unfold patternWeightedRxSector
  rw [norm_mul, norm_rxSteeringSector, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Pattern-weighted transmit steering vector entry
$[\mathbf{b}^{\mathrm{p}}_l(\theta)]_m = F_{\mathrm{I}}(\theta, l) [\mathbf{b}_l(\theta)]_m$
at intelligent surface element $m$ of sector $l$. -/
noncomputable def patternWeightedTxSector (L M_I l : ℕ) (F_I : ℝ → ℕ → ℝ) (θ : ℝ)
    (m : Fin M_I) : ℂ :=
  (F_I θ l : ℂ) * txSteeringSector L M_I l θ m

/-- Definitional expansion of `patternWeightedTxSector`. -/
theorem patternWeightedTxSector_def (L M_I l : ℕ) (F_I : ℝ → ℕ → ℝ) (θ : ℝ) (m : Fin M_I) :
    patternWeightedTxSector L M_I l F_I θ m =
      (F_I θ l : ℂ) * txSteeringSector L M_I l θ m := rfl

/-- Squared norm of a pattern-weighted transmit steering vector entry:
$\|[\mathbf{b}^{\mathrm{p}}_l(\theta)]_m\|^2 = F_{\mathrm{I}}(\theta, l)^2$. -/
@[simp] theorem norm_patternWeightedTxSector_sq (L M_I l : ℕ) (F_I : ℝ → ℕ → ℝ) (θ : ℝ)
    (m : Fin M_I) : ‖patternWeightedTxSector L M_I l F_I θ m‖ ^ 2 = (F_I θ l) ^ 2 := by
  unfold patternWeightedTxSector
  rw [norm_mul, norm_txSteeringSector, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Conjugation symmetry $[\mathbf{b}^{\mathrm{p}}_l(\theta)]_m =
\overline{[\mathbf{a}^{\mathrm{p}}_l(\theta)]_m}$ when IS elements and sensors share the same
array size $M$ and radiation pattern $F$. -/
theorem patternWeightedTxSector_eq_star_patternWeightedRxSector (L M l : ℕ) (F : ℝ → ℕ → ℝ)
    (θ : ℝ) (m : Fin M) :
    patternWeightedTxSector L M l F θ m = star (patternWeightedRxSector L M l F θ m) := by
  unfold patternWeightedTxSector patternWeightedRxSector
  rw [star_mul, txSteeringSector_eq_star_rxSteeringSector, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- Entry $[\mathbf{U}(\theta)]_{(l, m), q} = F_{\mathrm{S}}(\theta, l) [\mathbf{a}_l(\theta)]_m
\sum_{l'=1}^L F_{\mathrm{I}}(\theta, l') \mathbf{b}_{l'}(\theta)^H \mathbf{x}_{l', q}$
of the unit-path-loss echoed signal matrix $\mathbf{U}(\theta) =
\mathbf{F}_{\mathrm{S}}(\theta)\mathbf{a}(\theta)\mathbf{b}(\theta)^H
\mathbf{F}_{\mathrm{I}}(\theta)^T \mathbf{X}$ at sector $l$, sensor $m$, and snapshot $q$. -/
noncomputable def echoSignalMeanEntry (L M_S M_I : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (l : ℕ) (m : Fin M_S) (q : ℕ) : ℂ :=
  patternWeightedRxSector L M_S l F_S θ m *
    ∑ l' ∈ Finset.Icc 1 L, ∑ m' : Fin M_I,
      star (patternWeightedTxSector L M_I l' F_I θ m') * X l' q m'

/-- Definitional expansion of `echoSignalMeanEntry`. -/
theorem echoSignalMeanEntry_def (L M_S M_I : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (l : ℕ) (m : Fin M_S) (q : ℕ) :
    echoSignalMeanEntry L M_S M_I F_S F_I X θ l m q =
      patternWeightedRxSector L M_S l F_S θ m *
        ∑ l' ∈ Finset.Icc 1 L, ∑ m' : Fin M_I,
          star (patternWeightedTxSector L M_I l' F_I θ m') * X l' q m' := rfl

/-- Vectorized Kronecker signal mean entry
$[\boldsymbol{\mu}(\theta)]_{(q, (l, m))} =
[(\mathbf{X}^T \mathbf{F}_{\mathrm{I}}(\theta)\mathbf{b}(\theta)^*) \otimes
(\mathbf{F}_{\mathrm{S}}(\theta)\mathbf{a}(\theta))]_{(q, (l, m))}$ at snapshot $q$,
sector $l$, and sensor $m$. -/
noncomputable def vecSignalMeanEntry (L M_S M_I : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (q : ℕ) (l : ℕ) (m : Fin M_S) : ℂ :=
  (∑ l' ∈ Finset.Icc 1 L, ∑ m' : Fin M_I,
    X l' q m' * star (patternWeightedTxSector L M_I l' F_I θ m')) *
    patternWeightedRxSector L M_S l F_S θ m

/-- Definitional expansion of `vecSignalMeanEntry`. -/
theorem vecSignalMeanEntry_def (L M_S M_I : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (q : ℕ) (l : ℕ) (m : Fin M_S) :
    vecSignalMeanEntry L M_S M_I F_S F_I X θ q l m =
      (∑ l' ∈ Finset.Icc 1 L, ∑ m' : Fin M_I,
        X l' q m' * star (patternWeightedTxSector L M_I l' F_I θ m')) *
        patternWeightedRxSector L M_S l F_S θ m := rfl

/-- Vectorization identity $\boldsymbol{\mu}(\theta) = \mathrm{vec}\{\mathbf{U}(\theta)\}$
equating the Kronecker factorized entry `vecSignalMeanEntry` with the matrix entry
`echoSignalMeanEntry`. -/
theorem vecSignalMeanEntry_eq_echoSignalMeanEntry (L M_S M_I : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (q : ℕ) (l : ℕ) (m : Fin M_S) :
    vecSignalMeanEntry L M_S M_I F_S F_I X θ q l m =
      echoSignalMeanEntry L M_S M_I F_S F_I X θ l m q := by
  unfold vecSignalMeanEntry echoSignalMeanEntry; rw [mul_comm]; congr 1
  refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_; ring

/-- Block-diagonal antenna radiation pattern matrix
$\mathbf{F}_{\mathrm{I/S}}(\theta) = \mathrm{diag}\{F_{\mathrm{I/S}}(\theta, 1), \dots,
F_{\mathrm{I/S}}(\theta, L)\} \otimes \mathbf{I}_{M_{\mathrm{I/S}}}$
over sector-element pairs `Fin L × Fin M`. -/
noncomputable def patternDiagMatrix (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    Matrix (Fin L × Fin M) (Fin L × Fin M) ℂ :=
  (Matrix.diagonal fun l : Fin L ↦ (F θ (l.1 + 1) : ℂ)) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional expansion of `patternDiagMatrix`. -/
theorem patternDiagMatrix_def (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    patternDiagMatrix L M F θ =
      (Matrix.diagonal fun l : Fin L ↦ (F θ (l.1 + 1) : ℂ)) ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ) :=
  rfl

/-- Entrywise evaluation of `patternDiagMatrix`. -/
@[simp] theorem patternDiagMatrix_apply (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ)
    (p q : Fin L × Fin M) :
    patternDiagMatrix L M F θ p q =
      if p.1 = q.1 ∧ p.2 = q.2 then (F θ (p.1.1 + 1) : ℂ) else 0 := by
  rcases p with ⟨l₁, m₁⟩
  rcases q with ⟨l₂, m₂⟩
  simp only [patternDiagMatrix_def, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hl : l₁ = l₂ <;> by_cases hm : m₁ = m₂ <;> simp [hl, hm]

/-- Symmetry $\mathbf{F}_{\mathrm{I/S}}(\theta)^T = \mathbf{F}_{\mathrm{I/S}}(\theta)$ of the
Kronecker-diagonal antenna pattern matrix. -/
theorem patternDiagMatrix_transpose (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    (patternDiagMatrix L M F θ)ᵀ = patternDiagMatrix L M F θ := by
  ext ⟨l₁, m₁⟩ ⟨l₂, m₂⟩
  simp only [Matrix.transpose_apply, patternDiagMatrix_apply]
  by_cases hl : l₁ = l₂ <;> by_cases hm : m₁ = m₂ <;> simp [hl, hm, eq_comm]

/-- Stacked multi-sector receive steering vector
$\mathbf{a}(\theta) = [\mathbf{a}_1(\theta)^T, \dots, \mathbf{a}_L(\theta)^T]^T \in
\mathbb{C}^{L M_{\mathrm{S}}}$ indexed by `Fin L × Fin M_S`. -/
noncomputable def rxSteeringStack (L M_S : ℕ) (θ : ℝ) : Fin L × Fin M_S → ℂ :=
  fun p ↦ rxSteeringSector L M_S (p.1.1 + 1) θ p.2

/-- Definitional expansion of `rxSteeringStack`. -/
theorem rxSteeringStack_def (L M_S : ℕ) (θ : ℝ) :
    rxSteeringStack L M_S θ = fun p ↦ rxSteeringSector L M_S (p.1.1 + 1) θ p.2 :=
  rfl

/-- Entrywise evaluation of `rxSteeringStack`. -/
@[simp] theorem rxSteeringStack_apply (L M_S : ℕ) (θ : ℝ) (p : Fin L × Fin M_S) :
    rxSteeringStack L M_S θ p = rxSteeringSector L M_S (p.1.1 + 1) θ p.2 :=
  rfl

/-- Action of $\mathbf{F}_{\mathrm{S}}(\theta)$ on the stacked receive steering vector
$\mathbf{a}(\theta)$:
$[\mathbf{F}_{\mathrm{S}}(\theta) \mathbf{a}(\theta)]_{(l, m)} =
[\mathbf{a}^{\mathrm{p}}_{l+1}(\theta)]_m$. -/
theorem patternDiagMatrix_mulVec_rxSteeringStack (L M_S : ℕ) (F_S : ℝ → ℕ → ℝ) (θ : ℝ)
    (p : Fin L × Fin M_S) :
    (patternDiagMatrix L M_S F_S θ).mulVec (rxSteeringStack L M_S θ) p =
      patternWeightedRxSector L M_S (p.1.1 + 1) F_S θ p.2 := by
  rcases p with ⟨l, m⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [patternDiagMatrix_apply, rxSteeringStack_apply, patternWeightedRxSector_def]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm'.symm]
    · intro hm_mem
      exact absurd (Finset.mem_univ m) hm_mem
  · intro l' _ hl'
    exact Finset.sum_eq_zero fun m' _ ↦ by simp [hl'.symm]
  · intro hl_mem
    exact absurd (Finset.mem_univ l) hl_mem

/-- Stacked multi-sector transmit steering vector
$\mathbf{b}(\theta) = [\mathbf{b}_1(\theta)^T, \dots, \mathbf{b}_L(\theta)^T]^T \in
\mathbb{C}^{L M_{\mathrm{I}}}$ indexed by `Fin L × Fin M_I`. -/
noncomputable def txSteeringStack (L M_I : ℕ) (θ : ℝ) : Fin L × Fin M_I → ℂ :=
  fun p ↦ txSteeringSector L M_I (p.1.1 + 1) θ p.2

/-- Definitional expansion of `txSteeringStack`. -/
theorem txSteeringStack_def (L M_I : ℕ) (θ : ℝ) :
    txSteeringStack L M_I θ = fun p ↦ txSteeringSector L M_I (p.1.1 + 1) θ p.2 :=
  rfl

/-- Entrywise evaluation of `txSteeringStack`. -/
@[simp] theorem txSteeringStack_apply (L M_I : ℕ) (θ : ℝ) (p : Fin L × Fin M_I) :
    txSteeringStack L M_I θ p = txSteeringSector L M_I (p.1.1 + 1) θ p.2 :=
  rfl

/-- Action of $\mathbf{F}_{\mathrm{I}}(\theta)$ on the conjugated stacked transmit steering
vector $\mathbf{b}(\theta)^*$:
$[\mathbf{F}_{\mathrm{I}}(\theta) \mathbf{b}(\theta)^*]_{(l, m)} =
\overline{[\mathbf{b}^{\mathrm{p}}_{l+1}(\theta)]_m}$. -/
theorem patternDiagMatrix_mulVec_txSteeringStack (L M_I : ℕ) (F_I : ℝ → ℕ → ℝ) (θ : ℝ)
    (p : Fin L × Fin M_I) :
    (patternDiagMatrix L M_I F_I θ).mulVec (star (txSteeringStack L M_I θ)) p =
      star (patternWeightedTxSector L M_I (p.1.1 + 1) F_I θ p.2) := by
  rcases p with ⟨l, m⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [patternDiagMatrix_apply, Pi.star_apply, txSteeringStack_apply,
    patternWeightedTxSector_def, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single m]
    · simp [mul_comm]
    · intro m' _ hm'
      simp [hm'.symm]
    · intro hm_mem
      exact absurd (Finset.mem_univ m) hm_mem
  · intro l' _ hl'
    exact Finset.sum_eq_zero fun m' _ ↦ by simp [hl'.symm]
  · intro hl_mem
    exact absurd (Finset.mem_univ l) hl_mem

/-- Stacked multi-sector radiated signal codebook matrix
$\mathbf{X} = [\mathbf{X}_1^T, \dots, \mathbf{X}_L^T]^T \in \mathbb{C}^{L M_{\mathrm{I}} \times Q}$
indexed by `(Fin L × Fin M_I) × Fin Q`. -/
def codebookMatrix (L M_I Q : ℕ) (X : ℕ → ℕ → Fin M_I → ℂ) :
    Matrix (Fin L × Fin M_I) (Fin Q) ℂ :=
  Matrix.of fun (p : Fin L × Fin M_I) (q : Fin Q) ↦ X (p.1.1 + 1) q p.2

/-- Definitional expansion of `codebookMatrix`. -/
theorem codebookMatrix_def (L M_I Q : ℕ) (X : ℕ → ℕ → Fin M_I → ℂ) :
    codebookMatrix L M_I Q X =
      Matrix.of fun (p : Fin L × Fin M_I) (q : Fin Q) ↦ X (p.1.1 + 1) q p.2 :=
  rfl

/-- Entrywise evaluation of `codebookMatrix`. -/
@[simp] theorem codebookMatrix_apply (L M_I Q : ℕ) (X : ℕ → ℕ → Fin M_I → ℂ)
    (p : Fin L × Fin M_I) (q : Fin Q) :
    codebookMatrix L M_I Q X p q = X (p.1.1 + 1) q p.2 :=
  rfl

/-- Unit-path-loss echoed signal matrix
$\mathbf{U}(\theta) = \mathbf{F}_{\mathrm{S}}(\theta) \mathbf{a}(\theta) \mathbf{b}(\theta)^H
\mathbf{F}_{\mathrm{I}}(\theta)^T \mathbf{X} \in \mathbb{C}^{L M_{\mathrm{S}} \times Q}$. -/
noncomputable def unitEchoMeanMatrix (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) : Matrix (Fin L × Fin M_S) (Fin Q) ℂ :=
  (Matrix.of (fun p (_ : Fin 1) ↦
      (patternDiagMatrix L M_S F_S θ).mulVec (rxSteeringStack L M_S θ) p) *
    (Matrix.of (fun r (_ : Fin 1) ↦ txSteeringStack L M_I θ r))ᴴ) *
    (patternDiagMatrix L M_I F_I θ)ᵀ *
    codebookMatrix L M_I Q X

/-- Definitional expansion of `unitEchoMeanMatrix`. -/
theorem unitEchoMeanMatrix_def (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) :
    unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ =
      (Matrix.of (fun p (_ : Fin 1) ↦
          (patternDiagMatrix L M_S F_S θ).mulVec (rxSteeringStack L M_S θ) p) *
        (Matrix.of (fun r (_ : Fin 1) ↦ txSteeringStack L M_I θ r))ᴴ) *
        (patternDiagMatrix L M_I F_I θ)ᵀ *
        codebookMatrix L M_I Q X :=
  rfl

private theorem sum_Icc_eq_sum_fin_succ {α : Type*} [AddCommMonoid α] (L : ℕ) (g : ℕ → α) :
    (∑ l ∈ Finset.Icc 1 L, g l) = ∑ l : Fin L, g (l.1 + 1) := by
  refine (Finset.sum_bij (fun (l : Fin L) _ ↦ l.1 + 1)
    (fun l _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, l.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun n hn ↦ let ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; ⟨⟨n - 1, by omega⟩, Finset.mem_univ _,
      by dsimp; omega⟩)
    (fun _ _ ↦ rfl)).symm

/-- Entrywise equivalence between the stacked matrix product `unitEchoMeanMatrix`
($\mathbf{U}(\theta) = \mathbf{F}_{\mathrm{S}}(\theta) \mathbf{a}(\theta) \mathbf{b}(\theta)^H
\mathbf{F}_{\mathrm{I}}(\theta)^T \mathbf{X}$) and the sector-summed entry `echoSignalMeanEntry`. -/
theorem unitEchoMeanMatrix_apply (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : Fin L × Fin M_S) (q : Fin Q) :
    unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ p q =
      echoSignalMeanEntry L M_S M_I F_S F_I X θ (p.1.1 + 1) p.2 q := by
  rw [unitEchoMeanMatrix_def, echoSignalMeanEntry_def]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [patternDiagMatrix_mulVec_rxSteeringStack,
    sum_Icc_eq_sum_fin_succ L (fun l' ↦
      ∑ m' : Fin M_I, star (patternWeightedTxSector L M_I l' F_I θ m') * X l' q m')]
  have h_prod :
      (∑ x : Fin L, ∑ y : Fin M_I,
        star (patternWeightedTxSector L M_I (x.1 + 1) F_I θ y) * X (x.1 + 1) q y) =
      ∑ r : Fin L × Fin M_I,
        star (patternWeightedTxSector L M_I (r.1.1 + 1) F_I θ r.2) * X (r.1.1 + 1) q r.2 := by
    rw [Fintype.sum_prod_type]
  rw [h_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h_in :
      (∑ x : Fin L × Fin M_I,
        patternWeightedRxSector L M_S (p.1.1 + 1) F_S θ p.2 *
          star (txSteeringStack L M_I θ x) *
          patternDiagMatrix L M_I F_I θ r x) =
      patternWeightedRxSector L M_S (p.1.1 + 1) F_S θ p.2 *
        star (patternWeightedTxSector L M_I (r.1.1 + 1) F_I θ r.2) := by
    rw [Finset.sum_eq_single r]
    · simp [patternWeightedTxSector_def, star_mul, Complex.conj_ofReal]
      ring
    · intro x _ hxr
      have hnot : ¬ (r.1 = x.1 ∧ r.2 = x.2) := fun ⟨h1, h2⟩ ↦
        hxr (Prod.ext h1.symm h2.symm)
      simp [patternDiagMatrix_apply, hnot]
    · intro hr_mem
      exact absurd (Finset.mem_univ r) hr_mem
  rw [h_in, codebookMatrix_apply]
  ring

/-- Kronecker vectorization identity $\boldsymbol{\mu}(\theta) = \mathrm{vec}\{\mathbf{U}(\theta)\}
= (\mathbf{X}^T \mathbf{F}_{\mathrm{I}}(\theta) \mathbf{b}(\theta)^*) \otimes
(\mathbf{F}_{\mathrm{S}}(\theta) \mathbf{a}(\theta))$ linking `unitEchoMeanMatrix` to both
the explicit matrix-vector Kronecker product and `vecSignalMeanEntry`. -/
theorem unitEchoMeanMatrix_apply_eq_kronecker (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : Fin L × Fin M_S) (q : Fin Q) :
    unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ p q =
        ((codebookMatrix L M_I Q X)ᵀ.mulVec
          ((patternDiagMatrix L M_I F_I θ).mulVec (star (txSteeringStack L M_I θ))) q) *
          ((patternDiagMatrix L M_S F_S θ).mulVec (rxSteeringStack L M_S θ) p) ∧
      unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ p q =
        vecSignalMeanEntry L M_S M_I F_S F_I X θ q (p.1.1 + 1) p.2 := by
  have h1 : unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ p q =
      echoSignalMeanEntry L M_S M_I F_S F_I X θ (p.1.1 + 1) p.2 q :=
    unitEchoMeanMatrix_apply L M_S M_I Q F_S F_I X θ p q
  have h2 : echoSignalMeanEntry L M_S M_I F_S F_I X θ (p.1.1 + 1) p.2 q =
      vecSignalMeanEntry L M_S M_I F_S F_I X θ q (p.1.1 + 1) p.2 :=
    (vecSignalMeanEntry_eq_echoSignalMeanEntry L M_S M_I F_S F_I X θ q (p.1.1 + 1) p.2).symm
  refine ⟨?_, h1.trans h2⟩
  rw [h1, h2, vecSignalMeanEntry_def, patternDiagMatrix_mulVec_rxSteeringStack]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sum_Icc_eq_sum_fin_succ L (fun l' ↦
      ∑ m' : Fin M_I, X l' q m' * star (patternWeightedTxSector L M_I l' F_I θ m'))]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.transpose_apply, codebookMatrix_apply, patternDiagMatrix_mulVec_txSteeringStack]

/-- Full matrix Kronecker vectorization identity
$\mathrm{vec}\{\mathbf{U}(\theta)\} = (\mathbf{X}^T \mathbf{F}_{\mathrm{I}}(\theta)
\mathbf{b}(\theta)^*) \otimes (\mathbf{F}_{\mathrm{S}}(\theta) \mathbf{a}(\theta))$ using
`Matrix.kronecker` (`⊗ₖ`). -/
theorem unitEchoMeanMatrix_eq_kronecker (L M_S M_I Q : ℕ) (F_S F_I : ℝ → ℕ → ℝ)
    (X : ℕ → ℕ → Fin M_I → ℂ) (θ : ℝ) (p : Fin L × Fin M_S) (q : Fin Q) :
    unitEchoMeanMatrix L M_S M_I Q F_S F_I X θ p q =
      (Matrix.of (fun (q' : Fin Q) (_ : Fin 1) ↦
          (codebookMatrix L M_I Q X)ᵀ.mulVec
            ((patternDiagMatrix L M_I F_I θ).mulVec (star (txSteeringStack L M_I θ))) q') ⊗ₖ
        Matrix.of (fun (p' : Fin L × Fin M_S) (_ : Fin 1) ↦
          (patternDiagMatrix L M_S F_S θ).mulVec (rxSteeringStack L M_S θ) p'))
        (q, p) (0, 0) := by
  rw [Matrix.kronecker_apply, Matrix.of_apply, Matrix.of_apply]
  exact (unitEchoMeanMatrix_apply_eq_kronecker L M_S M_I Q F_S F_I X θ p q).1

/-! ### Section III.A & III.B: Fundamental CRB Components $e(\theta)$ and $r^2(\theta)$ -/

/-- Exact probing power on the target
$e(\theta) = P^{\mathrm{tr}} \left\|\sum_{l=1}^L F(\theta, l) \mathbf{b}_l(\theta)\right\|^2$
under the periodic DFT radiation codebook. -/
noncomputable def probingPowerExact (P_tr : ℝ) (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  P_tr * ∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L, patternWeightedTxSector L M l F θ m‖ ^ 2

/-- Definitional expansion of `probingPowerExact`. -/
theorem probingPowerExact_def (P_tr : ℝ) (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerExact P_tr L M F θ =
      P_tr * ∑ m : Fin M, ‖∑ l ∈ Finset.Icc 1 L, patternWeightedTxSector L M l F θ m‖ ^ 2 := rfl

/-- The exact probing power `probingPowerExact` is non-negative for $P^{\mathrm{tr}} \ge 0$. -/
theorem probingPowerExact_nonneg (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (F : ℝ → ℕ → ℝ) (θ : ℝ) : 0 ≤ probingPowerExact P_tr L M F θ := by
  unfold probingPowerExact; exact mul_nonneg hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Diagonal (asymptotic large-$M$) probing power on the target
$P^{\mathrm{tr}} \sum_{l=1}^L F(\theta, l)^2 \|\mathbf{b}_l(\theta)\|^2$ obtained when
cross-sector steering inner products vanish. -/
noncomputable def probingPowerDiag (P_tr : ℝ) (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  P_tr * ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2 * ∑ m : Fin M, ‖txSteeringSector L M l θ m‖ ^ 2

/-- Definitional expansion of `probingPowerDiag`. -/
theorem probingPowerDiag_def (P_tr : ℝ) (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerDiag P_tr L M F θ =
      P_tr * ∑ l ∈ Finset.Icc 1 L,
        (F θ l) ^ 2 * ∑ m : Fin M, ‖txSteeringSector L M l θ m‖ ^ 2 := rfl

/-- Closed-form evaluation of `probingPowerDiag`: since every steering vector entry has unit
modulus, $P^{\mathrm{tr}} \sum_{l=1}^L F(\theta, l)^2 \|\mathbf{b}_l(\theta)\|^2 =
P^{\mathrm{tr}} M \sum_{l=1}^L F(\theta, l)^2$. -/
theorem probingPowerDiag_eq (P_tr : ℝ) (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    probingPowerDiag P_tr L M F θ = P_tr * (M : ℝ) * ∑ l ∈ Finset.Icc 1 L, (F θ l) ^ 2 := by
  unfold probingPowerDiag
  simp only [norm_txSteeringSector, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul]; ring

/-- The diagonal probing power `probingPowerDiag` is non-negative for $P^{\mathrm{tr}} \ge 0$. -/
theorem probingPowerDiag_nonneg (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M : ℕ)
    (F : ℝ → ℕ → ℝ) (θ : ℝ) : 0 ≤ probingPowerDiag P_tr L M F θ := by
  rw [probingPowerDiag_eq]
  exact mul_nonneg (mul_nonneg hP (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact squared rate of target angle
$r^2(\theta) = \|\dot{\mathbf{a}}^{\mathrm{p}}(\theta)\|^2 =
\sum_{l=1}^L \sum_{m=0}^{M-1} \left\|\frac{\partial (F(\theta, l) [\mathbf{a}_l(\theta)]_m)}
{\partial \theta}\right\|^2$. -/
noncomputable def angleRateSqExact (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
    ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2

/-- Definitional expansion of `angleRateSqExact`. -/
theorem angleRateSqExact_def (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    angleRateSqExact L M F θ =
      ∑ l ∈ Finset.Icc 1 L, ∑ m : Fin M,
        ‖deriv (fun t ↦ patternWeightedRxSector L M l F t m) θ‖ ^ 2 := rfl

/-- The squared rate of target angle `angleRateSqExact` is always non-negative. -/
theorem angleRateSqExact_nonneg (L M : ℕ) (F : ℝ → ℕ → ℝ) (θ : ℝ) :
    0 ≤ angleRateSqExact L M F θ := by
  unfold angleRateSqExact
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Papers.arxiv_2406_15945
