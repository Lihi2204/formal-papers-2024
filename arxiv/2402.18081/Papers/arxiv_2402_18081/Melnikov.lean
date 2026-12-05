module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres,
   "Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem",
   arXiv:2402.18081, https://arxiv.org/abs/2402.18081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, symmetries, normal-form equations, and theorems formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.ODE.Periodic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Subharmonic Melnikov Theory, Symplectic Monodromy Spectra, and the Bicircular Problem

Formalization of the continuation and linear stability machinery around the Earth-Moon triangular
points in the Hill restricted 4-body problem (HR4BP) and its comparison with the bicircular
restricted 4-body problem (BCP):

1. **Second-order HR4BP Melnikov perturbation and energy principle**: the $O(m^2)$ perturbation
   tensors (`melnikovMatrixP`, `melnikovTidalMatrix`, `melnikovForcingH2`,
   `melnikovPerturbationG2`), the subharmonic Melnikov integral `hr4bpMelnikov` on $2\pi$-periodic
   orbits, its $\pi$-periodicity in initial epoch $\tau_0$, phase-shift covariance, $\pi$-symmetry
   and $\pi/2$-antiperiodicity along $2\pi$-periodic orbits, reduction of the full $\mathbf{g}_2$
   work integral to `hr4bpMelnikov`, a closed-form collision-free benchmark with four evenly spaced
   zeros, and the Hamiltonian and rotating-frame energy principles (`energy_principle_periodic`,
   `energy_change_eq_zero_of_periodic`, `hasDerivAt_mechanicalEnergy`).
2. **Symplectic stroboscopic monodromy and $2 \times 2$ spectral dichotomy**: symplecticity of the
   coordinate monodromy matrix `stroboscopicMonodromyMatrix` of a jointly $C^2$ time-dependent
   Hamiltonian flow on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, Krein reciprocal and
   conjugate eigenvalue quartets (`stroboscopicMonodromyMatrix_eigenvalue_quartet`), the Fredholm
   bifurcation criterion via `TauCeti.twistedLinearOperator`, and the exhaustive elliptic /
   hyperbolic / parabolic spectral trichotomy (`symplectic_finOne_eigenvalue_trichotomy`) for
   $2 \times 2$ real symplectic blocks, including the negative hyperbolic regime
   $\mathrm{tr}(M) < -2$ governing period-doubling and DE $L_4$.
3. **Bicircular restricted 4-body problem (BCP) comparison**: primary and solar positions
   (`bcpEarthPos`, `bcpMoonPos`, `bcpSunPos`), collision-free domain (`IsBCPCollisionFree`), the
   full and $\varepsilon$-continuation BCP Hamiltonians (`bcpHamiltonian`,
   `bcpContinuationHamiltonian`), endpoint specializations at $\varepsilon = 0$ and
   $\varepsilon = 1$, canonical equivalence with the standard CR3BP primary convention via the
   $180^\circ$ planar phase-space involution (`planarHalfTurnEquiv`, `bcp_rotated_cr3bp_equiv`), and
   $(2\pi / \omega_S)$-periodicity in time (`bcpHamiltonian_add_period`).

## Main declarations

- `Papers.arxiv_2402_18081.melnikovMatrixP`, `Papers.arxiv_2402_18081.melnikovMatrixP_isSymm`,
  `Papers.arxiv_2402_18081.melnikovForcingH2`, `Papers.arxiv_2402_18081.melnikovPerturbationG2`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov`
- `Papers.arxiv_2402_18081.melnikovForcingH2_add_pi`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_add_pi_time`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_add_phase`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_add_pi_phase`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_add_pi_div_two_of_planar`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_add_pi_div_two`,
  `Papers.arxiv_2402_18081.integral_inner_melnikovPerturbationG2_eq_hr4bpMelnikov`,
  `Papers.arxiv_2402_18081.hr4bpMelnikov_perpendicularBisectorCircle`
- `Papers.arxiv_2402_18081.hasDerivAt_mechanicalEnergy`,
  `Papers.arxiv_2402_18081.energy_principle_periodic`,
  `Papers.arxiv_2402_18081.energy_change_eq_zero_of_periodic`,
  `Papers.arxiv_2402_18081.net_work_eq_zero_of_periodic_perturbed`
- `Papers.arxiv_2402_18081.phaseCoordEquiv`, `Papers.arxiv_2402_18081.phaseSpaceMatrix`,
  `Papers.arxiv_2402_18081.stroboscopicMonodromyMatrix`,
  `Papers.arxiv_2402_18081.isSymplecticMatrix_stroboscopicMonodromyMatrix`,
  `Papers.arxiv_2402_18081.stroboscopicMonodromyMatrix_eigenvalue_quartet`,
  `Papers.arxiv_2402_18081.bijective_twistedLinearOperator_iff_not_isRoot_monodromy`,
  `Papers.arxiv_2402_18081.symplectic_finOne_eigenvalue_trichotomy`
- `Papers.arxiv_2402_18081.bcpEarthPos`, `Papers.arxiv_2402_18081.bcpMoonPos`,
  `Papers.arxiv_2402_18081.bcpSunPos`, `Papers.arxiv_2402_18081.IsBCPCollisionFree`,
  `Papers.arxiv_2402_18081.bcpRotatedCR3BPHamiltonian`,
  `Papers.arxiv_2402_18081.bcpPerturbation`,
  `Papers.arxiv_2402_18081.gradient_bcpPerturbation_zero`,
  `Papers.arxiv_2402_18081.bcpHamiltonian`,
  `Papers.arxiv_2402_18081.bcpContinuationHamiltonian`,
  `Papers.arxiv_2402_18081.bcpContinuationHamiltonian_zero`,
  `Papers.arxiv_2402_18081.bcpContinuationHamiltonian_one`,
  `Papers.arxiv_2402_18081.bcp_cr3bp_hamiltonian_tendsto`,
  `Papers.arxiv_2402_18081.planarHalfTurnEquiv`,
  `Papers.arxiv_2402_18081.bcp_rotated_cr3bp_equiv`,
  `Papers.arxiv_2402_18081.bcpHamiltonian_add_period`,
  `Papers.arxiv_2402_18081.hr4bp_bcp_period_comparison`

## Source correspondence

Read against `main.tex`:
- `\label{sec:Continuation}` (Section 2.2, lines 211–274): energy principle, $O(m^2)$ perturbation
  equations $\mathbf{g}_2$, $\mathbf{h}_2$, and $[P]$ (lines 218–224), subharmonic Melnikov
  integral $\mathcal{M}(s, \tau_0)$ (line 228), $\pi$-periodicity and phase-shift pairing of its
  four evenly spaced zeros (line 230), and symplectic monodromy eigenvalue structure of the
  $\pi$-stroboscopic map (line 234 and `\label{tab:L4_Stability}`, lines 259–274).
- `\label{sec:BCP}` (Section 5.1, lines 693–726): bicircular restricted 4-body problem Hamiltonian
  $H_{\mathrm{BCP}}$ (lines 699–701, with solar angle $\theta = \omega_S t$, written
  $\omega_S = \omega_S t$ in line 701), continuation family
  $H_{\mathrm{BCP}}^\varepsilon = H_{\mathrm{CR3BP}} + \varepsilon \widehat{H}_{\mathrm{BCP}}$
  (lines 705–707), barycentric solar tidal cancellation verifying the indirect-term sign,
  $180^\circ$ planar rotation relating the BCP and HR4BP primary conventions (line 701), and
  comparison of the $(2\pi / \omega_S)$ BCP period with the $\pi$ HR4BP period (line 725).

## Formalization Notes
None.
-/

@[expose] public section

open Function Matrix MeasureTheory Polynomial TauCeti intervalIntegral
open scoped Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2402_18081

/-! ### 1. Second-Order HR4BP Melnikov Perturbation and Energy Principle -/

section MelnikovPerturbation

/-- Unit angular-velocity vector $\boldsymbol{\Omega} = (0, 0, 1)$ of the rotating frame. -/
noncomputable def melnikovOmega : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 1]
/-- Defining equality for `melnikovOmega`. -/
theorem melnikovOmega_def : melnikovOmega = !₂[(0 : ℝ), 0, 1] := rfl
@[simp, grind =] theorem melnikovOmega_zero : melnikovOmega 0 = 0 := rfl
@[simp, grind =] theorem melnikovOmega_one : melnikovOmega 1 = 0 := rfl
@[simp, grind =] theorem melnikovOmega_two : melnikovOmega 2 = 1 := rfl

/-- The Coriolis cross product $\boldsymbol{\Omega} \times \mathbf{v}$ is orthogonal to
$\mathbf{v}$. -/
@[simp, grind =] theorem inner_melnikovOmega_cross_self (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ v.ofLp), v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [cross_apply, melnikovOmega]; ring

/-- Solar tidal $3 \times 3$ matrix appearing in the second-order HR4BP forcing $\mathbf{h}_2$. -/
noncomputable def melnikovTidalMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
    ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, -(2 / 3 : ℝ)]]
/-- Defining equality for `melnikovTidalMatrix`. -/
theorem melnikovTidalMatrix_def (α : ℝ) :
    melnikovTidalMatrix α = Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
      ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, -(2 / 3 : ℝ)]] := rfl
/-- The solar tidal matrix `melnikovTidalMatrix α` is symmetric for every phase `α`. -/
theorem melnikovTidalMatrix_isSymm (α : ℝ) : (melnikovTidalMatrix α).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [melnikovTidalMatrix]
@[simp, grind =] theorem melnikovTidalMatrix_transpose (α : ℝ) :
    (melnikovTidalMatrix α)ᵀ = melnikovTidalMatrix α := melnikovTidalMatrix_isSymm α
@[simp, grind =] theorem melnikovTidalMatrix_add_pi (α : ℝ) :
    melnikovTidalMatrix (α + Real.pi) = melnikovTidalMatrix α := by
  have h2 : 2 * (α + Real.pi) = 2 * α + 2 * Real.pi := by ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [melnikovTidalMatrix, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Second-harmonic Hill variation vector $(-8 \cos 2\alpha, 11 \sin 2\alpha, 0)$. -/
noncomputable def melnikovHarmonicVec (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0]
/-- Defining equality for `melnikovHarmonicVec`. -/
theorem melnikovHarmonicVec_def (α : ℝ) :
    melnikovHarmonicVec α = !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0] := rfl
@[simp, grind =] theorem melnikovHarmonicVec_add_pi (α : ℝ) :
    melnikovHarmonicVec (α + Real.pi) = melnikovHarmonicVec α := by
  have h2 : 2 * (α + Real.pi) = 2 * α + 2 * Real.pi := by ring
  ext i; fin_cases i <;> simp [melnikovHarmonicVec, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
@[simp, grind =] theorem melnikovHarmonicVec_add_pi_div_two (α : ℝ) :
    melnikovHarmonicVec (α + Real.pi / 2) = -melnikovHarmonicVec α := by
  have h2 : 2 * (α + Real.pi / 2) = 2 * α + Real.pi := by ring
  ext i; fin_cases i <;> simp [melnikovHarmonicVec, h2, Real.cos_add_pi, Real.sin_add_pi]

/-- Coupling matrix $[P] = \left(\frac{1-\mu}{\|\mathbf{r}_E\|^3} -
\frac{\mu}{\|\mathbf{r}_M\|^3}\right) I_3 - \frac{3}{\|\mathbf{r}_E\|^5} \mathbf{r}_E
\mathbf{r}_E^{\mathsf{T}} + \frac{3}{\|\mathbf{r}_M\|^5} \mathbf{r}_M \mathbf{r}_M^{\mathsf{T}}$
in the second-order HR4BP Melnikov forcing. -/
noncomputable def melnikovMatrixP (μ : ℝ) (rE rM : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 - μ) / ‖rE‖ ^ 3 - μ / ‖rM‖ ^ 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (3 / ‖rE‖ ^ 5) • Matrix.vecMulVec rE.ofLp rE.ofLp +
    (3 / ‖rM‖ ^ 5) • Matrix.vecMulVec rM.ofLp rM.ofLp
/-- Defining equality for `melnikovMatrixP`. -/
theorem melnikovMatrixP_def (μ : ℝ) (rE rM : EuclideanSpace ℝ (Fin 3)) :
    melnikovMatrixP μ rE rM = ((1 - μ) / ‖rE‖ ^ 3 - μ / ‖rM‖ ^ 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (3 / ‖rE‖ ^ 5) • Matrix.vecMulVec rE.ofLp rE.ofLp +
      (3 / ‖rM‖ ^ 5) • Matrix.vecMulVec rM.ofLp rM.ofLp := rfl
/-- Symmetry $[P]^{\mathsf{T}} = [P]$ of `melnikovMatrixP`. -/
theorem melnikovMatrixP_isSymm (μ : ℝ) (rE rM : EuclideanSpace ℝ (Fin 3)) :
    (melnikovMatrixP μ rE rM).IsSymm := by
  ext i j; simp [melnikovMatrixP, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
@[simp, grind =] theorem melnikovMatrixP_transpose (μ : ℝ) (rE rM : EuclideanSpace ℝ (Fin 3)) :
    (melnikovMatrixP μ rE rM)ᵀ = melnikovMatrixP μ rE rM := melnikovMatrixP_isSymm μ rE rM

/-- Trace of `melnikovMatrixP μ rE rM` away from Earth and Moon collisions. -/
theorem melnikovMatrixP_trace (μ : ℝ) {rE rM : EuclideanSpace ℝ (Fin 3)}
    (hrE : rE ≠ 0) (hrM : rM ≠ 0) :
    (melnikovMatrixP μ rE rM).trace =
      3 * ((1 - μ) / ‖rE‖ ^ 3 - μ / ‖rM‖ ^ 3) - 3 / ‖rE‖ ^ 3 + 3 / ‖rM‖ ^ 3 := by
  have hnE : ‖rE‖ ≠ 0 := norm_ne_zero_iff.mpr hrE
  have hnM : ‖rM‖ ≠ 0 := norm_ne_zero_iff.mpr hrM
  have hsqE : rE 0 ^ 2 + rE 1 ^ 2 + rE 2 ^ 2 = ‖rE‖ ^ 2 := by
    simpa [Fin.sum_univ_three] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) rE).symm
  have hsqM : rM 0 ^ 2 + rM 1 ^ 2 + rM 2 ^ 2 = ‖rM‖ ^ 2 := by
    simpa [Fin.sum_univ_three] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) rM).symm
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [melnikovMatrixP, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, ↓reduceIte]
  field_simp; linear_combination -3 * ‖rM‖ ^ 5 * hsqE + 3 * ‖rE‖ ^ 5 * hsqM

/-- Explicit time-periodic forcing vector $\mathbf{h}_2(\mathbf{X}, \alpha)$ in the $O(m^2)$
expansion of the HR4BP equations of motion about $m = 0$. -/
noncomputable def melnikovForcingH2 (μ : ℝ) (r rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -(3 / 2 : ℝ) • Matrix.toEuclideanLin (melnikovTidalMatrix α) r -
    ((1 / 8 : ℝ) * (1 - μ) * μ) •
      Matrix.toEuclideanLin (melnikovMatrixP μ rE rM) (melnikovHarmonicVec α)
/-- Defining equality for `melnikovForcingH2`. -/
theorem melnikovForcingH2_def (μ : ℝ) (r rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovForcingH2 μ r rE rM α = -(3 / 2 : ℝ) • Matrix.toEuclideanLin (melnikovTidalMatrix α) r -
      ((1 / 8 : ℝ) * (1 - μ) * μ) •
        Matrix.toEuclideanLin (melnikovMatrixP μ rE rM) (melnikovHarmonicVec α) := rfl
/-- $\pi$-periodicity of `melnikovForcingH2` in the solar phase angle `α`. -/
@[simp, grind =] theorem melnikovForcingH2_add_pi (μ : ℝ)
    (r rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovForcingH2 μ r rE rM (α + Real.pi) = melnikovForcingH2 μ r rE rM α := by
  simp [melnikovForcingH2]
@[simp, grind =] theorem melnikovForcingH2_add_two_pi (μ : ℝ)
    (r rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovForcingH2 μ r rE rM (α + 2 * Real.pi) = melnikovForcingH2 μ r rE rM α := by
  rw [show α + 2 * Real.pi = (α + Real.pi) + Real.pi by ring,
    melnikovForcingH2_add_pi, melnikovForcingH2_add_pi]

/-- Under a quarter-period shift $\alpha \mapsto \alpha + \pi / 2$, all $\cos(2\alpha)$ and
$\sin(2\alpha)$ harmonics in `melnikovForcingH2` reverse sign, leaving $(0, 0, 2 z)$. -/
theorem melnikovForcingH2_add_pi_div_two (μ : ℝ) (r rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovForcingH2 μ r rE rM (α + Real.pi / 2) + melnikovForcingH2 μ r rE rM α =
      !₂[0, 0, 2 * r 2] := by
  have h2 : 2 * (α + Real.pi / 2) = 2 * α + Real.pi := by ring
  have hharm :
      Matrix.toEuclideanLin (melnikovMatrixP μ rE rM) (melnikovHarmonicVec (α + Real.pi / 2)) =
        -Matrix.toEuclideanLin (melnikovMatrixP μ rE rM) (melnikovHarmonicVec α) := by
    rw [melnikovHarmonicVec_add_pi_div_two, map_neg]
  rw [melnikovForcingH2, melnikovForcingH2, hharm, smul_neg, sub_neg_eq_add]
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, melnikovTidalMatrix, dotProduct,
      Fin.sum_univ_three, h2, Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- On the planar subspace $z = 0$, `melnikovForcingH2` is $\pi/2$-antiperiodic in `α`. -/
theorem melnikovForcingH2_add_pi_div_two_of_planar (μ : ℝ)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r 2 = 0) (rE rM : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovForcingH2 μ r rE rM (α + Real.pi / 2) = -melnikovForcingH2 μ r rE rM α := by
  rw [eq_neg_iff_add_eq_zero, melnikovForcingH2_add_pi_div_two]; ext i; fin_cases i <;> simp [hr]

/-- Full $O(m^2)$ acceleration perturbation $\mathbf{g}_2 = 3 \boldsymbol{\Omega} \times
\mathbf{r}' + \frac{3}{2} \mathbf{f} + \mathbf{h}_2$ in the HR4BP expansion about $m = 0$. -/
noncomputable def melnikovPerturbationG2 (μ : ℝ)
    (f r rE rM r' : EuclideanSpace ℝ (Fin 3)) (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (3 : ℝ) • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ r'.ofLp) +
    (3 / 2 : ℝ) • f + melnikovForcingH2 μ r rE rM α
/-- Defining equality for `melnikovPerturbationG2`. -/
theorem melnikovPerturbationG2_def (μ : ℝ)
    (f r rE rM r' : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovPerturbationG2 μ f r rE rM r' α =
      (3 : ℝ) • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ r'.ofLp) +
        (3 / 2 : ℝ) • f + melnikovForcingH2 μ r rE rM α := rfl
@[simp, grind =] theorem melnikovPerturbationG2_add_pi (μ : ℝ)
    (f r rE rM r' : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    melnikovPerturbationG2 μ f r rE rM r' (α + Real.pi) =
      melnikovPerturbationG2 μ f r rE rM r' α := by simp [melnikovPerturbationG2]

/-- Subharmonic Melnikov function $\mathcal{M}(s, \tau_0) = \int_0^{2\pi} \langle
\mathbf{h}_2(\mathbf{X}(s + \tau), \tau_0 + \tau), \mathbf{r}'(s + \tau) \rangle \, d\tau$. -/
noncomputable def hr4bpMelnikov (μ : ℝ) (r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3))
    (s τ₀ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi),
    ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ
/-- Defining equality for `hr4bpMelnikov`. -/
theorem hr4bpMelnikov_def (μ : ℝ) (r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' s τ₀ = ∫ τ in (0 : ℝ)..(2 * Real.pi),
      ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ := rfl

private lemma continuous_toEuclideanLin_apply {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun t ↦ Matrix.toEuclideanLin (A t) (v t)) := by
  have heq : (fun t ↦ Matrix.toEuclideanLin (A t) (v t)) =
      fun t ↦ WithLp.toLp 2
        (fun i ↦ A t i 0 * v t 0 + A t i 1 * v t 1 + A t i 2 * v t 2) := by
    ext t i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have term : ∀ j : Fin 3, Continuous (fun t ↦ A t i j * v t j) :=
    fun j ↦ ((continuous_apply_apply i j).comp hA).mul ((PiLp.continuous_apply 2 _ j).comp hv)
  exact ((term 0).add (term 1)).add (term 2)

private lemma continuous_melnikovForcingH2_along (μ : ℝ)
    {r rE rM : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ}
    (hr : Continuous r) (hrE : Continuous rE) (hrM : Continuous rM) (hφ : Continuous φ)
    (hE0 : ∀ t, rE t ≠ 0) (hM0 : ∀ t, rM t ≠ 0) :
    Continuous (fun t ↦ melnikovForcingH2 μ (r t) (rE t) (rM t) (φ t)) := by
  have hT : Continuous (fun t ↦ melnikovTidalMatrix (φ t)) :=
    continuous_matrix fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [melnikovTidalMatrix] <;>
      fun_prop
  have hV : Continuous (fun t ↦ melnikovHarmonicVec (φ t)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp [melnikovHarmonicVec] <;> fun_prop)
  have hP : Continuous (fun t ↦ melnikovMatrixP μ (rE t) (rM t)) :=
    continuous_matrix fun i j ↦ by
      dsimp [melnikovMatrixP, Matrix.vecMulVec_apply, Matrix.one_apply]
      have hnE : ∀ t, ‖rE t‖ ^ 3 ≠ 0 := fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hE0 t))
      have hnM : ∀ t, ‖rM t‖ ^ 3 ≠ 0 := fun t ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hM0 t))
      have hnE5 : ∀ t, ‖rE t‖ ^ 5 ≠ 0 := fun t ↦ pow_ne_zero 5 (norm_ne_zero_iff.mpr (hE0 t))
      have hnM5 : ∀ t, ‖rM t‖ ^ 5 ≠ 0 := fun t ↦ pow_ne_zero 5 (norm_ne_zero_iff.mpr (hM0 t))
      have hEi := (PiLp.continuous_apply 2 _ i).comp hrE
      have hEj := (PiLp.continuous_apply 2 _ j).comp hrE
      have hMi := (PiLp.continuous_apply 2 _ i).comp hrM
      have hMj := (PiLp.continuous_apply 2 _ j).comp hrM
      fun_prop (disch := solve | exact hnE _ | exact hnM _ | exact hnE5 _ | exact hnM5 _)
  exact ((continuous_toEuclideanLin_apply hT hr).const_smul (-(3 / 2 : ℝ))).sub
    ((continuous_toEuclideanLin_apply hP hV).const_smul ((1 / 8 : ℝ) * (1 - μ) * μ))

/-- Along any continuous collision-free curve `(r, rE, rM, r')`, the integrand of `hr4bpMelnikov`
is interval-integrable on every compact interval `[a, b]`. -/
theorem intervalIntegrable_hr4bpMelnikov_integrand (μ : ℝ)
    {r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : Continuous r) (hrE : Continuous rE) (hrM : Continuous rM) (hr' : Continuous r')
    (hE0 : ∀ t, rE t ≠ 0) (hM0 : ∀ t, rM t ≠ 0) (s τ₀ a b : ℝ) :
    IntervalIntegrable
      (fun τ ↦ ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ),
        r' (s + τ)⟫_ℝ) volume a b := by
  have hshift : Continuous (fun τ : ℝ ↦ s + τ) := continuous_const.add continuous_id
  exact ((continuous_melnikovForcingH2_along μ (hr.comp hshift) (hrE.comp hshift) (hrM.comp hshift)
    (continuous_const.add continuous_id) (fun τ ↦ hE0 (s + τ)) (fun τ ↦ hM0 (s + τ))).inner
    (hr'.comp hshift)).intervalIntegrable a b

/-- $\pi$-periodicity of `hr4bpMelnikov` in the initial solar epoch $\tau_0$. -/
@[simp, grind =] theorem hr4bpMelnikov_add_pi_time (μ : ℝ)
    (r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' s (τ₀ + Real.pi) = hr4bpMelnikov μ r rE rM r' s τ₀ := by
  unfold hr4bpMelnikov; congr 1; ext τ
  rw [show τ₀ + Real.pi + τ = (τ₀ + τ) + Real.pi by ring, melnikovForcingH2_add_pi]
@[simp, grind =] theorem hr4bpMelnikov_add_two_pi_time (μ : ℝ)
    (r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' s (τ₀ + 2 * Real.pi) = hr4bpMelnikov μ r rE rM r' s τ₀ := by
  rw [show τ₀ + 2 * Real.pi = (τ₀ + Real.pi) + Real.pi by ring,
    hr4bpMelnikov_add_pi_time, hr4bpMelnikov_add_pi_time]

section PeriodicOrbitSymmetries
variable (μ : ℝ) {r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Phase-shift covariance of `hr4bpMelnikov`: along a $2\pi$-periodic unperturbed orbit, advancing
`s` by `δ` is equivalent to shifting the initial epoch `τ₀` by `-δ`. -/
theorem hr4bpMelnikov_add_phase (hr : Periodic r (2 * Real.pi)) (hrE : Periodic rE (2 * Real.pi))
    (hrM : Periodic rM (2 * Real.pi)) (hr' : Periodic r' (2 * Real.pi)) (s δ τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' (s + δ) τ₀ = hr4bpMelnikov μ r rE rM r' s (τ₀ - δ) := by
  let F : ℝ → ℝ := fun u ↦
    ⟪melnikovForcingH2 μ (r (s + u)) (rE (s + u)) (rM (s + u)) (τ₀ - δ + u), r' (s + u)⟫_ℝ
  have hF_per : Periodic F (2 * Real.pi) := fun u ↦ by
    dsimp [F]
    rw [show s + (u + 2 * Real.pi) = (s + u) + 2 * Real.pi by ring,
      show τ₀ - δ + (u + 2 * Real.pi) = (τ₀ - δ + u) + 2 * Real.pi by ring,
      hr (s + u), hrE (s + u), hrM (s + u), hr' (s + u), melnikovForcingH2_add_two_pi]
  have hrew : hr4bpMelnikov μ r rE rM r' (s + δ) τ₀ = ∫ τ in (0 : ℝ)..(2 * Real.pi), F (δ + τ) := by
    unfold hr4bpMelnikov; congr 1; ext τ; dsimp [F]
    rw [show s + δ + τ = s + (δ + τ) by ring, show τ₀ - δ + (δ + τ) = τ₀ + τ by ring]
  rw [hrew, integral_comp_add_left F δ, add_zero, hF_per.intervalIntegral_add_eq δ 0, zero_add]; rfl

/-- Half-period phase invariance: opposite points $s$ and $s + \pi$ along a $2\pi$-periodic orbit
have identical Melnikov values. -/
theorem hr4bpMelnikov_add_pi_phase (hr : Periodic r (2 * Real.pi)) (hrE : Periodic rE (2 * Real.pi))
    (hrM : Periodic rM (2 * Real.pi)) (hr' : Periodic r' (2 * Real.pi)) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' (s + Real.pi) τ₀ = hr4bpMelnikov μ r rE rM r' s τ₀ := by
  rw [hr4bpMelnikov_add_phase μ hr hrE hrM hr',
    ← hr4bpMelnikov_add_pi_time μ r rE rM r' s (τ₀ - Real.pi), sub_add_cancel]

/-- Zeros of `hr4bpMelnikov` along a $2\pi$-periodic orbit occur in $\pi$-spaced opposite pairs. -/
theorem hr4bpMelnikov_eq_zero_add_pi_iff (hr : Periodic r (2 * Real.pi))
    (hrE : Periodic rE (2 * Real.pi)) (hrM : Periodic rM (2 * Real.pi))
    (hr' : Periodic r' (2 * Real.pi)) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' (s + Real.pi) τ₀ = 0 ↔ hr4bpMelnikov μ r rE rM r' s τ₀ = 0 := by
  rw [hr4bpMelnikov_add_pi_phase μ hr hrE hrM hr']

/-- Quarter-period antiperiodicity of `hr4bpMelnikov` along any planar $2\pi$-periodic orbit:
shifting $s$ by $\pi / 2$ negates $\mathcal{M}(s, \tau_0)$. -/
theorem hr4bpMelnikov_add_pi_div_two_of_planar (hr : Periodic r (2 * Real.pi))
    (hrE : Periodic rE (2 * Real.pi)) (hrM : Periodic rM (2 * Real.pi))
    (hr' : Periodic r' (2 * Real.pi)) (hplanar : ∀ t, r t 2 = 0) (s τ₀ : ℝ) :
    hr4bpMelnikov μ r rE rM r' (s + Real.pi / 2) τ₀ = -hr4bpMelnikov μ r rE rM r' s τ₀ := by
  rw [hr4bpMelnikov_add_phase μ hr hrE hrM hr' s (Real.pi / 2) τ₀,
    ← hr4bpMelnikov_add_pi_time μ r rE rM r' s (τ₀ - Real.pi / 2),
    show τ₀ - Real.pi / 2 + Real.pi = τ₀ + Real.pi / 2 by ring]
  unfold hr4bpMelnikov; rw [← intervalIntegral.integral_neg]; congr 1; ext τ
  rw [show τ₀ + Real.pi / 2 + τ = (τ₀ + τ) + Real.pi / 2 by ring,
    melnikovForcingH2_add_pi_div_two_of_planar μ (hplanar (s + τ)), inner_neg_left]

/-- Quarter-period antiperiodicity of `hr4bpMelnikov` along any spatial $2\pi$-periodic $C^1$ orbit:
the vertical secular residual $(0, 0, 2 z) \cdot \mathbf{r}' = \frac{d}{d\tau}(z^2)$ integrates to
zero over $[0, 2\pi]$. -/
theorem hr4bpMelnikov_add_pi_div_two (hr : Periodic r (2 * Real.pi))
    (hrE : Periodic rE (2 * Real.pi)) (hrM : Periodic rM (2 * Real.pi))
    (hr' : Periodic r' (2 * Real.pi)) (hderiv : ∀ t, HasDerivAt r (r' t) t)
    (hcont' : Continuous r') {s τ₀ : ℝ}
    (hint : IntervalIntegrable
      (fun τ ↦ ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ),
        r' (s + τ)⟫_ℝ) volume 0 (2 * Real.pi)) :
    hr4bpMelnikov μ r rE rM r' (s + Real.pi / 2) τ₀ = -hr4bpMelnikov μ r rE rM r' s τ₀ := by
  rw [hr4bpMelnikov_add_phase μ hr hrE hrM hr' s (Real.pi / 2) τ₀,
    ← hr4bpMelnikov_add_pi_time μ r rE rM r' s (τ₀ - Real.pi / 2),
    show τ₀ - Real.pi / 2 + Real.pi = τ₀ + Real.pi / 2 by ring]
  have hcont_r : Continuous r :=
    (show Differentiable ℝ r from fun t ↦ (hderiv t).differentiableAt).continuous
  have hsec_cont : Continuous (fun τ : ℝ ↦ 2 * r (s + τ) 2 * r' (s + τ) 2) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (hcont_r.comp (continuous_const.add continuous_id)))).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
        (hcont'.comp (continuous_const.add continuous_id)))
  have hpoint : ∀ τ,
      ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + Real.pi / 2 + τ),
        r' (s + τ)⟫_ℝ = 2 * r (s + τ) 2 * r' (s + τ) 2 -
        ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ := by
    intro τ; rw [eq_sub_iff_add_eq, ← inner_add_left,
      show τ₀ + Real.pi / 2 + τ = (τ₀ + τ) + Real.pi / 2 by ring, melnikovForcingH2_add_pi_div_two,
      PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
  have hsec_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ r (s + u) 2 * r (s + u) 2) (2 * r (s + τ) 2 * r' (s + τ) 2) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u ↦ r (s + u)) (r' (s + τ)) τ :=
      ((hderiv (s + τ)).scomp τ ((hasDerivAt_id τ).const_add s)).congr_deriv (one_smul ℝ _)
    have h2 : HasDerivAt (fun u ↦ r (s + u) 2) (r' (s + τ) 2) τ :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt τ h1
    exact (h2.fun_mul h2).congr_deriv (by ring)
  have hsec_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), 2 * r (s + τ) 2 * r' (s + τ) 2 = 0 := by
    rw [integral_eq_sub_of_hasDerivAt hsec_deriv (hsec_cont.intervalIntegrable 0 (2 * Real.pi)),
      add_zero, hr s, sub_self]
  unfold hr4bpMelnikov; simp_rw [hpoint]
  rw [integral_sub (hsec_cont.intervalIntegrable 0 (2 * Real.pi)) hint, hsec_int, zero_sub]

end PeriodicOrbitSymmetries

/-- Reduction of the full $O(m^2)$ work integral to `hr4bpMelnikov`: along any $2\pi$-periodic
unperturbed orbit $\mathbf{r}'' = \mathbf{f}$, both $3 \boldsymbol{\Omega} \times \mathbf{r}'$ and
$\frac{3}{2} \mathbf{f}$ do zero net work over $[0, 2\pi]$. -/
theorem integral_inner_melnikovPerturbationG2_eq_hr4bpMelnikov (μ : ℝ)
    {f r rE rM r' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (haccel : ∀ t, HasDerivAt r' (f t) t) (hf_cont : Continuous f)
    (hr'_per : Periodic r' (2 * Real.pi)) {s τ₀ : ℝ}
    (hint : IntervalIntegrable
      (fun τ ↦ ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ),
        r' (s + τ)⟫_ℝ) volume 0 (2 * Real.pi)) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi),
      ⟪melnikovPerturbationG2 μ (f (s + τ)) (r (s + τ)) (rE (s + τ)) (rM (s + τ))
        (r' (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ) = hr4bpMelnikov μ r rE rM r' s τ₀ := by
  have hr'_cont : Continuous r' :=
    (show Differentiable ℝ r' from fun t ↦ (haccel t).differentiableAt).continuous
  have hf_int_cont : Continuous (fun τ : ℝ ↦ (3 / 2 : ℝ) * ⟪f (s + τ), r' (s + τ)⟫_ℝ) :=
    continuous_const.mul ((hf_cont.comp (continuous_const.add continuous_id)).inner
      (hr'_cont.comp (continuous_const.add continuous_id)))
  have hpoint : ∀ τ,
      ⟪melnikovPerturbationG2 μ (f (s + τ)) (r (s + τ)) (rE (s + τ)) (rM (s + τ))
        (r' (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ = (3 / 2 : ℝ) * ⟪f (s + τ), r' (s + τ)⟫_ℝ +
        ⟪melnikovForcingH2 μ (r (s + τ)) (rE (s + τ)) (rM (s + τ)) (τ₀ + τ), r' (s + τ)⟫_ℝ := by
    intro τ; rw [melnikovPerturbationG2, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_melnikovOmega_cross_self]; simp
  have hkin_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ (3 / 4 : ℝ) * ⟪r' (s + u), r' (s + u)⟫_ℝ)
        ((3 / 2 : ℝ) * ⟪f (s + τ), r' (s + τ)⟫_ℝ) τ := by
    intro τ _
    have hv : HasDerivAt (fun u ↦ r' (s + u)) (f (s + τ)) τ :=
      ((haccel (s + τ)).scomp τ ((hasDerivAt_id τ).const_add s)).congr_deriv (one_smul ℝ _)
    exact ((hv.inner ℝ hv).const_mul (3 / 4 : ℝ)).congr_deriv (by
      rw [real_inner_comm (r' (s + τ))]; ring)
  have hkin_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), (3 / 2 : ℝ) * ⟪f (s + τ), r' (s + τ)⟫_ℝ = 0 := by
    rw [integral_eq_sub_of_hasDerivAt hkin_deriv (hf_int_cont.intervalIntegrable 0 (2 * Real.pi)),
      add_zero, hr'_per s, sub_self]
  simp_rw [hpoint]
  rw [integral_add (hf_int_cont.intervalIntegrable 0 (2 * Real.pi)) hint, hkin_zero, zero_add]; rfl

private lemma integral_sin_linear_two_pi {k : ℤ} (hk : k ≠ 0) (φ : ℝ) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (φ + (k : ℝ) * τ)) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ -(Real.cos (φ + (k : ℝ) * u) / (k : ℝ)))
        (Real.sin (φ + (k : ℝ) * τ)) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun u ↦ φ + (k : ℝ) * u) (k : ℝ) τ :=
      (((hasDerivAt_id τ).const_mul (k : ℝ)).const_add φ).congr_deriv (mul_one _)
    exact (((Real.hasDerivAt_cos (φ + (k : ℝ) * τ)).scomp τ hlin).div_const
      (k : ℝ)).fun_neg.congr_deriv (by simp [smul_eq_mul]; field_simp)
  have hcont : Continuous (fun τ : ℝ ↦ Real.sin (φ + (k : ℝ) * τ)) :=
    Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.cos_add_int_mul_two_pi φ k]

/-- Closed-form benchmark evaluation of `hr4bpMelnikov` on the collision-free perpendicular-bisector
circular orbit $\mathbf{r}(t) = (0, \cos t, \sin t)$ at $\mu = 1/2$ with primary relative vectors
$\mathbf{r}_E(t) = (1/2, \cos t, \sin t)$ and $\mathbf{r}_M(t) = (-1/2, \cos t, \sin t)$:
$\mathcal{M}(s, \tau_0) = -\frac{3\pi}{4} \sin(2(\tau_0 - s))$, vanishing at the four evenly spaced
phases $s \equiv \tau_0 \pmod{\pi / 2}$. -/
theorem hr4bpMelnikov_perpendicularBisectorCircle (s τ₀ : ℝ) :
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[0, Real.cos t, Real.sin t]
    let rE : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[1 / 2, Real.cos t, Real.sin t]
    let rM : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[-(1 / 2), Real.cos t, Real.sin t]
    let r' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[0, -Real.sin t, Real.cos t]
    (∀ t, rE t ≠ 0 ∧ rM t ≠ 0) ∧
      hr4bpMelnikov (1 / 2) r rE rM r' s τ₀ =
        -(3 / 4 : ℝ) * Real.pi * Real.sin (2 * (τ₀ - s)) := by
  dsimp only; refine ⟨fun t ↦ ⟨fun hE ↦ ?_, fun hM ↦ ?_⟩, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hE; norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hM; norm_num at h0
  · have hpoint : ∀ τ : ℝ,
        ⟪melnikovForcingH2 (1 / 2) (!₂[0, Real.cos (s + τ), Real.sin (s + τ)])
          (!₂[1 / 2, Real.cos (s + τ), Real.sin (s + τ)])
          (!₂[-(1 / 2), Real.cos (s + τ), Real.sin (s + τ)]) (τ₀ + τ),
          !₂[0, -Real.sin (s + τ), Real.cos (s + τ)]⟫_ℝ =
        -(3 / 8 : ℝ) * Real.sin (2 * (τ₀ - s)) +
          (3 / 8 : ℝ) * Real.sin (2 * (s + τ₀) + (4 : ℤ) * τ) +
          (1 / 2 : ℝ) * Real.sin (2 * s + (2 : ℤ) * τ) := fun τ ↦ by
      have hlhs :
          ⟪melnikovForcingH2 (1 / 2) (!₂[0, Real.cos (s + τ), Real.sin (s + τ)])
            (!₂[1 / 2, Real.cos (s + τ), Real.sin (s + τ)])
            (!₂[-(1 / 2), Real.cos (s + τ), Real.sin (s + τ)]) (τ₀ + τ),
            !₂[0, -Real.sin (s + τ), Real.cos (s + τ)]⟫_ℝ =
          (3 / 2 : ℝ) * (Real.sin (s + τ) * Real.cos (s + τ)) * Real.cos (2 * (τ₀ + τ)) +
            Real.sin (s + τ) * Real.cos (s + τ) := by
        have hn : ‖(!₂[-(1 / 2 : ℝ), Real.cos (s + τ), Real.sin (s + τ)] :
            EuclideanSpace ℝ (Fin 3))‖ =
            ‖(!₂[(1 / 2 : ℝ), Real.cos (s + τ), Real.sin (s + τ)] : EuclideanSpace ℝ (Fin 3))‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp
        rw [melnikovForcingH2, melnikovMatrixP, hn, PiLp.inner_apply, Fin.sum_univ_three]
        simp [melnikovTidalMatrix, melnikovHarmonicVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        ring
      have htrig1 : Real.sin (2 * (s + τ)) = 2 * Real.sin (s + τ) * Real.cos (s + τ) := by
        simpa [two_mul] using Real.sin_two_mul (s + τ)
      have htrig2 : Real.sin (2 * (s + τ₀) + 4 * τ) - Real.sin (2 * (τ₀ - s)) =
          2 * Real.sin (2 * (s + τ)) * Real.cos (2 * (τ₀ + τ)) := by
        rw [Real.sin_sub_sin]
        have hA : (2 * (s + τ₀) + 4 * τ - 2 * (τ₀ - s)) / 2 = 2 * (s + τ) := by ring
        have hB : (2 * (s + τ₀) + 4 * τ + 2 * (τ₀ - s)) / 2 = 2 * (τ₀ + τ) := by ring
        rw [hA, hB]
      have hprod : 2 * (Real.sin (s + τ) * Real.cos (s + τ)) * Real.cos (2 * (τ₀ + τ)) =
          Real.sin (2 * (s + τ)) * Real.cos (2 * (τ₀ + τ)) := by rw [htrig1]; ring
      have hlinArg : Real.sin (2 * (s + τ)) = Real.sin (2 * s + 2 * τ) := by congr 1; ring
      rw [hlhs]; push_cast; linarith
    unfold hr4bpMelnikov; simp_rw [hpoint]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ -(3 / 8 : ℝ) * Real.sin (2 * (τ₀ - s)))
        volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable 0 (2 * Real.pi)
    have hc2 : IntervalIntegrable
        (fun τ : ℝ ↦ (3 / 8 : ℝ) * Real.sin (2 * (s + τ₀) + (4 : ℤ) * τ)) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * s + (2 : ℤ) * τ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [integral_add (hc1.add hc2) hc3, integral_add hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_linear_two_pi (by decide : (4 : ℤ) ≠ 0),
      integral_sin_linear_two_pi (by decide : (2 : ℤ) ≠ 0)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; ring

/-! #### Mechanical and Hamiltonian Energy Principles -/

/-- Instantaneous rate of change of mechanical energy $\frac{1}{2} \|\mathbf{r}'\|^2 +
\Phi(\mathbf{r})$ along a trajectory: $\frac{d}{dt}\left(\frac{1}{2}\|\mathbf{r}'\|^2 +
\Phi(\mathbf{r})\right) = \langle \mathbf{r}'' + \nabla \Phi(\mathbf{r}), \mathbf{r}' \rangle$. -/
theorem hasDerivAt_mechanicalEnergy {r r' : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r'' : EuclideanSpace ℝ (Fin 3)} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' r'' t)
    (hΦ : DifferentiableAt ℝ Φ (r t)) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖r' τ‖ ^ 2 + Φ (r τ)) ⟪r'' + ∇ Φ (r t), r' t⟫_ℝ t := by
  have hnorm_eq : (fun τ ↦ (1 / 2 : ℝ) * ‖r' τ‖ ^ 2) = fun τ ↦ (1 / 2 : ℝ) * ⟪r' τ, r' τ⟫_ℝ := by
    ext τ; rw [real_inner_self_eq_norm_sq]
  have hkin : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖r' τ‖ ^ 2) ⟪r'', r' t⟫_ℝ t := by
    rw [hnorm_eq]
    exact ((hr'.inner ℝ hr').const_mul (1 / 2 : ℝ)).congr_deriv
      (by rw [real_inner_comm (r' t)]; ring)
  have hpot : HasDerivAt (fun τ ↦ Φ (r τ)) ⟪∇ Φ (r t), r' t⟫_ℝ t :=
    (hΦ.hasFDerivAt.comp_hasDerivAt t hr).congr_deriv inner_gradient_left.symm
  exact (hkin.fun_add hpot).congr_deriv (inner_add_left _ _ _).symm

/-- Along a perturbed rotating-frame trajectory $\mathbf{r}'' = -\nabla \Phi(\mathbf{r}) +
c (\boldsymbol{\Omega} \times \mathbf{r}') + \varepsilon \mathbf{g}$, the mechanical energy changes
at the work rate $\varepsilon \langle \mathbf{g}, \mathbf{r}' \rangle$. -/
theorem hasDerivAt_mechanicalEnergy_perturbed {r r' g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {c ε t : ℝ} (hr : HasDerivAt r (r' t) t)
    (hr' : HasDerivAt r'
      (-∇ Φ (r t) + c • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ (r' t).ofLp) + ε • g t) t)
    (hΦ : DifferentiableAt ℝ Φ (r t)) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖r' τ‖ ^ 2 + Φ (r τ)) (ε * ⟪g t, r' t⟫_ℝ) t := by
  refine (hasDerivAt_mechanicalEnergy hr hr' hΦ).congr_deriv ?_
  have hcancel :
      -∇ Φ (r t) + c • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ (r' t).ofLp) + ε • g t + ∇ Φ (r t) =
        c • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ (r' t).ofLp) + ε • g t := by abel
  rw [hcancel, inner_add_left, inner_smul_left, inner_smul_left, inner_melnikovOmega_cross_self]
  simp

/-- **Newtonian rotating-frame energy principle for $2\pi$-periodic orbits**: along any
$2\pi$-periodic solution of $\mathbf{r}'' = -\nabla \Phi(\mathbf{r}) +
c(\boldsymbol{\Omega} \times \mathbf{r}') + \varepsilon \mathbf{g}$, the net work vanishes. -/
theorem net_work_eq_zero_of_periodic_perturbed {r r' g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {c ε : ℝ} (hr : ∀ t, HasDerivAt r (r' t) t)
    (hr' : ∀ t, HasDerivAt r'
      (-∇ Φ (r t) + c • WithLp.toLp 2 (melnikovOmega.ofLp ⨯₃ (r' t).ofLp) + ε • g t) t)
    (hΦ : ∀ t, DifferentiableAt ℝ Φ (r t))
    (hr_per : Periodic r (2 * Real.pi)) (hr'_per : Periodic r' (2 * Real.pi))
    (hg_int : IntervalIntegrable (fun t ↦ ⟪g t, r' t⟫_ℝ) volume 0 (2 * Real.pi)) :
    ε * (∫ t in (0 : ℝ)..(2 * Real.pi), ⟪g t, r' t⟫_ℝ) = 0 := by
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mechanicalEnergy_perturbed (hr t) (hr' t) (hΦ t)) (hg_int.const_mul ε)]
  have hr2 : r (2 * Real.pi) = r 0 := by simpa using hr_per 0
  have hr'2 : r' (2 * Real.pi) = r' 0 := by simpa using hr'_per 0
  simp [hr2, hr'2]

section HamiltonianEnergy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {E H : ℝ → V → ℝ} {x : ℝ → V}

/-- **Hamiltonian energy-change integral identity**: along a solution `x` of
$x'(t) = X_{H_t}(x(t))$, $E(2\pi, x(2\pi)) - E(0, x(0)) = \int_0^{2\pi} (\partial_t E +
\{E_t, H_t\})(x(t)) \, dt$. -/
theorem energy_principle_periodic (hE : ∀ t, DifferentiableAt ℝ (uncurry E) (t, x t))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hint : IntervalIntegrable
      (fun t ↦ timeFDeriv (uncurry E) t (x t) + ω.poissonBracket (E t) (H t) (x t))
      volume 0 (2 * Real.pi)) :
    E (2 * Real.pi) (x (2 * Real.pi)) - E 0 (x 0) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (timeFDeriv (uncurry E) t (x t) + ω.poissonBracket (E t) (H t) (x t)) :=
  (integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ω.hasDerivAt_apply_of_hasDerivAt_hamiltonianVectorField (hE t) (hx t)) hint).symm

/-- **Zero net energy change on $2\pi$-periodic Hamiltonian orbits**: if `t ↦ E t (x t)` is
$2\pi$-periodic along $x'(t) = X_{H_t}(x(t))$, then $\int_0^{2\pi} (\partial_t E +
\{E_t, H_t\})(x(t)) \, dt = 0$. -/
theorem energy_change_eq_zero_of_periodic (hE : ∀ t, DifferentiableAt ℝ (uncurry E) (t, x t))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hper : Periodic (fun t ↦ E t (x t)) (2 * Real.pi))
    (hint : IntervalIntegrable
      (fun t ↦ timeFDeriv (uncurry E) t (x t) + ω.poissonBracket (E t) (H t) (x t))
      volume 0 (2 * Real.pi)) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (timeFDeriv (uncurry E) t (x t) + ω.poissonBracket (E t) (H t) (x t))) = 0 := by
  rw [← energy_principle_periodic ω hE hx hint]
  have h0 : E (2 * Real.pi) (x (2 * Real.pi)) = E 0 (x 0) := by simpa using hper 0
  linarith

end HamiltonianEnergy
end MelnikovPerturbation

/-! ### 2. Symplectic Stroboscopic Monodromy and $2 \times 2$ Spectral Dichotomy -/

section SymplecticMonodromy

/-- Canonical $2n \times 2n$ real symplectic matrix
$J_n = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$. -/
def canonicalSymplecticMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Defining formula for `canonicalSymplecticMatrix`. -/
theorem canonicalSymplecticMatrix_def (n : ℕ) :
    canonicalSymplecticMatrix n = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- Predicate that a $2n \times 2n$ real matrix preserves `canonicalSymplecticMatrix n`:
$M^{\mathsf{T}} J_n M = J_n$. -/
def IsSymplecticMatrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * canonicalSymplecticMatrix n * M = canonicalSymplecticMatrix n

/-- Defining characterization of `IsSymplecticMatrix`. -/
theorem isSymplecticMatrix_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsSymplecticMatrix M ↔
      Mᵀ * canonicalSymplecticMatrix n * M = canonicalSymplecticMatrix n := Iff.rfl

private lemma canonicalSymplecticMatrix_eq_neg_J (n : ℕ) :
    canonicalSymplecticMatrix n = -Matrix.J (Fin n) ℝ := by
  ext (i | i) (j | j) <;> simp [canonicalSymplecticMatrix, Matrix.J]

/-- `IsSymplecticMatrix M` is equivalent to membership in `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem isSymplecticMatrix_iff_mem_symplecticGroup {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsSymplecticMatrix M ↔ M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [isSymplecticMatrix_iff, SymplecticGroup.mem_iff', canonicalSymplecticMatrix_eq_neg_J,
    Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- `canonicalSymplecticMatrix n` is symplectic. -/
theorem isSymplecticMatrix_canonicalSymplecticMatrix (n : ℕ) :
    IsSymplecticMatrix (canonicalSymplecticMatrix n) := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup, canonicalSymplecticMatrix_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ)

/-- Every symplectic matrix has determinant `1`. -/
theorem IsSymplecticMatrix.det_eq_one {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsSymplecticMatrix M) : M.det = 1 :=
  SymplecticGroup.det_eq_one (isSymplecticMatrix_iff_mem_symplecticGroup.mp hM)

/-- Reciprocal symmetry of eigenvalues of a real symplectic matrix. -/
theorem IsSymplecticMatrix.root_charpoly_inv {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) {μ : ℂ}
    (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ⁻¹ := by
  set A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  set JC : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (canonicalSymplecticMatrix n).map (algebraMap ℝ ℂ)
  have hdetA : A.det = 1 := by
    change ((algebraMap ℝ ℂ).mapMatrix M).det = 1
    rw [← RingHom.map_det, hM.det_eq_one, map_one]
  have hdetJ : JC.det = 1 := by
    change ((algebraMap ℝ ℂ).mapMatrix (canonicalSymplecticMatrix n)).det = 1
    rw [← RingHom.map_det, (isSymplecticMatrix_canonicalSymplecticMatrix n).det_eq_one, map_one]
  have heval : ∀ z : ℂ, A.charpoly.eval z = (z • (1 : Matrix _ _ ℂ) - A).det := fun z ↦ by
    rw [Matrix.eval_charpoly]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hroot : (μ • (1 : Matrix _ _ ℂ) - A).det = 0 := by
    rw [← heval]; exact hμ
  have hμ0 : μ ≠ 0 := by
    intro h0; subst h0
    simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin] at hroot
    have hpow : (-1 : ℂ) ^ (n + n) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul, hdetA] at hroot
    exact one_ne_zero hroot
  have hsympC : Aᵀ * JC * A = JC := by
    have h := congrArg (RingHom.mapMatrix (algebraMap ℝ ℂ)) (isSymplecticMatrix_iff.mp hM)
    rw [map_mul, map_mul] at h
    simpa [A, JC, RingHom.mapMatrix_apply, Matrix.transpose_map] using h
  have hfac : JC * (μ⁻¹ • (1 : Matrix _ _ ℂ) - A) =
      (-μ⁻¹) • ((μ • (1 : Matrix _ _ ℂ) - A)ᵀ * JC * A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, hsympC,
      neg_mul, inv_mul_cancel₀ hμ0, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm,
      sub_eq_add_neg]
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, hdetJ, one_mul, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hroot, zero_mul, zero_mul, mul_zero] at hdet
  rw [Polynomial.IsRoot, heval, hdet]

/-- Spectral symmetry of a real symplectic matrix: every complex eigenvalue `μ` is nonzero and
accompanied by `μ⁻¹` and `starRingEnd ℂ μ`. -/
theorem IsSymplecticMatrix.root_charpoly_spectral_symmetry {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticMatrix M) {μ : ℂ}
    (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ⁻¹ ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
  have hμ0 : μ ≠ 0 := by
    intro h0; subst h0
    have heval : (M.map (algebraMap ℝ ℂ)).charpoly.eval 0 =
        (-(M.map (algebraMap ℝ ℂ))).det := by
      rw [Matrix.eval_charpoly]
      congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    have hroot : (-(M.map (algebraMap ℝ ℂ))).det = 0 := by
      rw [← heval]; exact hμ
    have hdetA : (M.map (algebraMap ℝ ℂ)).det = 1 := by
      change ((algebraMap ℝ ℂ).mapMatrix M).det = 1
      rw [← RingHom.map_det, hM.det_eq_one, map_one]
    rw [Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul, hdetA] at hroot
    norm_num at hroot
  have hconj : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
    rw [Polynomial.IsRoot, Matrix.charpoly_map] at hμ ⊢
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    have h := congrArg (starRingEnd ℂ) hμ
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map] at h
    exact h
  exact ⟨hμ0, hM.root_charpoly_inv hμ, hconj⟩

/-- Canonical coordinate linear equivalence between the cotangent phase space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` and `Fin n ⊕ Fin n → ℝ`. -/
noncomputable def phaseCoordEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) where
  toFun qp := Sum.elim qp.1.ofLp qp.2.ofLp
  map_add' _ _ := by ext (i | i) <;> rfl
  map_smul' _ _ := by ext (i | i) <;> rfl
  invFun v := (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr))
  left_inv _ := by ext i <;> rfl
  right_inv _ := by ext (i | i) <;> rfl
/-- Defining formula for `phaseCoordEquiv`. -/
theorem phaseCoordEquiv_def (n : ℕ) (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseCoordEquiv n qp = Sum.elim qp.1.ofLp qp.2.ofLp := rfl
@[simp, grind =] theorem phaseCoordEquiv_apply_inl {n : ℕ}
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phaseCoordEquiv n qp (Sum.inl i) = qp.1 i := rfl
@[simp, grind =] theorem phaseCoordEquiv_apply_inr {n : ℕ}
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    phaseCoordEquiv n qp (Sum.inr i) = qp.2 i := rfl
@[simp, grind =] theorem phaseCoordEquiv_symm_apply {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    (phaseCoordEquiv n).symm v = (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr)) := rfl

/-- Under `phaseCoordEquiv n`, `TauCeti.stdSymplecticForm` corresponds to the bilinear pairing
$u^{\mathsf{T}} J_n w$ with `canonicalSymplecticMatrix n`. -/
theorem stdSymplecticForm_phaseCoordEquiv_symm {n : ℕ} (u w : Fin n ⊕ Fin n → ℝ) :
    stdSymplecticForm ((phaseCoordEquiv n).symm u) ((phaseCoordEquiv n).symm w) =
      u ⬝ᵥ (canonicalSymplecticMatrix n).mulVec w := by
  have hmul : (canonicalSymplecticMatrix n).mulVec w = Sum.elim (w ∘ Sum.inr) (-(w ∘ Sum.inl)) := by
    ext (i | i) <;> simp [canonicalSymplecticMatrix_def, Matrix.mulVec, dotProduct,
      Matrix.one_apply]
  rw [stdSymplecticForm_apply, phaseCoordEquiv_symm_apply, phaseCoordEquiv_symm_apply,
    hmul, PiLp.inner_apply, PiLp.inner_apply, dotProduct, Fintype.sum_sum_type]
  simp [mul_comm, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Matrix representation on `Fin n ⊕ Fin n` of a continuous linear endomorphism of
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def phaseSpaceMatrix {n : ℕ}
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toMatrix'
    ((phaseCoordEquiv n).toLinearMap.comp (L.toLinearMap.comp (phaseCoordEquiv n).symm.toLinearMap))
/-- Defining equality for `phaseSpaceMatrix`. -/
theorem phaseSpaceMatrix_def {n : ℕ}
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    phaseSpaceMatrix L = LinearMap.toMatrix' ((phaseCoordEquiv n).toLinearMap.comp
      (L.toLinearMap.comp (phaseCoordEquiv n).symm.toLinearMap)) := rfl
@[simp, grind =] theorem phaseSpaceMatrix_mulVec {n : ℕ}
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (v : Fin n ⊕ Fin n → ℝ) :
    (phaseSpaceMatrix L).mulVec v = phaseCoordEquiv n (L ((phaseCoordEquiv n).symm v)) := by
  simpa only [phaseSpaceMatrix, Matrix.toLin'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe] using LinearMap.congr_fun (Matrix.toLin'_toMatrix'
      ((phaseCoordEquiv n).toLinearMap.comp
        (L.toLinearMap.comp (phaseCoordEquiv n).symm.toLinearMap))) v

/-- A continuous linear map `L` preserves `TauCeti.stdSymplecticForm` if and only if
`phaseSpaceMatrix L` is a symplectic matrix. -/
theorem isSymplecticMatrix_phaseSpaceMatrix_iff {n : ℕ}
    (L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsSymplecticMatrix (phaseSpaceMatrix L) ↔
      ∀ x y, stdSymplecticForm (L x) (L y) = stdSymplecticForm x y := by
  set M := phaseSpaceMatrix L
  have hquad : ∀ u w : Fin n ⊕ Fin n → ℝ,
      stdSymplecticForm (L ((phaseCoordEquiv n).symm u)) (L ((phaseCoordEquiv n).symm w)) =
        u ⬝ᵥ (Mᵀ * canonicalSymplecticMatrix n * M).mulVec w := fun u w ↦ by
    have hu : L ((phaseCoordEquiv n).symm u) = (phaseCoordEquiv n).symm (M.mulVec u) := by
      rw [phaseSpaceMatrix_mulVec, LinearEquiv.symm_apply_apply]
    have hw : L ((phaseCoordEquiv n).symm w) = (phaseCoordEquiv n).symm (M.mulVec w) := by
      rw [phaseSpaceMatrix_mulVec, LinearEquiv.symm_apply_apply]
    rw [hu, hw, stdSymplecticForm_phaseCoordEquiv_symm, ← Matrix.vecMul_transpose M u,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun hM x y ↦ ?_, fun hpres ↦ ?_⟩
  · rw [← (phaseCoordEquiv n).symm_apply_apply x, ← (phaseCoordEquiv n).symm_apply_apply y,
      hquad, isSymplecticMatrix_iff.mp hM, stdSymplecticForm_phaseCoordEquiv_symm]
  · rw [isSymplecticMatrix_iff]; ext i j
    have hij := hpres ((phaseCoordEquiv n).symm (Pi.single i 1))
      ((phaseCoordEquiv n).symm (Pi.single j 1))
    rw [hquad, stdSymplecticForm_phaseCoordEquiv_symm] at hij
    simpa [Matrix.mulVec_single_one] using hij

section StroboscopicFlow

/-- Coordinate monodromy / state-transition matrix of the time-dependent Hamiltonian flow of `H`
from initial epoch `s` to final epoch `t` at `x`. -/
noncomputable def stroboscopicMonodromyMatrix {n : ℕ}
    (H : ℝ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H))
    (s t : ℝ) (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  phaseSpaceMatrix (fderiv ℝ
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow H hX s t) x)
/-- Defining equality for `stroboscopicMonodromyMatrix`. -/
theorem stroboscopicMonodromyMatrix_def {n : ℕ}
    (H : ℝ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H))
    (s t : ℝ) (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stroboscopicMonodromyMatrix H hX s t x = phaseSpaceMatrix (fderiv ℝ
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianFlow
        H hX s t) x) := rfl

variable {n : ℕ} {H : ℝ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K
    ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).timeDependentHamiltonianSuspension H))

/-- For any jointly $C^2$ time-dependent Hamiltonian `H` (in particular for the $\pi$-stroboscopic
map `s = 0`, `t = π` on `n = 3`), `stroboscopicMonodromyMatrix` is a symplectic matrix. -/
theorem isSymplecticMatrix_stroboscopicMonodromyMatrix (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsSymplecticMatrix (stroboscopicMonodromyMatrix H hX s t x) := by
  rw [stroboscopicMonodromyMatrix, isSymplecticMatrix_phaseSpaceMatrix_iff]
  let ω := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  exact fun u v ↦ ω.apply_fderiv_timeDependentHamiltonianFlow hX hH s t x u v

/-- Membership of `stroboscopicMonodromyMatrix` in `Matrix.symplecticGroup (Fin n) ℝ` for any
jointly $C^2$ time-dependent Hamiltonian `H`. -/
theorem stroboscopicMonodromyMatrix_mem_symplecticGroup (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    stroboscopicMonodromyMatrix H hX s t x ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  isSymplecticMatrix_iff_mem_symplecticGroup.mp
    (isSymplecticMatrix_stroboscopicMonodromyMatrix hX hH s t x)

/-- Unit determinant of `stroboscopicMonodromyMatrix` for any jointly $C^2$ time-dependent `H`. -/
theorem stroboscopicMonodromyMatrix_det_eq_one (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (stroboscopicMonodromyMatrix H hX s t x).det = 1 :=
  (isSymplecticMatrix_stroboscopicMonodromyMatrix hX hH s t x).det_eq_one

/-- **Krein reciprocal and conjugate quartet symmetry of stroboscopic monodromy eigenvalues**: if
$\mu \in \mathbb{C}$ is an eigenvalue of `stroboscopicMonodromyMatrix H hX s t x`, then $\mu \neq 0$
and all four of $\mu$, $\mu^{-1}$, $\overline{\mu}$, and $\overline{\mu}^{-1}$ are eigenvalues. -/
theorem stroboscopicMonodromyMatrix_eigenvalue_quartet (hH : ContDiff ℝ 2 (uncurry H)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) {μ : ℂ}
    (hμ : ((stroboscopicMonodromyMatrix H hX s t x).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ ≠ 0 ∧
      ((stroboscopicMonodromyMatrix H hX s t x).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ⁻¹ ∧
      ((stroboscopicMonodromyMatrix H hX s t x).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        (starRingEnd ℂ μ) ∧
      ((stroboscopicMonodromyMatrix H hX s t x).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        (starRingEnd ℂ μ)⁻¹ := by
  have hsymp := isSymplecticMatrix_stroboscopicMonodromyMatrix hX hH s t x
  obtain ⟨h0, hinv, hconj⟩ := hsymp.root_charpoly_spectral_symmetry hμ
  exact ⟨h0, hinv, hconj, hsymp.root_charpoly_inv hconj⟩

/-- **Fredholm continuation and period-doubling criterion**: along an orbit `x` of a $T$-periodic
jointly $C^2$ Hamiltonian `H` ($T > 0$), `TauCeti.twistedLinearOperator` ($\varepsilon = 1$ for
$T$-periodic continuation, $\varepsilon = -1$ for period-doubling bifurcation) is bijective if and
only if $\varepsilon$ is not an eigenvalue of `stroboscopicMonodromyMatrix H hX 0 T (x 0)`. -/
theorem bijective_twistedLinearOperator_iff_not_isRoot_monodromy (hH : ContDiff ℝ 2 (uncurry H))
    {T ε : ℝ} (hT : 0 < T) (hε : ε ≠ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hx : ∀ t, HasDerivAt x
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField (H t) (x t)) t)
    (hM_cont : Continuous (fun t ↦ fderiv ℝ
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField (H t)) (x t)))
    (hM_per : Periodic (fun t ↦ fderiv ℝ
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField (H t)) (x t)) T) :
    Bijective (twistedLinearOperator hM_cont hM_per ε) ↔
      ¬ (stroboscopicMonodromyMatrix H hX 0 T (x 0)).charpoly.IsRoot ε := by
  rw [bijective_twistedLinearOperator_iff_det_ne_zero hM_cont hM_per hT hε]
  let ω := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hdyson := ω.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hX hH hx 0 T
  simp only [zero_add, sub_zero] at hdyson; rw [← hdyson]
  set P := fderiv ℝ (ω.timeDependentHamiltonianFlow H hX 0 T) (x 0)
  let e := phaseCoordEquiv n
  have hconj : LinearMap.det (ε • (1 : Module.End ℝ _) - P.toLinearMap) =
      LinearMap.det (e.toLinearMap.comp ((ε • 1 - P.toLinearMap).comp e.symm.toLinearMap)) :=
    (LinearMap.det_conj (ε • (1 : Module.End ℝ _) - P.toLinearMap) e).symm
  have hmat : LinearMap.toMatrix'
      (e.toLinearMap.comp ((ε • 1 - P.toLinearMap).comp e.symm.toLinearMap)) =
      ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
        stroboscopicMonodromyMatrix H hX 0 T (x 0) := by
    have hlin : e.toLinearMap.comp ((ε • 1 - P.toLinearMap).comp e.symm.toLinearMap) =
        ε • LinearMap.id - e.toLinearMap.comp (P.toLinearMap.comp e.symm.toLinearMap) := by
      ext v; simp
    rw [hlin, map_sub, map_smul, LinearMap.toMatrix'_id]; rfl
  have heval : (stroboscopicMonodromyMatrix H hX 0 T (x 0)).charpoly.eval ε =
      (ε • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
        stroboscopicMonodromyMatrix H hX 0 T (x 0)).det := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hconj, ← LinearMap.det_toMatrix', hmat, Polynomial.IsRoot, heval]

end StroboscopicFlow

/-! #### $2 \times 2$ Real Symplectic Eigenvalue Trichotomy -/

private def finOneSumEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun | Sum.inl _ => 0 | Sum.inr _ => 1
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0
  left_inv | Sum.inl i => by fin_cases i; rfl | Sum.inr i => by fin_cases i; rfl
  right_inv i := by fin_cases i <;> rfl

/-- Characteristic polynomial of any $2 \times 2$ real symplectic matrix
$M \in \mathrm{Sp}(2, \mathbb{R})$: $\chi_M(X) = X^2 - \mathrm{tr}(M) X + 1$. -/
theorem symplectic_finOne_charpoly {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ) :
    M.charpoly = X ^ 2 - C M.trace * X + 1 := by
  have hdet1 : M.det = 1 := SymplecticGroup.det_eq_one hM
  have hdet_sub : (M.submatrix finOneSumEquiv.symm finOneSumEquiv.symm).det = M.det :=
    Matrix.det_reindex_self finOneSumEquiv M
  have htr_sub : M.trace = M (Sum.inl 0) (Sum.inl 0) + M (Sum.inr 0) (Sum.inr 0) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [← Matrix.charpoly_reindex finOneSumEquiv M]
  change (Matrix.charmatrix (M.submatrix finOneSumEquiv.symm finOneSumEquiv.symm)).det = _
  rw [Matrix.det_fin_two]; rw [Matrix.det_fin_two] at hdet_sub
  have hrel : M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) = 1 := by
    simpa [finOneSumEquiv, hdet1] using hdet_sub
  simp [finOneSumEquiv, htr_sub, ← C.map_one, ← hrel]; ring

private lemma isRoot_charpoly_symplectic_finOne_iff {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ) (μ : ℂ) :
    ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot μ ↔ μ ^ 2 - (M.trace : ℂ) * μ + 1 = 0 := by
  rw [Polynomial.IsRoot, Matrix.charpoly_map, symplectic_finOne_charpoly hM]; simp

private lemma hyperbolic_root_exists {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ) {r₀ : ℝ}
    (habs : 1 < |r₀|) (hprod : r₀ * (M.trace - r₀) = 1)
    (hpos : 0 < r₀ ↔ 2 < M.trace) (hneg : r₀ < 0 ↔ M.trace < -2) :
    ∃ r₁ : ℝ, 1 < |r₁| ∧ r₁ + r₁⁻¹ = M.trace ∧ (0 < r₁ ↔ 2 < M.trace) ∧ (r₁ < 0 ↔ M.trace < -2) ∧
      ∀ z : ℂ, ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔
        z = (r₁ : ℂ) ∨ z = ((r₁⁻¹ : ℝ) : ℂ) := by
  have hinv : r₀⁻¹ = M.trace - r₀ := inv_eq_of_mul_eq_one_right hprod
  have hprodC : (r₀ : ℂ) * ((M.trace : ℂ) - (r₀ : ℂ)) = 1 := by exact_mod_cast hprod
  refine ⟨r₀, habs, by linarith, hpos, hneg, fun z ↦ ?_⟩
  rw [isRoot_charpoly_symplectic_finOne_iff hM]
  have hfac : z ^ 2 - (M.trace : ℂ) * z + 1 = (z - (r₀ : ℂ)) * (z - ((r₀⁻¹ : ℝ) : ℂ)) := by
    rw [hinv]; push_cast; linear_combination -hprodC
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Exhaustive $2 \times 2$ real symplectic spectral trichotomy**: for every
$M \in \mathrm{Sp}(2, \mathbb{R})$, $\det M = 1$ and according to $\mathrm{tr}(M)$ either:
1. **Elliptic** ($|\mathrm{tr}(M)| < 2$): conjugate-reciprocal eigenvalues $\mu, \mu^{-1}$ on
   $\|\mu\| = 1$ with $\mathrm{Im}(\mu) \neq 0$;
2. **Hyperbolic** ($|\mathrm{tr}(M)| > 2$): distinct real reciprocal eigenvalues $r_0, r_0^{-1}$
   with $|r_0| > 1$, positive when $\mathrm{tr}(M) > 2$ and negative when $\mathrm{tr}(M) < -2$
   (as in SEM HR4BP DE $L_4$ and period-doubling); or
3. **Parabolic / bifurcation** ($\mathrm{tr}(M) = \pm 2$): double root $+1$ or $-1$. -/
theorem symplectic_finOne_eigenvalue_trichotomy {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ) :
    M.det = 1 ∧
      ((|M.trace| < 2 ∧
          ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ.im ≠ 0 ∧ μ⁻¹ = starRingEnd ℂ μ ∧
            ∀ z : ℂ, ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔ z = μ ∨ z = μ⁻¹) ∨
        (2 < |M.trace| ∧
          ∃ r₀ : ℝ, 1 < |r₀| ∧ r₀ + r₀⁻¹ = M.trace ∧
            (0 < r₀ ↔ 2 < M.trace) ∧ (r₀ < 0 ↔ M.trace < -2) ∧
            ∀ z : ℂ, ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔
              z = (r₀ : ℂ) ∨ z = ((r₀⁻¹ : ℝ) : ℂ)) ∨
        ((M.trace = 2 ∧ ∀ z : ℂ, ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔ z = 1) ∨
          (M.trace = -2 ∧ ∀ z : ℂ, ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔ z = -1))) := by
  refine ⟨SymplecticGroup.det_eq_one hM, ?_⟩
  rcases lt_trichotomy |M.trace| 2 with hlt | heq | hgt
  · left; refine ⟨hlt, ?_⟩
    have hsq_lt : (M.trace / 2) ^ 2 < 1 := by
      have habs : |M.trace / 2| < 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      nlinarith [abs_lt.mp habs]
    have hrad_pos : 0 < 1 - (M.trace / 2) ^ 2 := sub_pos.mpr hsq_lt
    let y : ℝ := Real.sqrt (1 - (M.trace / 2) ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hrad_pos
    have hy_sq : y ^ 2 = 1 - (M.trace / 2) ^ 2 := Real.sq_sqrt hrad_pos.le
    let μ : ℂ := ⟨M.trace / 2, y⟩
    have hnorm_sq : Complex.normSq μ = 1 := by rw [Complex.normSq_mk]; nlinarith [hy_sq]
    have hnorm : ‖μ‖ = 1 := by rw [Complex.norm_def, hnorm_sq, Real.sqrt_one]
    have hinv : μ⁻¹ = starRingEnd ℂ μ := by rw [Complex.inv_def, hnorm_sq]; simp
    have hsum : μ + μ⁻¹ = (M.trace : ℂ) := by rw [hinv]; apply Complex.ext <;> simp [μ]
    have hprod : μ * μ⁻¹ = 1 := mul_inv_cancel₀ (by intro h0; simp [h0] at hnorm)
    refine ⟨μ, hnorm, ne_of_gt hy_pos, hinv, fun z ↦ ?_⟩
    rw [isRoot_charpoly_symplectic_finOne_iff hM, ← hsum, ← hprod]
    have hfac : z ^ 2 - (μ + μ⁻¹) * z + μ * μ⁻¹ = (z - μ) * (z - μ⁻¹) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · right; right
    rcases eq_or_eq_neg_of_abs_eq heq with htr2 | htr_neg2
    · left; refine ⟨htr2, fun z ↦ ?_⟩
      rw [isRoot_charpoly_symplectic_finOne_iff hM, htr2]; push_cast
      have hfac : z ^ 2 - 2 * z + 1 = (z - 1) ^ 2 := by ring
      rw [hfac, sq_eq_zero_iff, sub_eq_zero]
    · right; refine ⟨htr_neg2, fun z ↦ ?_⟩
      rw [isRoot_charpoly_symplectic_finOne_iff hM, htr_neg2]; push_cast
      have hfac : z ^ 2 - (-2) * z + 1 = (z + 1) ^ 2 := by ring
      rw [hfac, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]
  · right; left; refine ⟨hgt, ?_⟩
    have hsq_gt : 1 < (M.trace / 2) ^ 2 := by
      rcases lt_abs.mp hgt with hpos | hneg <;> nlinarith
    have hrad_pos : 0 < (M.trace / 2) ^ 2 - 1 := sub_pos.mpr hsq_gt
    let s : ℝ := Real.sqrt ((M.trace / 2) ^ 2 - 1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
    have hs_sq : s ^ 2 = (M.trace / 2) ^ 2 - 1 := Real.sq_sqrt hrad_pos.le
    rcases lt_abs.mp hgt with htr_pos | htr_neg
    · exact hyperbolic_root_exists hM (r₀ := M.trace / 2 + s)
        (lt_of_lt_of_le (by linarith) (le_abs_self _)) (by nlinarith [hs_sq])
        ⟨fun _ ↦ htr_pos, fun _ ↦ by linarith⟩ ⟨fun h0 ↦ by linarith, fun _ ↦ by linarith⟩
    · exact hyperbolic_root_exists hM (r₀ := M.trace / 2 - s)
        (by rw [abs_of_neg (by linarith)]; linarith) (by nlinarith [hs_sq])
        ⟨fun h0 ↦ by linarith, fun _ ↦ by linarith⟩ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Intended-domain witness for the negative hyperbolic regime ($\mathrm{tr}(M) < -2$) of
`symplectic_finOne_eigenvalue_trichotomy`, modeling the saddle block of SEM HR4BP DE $L_4$. -/
theorem exists_symplectic_finOne_neg_hyperbolic :
    ∃ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      M ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧ M.trace < -2 ∧
        ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot (-2 : ℂ) ∧
        ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot (-(1 / 2 : ℂ)) := by
  let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((-2 : ℝ) • 1) 0 0 ((-(1 / 2 : ℝ)) • 1)
  have hM : M ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [← isSymplecticMatrix_iff_mem_symplecticGroup, isSymplecticMatrix_iff]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M, canonicalSymplecticMatrix_def, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply]
  have htr : M.trace = -(5 / 2 : ℝ) := by simp [M, Matrix.trace, Fintype.sum_sum_type]; norm_num
  refine ⟨M, hM, by linarith, ?_, ?_⟩ <;>
    · rw [isRoot_charpoly_symplectic_finOne_iff hM, htr]; norm_num

/-- Intended-domain witness for the elliptic regime ($|\mathrm{tr}(M)| < 2$) of
`symplectic_finOne_eigenvalue_trichotomy`: `canonicalSymplecticMatrix 1` has trace `0` and
eigenvalues $\pm i$. -/
theorem exists_symplectic_finOne_elliptic :
    ∃ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
      M ∈ Matrix.symplecticGroup (Fin 1) ℝ ∧ |M.trace| < 2 ∧
        ((M.map (algebraMap ℝ ℂ)).charpoly).IsRoot Complex.I := by
  have hM := isSymplecticMatrix_iff_mem_symplecticGroup.mp
    (isSymplecticMatrix_canonicalSymplecticMatrix 1)
  have htr : (canonicalSymplecticMatrix 1).trace = 0 := by
    simp [canonicalSymplecticMatrix_def, Matrix.trace, Fintype.sum_sum_type]
  refine ⟨canonicalSymplecticMatrix 1, hM, by rw [htr, abs_zero]; norm_num, ?_⟩
  rw [isRoot_charpoly_symplectic_finOne_iff hM, htr]; simp

end SymplecticMonodromy

/-! ### 3. Bicircular Restricted 4-Body Problem (BCP) Comparison -/

section BicircularProblem

/-- Position $(\mu, 0, 0)$ of the Earth in the BCP rotating frame ($180^\circ$-rotated in the
$x$-$y$ plane relative to the HR4BP convention). -/
noncomputable def bcpEarthPos (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[μ, 0, 0]
/-- Defining equality for `bcpEarthPos`. -/
theorem bcpEarthPos_def (μ : ℝ) : bcpEarthPos μ = !₂[μ, 0, 0] := rfl
@[simp, grind =] theorem bcpEarthPos_zero (μ : ℝ) : bcpEarthPos μ 0 = μ := rfl
@[simp, grind =] theorem bcpEarthPos_one (μ : ℝ) : bcpEarthPos μ 1 = 0 := rfl
@[simp, grind =] theorem bcpEarthPos_two (μ : ℝ) : bcpEarthPos μ 2 = 0 := rfl

/-- Position $(-(1 - \mu), 0, 0)$ of the Moon in the BCP rotating frame. -/
noncomputable def bcpMoonPos (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-(1 - μ), 0, 0]
/-- Defining equality for `bcpMoonPos`. -/
theorem bcpMoonPos_def (μ : ℝ) : bcpMoonPos μ = !₂[-(1 - μ), 0, 0] := rfl
@[simp, grind =] theorem bcpMoonPos_zero (μ : ℝ) : bcpMoonPos μ 0 = -(1 - μ) := rfl
@[simp, grind =] theorem bcpMoonPos_one (μ : ℝ) : bcpMoonPos μ 1 = 0 := rfl
@[simp, grind =] theorem bcpMoonPos_two (μ : ℝ) : bcpMoonPos μ 2 = 0 := rfl

/-- Position $(a_S \cos \theta, -a_S \sin \theta, 0)$ of the Sun in the BCP rotating frame. -/
noncomputable def bcpSunPos (aS θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[aS * Real.cos θ, -aS * Real.sin θ, 0]
/-- Defining equality for `bcpSunPos`. -/
theorem bcpSunPos_def (aS θ : ℝ) :
    bcpSunPos aS θ = !₂[aS * Real.cos θ, -aS * Real.sin θ, 0] := rfl
@[simp, grind =] theorem bcpSunPos_zero (aS θ : ℝ) : bcpSunPos aS θ 0 = aS * Real.cos θ := rfl
@[simp, grind =] theorem bcpSunPos_one (aS θ : ℝ) : bcpSunPos aS θ 1 = -aS * Real.sin θ := rfl
@[simp, grind =] theorem bcpSunPos_two (aS θ : ℝ) : bcpSunPos aS θ 2 = 0 := rfl

/-- The Sun moves on a circle of radius $|a_S|$ in the BCP rotating frame. -/
@[simp, grind =] theorem bcpSunPos_norm (aS θ : ℝ) : ‖bcpSunPos aS θ‖ = |aS| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [bcpSunPos_zero, bcpSunPos_one, bcpSunPos_two, Real.norm_eq_abs, sq_abs]
  have hsq : (aS * Real.cos θ) ^ 2 + (-aS * Real.sin θ) ^ 2 + 0 ^ 2 = aS ^ 2 := by
    calc (aS * Real.cos θ) ^ 2 + (-aS * Real.sin θ) ^ 2 + 0 ^ 2
        = aS ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = aS ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq_eq_abs]
@[simp, grind =] theorem bcpSunPos_add_two_pi (aS θ : ℝ) :
    bcpSunPos aS (θ + 2 * Real.pi) = bcpSunPos aS θ := by
  ext i; fin_cases i <;> simp [bcpSunPos, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Collision-free configuration predicate for the BCP: avoiding Earth, Moon, and Sun. -/
def IsBCPCollisionFree (μ aS θ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  r ≠ bcpEarthPos μ ∧ r ≠ bcpMoonPos μ ∧ r ≠ bcpSunPos aS θ
/-- Defining equality for `IsBCPCollisionFree`. -/
theorem isBCPCollisionFree_def (μ aS θ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsBCPCollisionFree μ aS θ r =
      (r ≠ bcpEarthPos μ ∧ r ≠ bcpMoonPos μ ∧ r ≠ bcpSunPos aS θ) := rfl
@[simp, grind =] theorem isBCPCollisionFree_iff {μ aS θ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    IsBCPCollisionFree μ aS θ r ↔
      r ≠ bcpEarthPos μ ∧ r ≠ bcpMoonPos μ ∧ r ≠ bcpSunPos aS θ := Iff.rfl
/-- Positive particle-Earth distance under `IsBCPCollisionFree`. -/
theorem IsBCPCollisionFree.earth_dist_pos {μ aS θ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h : IsBCPCollisionFree μ aS θ r) : 0 < ‖r - bcpEarthPos μ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h.1)
/-- Positive particle-Moon distance under `IsBCPCollisionFree`. -/
theorem IsBCPCollisionFree.moon_dist_pos {μ aS θ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h : IsBCPCollisionFree μ aS θ r) : 0 < ‖r - bcpMoonPos μ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h.2.1)
/-- Positive particle-Sun distance under `IsBCPCollisionFree`. -/
theorem IsBCPCollisionFree.sun_dist_pos {μ aS θ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (h : IsBCPCollisionFree μ aS θ r) : 0 < ‖r - bcpSunPos aS θ‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h.2.2)

/-- Intended-domain non-vacuity of `IsBCPCollisionFree`: for $\mu \in [0, 1]$ and $a_S > 2$, the
equilateral point $(\mu - 1/2, \sqrt{3}/2, 0)$ lies at unit distance from both primaries and avoids
the Sun for every solar phase $\theta$. -/
theorem isBCPCollisionFree_bcpTriangularPoint {μ aS : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (haS : 2 < aS) (θ : ℝ) :
    let rL : EuclideanSpace ℝ (Fin 3) := !₂[μ - 1 / 2, Real.sqrt 3 / 2, 0]
    ‖rL - bcpEarthPos μ‖ = 1 ∧ ‖rL - bcpMoonPos μ‖ = 1 ∧ IsBCPCollisionFree μ aS θ rL := by
  intro rL
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hE_sq : ‖rL - bcpEarthPos μ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [rL, bcpEarthPos, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]; nlinarith [h3]
  have hE : ‖rL - bcpEarthPos μ‖ = 1 := by nlinarith [hE_sq, norm_nonneg (rL - bcpEarthPos μ)]
  have hM_sq : ‖rL - bcpMoonPos μ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [rL, bcpMoonPos, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]; nlinarith [h3]
  have hM : ‖rL - bcpMoonPos μ‖ = 1 := by nlinarith [hM_sq, norm_nonneg (rL - bcpMoonPos μ)]
  refine ⟨hE, hM, sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith)),
    sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith)), fun hS ↦ ?_⟩
  have htri := norm_le_insert' rL (bcpEarthPos μ)
  have hnormE : ‖bcpEarthPos μ‖ = μ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [bcpEarthPos, Real.sqrt_sq hμ0]
  have hnorm_S : ‖bcpSunPos aS θ‖ = aS := by rw [bcpSunPos_norm, abs_of_pos (by linarith)]
  rw [hE, hnormE, hS, hnorm_S] at htri; linarith

/-- Base CR3BP Hamiltonian in the BCP $180^\circ$-rotated primary convention. -/
noncomputable def bcpRotatedCR3BPHamiltonian (μ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
    (1 - μ) / ‖qp.1 - bcpEarthPos μ‖ - μ / ‖qp.1 - bcpMoonPos μ‖
/-- Defining equality for `bcpRotatedCR3BPHamiltonian`. -/
theorem bcpRotatedCR3BPHamiltonian_def (μ : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpRotatedCR3BPHamiltonian μ qp = (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 +
      (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) - (1 - μ) / ‖qp.1 - bcpEarthPos μ‖ -
      μ / ‖qp.1 - bcpMoonPos μ‖ := rfl

/-- Direct solar perturbation Hamiltonian $\widehat{H}_{\mathrm{BCP}}$ in the BCP. -/
noncomputable def bcpPerturbation (mS aS θ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -mS * (1 / ‖r - bcpSunPos aS θ‖ + (r 1 * Real.sin θ - r 0 * Real.cos θ) / aS ^ 2)
/-- Defining equality for `bcpPerturbation`. -/
theorem bcpPerturbation_def (mS aS θ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    bcpPerturbation mS aS θ r =
      -mS * (1 / ‖r - bcpSunPos aS θ‖ + (r 1 * Real.sin θ - r 0 * Real.cos θ) / aS ^ 2) := rfl

/-- For $a_S \neq 0$, the barycentric inertial-frame correction in `bcpPerturbation` equals
$-\langle \mathbf{r}, \mathbf{r}_S \rangle / a_S^3$. -/
theorem bcpPerturbation_eq_inner_bcpSunPos (mS : ℝ) {aS : ℝ} (haS : aS ≠ 0) (θ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    bcpPerturbation mS aS θ r =
      -mS * (1 / ‖r - bcpSunPos aS θ‖ - ⟪r, bcpSunPos aS θ⟫_ℝ / aS ^ 3) := by
  rw [bcpPerturbation, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [bcpSunPos_zero, bcpSunPos_one, bcpSunPos_two, RCLike.inner_apply, conj_trivial]
  congr 1; field_simp; ring
@[simp, grind =] theorem bcpPerturbation_add_two_pi (mS aS θ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    bcpPerturbation mS aS (θ + 2 * Real.pi) r = bcpPerturbation mS aS θ r := by
  simp [bcpPerturbation, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Exact cancellation of direct solar attraction and indirect barycentric frame acceleration at the
Earth-Moon barycenter $\mathbf{r} = \mathbf{0}$ ($a_S > 0$):
$\nabla (\widehat{H}_{\mathrm{BCP}})(\mathbf{0}) = \mathbf{0}$, confirming the sign
$-(m_S / a_S^2)(y \sin \theta - x \cos \theta)$ in `bcpPerturbation` and `bcpHamiltonian`. -/
theorem gradient_bcpPerturbation_zero (mS : ℝ) {aS : ℝ} (haS : 0 < aS) (θ : ℝ) :
    ∇ (bcpPerturbation mS aS θ) 0 = 0 := by
  let rS := bcpSunPos aS θ
  have haS_ne : aS ≠ 0 := ne_of_gt haS
  have hrS_norm : ‖rS‖ = aS := by rw [bcpSunPos_norm, abs_of_pos haS]
  have hsq : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - rS‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ rS) 0 := by
    refine (((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).sub_const rS).norm_sq).congr_fderiv ?_
    ext v; simp [two_smul]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * aS)) (‖(0 : EuclideanSpace ℝ (Fin 3)) - rS‖ ^ 2) := by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - rS‖ ^ 2 = aS ^ 2 := by
      rw [zero_sub, norm_neg, hrS_norm]
    rw [h0]
    convert Real.hasDerivAt_sqrt (sq_pos_of_pos haS).ne' using 1
    rw [Real.sqrt_sq haS.le]
  have hnorm_fd : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - rS‖)
      ((1 / (2 * aS) : ℝ) • ((-2 : ℝ) • innerSL ℝ rS)) 0 := by
    have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r - rS‖) =
        fun r ↦ Real.sqrt (‖r - rS‖ ^ 2) := by ext r; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [heq]; exact hsqrt.comp_hasFDerivAt 0 hsq
  have hinv_d : HasDerivAt Inv.inv (-(aS ^ 2)⁻¹) ‖(0 : EuclideanSpace ℝ (Fin 3)) - rS‖ := by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - rS‖ = aS := by rw [zero_sub, norm_neg, hrS_norm]
    rw [h0]; exact hasDerivAt_inv haS_ne
  have hdir : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖r - rS‖)
      ((1 / aS ^ 3 : ℝ) • innerSL ℝ rS) 0 := by
    have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 / ‖r - rS‖) =
        fun r ↦ (‖r - rS‖)⁻¹ := by ext r; exact one_div _
    rw [heq]
    refine (hinv_d.comp_hasFDerivAt 0 hnorm_fd).congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
  have hind : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ⟪r, rS⟫_ℝ / aS ^ 3)
      ((1 / aS ^ 3 : ℝ) • innerSL ℝ rS) 0 := by
    have hlin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ⟪rS, r⟫_ℝ) (innerSL ℝ rS) 0 :=
      (innerSL ℝ rS).hasFDerivAt
    have heq : (fun r : EuclideanSpace ℝ (Fin 3) ↦ ⟪r, rS⟫_ℝ / aS ^ 3) =
        fun r ↦ (1 / aS ^ 3 : ℝ) * ⟪rS, r⟫_ℝ := by ext r; rw [real_inner_comm]; ring
    rw [heq]; exact hlin.const_mul (1 / aS ^ 3 : ℝ)
  have htot : HasFDerivAt (bcpPerturbation mS aS θ)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have heq : bcpPerturbation mS aS θ =
        fun r ↦ -mS * (1 / ‖r - rS‖ - ⟪r, rS⟫_ℝ / aS ^ 3) := by
      ext r; exact bcpPerturbation_eq_inner_bcpSunPos mS haS_ne θ r
    have hdiff : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦
        1 / ‖r - rS‖ - ⟪r, rS⟫_ℝ / aS ^ 3) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
      (hdir.fun_sub hind).congr_fderiv (sub_self _)
    rw [heq]
    exact (hdiff.const_mul (-mS)).congr_fderiv (smul_zero (-mS))
  exact (InnerProductSpace.toDual ℝ _).injective (by rw [toDual_gradient, htot.fderiv, map_zero])

/-- Full time-dependent Hamiltonian $H_{\mathrm{BCP}}$ of the bicircular restricted 4-body problem
with solar phase $\theta = \omega_S t$. -/
noncomputable def bcpHamiltonian (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
    (1 - μ) / ‖qp.1 - bcpEarthPos μ‖ - μ / ‖qp.1 - bcpMoonPos μ‖ -
    mS / ‖qp.1 - bcpSunPos aS (ωS * t)‖ -
    (mS / aS ^ 2) * (qp.1 1 * Real.sin (ωS * t) - qp.1 0 * Real.cos (ωS * t))
/-- Defining equality for `bcpHamiltonian`. -/
theorem bcpHamiltonian_def (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpHamiltonian μ mS aS ωS t qp = (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 +
      (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) - (1 - μ) / ‖qp.1 - bcpEarthPos μ‖ -
      μ / ‖qp.1 - bcpMoonPos μ‖ - mS / ‖qp.1 - bcpSunPos aS (ωS * t)‖ -
      (mS / aS ^ 2) * (qp.1 1 * Real.sin (ωS * t) - qp.1 0 * Real.cos (ωS * t)) := rfl

/-- One-parameter continuation Hamiltonian $H_{\mathrm{BCP}}^\varepsilon =
H_{\mathrm{CR3BP}}^{\mathrm{BCP}} + \varepsilon \widehat{H}_{\mathrm{BCP}}$. -/
noncomputable def bcpContinuationHamiltonian (μ mS aS ωS ε t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bcpRotatedCR3BPHamiltonian μ qp + ε * bcpPerturbation mS aS (ωS * t) qp.1
/-- Defining equality for `bcpContinuationHamiltonian`. -/
theorem bcpContinuationHamiltonian_def (μ mS aS ωS ε t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpContinuationHamiltonian μ mS aS ωS ε t qp =
      bcpRotatedCR3BPHamiltonian μ qp + ε * bcpPerturbation mS aS (ωS * t) qp.1 := rfl
/-- At $\varepsilon = 0$, `bcpContinuationHamiltonian` recovers `bcpRotatedCR3BPHamiltonian`. -/
@[simp, grind =] theorem bcpContinuationHamiltonian_zero (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpContinuationHamiltonian μ mS aS ωS 0 t qp = bcpRotatedCR3BPHamiltonian μ qp := by
  simp [bcpContinuationHamiltonian]
/-- At $\varepsilon = 1$, `bcpContinuationHamiltonian` recovers `bcpHamiltonian`. -/
@[simp, grind =] theorem bcpContinuationHamiltonian_one (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpContinuationHamiltonian μ mS aS ωS 1 t qp = bcpHamiltonian μ mS aS ωS t qp := by
  simp only [bcpContinuationHamiltonian, bcpRotatedCR3BPHamiltonian, bcpPerturbation,
    bcpHamiltonian, one_mul]; ring

/-- Continuation limit $\varepsilon \to 0$: `bcpContinuationHamiltonian` converges pointwise to the
unperturbed CR3BP Hamiltonian `bcpRotatedCR3BPHamiltonian`. -/
theorem bcp_cr3bp_hamiltonian_tendsto (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Filter.Tendsto (fun ε ↦ bcpContinuationHamiltonian μ mS aS ωS ε t qp)
      (nhds 0) (nhds (bcpRotatedCR3BPHamiltonian μ qp)) := by
  rw [← bcpContinuationHamiltonian_zero μ mS aS ωS t qp]
  exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt

/-- For $\omega_S \neq 0$, `bcpHamiltonian` is $(2\pi / \omega_S)$-periodic in time `t`. -/
theorem bcpHamiltonian_add_period (μ mS aS : ℝ) {ωS : ℝ} (hω : ωS ≠ 0) (t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpHamiltonian μ mS aS ωS (t + 2 * Real.pi / ωS) qp = bcpHamiltonian μ mS aS ωS t qp := by
  have hmul : ωS * (t + 2 * Real.pi / ωS) = ωS * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  simp [bcpHamiltonian, hmul, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For $\omega_S \neq 0$, `bcpContinuationHamiltonian` is $(2\pi / \omega_S)$-periodic in `t`. -/
theorem bcpContinuationHamiltonian_add_period (μ mS aS : ℝ) {ωS : ℝ} (hω : ωS ≠ 0) (ε t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpContinuationHamiltonian μ mS aS ωS ε (t + 2 * Real.pi / ωS) qp =
      bcpContinuationHamiltonian μ mS aS ωS ε t qp := by
  have hmul : ωS * (t + 2 * Real.pi / ωS) = ωS * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hω]
  simp [bcpContinuationHamiltonian, hmul]

/-- Comparison of perturbation periods between the HR4BP and the BCP: the HR4BP $O(m^2)$ forcing is
$\pi$-periodic ($2\pi / \omega_S = \pi$ at normalized synodic rate $\omega_S = 2$), whereas for
$\omega_S \neq 0$ the BCP is $(2\pi / \omega_S)$-periodic and satisfies $2\pi / \omega_S \neq \pi$
whenever $\omega_S \neq 2$ (in the Sun-Earth-Moon BCP, $\omega_S \approx 0.9252$). -/
theorem hr4bp_bcp_period_comparison {ωS : ℝ} (hω0 : ωS ≠ 0) (hω2 : ωS ≠ 2) :
    2 * Real.pi / (2 : ℝ) = Real.pi ∧ 2 * Real.pi / ωS ≠ Real.pi ∧
      (∀ μ r rE rM, Periodic (melnikovForcingH2 μ r rE rM) Real.pi) ∧
      (∀ μ mS aS qp, Periodic (fun t ↦ bcpHamiltonian μ mS aS ωS t qp) (2 * Real.pi / ωS)) := by
  refine ⟨by ring, fun heq ↦ hω2 ?_, fun μ r rE rM α ↦ melnikovForcingH2_add_pi μ r rE rM α,
    fun μ mS aS qp t ↦ bcpHamiltonian_add_period μ mS aS hω0 t qp⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul := (div_eq_iff hω0).mp heq
  exact mul_right_cancel₀ hpi (by linarith)

/-- Canonical $180^\circ$ rotation in the $x$-$y$ plane on $6$-dimensional phase space:
$(x, y, z, p_x, p_y, p_z) \mapsto (-x, -y, z, -p_x, -p_y, p_z)$. -/
noncomputable def planarHalfTurnEquiv :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) where
  toFun qp := (!₂[-qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, -qp.2 1, qp.2 2])
  map_add' _ _ := by ext i : 2 <;> · fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i : 2 <;> · fin_cases i <;> simp
  invFun qp := (!₂[-qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, -qp.2 1, qp.2 2])
  left_inv _ := by ext i : 2 <;> · fin_cases i <;> simp
  right_inv _ := by ext i : 2 <;> · fin_cases i <;> simp
/-- Defining formula for `planarHalfTurnEquiv`. -/
theorem planarHalfTurnEquiv_def (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurnEquiv qp = (!₂[-qp.1 0, -qp.1 1, qp.1 2], !₂[-qp.2 0, -qp.2 1, qp.2 2]) := rfl
@[simp, grind =] theorem planarHalfTurnEquiv_fst
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (planarHalfTurnEquiv qp).1 = !₂[-qp.1 0, -qp.1 1, qp.1 2] := rfl
@[simp, grind =] theorem planarHalfTurnEquiv_snd
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (planarHalfTurnEquiv qp).2 = !₂[-qp.2 0, -qp.2 1, qp.2 2] := rfl
@[simp, grind =] theorem planarHalfTurnEquiv_symm :
    planarHalfTurnEquiv.symm = planarHalfTurnEquiv := rfl
@[simp, grind =] theorem planarHalfTurnEquiv_involutive
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    planarHalfTurnEquiv (planarHalfTurnEquiv qp) = qp := planarHalfTurnEquiv.left_inv qp

/-- The $180^\circ$ planar phase-space rotation `planarHalfTurnEquiv` preserves
`TauCeti.stdSymplecticForm` (it is a linear symplectomorphism). -/
@[grind =] theorem stdSymplecticForm_planarHalfTurnEquiv
    (u w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    stdSymplecticForm (planarHalfTurnEquiv u) (planarHalfTurnEquiv w) = stdSymplecticForm u w := by
  rw [stdSymplecticForm_apply, stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [planarHalfTurnEquiv]

/-- **Equivalence of the $\varepsilon = 0$ BCP Hamiltonian and the standard CR3BP Hamiltonian**:
conjugating `bcpContinuationHamiltonian` at $\varepsilon = 0$ by `planarHalfTurnEquiv` maps Earth
to $(-\mu, 0, 0)$ and Moon to $(1 - \mu, 0, 0)$, recovering the standard CR3BP Hamiltonian formula.
-/
theorem bcp_rotated_cr3bp_equiv (μ mS aS ωS t : ℝ)
    (qp : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    bcpContinuationHamiltonian μ mS aS ωS 0 t (planarHalfTurnEquiv qp) =
      (1 / 2 : ℝ) * ‖qp.2‖ ^ 2 + (qp.1 1 * qp.2 0 - qp.1 0 * qp.2 1) -
        (1 - μ) / ‖qp.1 - !₂[-μ, 0, 0]‖ - μ / ‖qp.1 - !₂[1 - μ, 0, 0]‖ := by
  rw [bcpContinuationHamiltonian_zero, bcpRotatedCR3BPHamiltonian]
  have hp : ‖(planarHalfTurnEquiv qp).2‖ ^ 2 = ‖qp.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]; simp
  have hE : ‖(planarHalfTurnEquiv qp).1 - bcpEarthPos μ‖ = ‖qp.1 - !₂[-μ, 0, 0]‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [bcpEarthPos]; ring
  have hM : ‖(planarHalfTurnEquiv qp).1 - bcpMoonPos μ‖ = ‖qp.1 - !₂[1 - μ, 0, 0]‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [bcpMoonPos]; ring
  rw [hp, hE, hM]; simp

end BicircularProblem

end Papers.arxiv_2402_18081
