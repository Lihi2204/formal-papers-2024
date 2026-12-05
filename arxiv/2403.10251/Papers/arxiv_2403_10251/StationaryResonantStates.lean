module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v1), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Stationary One- and Two-Body Resonant States and Siegert Conditions

This module formalizes Appendix A of Nishino and Hatano (`arXiv:2403.10251v1`), constructing the
non-Hermitian effective Hamiltonian, one- and two-body stationary resonant states under Siegert
outgoing-wave boundary conditions, matching conditions at the lead-dot junctions, stationary
differential equations, exceptional-point eigenvector coalescence, and spatial $L^2$ divergence.

## Main declarations

- `DoubleQuantumDot.effectiveHamiltonian`, `DoubleQuantumDot.effectiveHamiltonian_trace`,
  `DoubleQuantumDot.effectiveHamiltonian_charDet`,
  `DoubleQuantumDot.effectiveHamiltonian_det_sub_resEnergy_eq_zero`: the $2 \times 2$ non-Hermitian
  effective Hamiltonian $H_{\mathrm{eff}}$ with energy-independent lead self-energies
  $-\mathrm{i}\Gamma_{\alpha\beta}$, its trace $2 E_R^{(1)0}$, and its characteristic polynomial
  $(E - E_R^{(1)+})(E - E_R^{(1)-})$.
- `DoubleQuantumDot.oneBodyStationaryResDot`, `DoubleQuantumDot.oneBodyStationaryResLead`: the
  one-body stationary resonant state components $(e_{\alpha,R}^s, g_{m,R}^s(x))$ for branch
  $s \in \{+, -\}$.
- `DoubleQuantumDot.effectiveHamiltonian_mulVec_oneBodyStationaryResDot`,
  `DoubleQuantumDot.oneBodyStationaryResDot_ratio`, `DoubleQuantumDot.sum_oneBodyStationaryResDot`,
  `DoubleQuantumDot.oneBodyStationaryResLead_siegert`,
  `DoubleQuantumDot.oneBodyStationaryResLead_matching`,
  `DoubleQuantumDot.oneBodyStationaryResLead_ode_pos`,
  `DoubleQuantumDot.oneBodyStationaryResDot_timeIndep_eq`: eigenvector equation, component ratio,
  completeness sum, Siegert no-incident-wave condition for $x < 0$, junction jump and midpoint
  rules at $x = 0$, spatial ODE for $x > 0$, and stationary dot equation.
- `DoubleQuantumDot.effectiveHamiltonian_eigenvectors_collinear_of_eta_eq_zero`,
  `DoubleQuantumDot.parallelDQD_exceptional_eigenvectors_collinear`,
  `exists_diabolic_eta_eq_zero_independent_eigenvectors`: eigenvector coalescence at non-scalar
  exceptional points ($\eta = 0$, $H_{\mathrm{eff}} \neq E_R^{(1)0} I$), specialization to the
  parallel-coupled benchmark at $\Gamma = |\epsilon|$, and a diabolic-point counterexample showing
  necessity of the non-scalar hypothesis.
- `DoubleQuantumDot.not_integrable_normSq_oneBodyStationaryResLead`: spatial exponential growth and
  non-$L^2$-integrability of $g_{m,R}^s(x)$ on $\mathbb{R}$ when $|\mathrm{Re}(\eta)| / 2 <
  \overline{\Gamma}$.
- `DoubleQuantumDot.twoBodyStationaryResLead`, `DoubleQuantumDot.twoBodyStationaryResLeadDot`,
  `twoBodyStationaryResDoubleOcc`: two-body stationary resonant state components
  $(g_{m_1 m_2, R}(x_1, x_2), e_{m,\alpha, R}(x), f_{\alpha\overline{\alpha}, R})$.
- `DoubleQuantumDot.twoBodyStationaryResLead_antisymm`, `twoBodyStationaryResDoubleOcc_antisymm`,
  `DoubleQuantumDot.twoBodyStationaryResLead_siegert`,
  `DoubleQuantumDot.twoBodyStationaryResLeadDot_siegert`,
  `DoubleQuantumDot.twoBodyStationaryResLeadDot_matching`,
  `DoubleQuantumDot.twoBodyStationaryResLead_matching`,
  `DoubleQuantumDot.twoBodyStationaryResLead_pde`,
  `DoubleQuantumDot.twoBodyStationaryResLeadDot_ode`,
  `DoubleQuantumDot.twoBodyStationaryResDoubleOcc_eq`: fermionic antisymmetry, two-body Siegert
  conditions, junction matching rules, two-lead PDE, lead-dot ODE, and double-occupancy equation.

## Source correspondence

In `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
- Appendix A.1 (`\label{sec:1-ResonantStates}`, lines 2672–2805) and Section 4.1 (lines 2044–2059):
  one-body stationary Schrödinger equations, Siegert condition, non-Hermitian effective Hamiltonian,
  eigenvalue/eigenvector analysis, exceptional points at $\eta = 0$, and spatial divergence.
- Appendix A.2 (`\label{sec:2-ResonantStates}`, lines 2808–2887) and Section 4.2 (lines 2319–2323):
  two-body stationary Schrödinger equations, extended Siegert boundary conditions, two-body
  resonance energy $E_R^{(2)}$, and two-body stationary resonant wavefunctions.

## Formalization Notes

In Appendix A.1 (`arXiv:2403.10251v1`, lines 2750–2759), it is stated that at parameter points
satisfying $\eta = 0$, the eigenvectors of the effective Hamiltonian for the merged eigenvalue
$E_R^{(1)0} = \overline{\epsilon}_{\mathrm{d}} - \mathrm{i}\overline{\Gamma}$ become parallel to
each other. Strictly speaking, $\eta = 0$ is necessary but not sufficient unless $H_{\mathrm{eff}}$
is non-scalar ($H_{\mathrm{eff}} \neq E_R^{(1)0} I$, i.e., $v'_\alpha -
\mathrm{i}\Gamma_{\alpha\overline{\alpha}} \neq 0$ for at least one $\alpha$, an exceptional point
rather than a diabolic point): if $\Delta\epsilon_{\mathrm{d}} = \Delta\Gamma = 0$ and
$v' = \mathrm{i}\Gamma_{01} = 0$, then $\eta = 0$ and $H_{\mathrm{eff}} = E_R^{(1)0} I$, leaving a
two-dimensional eigenspace. Both the sharp repaired theorem under
$H_{\mathrm{eff}} \neq E_R^{(1)0} I$ and the diabolic-point witness are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open scoped Matrix

/-! ### Private algebraic and analytic helpers -/

private theorem sum_fin2_otherDot {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) (α : Fin 2) :
    (∑ β : Fin 2, f β) = f α + f (otherDot α) := by
  fin_cases α
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, add_comm]

private theorem mulVec_fin2_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (α : Fin 2) :
    (M *ᵥ v) α = M α α * v α + M α (otherDot α) * v (otherDot α) := by
  rw [Matrix.mulVec, dotProduct, sum_fin2_otherDot]

private theorem gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β :=
  rfl

private theorem oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 :=
  rfl

private theorem oneBodyResEnergyZero_eq (dqd : DoubleQuantumDot) :
    dqd.oneBodyResEnergyZero = dqd.epsBar - Complex.I * dqd.gammaBar :=
  rfl

private theorem twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar :=
  rfl

private theorem couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) :=
  rfl

private theorem hasDerivAt_cexp_affine (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ) + b))
      (a * Complex.exp (a * (x : ℂ) + b)) x := by
  have hlin : HasDerivAt (fun w : ℂ ↦ a * w + b) a x := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul a).add_const b
  simpa [mul_comm] using hlin.cexp.comp_ofReal

private theorem tendsto_cexp_affine_nhds (a b : ℂ) (x₀ : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Complex.exp (a * (x : ℂ) + b))
      (nhds x₀) (nhds (Complex.exp (a * (x₀ : ℂ) + b))) :=
  (hasDerivAt_cexp_affine a b x₀).continuousAt.tendsto

namespace DoubleQuantumDot

/-! ### Non-Hermitian effective Hamiltonian (Appendix A.1) -/

/-- Non-Hermitian effective one-body Hamiltonian $H_{\mathrm{eff}}$ on the two quantum dots,
with diagonal entries $\epsilon_{\mathrm{d}\alpha} - \mathrm{i}\Gamma_{\alpha\alpha}$ and
off-diagonal entries $v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}}$. -/
noncomputable def effectiveHamiltonian (dqd : DoubleQuantumDot) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun α β ↦
    if α = β then (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α
    else dqd.vPrimeDot α - Complex.I * dqd.gamma α β

@[simp]
theorem effectiveHamiltonian_apply (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.effectiveHamiltonian α β =
      if α = β then (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α
      else dqd.vPrimeDot α - Complex.I * dqd.gamma α β :=
  rfl

theorem effectiveHamiltonian_diag (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.effectiveHamiltonian α α = (dqd.epsD α : ℂ) - Complex.I * dqd.gamma α α := by
  simp [effectiveHamiltonian_apply]

theorem effectiveHamiltonian_otherDot (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.effectiveHamiltonian α (otherDot α) =
      dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α) := by
  have hne : α ≠ otherDot α := (otherDot_ne α).symm
  simp [effectiveHamiltonian_apply, hne]

/-- The trace of the effective Hamiltonian equals $2 E_R^{(1)0} =
2(\overline{\epsilon}_{\mathrm{d}} - \mathrm{i}\overline{\Gamma})$. -/
theorem effectiveHamiltonian_trace (dqd : DoubleQuantumDot) :
    Matrix.trace dqd.effectiveHamiltonian = 2 * dqd.oneBodyResEnergyZero := by
  rw [Matrix.trace, sum_fin2]
  change dqd.effectiveHamiltonian 0 0 + dqd.effectiveHamiltonian 1 1 =
    2 * dqd.oneBodyResEnergyZero
  rw [effectiveHamiltonian_diag, effectiveHamiltonian_diag, oneBodyResEnergyZero_eq]
  have heps : (dqd.epsBar : ℂ) = ((dqd.epsD 0 : ℂ) + (dqd.epsD 1 : ℂ)) / 2 := by
    rw [dqd.epsBar_eq_alpha 0]
    push_cast
    rfl
  rw [heps, dqd.gammaBar_eq]
  ring

/-- Characteristic determinant $\det(E I - H_{\mathrm{eff}}) =
(E - E_R^{(1)+})(E - E_R^{(1)-})$ of the effective one-body Hamiltonian. -/
theorem effectiveHamiltonian_charDet (dqd : DoubleQuantumDot) (E : ℂ) :
    Matrix.det (E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dqd.effectiveHamiltonian) =
      (E - dqd.oneBodyResEnergy .pos) * (E - dqd.oneBodyResEnergy .neg) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ↓reduceIte, mul_one, zero_ne_one, mul_zero, zero_sub, one_ne_zero]
  change (E - dqd.effectiveHamiltonian 0 0) * (E - dqd.effectiveHamiltonian 1 1) -
      (-dqd.effectiveHamiltonian 0 (otherDot 0)) * (-dqd.effectiveHamiltonian 1 (otherDot 1)) =
    (E - dqd.oneBodyResEnergy .pos) * (E - dqd.oneBodyResEnergy .neg)
  simp only [effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
  simp only [otherDot_zero, otherDot_one]
  have hE0 : (dqd.epsD 0 : ℂ) - Complex.I * dqd.gamma 0 0 =
      dqd.oneBodyResEnergy .pos - Complex.I * dqd.lambda 0 .pos := by
    rw [dqd.oneBodyResEnergy_eq_lambda 0 .pos]
    ring
  have hE1 : (dqd.epsD 1 : ℂ) - Complex.I * dqd.gamma 1 1 =
      dqd.oneBodyResEnergy .pos - Complex.I * dqd.lambda 1 .pos := by
    rw [dqd.oneBodyResEnergy_eq_lambda 1 .pos]
    ring
  have hprod : -(dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) *
      -(dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) =
      -(dqd.lambda 0 .pos * dqd.lambda 1 .pos) := by
    have hmul := dqd.lambda_mul_otherDot 0 .pos
    rw [otherDot_zero] at hmul
    rw [neg_mul_neg, hmul, ← neg_mul, neg_neg]
  have hdiff : dqd.oneBodyResEnergy .neg =
      dqd.oneBodyResEnergy .pos - Complex.I * (dqd.lambda 0 .pos + dqd.lambda 1 .pos) := by
    have hsub := dqd.lambda_sub_flip 0 .pos
    simp only [BranchSign.flip_pos, etaSigned_pos] at hsub
    have h1 : dqd.lambda 1 .pos = -dqd.lambda 0 .neg := by
      simpa [otherDot_zero] using dqd.lambda_otherDot 0 .pos
    rw [oneBodyResEnergy_eq, oneBodyResEnergy_eq, etaSigned_pos, etaSigned_neg, h1, ← hsub]
    ring
  rw [hE0, hE1, hprod, hdiff]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Each one-body resonance energy $E_R^{(1)s}$ is an eigenvalue of $H_{\mathrm{eff}}$. -/
theorem effectiveHamiltonian_det_sub_resEnergy_eq_zero
    (dqd : DoubleQuantumDot) (s : BranchSign) :
    Matrix.det (dqd.oneBodyResEnergy s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      dqd.effectiveHamiltonian) = 0 := by
  rw [dqd.effectiveHamiltonian_charDet]
  cases s <;> simp

/-! ### One-body stationary resonant states (Appendix A.1) -/

/-- Quantum-dot amplitude $e_{\alpha, R}^s = \frac{1}{\eta_{\overline{s}}} \bigl(\psi_\alpha
\lambda_{\alpha,\overline{s}} + \psi_{\overline{\alpha}} \mathrm{i}(v'_\alpha -
\mathrm{i}\Gamma_{\alpha\overline{\alpha}})\bigr)$ of the one-body stationary resonant state. -/
noncomputable def oneBodyStationaryResDot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) : ℂ :=
  (1 / dqd.etaSigned s.flip) *
    (ψ α * dqd.lambda α s.flip +
      ψ (otherDot α) * Complex.I *
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)))

/-- Lead wavefunction $g_{m, R}^s(x) = \sum_\alpha \psi_{\overline{\alpha}} y_{m\alpha,\overline{s}}
\e^{\mathrm{i} E_R^{(1)s} x} \theta(x)$ of the one-body stationary resonant state. -/
noncomputable def oneBodyStationaryResLead
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) (x : ℝ) : ℂ :=
  (∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip) *
    Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) * heavisideHalf x

/-- Eigenvector ratio identity
$\mathrm{i}\lambda_{\alpha, s} e_{\alpha, R}^s = (v'_\alpha -
\mathrm{i}\Gamma_{\alpha\overline{\alpha}}) e_{\overline{\alpha}, R}^s$. -/
theorem oneBodyStationaryResDot_ratio
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) :
    Complex.I * dqd.lambda α s * dqd.oneBodyStationaryResDot ψ s α =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        dqd.oneBodyStationaryResDot ψ s (otherDot α) := by
  rw [oneBodyStationaryResDot, oneBodyStationaryResDot, otherDot_otherDot]
  have h1 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 := dqd.lambda_mul_flip α s
  have h3 : dqd.lambda (otherDot α) s.flip = -dqd.lambda α s := by
    rw [dqd.lambda_otherDot, BranchSign.flip_flip]
  rw [h3]
  have hnum : Complex.I * dqd.lambda α s *
      (ψ α * dqd.lambda α s.flip +
        ψ (otherDot α) * Complex.I *
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) =
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (ψ (otherDot α) * (-dqd.lambda α s) +
          ψ α * Complex.I *
            (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α)) := by
    linear_combination (Complex.I * ψ α) * h2 +
      (ψ (otherDot α) * dqd.lambda α s *
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) * h1
  linear_combination (1 / dqd.etaSigned s.flip) * hnum

/-- Eigenvector equation $H_{\mathrm{eff}} e_R^s = E_R^{(1)s} e_R^s$ for the one-body stationary
resonant state on the double quantum dot. -/
theorem effectiveHamiltonian_mulVec_oneBodyStationaryResDot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) :
    dqd.effectiveHamiltonian *ᵥ dqd.oneBodyStationaryResDot ψ s =
      dqd.oneBodyResEnergy s • dqd.oneBodyStationaryResDot ψ s := by
  ext α
  rw [Pi.smul_apply, smul_eq_mul, mulVec_fin2_apply]
  simp only [effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
  have hE := dqd.oneBodyResEnergy_eq_lambda α s
  have hrat := dqd.oneBodyStationaryResDot_ratio ψ s α
  linear_combination -hrat - dqd.oneBodyStationaryResDot ψ s α * hE

/-- Completeness sum $\sum_{s = \pm} e_{\alpha, R}^s = \psi_\alpha$ for $\eta \neq 0$. -/
theorem sum_oneBodyStationaryResDot
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (ψ : Fin 2 → ℂ) (α : Fin 2) :
    (∑ s : BranchSign, dqd.oneBodyStationaryResDot ψ s α) = ψ α := by
  rw [sum_branchSign]
  simp only [oneBodyStationaryResDot, BranchSign.flip_pos, BranchSign.flip_neg,
    etaSigned_neg, etaSigned_pos]
  have hsub : dqd.lambda α .pos - dqd.lambda α .neg = dqd.eta := by
    have h := dqd.lambda_sub_flip α .pos
    simpa [BranchSign.flip_pos, etaSigned_pos] using h
  have hinv : (1 / dqd.eta) * dqd.eta = 1 := one_div_mul_cancel hη
  linear_combination (ψ α / dqd.eta) * hsub + ψ α * hinv

/-- Siegert outgoing-wave boundary condition for the one-body stationary resonant state:
$g_{m, R}^s(x) = 0$ for all $x < 0$ (no incident wave). -/
theorem oneBodyStationaryResLead_siegert
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2)
    {x : ℝ} (hx : x < 0) :
    dqd.oneBodyStationaryResLead ψ s m x = 0 := by
  simp [oneBodyStationaryResLead, heavisideHalf_neg hx]

private theorem neg_I_mul_sum_v_mul_oneBodyStationaryResDot
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) :
    -Complex.I * ∑ α : Fin 2, dqd.v m α * dqd.oneBodyStationaryResDot ψ s α =
      ∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip := by
  simp only [sum_fin2, oneBodyStationaryResDot, couplingY_eq, otherDot_zero, otherDot_one,
    BranchSign.flip_flip]
  have h0 : dqd.lambda 0 s = -dqd.lambda 1 s.flip := by
    simpa [otherDot_one] using dqd.lambda_otherDot 1 s
  have h1 : dqd.lambda 1 s = -dqd.lambda 0 s.flip := by
    simpa [otherDot_zero] using dqd.lambda_otherDot 0 s
  rw [h0, h1]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Junction matching and midpoint conditions at $x = 0$ for the one-body stationary resonant
state: $g_{m, R}^s(0+) - g_{m, R}^s(0-) = -\mathrm{i} \sum_\alpha v_{m\alpha} e_{\alpha, R}^s$
and $g_{m, R}^s(0) = \frac{1}{2}\bigl(g_{m, R}^s(0+) + g_{m, R}^s(0-)\bigr)$. -/
theorem oneBodyStationaryResLead_matching
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) :
    ∃ gPlus gMinus : ℂ,
      Filter.Tendsto (fun x : ℝ ↦ dqd.oneBodyStationaryResLead ψ s m x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
      Filter.Tendsto (fun x : ℝ ↦ dqd.oneBodyStationaryResLead ψ s m x)
        (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
      gPlus - gMinus =
        -Complex.I * ∑ α : Fin 2, dqd.v m α * dqd.oneBodyStationaryResDot ψ s α ∧
      dqd.oneBodyStationaryResLead ψ s m 0 = (1 / 2 : ℂ) * (gPlus + gMinus) := by
  set c : ℂ := ∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip
  refine ⟨c, 0, ?_, ?_, ?_, ?_⟩
  · have hexp : Filter.Tendsto
        (fun x : ℝ ↦ Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) + 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_cexp_affine_nhds (Complex.I * dqd.oneBodyResEnergy s) 0 0)
    have hstep : Filter.Tendsto (fun x : ℝ ↦ (heavisideHalf x : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_heavisideHalf_nhdsWithin_Ioi
    simpa [oneBodyStationaryResLead, c] using (hexp.const_mul c).mul hstep
  · refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx ↦
      (dqd.oneBodyStationaryResLead_siegert ψ s m hx).symm
  · rw [sub_zero]
    exact (dqd.neg_I_mul_sum_v_mul_oneBodyStationaryResDot ψ s m).symm
  · simp [oneBodyStationaryResLead, c]
    ring

/-- Spatial Schrödinger equation $\frac{1}{\mathrm{i}} \partial_x g_{m, R}^s(x) =
E_R^{(1)s} g_{m, R}^s(x)$ for $x > 0$. -/
theorem oneBodyStationaryResLead_ode_pos
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ dqd.oneBodyStationaryResLead ψ s m y)
      (Complex.I * dqd.oneBodyResEnergy s * dqd.oneBodyStationaryResLead ψ s m x) x := by
  set c : ℂ := ∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ c * Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (y : ℂ) + 0))
      (Complex.I * dqd.oneBodyResEnergy s *
        (c * Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) + 0))) x := by
    have h1 := (hasDerivAt_cexp_affine (Complex.I * dqd.oneBodyResEnergy s) 0 x).const_mul c
    convert h1 using 1
    ring
  have hev : (fun y : ℝ ↦ dqd.oneBodyStationaryResLead ψ s m y) =ᶠ[nhds x]
      fun y : ℝ ↦ c * Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (y : ℂ) + 0) := by
    filter_upwards [eventuallyEq_heavisideHalf_of_pos hx] with y hy
    simp [oneBodyStationaryResLead, c, hy]
  have hderiv' := hderiv.congr_of_eventuallyEq hev
  simpa [oneBodyStationaryResLead, c, heavisideHalf_pos hx] using hderiv'

/-- Time-independent dot Schrödinger equation
$(E_R^{(1)s} - \epsilon_{\mathrm{d}\alpha}) e_{\alpha, R}^s - v'_\alpha e_{\overline{\alpha}, R}^s
= \sum_m v_{m\alpha}^* g_{m, R}^s(0)$. -/
theorem oneBodyStationaryResDot_timeIndep_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) :
    (dqd.oneBodyResEnergy s - (dqd.epsD α : ℂ)) * dqd.oneBodyStationaryResDot ψ s α -
      dqd.vPrimeDot α * dqd.oneBodyStationaryResDot ψ s (otherDot α) =
      ∑ m : Fin 2, star (dqd.v m α) * dqd.oneBodyStationaryResLead ψ s m 0 := by
  have heig := congr_fun (dqd.effectiveHamiltonian_mulVec_oneBodyStationaryResDot ψ s) α
  rw [Pi.smul_apply, smul_eq_mul, mulVec_fin2_apply] at heig
  simp only [effectiveHamiltonian_diag, effectiveHamiltonian_otherDot] at heig
  have h1 : (dqd.oneBodyResEnergy s - (dqd.epsD α : ℂ)) * dqd.oneBodyStationaryResDot ψ s α -
      dqd.vPrimeDot α * dqd.oneBodyStationaryResDot ψ s (otherDot α) =
      -Complex.I * (dqd.gamma α α * dqd.oneBodyStationaryResDot ψ s α +
        dqd.gamma α (otherDot α) * dqd.oneBodyStationaryResDot ψ s (otherDot α)) := by
    linear_combination -heig
  rw [h1]
  have hrhs : (∑ m : Fin 2, star (dqd.v m α) * dqd.oneBodyStationaryResLead ψ s m 0) =
      ∑ m : Fin 2, star (dqd.v m α) *
        ((-Complex.I * ∑ β : Fin 2, dqd.v m β * dqd.oneBodyStationaryResDot ψ s β) *
          (1 / 2 : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlead : dqd.oneBodyStationaryResLead ψ s m 0 =
        (∑ β : Fin 2, ψ (otherDot β) * dqd.couplingY m β s.flip) * (1 / 2 : ℂ) := by
      simp [oneBodyStationaryResLead]
    rw [hlead, dqd.neg_I_mul_sum_v_mul_oneBodyStationaryResDot ψ s m]
  rw [hrhs]
  simp only [gamma_eq, sum_fin2]
  induction α using Fin.cases with
  | zero =>
    simp only [otherDot_zero]
    ring
  | succ i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change -Complex.I *
        ((1 / 2 : ℂ) * (star (dqd.v 0 1) * dqd.v 0 1 + star (dqd.v 1 1) * dqd.v 1 1) *
            dqd.oneBodyStationaryResDot ψ s 1 +
          (1 / 2 : ℂ) * (star (dqd.v 0 1) * dqd.v 0 (otherDot 1) +
            star (dqd.v 1 1) * dqd.v 1 (otherDot 1)) *
            dqd.oneBodyStationaryResDot ψ s (otherDot 1)) =
      star (dqd.v 0 1) *
          ((-Complex.I * (dqd.v 0 0 * dqd.oneBodyStationaryResDot ψ s 0 +
            dqd.v 0 1 * dqd.oneBodyStationaryResDot ψ s 1)) * (1 / 2 : ℂ)) +
        star (dqd.v 1 1) *
          ((-Complex.I * (dqd.v 1 0 * dqd.oneBodyStationaryResDot ψ s 0 +
            dqd.v 1 1 * dqd.oneBodyStationaryResDot ψ s 1)) * (1 / 2 : ℂ))
    simp only [otherDot_one]
    ring

/-! ### Exceptional-point eigenvector coalescence and diabolic-point sharpness -/

/-- At $\eta = 0$, the effective Hamiltonian differs from the scalar matrix $E_R^{(1)0} I$ if and
only if at least one off-diagonal coupling $v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}}$
is nonzero. -/
theorem effectiveHamiltonian_ne_scalar_iff_of_eta_eq_zero
    (dqd : DoubleQuantumDot) (hη : dqd.eta = 0) :
    dqd.effectiveHamiltonian ≠ dqd.oneBodyResEnergyZero • (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
      dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1 ≠ 0 ∨
        dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0 ≠ 0 := by
  have hdiag : ∀ α : Fin 2, dqd.effectiveHamiltonian α α - dqd.oneBodyResEnergyZero =
      -Complex.I * dqd.lambdaZero α := by
    intro α
    rw [effectiveHamiltonian_diag, dqd.oneBodyResEnergyZero_eq_lambdaZero α]
    ring
  have hlam0_sq : dqd.lambdaZero 0 ^ 2 =
      (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 1) *
        (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 0) := by
    simpa [otherDot_zero, otherDot_one] using dqd.lambdaZero_sq_of_eta_eq_zero 0 hη
  constructor
  · intro hne
    by_contra! hzero
    apply hne
    ext α β
    fin_cases α <;> fin_cases β
    · change dqd.effectiveHamiltonian 0 0 = dqd.oneBodyResEnergyZero * 1
      have hlam0 : dqd.lambdaZero 0 = 0 := by
        rw [hzero.1, hzero.2, mul_zero] at hlam0_sq
        exact sq_eq_zero_iff.mp hlam0_sq
      have hd := hdiag 0
      rw [hlam0, mul_zero, sub_eq_zero] at hd
      rw [hd, mul_one]
    · change dqd.effectiveHamiltonian 0 1 = dqd.oneBodyResEnergyZero * 0
      rw [← otherDot_zero, effectiveHamiltonian_otherDot, mul_zero]
      exact hzero.1
    · change dqd.effectiveHamiltonian 1 0 = dqd.oneBodyResEnergyZero * 0
      rw [← otherDot_one, effectiveHamiltonian_otherDot, mul_zero]
      exact hzero.2
    · change dqd.effectiveHamiltonian 1 1 = dqd.oneBodyResEnergyZero * 1
      have hlam0 : dqd.lambdaZero 0 = 0 := by
        rw [hzero.1, hzero.2, mul_zero] at hlam0_sq
        exact sq_eq_zero_iff.mp hlam0_sq
      have hlam1 : dqd.lambdaZero 1 = 0 := by
        have h := dqd.lambdaZero_otherDot 0
        rw [otherDot_zero, hlam0, neg_zero] at h
        exact h
      have hd := hdiag 1
      rw [hlam1, mul_zero, sub_eq_zero] at hd
      rw [hd, mul_one]
  · rintro (h01 | h10) heq
    · have h := congr_fun (congr_fun heq 0) 1
      change dqd.effectiveHamiltonian 0 1 = dqd.oneBodyResEnergyZero * 0 at h
      rw [← otherDot_zero, effectiveHamiltonian_otherDot, mul_zero] at h
      exact h01 h
    · have h := congr_fun (congr_fun heq 1) 0
      change dqd.effectiveHamiltonian 1 0 = dqd.oneBodyResEnergyZero * 0 at h
      rw [← otherDot_one, effectiveHamiltonian_otherDot, mul_zero] at h
      exact h10 h

/-- Eigenvector coalescence at an exceptional point ($\eta = 0$ and
$H_{\mathrm{eff}} \neq E_R^{(1)0} I$): any two eigenvectors of $H_{\mathrm{eff}}$ for the merged
eigenvalue $E_R^{(1)0}$ are linearly dependent over $\mathbb{C}$. -/
theorem effectiveHamiltonian_eigenvectors_collinear_of_eta_eq_zero
    (dqd : DoubleQuantumDot) (_hη : dqd.eta = 0)
    (hne : dqd.effectiveHamiltonian ≠ dqd.oneBodyResEnergyZero • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (u w : Fin 2 → ℂ)
    (hu : dqd.effectiveHamiltonian *ᵥ u = dqd.oneBodyResEnergyZero • u)
    (hw : dqd.effectiveHamiltonian *ᵥ w = dqd.oneBodyResEnergyZero • w) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • w = 0 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    dqd.effectiveHamiltonian - dqd.oneBodyResEnergyZero • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM_ne : M ≠ 0 := sub_ne_zero.mpr hne
  have hMu : M *ᵥ u = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_self]
  have hMw : M *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw, sub_self]
  have hMu0 : M 0 0 * u 0 + M 0 1 * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, sum_fin2] using congr_fun hMu 0
  have hMu1 : M 1 0 * u 0 + M 1 1 * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, sum_fin2] using congr_fun hMu 1
  have hMw0 : M 0 0 * w 0 + M 0 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, sum_fin2] using congr_fun hMw 0
  have hMw1 : M 1 0 * w 0 + M 1 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, sum_fin2] using congr_fun hMw 1
  set d : ℂ := u 0 * w 1 - u 1 * w 0
  have hd00 : M 0 0 * d = 0 := by
    linear_combination w 1 * hMu0 - u 1 * hMw0
  have hd01 : M 0 1 * d = 0 := by
    linear_combination u 0 * hMw0 - w 0 * hMu0
  have hd10 : M 1 0 * d = 0 := by
    linear_combination w 1 * hMu1 - u 1 * hMw1
  have hd11 : M 1 1 * d = 0 := by
    linear_combination u 0 * hMw1 - w 0 * hMu1
  have hd_zero : d = 0 := by
    by_contra hd
    apply hM_ne
    ext α β
    fin_cases α <;> fin_cases β
    · exact (mul_eq_zero.mp hd00).resolve_right hd
    · exact (mul_eq_zero.mp hd01).resolve_right hd
    · exact (mul_eq_zero.mp hd10).resolve_right hd
    · exact (mul_eq_zero.mp hd11).resolve_right hd
  by_cases hu0 : u 0 = 0
  · by_cases hu1 : u 1 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      ext α
      fin_cases α <;> simp [hu0, hu1]
    · refine ⟨w 1, -u 1, Or.inr (neg_ne_zero.mpr hu1), ?_⟩
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · change w 1 * u 0 + -u 1 * w 0 = 0
        calc
          w 1 * u 0 + -u 1 * w 0 = d := by simp only [d]; ring
          _ = 0 := hd_zero
      · change w 1 * u 1 + -u 1 * w 1 = 0
        ring
  · refine ⟨w 0, -u 0, Or.inr (neg_ne_zero.mpr hu0), ?_⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change w 0 * u 0 + -u 0 * w 0 = 0
      ring
    · change w 0 * u 1 + -u 0 * w 1 = 0
      calc
        w 0 * u 1 + -u 0 * w 1 = -d := by simp only [d]; ring
        _ = 0 := by rw [hd_zero, neg_zero]

/-- Specialization to the parallel-coupled DQD benchmark at its exceptional point
$\Gamma = |\epsilon| > 0$: any two eigenvectors for $E_R^{(1)0}$ are linearly dependent. -/
theorem parallelDQD_exceptional_eigenvectors_collinear
    (v eps uPrime : ℝ) (hv : v ≠ 0) (hEP : v ^ 2 = |eps|)
    (u w : Fin 2 → ℂ)
    (hu : (parallelDQD v eps uPrime).effectiveHamiltonian *ᵥ u =
      (parallelDQD v eps uPrime).oneBodyResEnergyZero • u)
    (hw : (parallelDQD v eps uPrime).effectiveHamiltonian *ᵥ w =
      (parallelDQD v eps uPrime).oneBodyResEnergyZero • w) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • w = 0 := by
  have hv4 : v ^ 4 = eps ^ 2 := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = |eps| ^ 2 := by rw [hEP]
      _ = eps ^ 2 := sq_abs eps
  have hη : (parallelDQD v eps uPrime).eta = 0 :=
    (parallelDQD_eta_eq_zero_iff v eps uPrime).mpr hv4
  have hne : (parallelDQD v eps uPrime).effectiveHamiltonian ≠
      (parallelDQD v eps uPrime).oneBodyResEnergyZero • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [effectiveHamiltonian_ne_scalar_iff_of_eta_eq_zero _ hη]
    left
    have hvPrime : (parallelDQD v eps uPrime).vPrimeDot 0 = 0 := rfl
    rw [hvPrime, parallelDQD_gamma, zero_sub, neg_ne_zero, mul_ne_zero_iff]
    exact ⟨Complex.I_ne_zero, pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv)⟩
  exact effectiveHamiltonian_eigenvectors_collinear_of_eta_eq_zero
    (parallelDQD v eps uPrime) hη hne u w hu hw

/-- Sharpness witness for `effectiveHamiltonian_eigenvectors_collinear_of_eta_eq_zero`: at a
diabolic point where $\eta = 0$ and $H_{\mathrm{eff}} = E_R^{(1)0} I$ (even with all lead-dot
couplings $v_{m\alpha} \neq 0$ and $\overline{\Gamma} > 0$), two linearly independent eigenvectors
exist for $E_R^{(1)0}$. -/
theorem exists_diabolic_eta_eq_zero_independent_eigenvectors :
    ∃ (dqd : DoubleQuantumDot) (u w : Fin 2 → ℂ),
      dqd.eta = 0 ∧
      0 < dqd.gammaBar ∧
      (∀ m α : Fin 2, dqd.v m α ≠ 0) ∧
      dqd.effectiveHamiltonian *ᵥ u = dqd.oneBodyResEnergyZero • u ∧
      dqd.effectiveHamiltonian *ᵥ w = dqd.oneBodyResEnergyZero • w ∧
      ¬ ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • w = 0 := by
  let dqd : DoubleQuantumDot :=
    { v := fun m α ↦ if m = 1 ∧ α = 1 then -1 else 1
      vPrime := 0
      epsD := fun _ ↦ 0
      uPrime := 1 }
  have hg00 : dqd.gamma 0 0 = 1 := by
    simp [dqd, gamma_eq]
  have hg11 : dqd.gamma 1 1 = 1 := by
    simp [dqd, gamma_eq]
    norm_num
  have hg01 : dqd.gamma 0 1 = 0 := by
    simp [dqd, gamma_eq]
  have hg10 : dqd.gamma 1 0 = 0 := by
    simp [dqd, gamma_eq]
  have hη : dqd.eta = 0 := by
    have hsq : dqd.etaSq = 0 := by
      change (Complex.I * (dqd.deltaEps 0 : ℂ) + (dqd.deltaGamma 0 : ℂ)) ^ 2 -
        4 * (dqd.vPrime - Complex.I * dqd.gamma 0 1) *
          (star dqd.vPrime - Complex.I * dqd.gamma 1 0) = 0
      have hdEps : dqd.deltaEps 0 = 0 := by
        change dqd.epsD 0 - dqd.epsD (otherDot 0) = 0
        simp [dqd]
      have hdGam : (dqd.deltaGamma 0 : ℂ) = 0 := by
        rw [dqd.coe_deltaGamma 0, otherDot_zero, hg00, hg11, sub_self]
      have hvp : dqd.vPrime = 0 := rfl
      rw [hdEps, hdGam, hvp, hg01, hg10]
      simp
    have h : dqd.eta = Complex.sqrt dqd.etaSq := rfl
    rw [h, hsq, Complex.sqrt_zero]
  have hgBarC : (dqd.gammaBar : ℂ) = 1 := by
    rw [dqd.gammaBar_eq, hg00, hg11]
    norm_num
  have hgBar : dqd.gammaBar = 1 := by
    exact_mod_cast hgBarC
  have hE0 : dqd.oneBodyResEnergyZero = -Complex.I := by
    have heps : dqd.epsBar = 0 := by
      rw [dqd.epsBar_eq_alpha 0]
      simp [dqd]
    rw [oneBodyResEnergyZero_eq, heps, hgBarC]
    simp
  refine ⟨dqd, ![1, 0], ![0, 1], hη, by linarith, ?_, ?_, ?_, ?_⟩
  · intro m α
    fin_cases m <;> fin_cases α <;> simp [dqd]
  · ext α
    fin_cases α
    · rw [mulVec_fin2_apply, effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
      simp [hg00, hg01, hE0, dqd]
    · rw [mulVec_fin2_apply, effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
      simp [hg10, hg11, hE0, dqd]
  · ext α
    fin_cases α
    · rw [mulVec_fin2_apply, effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
      simp [hg00, hg01, hE0, dqd]
    · rw [mulVec_fin2_apply, effectiveHamiltonian_diag, effectiveHamiltonian_otherDot]
      simp [hg10, hg11, hE0, dqd]
  · rintro ⟨a, b, hab, hcomb⟩
    have h0 := congr_fun hcomb 0
    have h1 := congr_fun hcomb 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, Pi.zero_apply] at h0 h1
    rcases hab with ha | hb
    · exact ha h0
    · exact hb h1

/-! ### Spatial divergence (non-$L^2$-normalizability) of stationary resonant states -/

/-- When $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$, both one-body resonance energies have
strictly negative imaginary part $\mathrm{Im}(E_R^{(1)s}) < 0$. -/
theorem oneBodyResEnergy_im_neg_of_lt_gammaBar
    (dqd : DoubleQuantumDot) (h : |dqd.eta.re| / 2 < dqd.gammaBar) (s : BranchSign) :
    (dqd.oneBodyResEnergy s).im < 0 := by
  cases s
  · have him : (dqd.oneBodyResEnergy .pos).im = -dqd.gammaBar + dqd.eta.re / 2 := by
      simp [oneBodyResEnergy_eq, div_eq_mul_inv]
    linarith [le_abs_self dqd.eta.re]
  · have him : (dqd.oneBodyResEnergy .neg).im = -dqd.gammaBar - dqd.eta.re / 2 := by
      simp [oneBodyResEnergy_eq, div_eq_mul_inv]
      ring
    linarith [neg_le_abs dqd.eta.re]

/-- Spatial $L^2$ divergence of the one-body stationary resonant state: when
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$ and the outgoing amplitude is nonzero,
$x \mapsto |g_{m, R}^s(x)|^2$ grows exponentially for $x > 0$ and is not Lebesgue integrable on
$\mathbb{R}$. -/
theorem not_integrable_normSq_oneBodyStationaryResLead
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar)
    (hc : ∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip ≠ 0) :
    ¬ MeasureTheory.Integrable
      (fun x : ℝ ↦ Complex.normSq (dqd.oneBodyStationaryResLead ψ s m x)) := by
  intro hint
  set c : ℂ := ∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip
  have hc_pos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
  have him_neg : (dqd.oneBodyResEnergy s).im < 0 :=
    dqd.oneBodyResEnergy_im_neg_of_lt_gammaBar hdecay s
  have hbound : ∀ x ∈ Set.Ioi (0 : ℝ),
      Complex.normSq c ≤ Complex.normSq (dqd.oneBodyStationaryResLead ψ s m x) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hlead : dqd.oneBodyStationaryResLead ψ s m x =
        c * Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)) := by
      simp [oneBodyStationaryResLead, c, heavisideHalf_pos hx_pos]
    rw [hlead, Complex.normSq_mul]
    have hexp_ge :
        1 ≤ Complex.normSq (Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hre : (Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)).re =
          -(dqd.oneBodyResEnergy s).im * x := by
        simp [mul_comm]
      rw [hre]
      have h1 : 1 ≤ Real.exp (-(dqd.oneBodyResEnergy s).im * x) :=
        Real.one_le_exp (mul_pos (neg_pos.mpr him_neg) hx_pos).le
      nlinarith
    exact le_mul_of_one_le_right hc_pos.le hexp_ge
  have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ Complex.normSq c) (Set.Ioi 0) := by
    refine hint.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc_pos.le]
    exact hbound x hx
  rw [MeasureTheory.integrableOn_const_iff] at hconst_int
  have hvol : MeasureTheory.volume (Set.Ioi (0 : ℝ)) < ⊤ :=
    hconst_int.resolve_left (eNorm_ne_zero.mpr hc_pos.ne')
  rw [Real.volume_Ioi] at hvol
  exact lt_irrefl ⊤ hvol

/-! ### Two-body stationary resonant states (Appendix A.2) -/

/-- Two-lead amplitude $g_{m_1 m_2, R}(x_1, x_2) = \mathrm{i} \sum_{Q,\alpha,s} (-1)^\alpha
\mathrm{sgn}(Q) v_{m_{Q_1}\alpha} y_{m_{Q_2}\alpha, s}
\e^{\mathrm{i}(U' + E_R^{(1)\overline{s}})(x_{Q_2} - x_{Q_1}) + \mathrm{i} E_R^{(2)} x_{Q_1}}
\theta(x_{Q_2} - x_{Q_1}) \theta(x_{Q_1})$ of the two-body stationary resonant state. -/
noncomputable def twoBodyStationaryResLead
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) : ℂ :=
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
    dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
      dqd.couplingY (m (Q 1)) α s *
      Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
        (x (Q 1) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * x (Q 0)) *
      heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))

/-- Mixed lead-dot amplitude $e_{m,\alpha, R}(x) = (-1)^\alpha \sum_s y_{m\alpha, s}
\e^{\mathrm{i}(U' + E_R^{(1)\overline{s}}) x} \theta(x)$ of the two-body stationary resonant
state. -/
noncomputable def twoBodyStationaryResLeadDot
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) : ℂ :=
  dotSign α *
    (∑ s : BranchSign, dqd.couplingY m α s *
      Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x)) *
    heavisideHalf x

end DoubleQuantumDot

/-- Double-occupancy amplitude $f_{\alpha\overline{\alpha}, R} = (-1)^{\overline{\alpha}}$ (with
$f_{\alpha\alpha, R} = 0$) of the two-body stationary resonant state. -/
def twoBodyStationaryResDoubleOcc (α β : Fin 2) : ℂ :=
  if α = β then 0 else dotSign (otherDot α)

@[simp]
theorem twoBodyStationaryResDoubleOcc_diag (α : Fin 2) :
    twoBodyStationaryResDoubleOcc α α = 0 := by
  simp [twoBodyStationaryResDoubleOcc]

@[simp]
theorem twoBodyStationaryResDoubleOcc_otherDot (α : Fin 2) :
    twoBodyStationaryResDoubleOcc α (otherDot α) = dotSign (otherDot α) := by
  have hne : α ≠ otherDot α := (otherDot_ne α).symm
  simp [twoBodyStationaryResDoubleOcc, hne]

/-- Fermionic antisymmetry $f_{\alpha\beta, R} = -f_{\beta\alpha, R}$ of the two-body stationary
double-occupancy amplitude. -/
theorem twoBodyStationaryResDoubleOcc_antisymm (α β : Fin 2) :
    twoBodyStationaryResDoubleOcc α β = -twoBodyStationaryResDoubleOcc β α := by
  fin_cases α <;> fin_cases β <;> simp [twoBodyStationaryResDoubleOcc]

namespace DoubleQuantumDot

private theorem twoBodyStationaryResLead_eq_sub
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) :
    dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ =
      Complex.I *
        ((∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₁ α * dqd.couplingY m₂ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x₂ - x₁) + Complex.I * dqd.twoBodyResEnergy * x₁)) *
          heavisideHalf (x₂ - x₁) * heavisideHalf x₁ -
         (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x₁ - x₂) + Complex.I * dqd.twoBodyResEnergy * x₂)) *
          heavisideHalf (x₁ - x₂) * heavisideHalf x₂) := by
  dsimp only [twoBodyStationaryResLead]
  have hperm := sum_perm_fin2 fun i j : Fin 2 ↦
    (∑ α : Fin 2, ∑ s : BranchSign,
      dotSign α * dqd.v (![m₁, m₂] i) α * dqd.couplingY (![m₁, m₂] j) α s *
        Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
          ((![x₁, x₂] j : ℝ) - (![x₁, x₂] i : ℝ)) +
          Complex.I * dqd.twoBodyResEnergy * (![x₁, x₂] i : ℝ))) *
      heavisideHalf (![x₁, x₂] j - ![x₁, x₂] i) * heavisideHalf (![x₁, x₂] i)
  have hrew :
      (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            ((![x₁, x₂] (Q 1) : ℝ) - (![x₁, x₂] (Q 0) : ℝ)) +
            Complex.I * dqd.twoBodyResEnergy * (![x₁, x₂] (Q 0) : ℝ)) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0))) =
      ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
        ((∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              ((![x₁, x₂] (Q 1) : ℝ) - (![x₁, x₂] (Q 0) : ℝ)) +
              Complex.I * dqd.twoBodyResEnergy * (![x₁, x₂] (Q 0) : ℝ))) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0))) := by
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hrew, hperm]
  simp

/-- Fermionic antisymmetry $g_{m_1 m_2, R}(x_1, x_2) = -g_{m_2 m_1, R}(x_2, x_1)$ of the
two-body stationary lead wavefunction. -/
theorem twoBodyStationaryResLead_antisymm
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) :
    dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ =
      -dqd.twoBodyStationaryResLead m₂ m₁ x₂ x₁ := by
  rw [twoBodyStationaryResLead_eq_sub, twoBodyStationaryResLead_eq_sub]
  ring

/-- Two-body Siegert boundary condition for the two-lead component:
$g_{m_1 m_2, R}(x_1, x_2) = 0$ whenever $x_1 < 0$ or $x_2 < 0$. -/
theorem twoBodyStationaryResLead_siegert
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x₁ x₂ : ℝ} (hx : x₁ < 0 ∨ x₂ < 0) :
    dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ = 0 := by
  have hfirst : ∀ (a b : Fin 2) (y₁ y₂ : ℝ), y₁ < 0 →
      heavisideHalf (y₂ - y₁) * heavisideHalf y₁ = 0 ∧
      heavisideHalf (y₁ - y₂) * heavisideHalf y₂ = 0 := by
    intro _ _ y₁ y₂ hy₁
    refine ⟨by simp [heavisideHalf_neg hy₁], ?_⟩
    rcases lt_or_ge y₂ 0 with hy₂ | hy₂
    · simp [heavisideHalf_neg hy₂]
    · have hsub : y₁ - y₂ < 0 := by linarith
      simp [heavisideHalf_neg hsub]
  rcases hx with hx₁ | hx₂
  · obtain ⟨hA, hB⟩ := hfirst m₁ m₂ x₁ x₂ hx₁
    have h1 : (heavisideHalf (x₂ - x₁) : ℂ) * (heavisideHalf x₁ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hA, Complex.ofReal_zero]
    have h2 : (heavisideHalf (x₁ - x₂) : ℂ) * (heavisideHalf x₂ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hB, Complex.ofReal_zero]
    rw [twoBodyStationaryResLead_eq_sub]
    simp only [mul_assoc, h1, h2, mul_zero, sub_zero]
  · obtain ⟨hA, hB⟩ := hfirst m₂ m₁ x₂ x₁ hx₂
    have h1 : (heavisideHalf (x₂ - x₁) : ℂ) * (heavisideHalf x₁ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hB, Complex.ofReal_zero]
    have h2 : (heavisideHalf (x₁ - x₂) : ℂ) * (heavisideHalf x₂ : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hA, Complex.ofReal_zero]
    rw [twoBodyStationaryResLead_eq_sub]
    simp only [mul_assoc, h1, h2, mul_zero, sub_zero]

private theorem eventuallyEq_heavisideHalf_sub_const {x₀ c : ℝ} (h : x₀ - c ≠ 0) :
    (fun y : ℝ ↦ heavisideHalf (y - c)) =ᶠ[nhds x₀] fun _ ↦ heavisideHalf (x₀ - c) := by
  have hcont : ContinuousAt (fun y : ℝ ↦ y - c) x₀ :=
    (continuous_id.sub continuous_const).continuousAt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (hcont.eventually (eventuallyEq_heavisideHalf_of_neg hlt)).mono fun y hy ↦ by
      change heavisideHalf (y - c) = heavisideHalf (x₀ - c)
      rw [hy, heavisideHalf_neg hlt]
  · exact (hcont.eventually (eventuallyEq_heavisideHalf_of_pos hgt)).mono fun y hy ↦ by
      change heavisideHalf (y - c) = heavisideHalf (x₀ - c)
      rw [hy, heavisideHalf_pos hgt]

private theorem eventuallyEq_heavisideHalf_const_sub {x₀ c : ℝ} (h : c - x₀ ≠ 0) :
    (fun y : ℝ ↦ heavisideHalf (c - y)) =ᶠ[nhds x₀] fun _ ↦ heavisideHalf (c - x₀) := by
  have hcont : ContinuousAt (fun y : ℝ ↦ c - y) x₀ :=
    (continuous_const.sub continuous_id).continuousAt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (hcont.eventually (eventuallyEq_heavisideHalf_of_neg hlt)).mono fun y hy ↦ by
      change heavisideHalf (c - y) = heavisideHalf (c - x₀)
      rw [hy, heavisideHalf_neg hlt]
  · exact (hcont.eventually (eventuallyEq_heavisideHalf_of_pos hgt)).mono fun y hy ↦ by
      change heavisideHalf (c - y) = heavisideHalf (c - x₀)
      rw [hy, heavisideHalf_pos hgt]

private theorem eventuallyEq_heavisideHalf_id {x₀ : ℝ} (h : x₀ ≠ 0) :
    (fun y : ℝ ↦ heavisideHalf y) =ᶠ[nhds x₀] fun _ ↦ heavisideHalf x₀ := by
  simpa using eventuallyEq_heavisideHalf_sub_const (c := 0) (by simpa using h)

/-- Two-body Siegert boundary condition for the mixed lead-dot component:
$e_{m,\alpha, R}(x) = 0$ for $x < 0$. -/
theorem twoBodyStationaryResLeadDot_siegert
    (dqd : DoubleQuantumDot) (m α : Fin 2) {x : ℝ} (hx : x < 0) :
    dqd.twoBodyStationaryResLeadDot m α x = 0 := by
  simp [twoBodyStationaryResLeadDot, heavisideHalf_neg hx]

/-- Junction matching and midpoint rules at $x = 0$ for $e_{m,\alpha, R}(x)$ (for $\eta \neq 0$):
$e_{m,\alpha, R}(0+) - e_{m,\alpha, R}(0-) = \mathrm{i} v_{m\overline{\alpha}}
f_{\alpha\overline{\alpha}, R}$ and
$e_{m,\alpha, R}(0) = \frac{1}{2}\bigl(e_{m,\alpha, R}(0+) + e_{m,\alpha, R}(0-)\bigr)$. -/
theorem twoBodyStationaryResLeadDot_matching
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (m α : Fin 2) :
    ∃ ePlus eMinus : ℂ,
      Filter.Tendsto (fun x : ℝ ↦ dqd.twoBodyStationaryResLeadDot m α x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ePlus) ∧
      Filter.Tendsto (fun x : ℝ ↦ dqd.twoBodyStationaryResLeadDot m α x)
        (nhdsWithin 0 (Set.Iio 0)) (nhds eMinus) ∧
      ePlus - eMinus =
        Complex.I * dqd.v m (otherDot α) * twoBodyStationaryResDoubleOcc α (otherDot α) ∧
      dqd.twoBodyStationaryResLeadDot m α 0 = (1 / 2 : ℂ) * (ePlus + eMinus) := by
  set ePlus : ℂ := dotSign α * ∑ s : BranchSign, dqd.couplingY m α s
  refine ⟨ePlus, 0, ?_, ?_, ?_, ?_⟩
  · have hterm : ∀ s : BranchSign, Filter.Tendsto
        (fun x : ℝ ↦ dqd.couplingY m α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            (x : ℂ) + 0))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (dqd.couplingY m α s * 1)) := by
      intro s
      refine Filter.Tendsto.const_mul _ ?_
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_cexp_affine_nhds
          (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip)) 0 0)
    have hsum : Filter.Tendsto
        (fun x : ℝ ↦ ∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            (x : ℂ) + 0))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ s : BranchSign, dqd.couplingY m α s * 1)) := by
      simp_rw [sum_branchSign]
      exact (hterm .pos).add (hterm .neg)
    have hstep : Filter.Tendsto (fun x : ℝ ↦ (heavisideHalf x : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_heavisideHalf_nhdsWithin_Ioi
    simpa [twoBodyStationaryResLeadDot, ePlus] using (hsum.const_mul (dotSign α)).mul hstep
  · refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx ↦
      (dqd.twoBodyStationaryResLeadDot_siegert m α hx).symm
  · dsimp only [ePlus]
    rw [sub_zero, dqd.sum_couplingY m α hη, twoBodyStationaryResDoubleOcc_otherDot,
      dotSign_otherDot]
    ring
  · simp [twoBodyStationaryResLeadDot, ePlus]
    ring

/-- Junction matching and midpoint rules at $x_2 = 0$ (for $x \neq 0$) for $g_{m_1 m_2, R}(x, x_2)$:
$g_{m_1 m_2, R}(x, 0+) - g_{m_1 m_2, R}(x, 0-) = -\mathrm{i} \sum_\alpha v_{m_2 \alpha}
e_{m_1, \alpha, R}(x)$ and
$g_{m_1 m_2, R}(x, 0) = \frac{1}{2}\bigl(g_{m_1 m_2, R}(x, 0+) + g_{m_1 m_2, R}(x, 0-)\bigr)$. -/
theorem twoBodyStationaryResLead_matching
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    ∃ gPlus gMinus : ℂ,
      Filter.Tendsto (fun y : ℝ ↦ dqd.twoBodyStationaryResLead m₁ m₂ x y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) ∧
      Filter.Tendsto (fun y : ℝ ↦ dqd.twoBodyStationaryResLead m₁ m₂ x y)
        (nhdsWithin 0 (Set.Iio 0)) (nhds gMinus) ∧
      gPlus - gMinus =
        -Complex.I * ∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyStationaryResLeadDot m₁ α x ∧
      dqd.twoBodyStationaryResLead m₁ m₂ x 0 = (1 / 2 : ℂ) * (gPlus + gMinus) := by
  set gPlus : ℂ :=
    -Complex.I * ∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyStationaryResLeadDot m₁ α x
  refine ⟨gPlus, 0, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hgPlus0 : gPlus = 0 := by
        simp [gPlus, dqd.twoBodyStationaryResLeadDot_siegert m₁ _ hx_neg]
      rw [hgPlus0]
      refine tendsto_const_nhds.congr' ?_
      have hmem : Set.Ioo x (-x) ∈ nhds (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨hx_neg, neg_pos.mpr hx_neg⟩
      filter_upwards [nhdsWithin_le_nhds hmem] with y hy
      have hxy : x - y < 0 := by linarith [hy.1, hy.2]
      rw [twoBodyStationaryResLead_eq_sub]
      simp [heavisideHalf_neg hx_neg, heavisideHalf_neg hxy]
    · have hexp : Filter.Tendsto
          (fun y : ℝ ↦ -Complex.I *
            (∑ α : Fin 2, ∑ s : BranchSign,
              dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
                Complex.exp
                  ((-Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) +
                    Complex.I * dqd.twoBodyResEnergy) * (y : ℂ) +
                    Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ))) *
            (heavisideHalf y : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds gPlus) := by
        have hterm : ∀ (α : Fin 2) (s : BranchSign), Filter.Tendsto
            (fun y : ℝ ↦ dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
              Complex.exp
                ((-Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) +
                  Complex.I * dqd.twoBodyResEnergy) * (y : ℂ) +
                  Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
              Complex.exp
                (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)))) := by
          intro α s
          refine Filter.Tendsto.const_mul _ ?_
          simpa using tendsto_nhdsWithin_of_tendsto_nhds
            (tendsto_cexp_affine_nhds
              (-Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) +
                Complex.I * dqd.twoBodyResEnergy)
              (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)) 0)
        have hsum : Filter.Tendsto
            (fun y : ℝ ↦ ∑ α : Fin 2, ∑ s : BranchSign,
              dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
                Complex.exp
                  ((-Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) +
                    Complex.I * dqd.twoBodyResEnergy) * (y : ℂ) +
                    Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (∑ α : Fin 2, ∑ s : BranchSign,
              dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
                Complex.exp
                  (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)))) := by
          simp_rw [sum_fin2, sum_branchSign]
          exact ((hterm 0 .pos).add (hterm 0 .neg)).add ((hterm 1 .pos).add (hterm 1 .neg))
        have hstep : Filter.Tendsto (fun y : ℝ ↦ (heavisideHalf y : ℂ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa only [Function.comp_def, Complex.ofReal_one] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_heavisideHalf_nhdsWithin_Ioi
        have hlim :
            -Complex.I *
              (∑ α : Fin 2, ∑ s : BranchSign,
                dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
                  Complex.exp
                    (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ))) *
              1 = gPlus := by
          simp only [gPlus, twoBodyStationaryResLeadDot, heavisideHalf_pos hx_pos,
            Complex.ofReal_one, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        rw [← hlim]
        exact (hsum.const_mul (-Complex.I)).mul hstep
      refine hexp.congr' ?_
      have hmem : Set.Ioo (-x) x ∈ nhds (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hx_pos, hx_pos⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hy_pos
      have hyx : y - x < 0 := sub_neg.mpr hy.2
      have hxy : 0 < x - y := sub_pos.mpr hy.2
      rw [twoBodyStationaryResLead_eq_sub]
      simp only [heavisideHalf_neg hyx, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
        heavisideHalf_pos hxy, heavisideHalf_pos hy_pos, Complex.ofReal_one, mul_one]
      rw [mul_neg, ← neg_mul]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      congr 1
      ring
  · refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦
      (dqd.twoBodyStationaryResLead_siegert m₁ m₂ (Or.inr hy)).symm
  · simp [gPlus]
  · rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hg0 : dqd.twoBodyStationaryResLead m₁ m₂ x 0 = 0 := by
        rw [twoBodyStationaryResLead_eq_sub]
        simp [heavisideHalf_neg hx_neg]
      have hgPlus0 : gPlus = 0 := by
        simp [gPlus, dqd.twoBodyStationaryResLeadDot_siegert m₁ _ hx_neg]
      rw [hg0, hgPlus0]
      ring
    · have hnx : -x < 0 := neg_lt_zero.mpr hx_pos
      have hsum :
          (∑ α : Fin 2, dqd.v m₂ α * (dotSign α *
            ∑ s : BranchSign, dqd.couplingY m₁ α s *
              Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x))) =
          ∑ α : Fin 2, ∑ s : BranchSign,
            dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
              Complex.exp
                (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rw [twoBodyStationaryResLead_eq_sub]
      simp only [zero_sub, sub_zero, heavisideHalf_neg hnx, Complex.ofReal_zero, mul_zero,
        add_zero, heavisideHalf_pos hx_pos, Complex.ofReal_one, mul_one, heavisideHalf_zero,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      simp only [gPlus, twoBodyStationaryResLeadDot, heavisideHalf_pos hx_pos, Complex.ofReal_one,
        mul_one]
      rw [hsum]
      ring

private theorem hasDerivAt_sum_branchSign
    (f : BranchSign → ℝ → ℂ) (f' : BranchSign → ℂ) (x : ℝ)
    (hf : ∀ s : BranchSign, HasDerivAt (f s) (f' s) x) :
    HasDerivAt (fun y : ℝ ↦ ∑ s : BranchSign, f s y) (∑ s : BranchSign, f' s) x := by
  simp_rw [sum_branchSign]
  exact (hf .pos).add (hf .neg)

/-- Two-body stationary partial differential equation
$\bigl(E_R^{(2)} + \mathrm{i}(\partial_{x_1} + \partial_{x_2})\bigr) g_{m_1 m_2, R}(x_1, x_2)
= 0$ on the open region $x_1 \neq 0, x_2 \neq 0, x_1 \neq x_2$. -/
theorem twoBodyStationaryResLead_pde
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₁₂ : x₁ ≠ x₂) :
    ∃ dg1 dg2 : ℂ,
      HasDerivAt (fun y : ℝ ↦ dqd.twoBodyStationaryResLead m₁ m₂ y x₂) dg1 x₁ ∧
      HasDerivAt (fun y : ℝ ↦ dqd.twoBodyStationaryResLead m₁ m₂ x₁ y) dg2 x₂ ∧
      dqd.twoBodyResEnergy * dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ +
        Complex.I * (dg1 + dg2) = 0 := by
  have hx₂₁ : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
  have hx₁₂' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  set A : BranchSign → ℂ := fun s ↦
    Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip)
  set B : ℂ := Complex.I * dqd.twoBodyResEnergy
  set c₁₂ : BranchSign → ℂ := fun s ↦
    ∑ α : Fin 2, dotSign α * dqd.v m₁ α * dqd.couplingY m₂ α s
  set c₂₁ : BranchSign → ℂ := fun s ↦
    ∑ α : Fin 2, dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s
  set E₁₂ : BranchSign → ℂ := fun s ↦
    Complex.exp (A s * (x₂ - x₁ : ℝ) + B * (x₁ : ℂ))
  set E₂₁ : BranchSign → ℂ := fun s ↦
    Complex.exp (A s * (x₁ - x₂ : ℝ) + B * (x₂ : ℂ))
  set H₁ : ℂ := (heavisideHalf (x₂ - x₁) : ℂ) * (heavisideHalf x₁ : ℂ)
  set H₂ : ℂ := (heavisideHalf (x₁ - x₂) : ℂ) * (heavisideHalf x₂ : ℂ)
  set dg1 : ℂ := Complex.I *
    ((∑ s : BranchSign, c₁₂ s * ((-A s + B) * E₁₂ s)) * H₁ -
     (∑ s : BranchSign, c₂₁ s * (A s * E₂₁ s)) * H₂)
  set dg2 : ℂ := Complex.I *
    ((∑ s : BranchSign, c₁₂ s * (A s * E₁₂ s)) * H₁ -
     (∑ s : BranchSign, c₂₁ s * ((-A s + B) * E₂₁ s)) * H₂)
  refine ⟨dg1, dg2, ?_, ?_, ?_⟩
  · have hd1 : HasDerivAt
        (fun y : ℝ ↦ Complex.I *
          ((∑ s : BranchSign, c₁₂ s *
            Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₂ : ℂ))) * H₁ -
           (∑ s : BranchSign, c₂₁ s *
            Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₂ : ℂ))) * H₂))
        dg1 x₁ := by
      have hs1 : HasDerivAt
          (fun y : ℝ ↦ ∑ s : BranchSign, c₁₂ s *
            Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₂ : ℂ)))
          (∑ s : BranchSign, c₁₂ s * ((-A s + B) * E₁₂ s)) x₁ := by
        refine hasDerivAt_sum_branchSign _ _ x₁ fun s ↦ ?_
        have h := (hasDerivAt_cexp_affine (-A s + B) (A s * (x₂ : ℂ)) x₁).const_mul (c₁₂ s)
        have hexp : (-A s + B) * (x₁ : ℂ) + A s * (x₂ : ℂ) =
            A s * ((x₂ - x₁ : ℝ) : ℂ) + B * (x₁ : ℂ) := by
          push_cast
          ring
        simpa only [E₁₂, hexp] using h
      have hs2 : HasDerivAt
          (fun y : ℝ ↦ ∑ s : BranchSign, c₂₁ s *
            Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₂ : ℂ)))
          (∑ s : BranchSign, c₂₁ s * (A s * E₂₁ s)) x₁ := by
        refine hasDerivAt_sum_branchSign _ _ x₁ fun s ↦ ?_
        have h := (hasDerivAt_cexp_affine (A s) ((-A s + B) * (x₂ : ℂ)) x₁).const_mul (c₂₁ s)
        have hexp : A s * (x₁ : ℂ) + (-A s + B) * (x₂ : ℂ) =
            A s * ((x₁ - x₂ : ℝ) : ℂ) + B * (x₂ : ℂ) := by
          push_cast
          ring
        simpa only [E₂₁, hexp] using h
      exact ((hs1.mul_const H₁).sub (hs2.mul_const H₂)).const_mul Complex.I
    refine hd1.congr_of_eventuallyEq ?_
    have hev1 : (fun y : ℝ ↦ heavisideHalf y) =ᶠ[nhds x₁] fun _ ↦ heavisideHalf x₁ :=
      eventuallyEq_heavisideHalf_id hx₁
    have hev2 : (fun y : ℝ ↦ heavisideHalf (x₂ - y)) =ᶠ[nhds x₁]
        fun _ ↦ heavisideHalf (x₂ - x₁) :=
      eventuallyEq_heavisideHalf_const_sub hx₂₁
    have hev3 : (fun y : ℝ ↦ heavisideHalf (y - x₂)) =ᶠ[nhds x₁]
        fun _ ↦ heavisideHalf (x₁ - x₂) :=
      eventuallyEq_heavisideHalf_sub_const hx₁₂'
    filter_upwards [hev1, hev2, hev3] with y hy1 hy2 hy3
    rw [twoBodyStationaryResLead_eq_sub]
    have hH1 : (heavisideHalf (x₂ - y) : ℂ) * (heavisideHalf y : ℂ) = H₁ := by
      simp [H₁, hy1, hy2]
    have hH2 : (heavisideHalf (y - x₂) : ℂ) * (heavisideHalf x₂ : ℂ) = H₂ := by
      simp [H₂, hy3]
    have hsum1 :
        (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₁ α * dqd.couplingY m₂ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x₂ - y) + Complex.I * dqd.twoBodyResEnergy * y)) =
        ∑ s : BranchSign, c₁₂ s * Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₂ : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [c₁₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      simp only [A, B]
      congr 1
      ring
    have hsum2 :
        (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (y - x₂) + Complex.I * dqd.twoBodyResEnergy * x₂)) =
        ∑ s : BranchSign, c₂₁ s * Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₂ : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [c₂₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      simp only [A, B]
      congr 1
      ring
    rw [mul_assoc _ (heavisideHalf (x₂ - y) : ℂ) (heavisideHalf y : ℂ), hH1,
      mul_assoc _ (heavisideHalf (y - x₂) : ℂ) (heavisideHalf x₂ : ℂ), hH2, hsum1, hsum2]
  · have hd2 : HasDerivAt
        (fun y : ℝ ↦ Complex.I *
          ((∑ s : BranchSign, c₁₂ s *
            Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₁ : ℂ))) * H₁ -
           (∑ s : BranchSign, c₂₁ s *
            Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₁ : ℂ))) * H₂))
        dg2 x₂ := by
      have hs1 : HasDerivAt
          (fun y : ℝ ↦ ∑ s : BranchSign, c₁₂ s *
            Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₁ : ℂ)))
          (∑ s : BranchSign, c₁₂ s * (A s * E₁₂ s)) x₂ := by
        refine hasDerivAt_sum_branchSign _ _ x₂ fun s ↦ ?_
        have h := (hasDerivAt_cexp_affine (A s) ((-A s + B) * (x₁ : ℂ)) x₂).const_mul (c₁₂ s)
        have hexp : A s * (x₂ : ℂ) + (-A s + B) * (x₁ : ℂ) =
            A s * ((x₂ - x₁ : ℝ) : ℂ) + B * (x₁ : ℂ) := by
          push_cast
          ring
        simpa only [E₁₂, hexp] using h
      have hs2 : HasDerivAt
          (fun y : ℝ ↦ ∑ s : BranchSign, c₂₁ s *
            Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₁ : ℂ)))
          (∑ s : BranchSign, c₂₁ s * ((-A s + B) * E₂₁ s)) x₂ := by
        refine hasDerivAt_sum_branchSign _ _ x₂ fun s ↦ ?_
        have h := (hasDerivAt_cexp_affine (-A s + B) (A s * (x₁ : ℂ)) x₂).const_mul (c₂₁ s)
        have hexp : (-A s + B) * (x₂ : ℂ) + A s * (x₁ : ℂ) =
            A s * ((x₁ - x₂ : ℝ) : ℂ) + B * (x₂ : ℂ) := by
          push_cast
          ring
        simpa only [E₂₁, hexp] using h
      exact ((hs1.mul_const H₁).sub (hs2.mul_const H₂)).const_mul Complex.I
    refine hd2.congr_of_eventuallyEq ?_
    have hev1 : (fun y : ℝ ↦ heavisideHalf y) =ᶠ[nhds x₂] fun _ ↦ heavisideHalf x₂ :=
      eventuallyEq_heavisideHalf_id hx₂
    have hev2 : (fun y : ℝ ↦ heavisideHalf (y - x₁)) =ᶠ[nhds x₂]
        fun _ ↦ heavisideHalf (x₂ - x₁) :=
      eventuallyEq_heavisideHalf_sub_const hx₂₁
    have hev3 : (fun y : ℝ ↦ heavisideHalf (x₁ - y)) =ᶠ[nhds x₂]
        fun _ ↦ heavisideHalf (x₁ - x₂) :=
      eventuallyEq_heavisideHalf_const_sub hx₁₂'
    filter_upwards [hev1, hev2, hev3] with y hy1 hy2 hy3
    rw [twoBodyStationaryResLead_eq_sub]
    have hH1 : (heavisideHalf (y - x₁) : ℂ) * (heavisideHalf x₁ : ℂ) = H₁ := by
      simp [H₁, hy2]
    have hH2 : (heavisideHalf (x₁ - y) : ℂ) * (heavisideHalf y : ℂ) = H₂ := by
      simp [H₂, hy1, hy3]
    have hsum1 :
        (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₁ α * dqd.couplingY m₂ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (y - x₁) + Complex.I * dqd.twoBodyResEnergy * x₁)) =
        ∑ s : BranchSign, c₁₂ s * Complex.exp (A s * (y : ℂ) + (-A s + B) * (x₁ : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [c₁₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      simp only [A, B]
      congr 1
      ring
    have hsum2 :
        (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x₁ - y) + Complex.I * dqd.twoBodyResEnergy * y)) =
        ∑ s : BranchSign, c₂₁ s * Complex.exp ((-A s + B) * (y : ℂ) + A s * (x₁ : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [c₂₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      simp only [A, B]
      congr 1
      ring
    rw [mul_assoc _ (heavisideHalf (y - x₁) : ℂ) (heavisideHalf x₁ : ℂ), hH1,
      mul_assoc _ (heavisideHalf (x₁ - y) : ℂ) (heavisideHalf y : ℂ), hH2, hsum1, hsum2]
  · have hg : dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ =
        Complex.I * ((∑ s : BranchSign, c₁₂ s * E₁₂ s) * H₁ -
          (∑ s : BranchSign, c₂₁ s * E₂₁ s) * H₂) := by
      rw [twoBodyStationaryResLead_eq_sub]
      have h1 :
          (∑ α : Fin 2, ∑ s : BranchSign,
            dotSign α * dqd.v m₁ α * dqd.couplingY m₂ α s *
              Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
                (x₂ - x₁) + Complex.I * dqd.twoBodyResEnergy * x₁)) =
          ∑ s : BranchSign, c₁₂ s * E₁₂ s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [c₁₂, E₁₂, A, B, Finset.sum_mul]
        push_cast
        rfl
      have h2 :
          (∑ α : Fin 2, ∑ s : BranchSign,
            dotSign α * dqd.v m₂ α * dqd.couplingY m₁ α s *
              Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
                (x₁ - x₂) + Complex.I * dqd.twoBodyResEnergy * x₂)) =
          ∑ s : BranchSign, c₂₁ s * E₂₁ s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [c₂₁, E₂₁, A, B, Finset.sum_mul]
        push_cast
        rfl
      rw [mul_assoc _ (heavisideHalf (x₂ - x₁) : ℂ) (heavisideHalf x₁ : ℂ),
        mul_assoc _ (heavisideHalf (x₁ - x₂) : ℂ) (heavisideHalf x₂ : ℂ), h1, h2]
    have hsum_add1 :
        (∑ s : BranchSign, c₁₂ s * ((-A s + B) * E₁₂ s)) +
          (∑ s : BranchSign, c₁₂ s * (A s * E₁₂ s)) =
        B * ∑ s : BranchSign, c₁₂ s * E₁₂ s := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hsum_add2 :
        (∑ s : BranchSign, c₂₁ s * (A s * E₂₁ s)) +
          (∑ s : BranchSign, c₂₁ s * ((-A s + B) * E₂₁ s)) =
        B * ∑ s : BranchSign, c₂₁ s * E₂₁ s := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hdg_sum : dg1 + dg2 = B * dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ := by
      rw [hg]
      simp only [dg1, dg2]
      linear_combination Complex.I * H₁ * hsum_add1 - Complex.I * H₂ * hsum_add2
    rw [hdg_sum]
    simp only [B]
    rw [← mul_assoc Complex.I (Complex.I * dqd.twoBodyResEnergy),
      ← mul_assoc Complex.I Complex.I dqd.twoBodyResEnergy, Complex.I_mul_I]
    ring

/-- Two-body stationary ordinary differential equation for $e_{m,\alpha, R}(x)$ on $x \neq 0$
(for $\eta \neq 0$):
$\bigl(E_R^{(2)} + \mathrm{i}\partial_x - \epsilon_{\mathrm{d}\alpha} +
\mathrm{i}\Gamma_{\alpha\alpha}\bigr) e_{m,\alpha, R}(x) -
(v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}}) e_{m,\overline{\alpha}, R}(x) =
\sum_n v_{n\alpha}^* g_{mn, R}(x, 0-)$. -/
theorem twoBodyStationaryResLeadDot_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (m α : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    ∃ de : ℂ, ∃ gMinus : Fin 2 → ℂ,
      HasDerivAt (fun y : ℝ ↦ dqd.twoBodyStationaryResLeadDot m α y) de x ∧
      (∀ n : Fin 2, Filter.Tendsto (fun y : ℝ ↦ dqd.twoBodyStationaryResLead m n x y)
        (nhdsWithin 0 (Set.Iio 0)) (nhds (gMinus n))) ∧
      (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
          dqd.twoBodyStationaryResLeadDot m α x +
        Complex.I * de -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          dqd.twoBodyStationaryResLeadDot m (otherDot α) x =
        ∑ n : Fin 2, star (dqd.v n α) * gMinus n := by
  set A : BranchSign → ℂ := fun s ↦
    Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip)
  set de : ℂ := dotSign α *
    (∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (x : ℂ)))) *
    heavisideHalf x
  refine ⟨de, fun _ ↦ 0, ?_, ?_, ?_⟩
  · have hderiv : HasDerivAt
        (fun y : ℝ ↦ dotSign α *
          (∑ s : BranchSign, dqd.couplingY m α s * Complex.exp (A s * (y : ℂ) + 0)) *
          (heavisideHalf x : ℂ))
        de x := by
      have hs : HasDerivAt
          (fun y : ℝ ↦ ∑ s : BranchSign, dqd.couplingY m α s * Complex.exp (A s * (y : ℂ) + 0))
          (∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (x : ℂ)))) x := by
        refine hasDerivAt_sum_branchSign _ _ x fun s ↦ ?_
        simpa using (hasDerivAt_cexp_affine (A s) 0 x).const_mul (dqd.couplingY m α s)
      exact ((hs.const_mul (dotSign α)).mul_const (heavisideHalf x : ℂ))
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [eventuallyEq_heavisideHalf_id hx] with y hy
    simp [twoBodyStationaryResLeadDot, A, hy]
  · intro n
    refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦
      (dqd.twoBodyStationaryResLead_siegert m n (Or.inr hy)).symm
  · simp only [mul_zero, Finset.sum_const_zero]
    have hcoeff : ∀ s : BranchSign,
        (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α +
          Complex.I * A s) = Complex.I * dqd.lambda α s := by
      intro s
      have h2 := dqd.twoBodyResEnergy_eq_add_branch s
      have h1 := dqd.oneBodyResEnergy_eq_lambda α s
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [A]
      linear_combination h2 + h1 + ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * hI
    simp only [twoBodyStationaryResLeadDot, de, dotSign_otherDot]
    have hsum_eq :
        (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
            (dotSign α *
              (∑ s : BranchSign, dqd.couplingY m α s * Complex.exp (A s * (x : ℂ))) *
              (heavisideHalf x : ℂ)) +
          Complex.I *
            (dotSign α *
              (∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (x : ℂ)))) *
              (heavisideHalf x : ℂ)) -
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            (-dotSign α *
              (∑ s : BranchSign,
                dqd.couplingY m (otherDot α) s * Complex.exp (A s * (x : ℂ))) *
              (heavisideHalf x : ℂ)) =
        dotSign α * (heavisideHalf x : ℂ) *
          ∑ s : BranchSign,
            (Complex.I * dqd.lambda α s * dqd.couplingY m α s +
              (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                dqd.couplingY m (otherDot α) s) *
            Complex.exp (A s * (x : ℂ)) := by
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hcoeff s]
      ring
    rw [hsum_eq]
    have hzero : ∀ s : BranchSign,
        Complex.I * dqd.lambda α s * dqd.couplingY m α s +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.couplingY m (otherDot α) s = 0 := by
      intro s
      rw [dqd.couplingY_relation m α s hη]
      ring
    simp [hzero]

/-- Time-independent double-occupancy Schrödinger equation
$(E_R^{(2)} - 2\overline{\epsilon}_{\mathrm{d}} - U' + 2\mathrm{i}\overline{\Gamma})
f_{\alpha\overline{\alpha}, R} = 0$. -/
theorem twoBodyStationaryResDoubleOcc_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    (dqd.twoBodyResEnergy - 2 * (dqd.epsBar : ℂ) - (dqd.uPrime : ℂ) +
      2 * Complex.I * (dqd.gammaBar : ℂ)) *
      twoBodyStationaryResDoubleOcc α (otherDot α) = 0 := by
  rw [twoBodyResEnergy_eq]
  ring

end DoubleQuantumDot

end Papers.arxiv_2403_10251
