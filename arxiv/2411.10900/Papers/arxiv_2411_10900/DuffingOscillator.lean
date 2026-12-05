module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Jain, Puneet Singla, Roshan Eapen,
   "Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation", arXiv:2411.10900,
   https://arxiv.org/abs/2411.10900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10900.FokkerPlanck
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Duffing Oscillator Hamiltonian, Stationary FPKE, and Bimodal Density

Formalization of the noise-driven Duffing oscillator dynamics, damped Hamiltonian FPKE reduction,
exact exponential stationary density, uniqueness among `C²` functions of the Hamiltonian,
integrability and normalization, and soft-spring bimodality from Jain, Singla, and Eapen,
*Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation* (`arXiv:2411.10900`).

## Main declarations

* `duffingPotential`, `duffingH`, `duffingDrift`, `phaseSpace1Equiv`, `duffingHPhase`,
  `duffingDriftPhase`, `duffingDiffusionPhase`: potential, Hamiltonian, damped drift, and
  degenerate velocity-only diffusion on `ℝ × ℝ` and `PhaseSpace 1`, together with the damped
  Hamiltonian vector-field identity `duffingDriftPhase_eq_hamiltonian_damped`.
* `duffing_fpke_reduction`, `duffing_fpke_reduction_comp`: reduction of
  `phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q) p` to the negative
  Poisson bracket plus damping and diffusion terms, and simplification when `p = ρ ∘ H`.
* `duffingStationaryPdf`, `duffingStationaryPdfPhase`, `duffingStationaryPdf_solves_fpke`: exact
  exponential stationary density `p₀ * exp(-(2 * η / Q) * H)` solving the Duffing FPKE whenever
  `Q ≠ 0`.
* `duffingStationary_unique_of_comp_H`, `duffingStationary_unique_eq_stationaryPdf`: uniqueness
  showing that any `C²` function `ρ ∘ H` satisfying the reduced Duffing equation and vanishing
  flux at infinity satisfies `η * ρ(h) + (1 / 2) * Q * deriv ρ h = 0` on the range of
  `duffingH α β` and equals `ρ h₀ * exp(-(2 * η / Q) * (h - h₀))`.
* `exp_neg_duffingH_integrable`, `duffingStationaryPdf_integrable`,
  `exists_normalized_duffingStationaryPdf`: global integrability on `ℝ × ℝ` and existence of a
  normalizing constant `p₀ > 0` for `0 < η`, `0 < Q`, `0 < β`.
* `duffingH_bimodal_min`, `duffingStationaryPdf_bimodal`, `duffing_benchmark_bimodal`: global
  minimum of the double-well Hamiltonian and global bimodality of the stationary density at
  `(± √(-α / β), 0)` when `α < 0` and `0 < β`, verified at `Q = 1`, `η = 10`, `α = -1`, `β = 3`.
* `erratum_duffing_deterministic_Q_drift`, `erratum_duffing_soft_spring_sign`: counterexamples for
  including deterministic forcing `+ Q` in the Duffing drift and for the insufficient soft-spring
  condition `α * β < 0`.

## Source correspondence

* Duffing dynamics, Hamiltonian, and reduced FPKE: `src/02_prob.tex` (lines 94–110).
* Flux integration and exact stationary exponential density: `src/02_prob.tex` (lines 111–130).
* Soft-spring bimodal stationary solution and benchmark parameters: `src/03_numeric.tex` (lines
  5–50).

## Formalization notes

* In `src/02_prob.tex` (lines 96, 100, 105), the noise intensity `Q` appears as an additive
  deterministic forcing `+ Q` in the acceleration equation, whereas the FPKE at line 109 omits
  this deterministic `+ Q` drift term. Theorem `erratum_duffing_deterministic_Q_drift` shows that
  including `+ Q` in the deterministic drift shifts the FPKE spatial operator by `- Q * ∂p/∂x₂`,
  which evaluates to `2 * exp(-1) ≠ 0` at `(0, 1)` for `η = 1`, `Q = 1`, `p₀ = 1`.
* In `src/03_numeric.tex` (line 34), the soft-spring bimodal stationary solution is stated under
  the condition `α * β < 0` and `η > 0`. Theorem `erratum_duffing_soft_spring_sign` exhibits
  `α = 1`, `β = -3` (where `α * β = -3 < 0`, `η = 10 > 0`, `Q = 1 > 0`), for which
  `exp(-20 * H(x₁, 0)) → +∞` as `x₁ → +∞` and the candidate density fails to be integrable on
  `ℝ × ℝ`; confinement requires `α < 0` and `β > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2411_10900

open Filter MeasureTheory
open scoped Topology

/-! ### Duffing Potential, Hamiltonian, Drift, and Phase-Space Formulation -/

/-- Potential energy `V(x₁) = α * x₁² / 2 + β * x₁⁴ / 4` of the Duffing oscillator. -/
noncomputable def duffingPotential (α β x₁ : ℝ) : ℝ :=
  α * x₁ ^ 2 / 2 + β * x₁ ^ 4 / 4

@[simp]
theorem duffingPotential_def (α β x₁ : ℝ) :
    duffingPotential α β x₁ = α * x₁ ^ 2 / 2 + β * x₁ ^ 4 / 4 := rfl

/-- Duffing oscillator Hamiltonian `H(x₁, x₂) = x₂² / 2 + α * x₁² / 2 + β * x₁⁴ / 4`. -/
noncomputable def duffingH (α β : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 2 / 2 + α * x.1 ^ 2 / 2 + β * x.1 ^ 4 / 4

@[simp]
theorem duffingH_def (α β : ℝ) (x : ℝ × ℝ) :
    duffingH α β x = x.2 ^ 2 / 2 + α * x.1 ^ 2 / 2 + β * x.1 ^ 4 / 4 := rfl

theorem duffingH_eq_kinetic_add_potential (α β : ℝ) (x : ℝ × ℝ) :
    duffingH α β x = x.2 ^ 2 / 2 + duffingPotential α β x.1 := by
  simp only [duffingH_def, duffingPotential_def]
  ring

theorem duffingH_contDiff (α β : ℝ) : ContDiff ℝ 2 (duffingH α β) := by
  unfold duffingH
  fun_prop

/-- Damped Duffing state-space drift `(x₂, -(α x₁ + β x₁³) - η x₂)` on `ℝ × ℝ`. -/
def duffingDrift (α β η : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -(α * x.1 + β * x.1 ^ 3) - η * x.2)

@[simp]
theorem duffingDrift_def (α β η : ℝ) (x : ℝ × ℝ) :
    duffingDrift α β η x = (x.2, -(α * x.1 + β * x.1 ^ 3) - η * x.2) := rfl

/-- Canonical continuous linear equivalence between `ℝ × ℝ` and `PhaseSpace 1`. -/
def phaseSpace1Equiv : (ℝ × ℝ) ≃L[ℝ] PhaseSpace 1 where
  toFun x := (fun _ ↦ x.1, fun _ ↦ x.2)
  invFun z := (z.1 0, z.2 0)
  left_inv _ := rfl
  right_inv z := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp [Subsingleton.elim i 0]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem phaseSpace1Equiv_apply (x : ℝ × ℝ) :
    phaseSpace1Equiv x = (fun _ ↦ x.1, fun _ ↦ x.2) := rfl

@[simp]
theorem phaseSpace1Equiv_symm_apply (z : PhaseSpace 1) :
    phaseSpace1Equiv.symm z = (z.1 0, z.2 0) := rfl

/-- Duffing Hamiltonian lifted to `PhaseSpace 1`. -/
noncomputable def duffingHPhase (α β : ℝ) (z : PhaseSpace 1) : ℝ :=
  duffingH α β (z.1 0, z.2 0)

@[simp]
theorem duffingHPhase_def (α β : ℝ) (z : PhaseSpace 1) :
    duffingHPhase α β z = duffingH α β (z.1 0, z.2 0) := rfl

theorem duffingHPhase_comp_equiv (α β : ℝ) (x : ℝ × ℝ) :
    duffingHPhase α β (phaseSpace1Equiv x) = duffingH α β x := rfl

theorem duffingHPhase_contDiff (α β : ℝ) : ContDiff ℝ 2 (duffingHPhase α β) := by
  unfold duffingHPhase duffingH
  fun_prop

/-- Damped Duffing drift vector field on `PhaseSpace 1`. -/
def duffingDriftPhase (α β η : ℝ) (z : PhaseSpace 1) : PhaseSpace 1 :=
  (fun _ ↦ z.2 0, fun _ ↦ -(α * z.1 0 + β * (z.1 0) ^ 3) - η * z.2 0)

@[simp]
theorem duffingDriftPhase_def (α β η : ℝ) (z : PhaseSpace 1) :
    duffingDriftPhase α β η z =
      (fun _ ↦ z.2 0, fun _ ↦ -(α * z.1 0 + β * (z.1 0) ^ 3) - η * z.2 0) := rfl

theorem duffingDriftPhase_comp_equiv (α β η : ℝ) (x : ℝ × ℝ) :
    duffingDriftPhase α β η (phaseSpace1Equiv x) = phaseSpace1Equiv (duffingDrift α β η x) := rfl

/-- Degenerate `2 × 2` diffusion matrix `[[0, 0], [0, Q]]` for velocity-driven Duffing noise. -/
def duffingDiffusionPhase (Q : ℝ) (_ : PhaseSpace 1) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun a b ↦ if a = Sum.inr 0 ∧ b = Sum.inr 0 then Q else 0

@[simp]
theorem duffingDiffusionPhase_apply (Q : ℝ) (z : PhaseSpace 1) (a b : Fin 1 ⊕ Fin 1) :
    duffingDiffusionPhase Q z a b = if a = Sum.inr 0 ∧ b = Sum.inr 0 then Q else 0 := rfl

theorem duffingDiffusionPhase_inr_inr (Q : ℝ) (z : PhaseSpace 1) :
    duffingDiffusionPhase Q z (Sum.inr 0) (Sum.inr 0) = Q := by
  simp [duffingDiffusionPhase]

private lemma phaseBasisVec_inl (i : Fin 1) :
    phaseBasisVec (Sum.inl i) = (Pi.single i (1 : ℝ), (0 : Fin 1 → ℝ)) := rfl

private lemma phaseBasisVec_inr (i : Fin 1) :
    phaseBasisVec (Sum.inr i) = ((0 : Fin 1 → ℝ), Pi.single i (1 : ℝ)) := rfl

private lemma phaseVecComp_inl {N : ℕ} (i : Fin N) (v : PhaseSpace N) :
    phaseVecComp (Sum.inl i) v = v.1 i := rfl

private lemma phaseVecComp_inr {N : ℕ} (i : Fin N) (v : PhaseSpace N) :
    phaseVecComp (Sum.inr i) v = v.2 i := rfl

private lemma partialDerivQ_eq {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    partialDerivQ i F z = phasePartialDeriv (Sum.inl i) F z := rfl

private lemma partialDerivP_eq {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    partialDerivP i F z = phasePartialDeriv (Sum.inr i) F z := rfl

theorem partialDerivQ_duffingHPhase (α β : ℝ) (z : PhaseSpace 1) :
    partialDerivQ 0 (duffingHPhase α β) z = α * z.1 0 + β * (z.1 0) ^ 3 := by
  have hdiff : DifferentiableAt ℝ (duffingHPhase α β) z :=
    (duffingHPhase_contDiff α β).contDiffAt.differentiableAt two_ne_zero
  have hline :
      (fun t : ℝ ↦ duffingHPhase α β (z + t • phaseBasisVec (Sum.inl (0 : Fin 1)))) =
        fun t : ℝ ↦ (z.2 0) ^ 2 / 2 + α * (z.1 0 + t) ^ 2 / 2 + β * (z.1 0 + t) ^ 4 / 4 := by
    ext t
    simp [duffingHPhase, duffingH, phaseBasisVec_inl]
  have hlin : HasDerivAt (fun t : ℝ ↦ z.1 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.1 0)
  have h2 : HasDerivAt (fun t : ℝ ↦ α * (z.1 0 + t) ^ 2 / 2)
      (α * (2 * (z.1 0 + (0 : ℝ)) ^ 1 * 1) / 2) 0 :=
    (((hlin.pow 2).const_mul α).div_const 2)
  have h4 : HasDerivAt (fun t : ℝ ↦ β * (z.1 0 + t) ^ 4 / 4)
      (β * (4 * (z.1 0 + (0 : ℝ)) ^ 3 * 1) / 4) 0 :=
    (((hlin.pow 4).const_mul β).div_const 4)
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ (z.2 0) ^ 2 / 2 + α * (z.1 0 + t) ^ 2 / 2 + β * (z.1 0 + t) ^ 4 / 4)
        (0 + α * (2 * (z.1 0 + (0 : ℝ)) ^ 1 * 1) / 2 +
          β * (4 * (z.1 0 + (0 : ℝ)) ^ 3 * 1) / 4) 0 :=
    ((hasDerivAt_const (0 : ℝ) ((z.2 0) ^ 2 / 2)).add h2).add h4
  rw [partialDerivQ_eq, phasePartialDeriv_eq_deriv_line hdiff, hline, hsum.deriv]
  ring

theorem partialDerivP_duffingHPhase (α β : ℝ) (z : PhaseSpace 1) :
    partialDerivP 0 (duffingHPhase α β) z = z.2 0 := by
  have hdiff : DifferentiableAt ℝ (duffingHPhase α β) z :=
    (duffingHPhase_contDiff α β).contDiffAt.differentiableAt two_ne_zero
  have hline :
      (fun t : ℝ ↦ duffingHPhase α β (z + t • phaseBasisVec (Sum.inr (0 : Fin 1)))) =
        fun t : ℝ ↦ (z.2 0 + t) ^ 2 / 2 + α * (z.1 0) ^ 2 / 2 + β * (z.1 0) ^ 4 / 4 := by
    ext t
    simp [duffingHPhase, duffingH, phaseBasisVec_inr]
  have hlin : HasDerivAt (fun t : ℝ ↦ z.2 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 0)
  have hkin : HasDerivAt (fun t : ℝ ↦ (z.2 0 + t) ^ 2 / 2)
      ((2 * (z.2 0 + (0 : ℝ)) ^ 1 * 1) / 2) 0 :=
    (hlin.pow 2).div_const 2
  have htot :
      HasDerivAt
        (fun t : ℝ ↦ (z.2 0 + t) ^ 2 / 2 + α * (z.1 0) ^ 2 / 2 + β * (z.1 0) ^ 4 / 4)
        ((2 * (z.2 0 + (0 : ℝ)) ^ 1 * 1) / 2) 0 := by
    simpa using (hkin.add_const (α * (z.1 0) ^ 2 / 2)).add_const (β * (z.1 0) ^ 4 / 4)
  rw [partialDerivP_eq, phasePartialDeriv_eq_deriv_line hdiff, hline, htot.deriv]
  ring

/-- The Duffing drift splits into the conservative Hamiltonian vector field plus linear momentum
damping `-η ∂H/∂p`. -/
theorem duffingDriftPhase_eq_hamiltonian_damped (α β η : ℝ) (z : PhaseSpace 1) :
    duffingDriftPhase α β η z =
      ((phaseHamiltonianDrift (duffingHPhase α β) z).1,
       fun i ↦ (phaseHamiltonianDrift (duffingHPhase α β) z).2 i -
         η * partialDerivP i (duffingHPhase α β) z) := by
  ext i
  · rw [Subsingleton.elim i 0]
    simp only [duffingDriftPhase_def, phaseHamiltonianDrift_def]
    rw [partialDerivP_duffingHPhase]
  · rw [Subsingleton.elim i 0]
    simp only [duffingDriftPhase_def, phaseHamiltonianDrift_def]
    rw [partialDerivQ_duffingHPhase, partialDerivP_duffingHPhase]

/-! ### Duffing FPKE Reduction -/

private lemma phasePartialDeriv_add {N : ℕ} (α : Fin N ⊕ Fin N) {F G : PhaseSpace N → ℝ}
    {z : PhaseSpace N} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    phasePartialDeriv α (fun w ↦ F w + G w) z =
      phasePartialDeriv α F z + phasePartialDeriv α G z := by
  rw [phasePartialDeriv_def, phasePartialDeriv_def, phasePartialDeriv_def, fderiv_fun_add hF hG]
  simp

private lemma phasePartialDeriv_sub {N : ℕ} (α : Fin N ⊕ Fin N) {F G : PhaseSpace N → ℝ}
    {z : PhaseSpace N} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    phasePartialDeriv α (fun w ↦ F w - G w) z =
      phasePartialDeriv α F z - phasePartialDeriv α G z := by
  rw [phasePartialDeriv_def, phasePartialDeriv_def, phasePartialDeriv_def, fderiv_fun_sub hF hG]
  simp

private lemma phasePartialDeriv_const_mul {N : ℕ} (α : Fin N ⊕ Fin N) (c : ℝ)
    {F : PhaseSpace N → ℝ} {z : PhaseSpace N} (hF : DifferentiableAt ℝ F z) :
    phasePartialDeriv α (fun w ↦ c * F w) z = c * phasePartialDeriv α F z := by
  change fderiv ℝ (fun w ↦ c • F w) z (phaseBasisVec α) =
    c * fderiv ℝ F z (phaseBasisVec α)
  rw [fderiv_fun_const_smul hF]
  simp

private lemma phasePartialDeriv_zero_zero {N : ℕ} (α β : Fin N ⊕ Fin N) (z : PhaseSpace N) :
    phasePartialDeriv α (phasePartialDeriv β (fun _ : PhaseSpace N ↦ (0 : ℝ))) z = 0 := by
  have hfn : phasePartialDeriv β (fun _ : PhaseSpace N ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext w
    exact phasePartialDeriv_const β 0 w
  rw [hfn, phasePartialDeriv_const]

/-- Reduction of the phase-space FPKE spatial operator for the damped Duffing oscillator to the
negative Poisson bracket with `duffingHPhase α β` plus velocity damping and diffusion. -/
theorem duffing_fpke_reduction (α β η Q : ℝ) {p : PhaseSpace 1 → ℝ} {z : PhaseSpace 1}
    (hp : ContDiffAt ℝ 2 p z) :
    phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q) p z =
      - phasePoissonBracket p (duffingHPhase α β) z +
        η * partialDerivP 0 (fun w ↦ p w * partialDerivP 0 (duffingHPhase α β) w) z +
        (1 / 2 : ℝ) * Q * partialDerivP 0 (partialDerivP 0 p) z := by
  let H := duffingHPhase α β
  have hH_cd : ContDiff ℝ 2 H := duffingHPhase_contDiff α β
  have hp_diff : DifferentiableAt ℝ p z := hp.differentiableAt two_ne_zero
  have hq_diff : DifferentiableAt ℝ (partialDerivQ 0 H) z :=
    phasePartialDeriv_differentiableAt (Sum.inl 0) hH_cd.contDiffAt
  have hpH_diff : DifferentiableAt ℝ (partialDerivP 0 H) z :=
    phasePartialDeriv_differentiableAt (Sum.inr 0) hH_cd.contDiffAt
  have hdrift_split :
      ∑ γ : Fin 1 ⊕ Fin 1,
        phasePartialDeriv γ (fun w ↦ p w * phaseVecComp γ (duffingDriftPhase α β η w)) z =
      phasePoissonBracket p H z -
        η * partialDerivP 0 (fun w ↦ p w * partialDerivP 0 H w) z := by
    have hham := phaseFpkeSpatialOp_hamiltonian (0 : PhaseSpace 1 → Matrix _ _ ℝ)
      hH_cd.contDiffAt hp_diff
    have hzero_sum :
        ∑ a : Fin 1 ⊕ Fin 1, ∑ b : Fin 1 ⊕ Fin 1,
          phasePartialDeriv a
            (phasePartialDeriv b
              (fun w ↦ (0 : PhaseSpace 1 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
                w a b * p w)) z = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hfn :
          (fun w ↦ (0 : PhaseSpace 1 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
            w a b * p w) = fun _ ↦ (0 : ℝ) := by
        ext w
        simp
      rw [hfn, phasePartialDeriv_zero_zero]
    rw [phaseFpkeSpatialOp_def, hzero_sum, mul_zero, add_zero] at hham
    have hham_sum :
        ∑ γ : Fin 1 ⊕ Fin 1,
          phasePartialDeriv γ (fun w ↦ p w * phaseVecComp γ (phaseHamiltonianDrift H w)) z =
        phasePoissonBracket p H z := by
      linarith
    have hcomp_inl :
        (fun w ↦ p w * phaseVecComp (Sum.inl (0 : Fin 1)) (duffingDriftPhase α β η w)) =
          fun w ↦ p w * phaseVecComp (Sum.inl (0 : Fin 1)) (phaseHamiltonianDrift H w) := by
      ext w
      change p w * (duffingDriftPhase α β η w).1 0 =
        p w * (phaseHamiltonianDrift H w).1 0
      simp only [duffingDriftPhase_def, phaseHamiltonianDrift_def]
      rw [partialDerivP_duffingHPhase]
    have hcomp_inr :
        (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (duffingDriftPhase α β η w)) =
          fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (phaseHamiltonianDrift H w) -
            η * (p w * partialDerivP 0 H w) := by
      ext w
      change p w * (duffingDriftPhase α β η w).2 0 =
        p w * (phaseHamiltonianDrift H w).2 0 - η * (p w * partialDerivP 0 H w)
      simp only [duffingDriftPhase_eq_hamiltonian_damped, H]
      ring
    have hterm_inr :
        phasePartialDeriv (Sum.inr (0 : Fin 1))
          (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (duffingDriftPhase α β η w)) z =
        phasePartialDeriv (Sum.inr (0 : Fin 1))
          (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (phaseHamiltonianDrift H w)) z -
          η * partialDerivP 0 (fun w ↦ p w * partialDerivP 0 H w) z := by
      rw [hcomp_inr]
      have h1 : DifferentiableAt ℝ
          (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (phaseHamiltonianDrift H w)) z := by
        have heq : (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (phaseHamiltonianDrift H w)) =
            fun w ↦ - (p w * partialDerivQ 0 H w) := by
          ext w
          change p w * (phaseHamiltonianDrift H w).2 0 = - (p w * partialDerivQ 0 H w)
          simp only [phaseHamiltonianDrift_def]
          ring
        rw [heq]
        exact (hp_diff.mul hq_diff).neg
      have hmul_diff : DifferentiableAt ℝ (fun w ↦ p w * partialDerivP 0 H w) z :=
        hp_diff.mul hpH_diff
      have h2 : DifferentiableAt ℝ (fun w ↦ η * (p w * partialDerivP 0 H w)) z :=
        hmul_diff.const_mul η
      rw [phasePartialDeriv_sub (Sum.inr 0) h1 h2]
      have hconst_eq :
          phasePartialDeriv (Sum.inr (0 : Fin 1)) (fun w ↦ η * (p w * partialDerivP 0 H w)) z =
            η * partialDerivP 0 (fun w ↦ p w * partialDerivP 0 H w) z := by
        change phasePartialDeriv (Sum.inr (0 : Fin 1)) (fun w ↦ η * (p w * partialDerivP 0 H w)) z =
          η * phasePartialDeriv (Sum.inr (0 : Fin 1)) (fun w ↦ p w * partialDerivP 0 H w) z
        exact phasePartialDeriv_const_mul (Sum.inr (0 : Fin 1)) η hmul_diff
      rw [hconst_eq]
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, hcomp_inl, hterm_inr]
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at hham_sum
    linarith
  have hdiff_split :
      (1 / 2 : ℝ) * ∑ a : Fin 1 ⊕ Fin 1, ∑ b : Fin 1 ⊕ Fin 1,
        phasePartialDeriv a
          (phasePartialDeriv b (fun w ↦ duffingDiffusionPhase Q w a b * p w)) z =
      (1 / 2 : ℝ) * Q * partialDerivP 0 (partialDerivP 0 p) z := by
    have hzero_ab (a b : Fin 1 ⊕ Fin 1) (hab : ¬ (a = Sum.inr 0 ∧ b = Sum.inr 0)) :
        phasePartialDeriv a
          (phasePartialDeriv b (fun w ↦ duffingDiffusionPhase Q w a b * p w)) z = 0 := by
      have hfn : (fun w ↦ duffingDiffusionPhase Q w a b * p w) = fun _ ↦ (0 : ℝ) := by
        ext w
        simp [duffingDiffusionPhase, hab]
      rw [hfn, phasePartialDeriv_zero_zero]
    have hmain_diff :
        partialDerivP 0 (partialDerivP 0 (fun w ↦ Q * p w)) z =
          Q * partialDerivP 0 (partialDerivP 0 p) z := by
      have hp_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 p w := hp.eventually (by decide)
      have hloc : partialDerivP 0 (fun w ↦ Q * p w) =ᶠ[𝓝 z] fun w ↦ Q * partialDerivP 0 p w := by
        filter_upwards [hp_ev] with w hw
        have hw_diff : DifferentiableAt ℝ p w := hw.differentiableAt two_ne_zero
        exact phasePartialDeriv_const_mul (Sum.inr 0) Q hw_diff
      have hfderiv_eq :
          fderiv ℝ (partialDerivP 0 (fun w ↦ Q * p w)) z =
            fderiv ℝ (fun w ↦ Q * partialDerivP 0 p w) z :=
        hloc.fderiv_eq
      have hdp_diff : DifferentiableAt ℝ (partialDerivP 0 p) z :=
        phasePartialDeriv_differentiableAt (Sum.inr 0) hp
      calc
        partialDerivP 0 (partialDerivP 0 (fun w ↦ Q * p w)) z
            = fderiv ℝ (partialDerivP 0 (fun w ↦ Q * p w)) z (phaseBasisVec (Sum.inr 0)) := rfl
        _ = fderiv ℝ (fun w ↦ Q * partialDerivP 0 p w) z (phaseBasisVec (Sum.inr 0)) := by
              rw [hfderiv_eq]
        _ = partialDerivP 0 (fun w ↦ Q * partialDerivP 0 p w) z := rfl
        _ = Q * partialDerivP 0 (partialDerivP 0 p) z :=
              phasePartialDeriv_const_mul (Sum.inr 0) Q hdp_diff
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one]
    rw [hzero_ab (Sum.inl 0) (Sum.inl 0) (by decide),
      hzero_ab (Sum.inl 0) (Sum.inr 0) (by decide),
      hzero_ab (Sum.inr 0) (Sum.inl 0) (by decide)]
    have hconst_fn :
        (fun w ↦ duffingDiffusionPhase Q w (Sum.inr 0) (Sum.inr 0) * p w) =
          fun w ↦ Q * p w := by
      ext w
      rw [duffingDiffusionPhase_inr_inr]
    change (1 / 2 : ℝ) * (0 + 0 + (0 + partialDerivP 0 (partialDerivP 0
        (fun w ↦ duffingDiffusionPhase Q w (Sum.inr 0) (Sum.inr 0) * p w)) z)) =
      (1 / 2 : ℝ) * Q * partialDerivP 0 (partialDerivP 0 p) z
    rw [hconst_fn, hmain_diff]
    ring
  rw [phaseFpkeSpatialOp_def, hdrift_split, hdiff_split]
  ring

/-- For `p = ρ ∘ duffingHPhase α β` with `ρ` of class `C²`, the Poisson bracket vanishes and the
Duffing FPKE operator reduces purely to the velocity damping and diffusion operator. -/
theorem duffing_fpke_reduction_comp (α β η Q : ℝ) {ρ : ℝ → ℝ} {z : PhaseSpace 1}
    (hρ : ContDiffAt ℝ 2 ρ (duffingHPhase α β z)) :
    phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q)
        (fun w ↦ ρ (duffingHPhase α β w)) z =
      η * partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) z +
        (1 / 2 : ℝ) * Q *
          partialDerivP 0 (partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w))) z := by
  have hH_cd : ContDiff ℝ 2 (duffingHPhase α β) := duffingHPhase_contDiff α β
  have hp_cd : ContDiffAt ℝ 2 (fun w ↦ ρ (duffingHPhase α β w)) z :=
    hρ.comp z hH_cd.contDiffAt
  have hρ_diff : DifferentiableAt ℝ ρ (duffingHPhase α β z) :=
    hρ.differentiableAt two_ne_zero
  have hH_diff : DifferentiableAt ℝ (duffingHPhase α β) z :=
    hH_cd.contDiffAt.differentiableAt two_ne_zero
  rw [duffing_fpke_reduction α β η Q hp_cd,
    phasePoissonBracket_comp_eq_zero hρ_diff hH_diff, neg_zero, zero_add]
  have hmul :
      (fun w ↦ ρ (duffingHPhase α β w) * partialDerivP 0 (duffingHPhase α β) w) =
        fun w ↦ ρ (duffingHPhase α β w) * w.2 0 := by
    ext w
    rw [partialDerivP_duffingHPhase]
  rw [hmul]

/-! ### Exact Stationary Solution and Uniqueness -/

/-- Exact Duffing stationary density `p₀ * exp(-(2 * η / Q) * H(x₁, x₂))` on `ℝ × ℝ`. -/
noncomputable def duffingStationaryPdf (α β η Q p₀ : ℝ) (x : ℝ × ℝ) : ℝ :=
  p₀ * Real.exp (-(2 * η / Q) * duffingH α β x)

@[simp]
theorem duffingStationaryPdf_def (α β η Q p₀ : ℝ) (x : ℝ × ℝ) :
    duffingStationaryPdf α β η Q p₀ x =
      p₀ * Real.exp (-(2 * η / Q) * duffingH α β x) := rfl

/-- Exact Duffing stationary density lifted to `PhaseSpace 1`. -/
noncomputable def duffingStationaryPdfPhase (α β η Q p₀ : ℝ) (z : PhaseSpace 1) : ℝ :=
  duffingStationaryPdf α β η Q p₀ (z.1 0, z.2 0)

@[simp]
theorem duffingStationaryPdfPhase_def (α β η Q p₀ : ℝ) (z : PhaseSpace 1) :
    duffingStationaryPdfPhase α β η Q p₀ z =
      duffingStationaryPdf α β η Q p₀ (z.1 0, z.2 0) := rfl

theorem duffingStationaryPdfPhase_eq_comp (α β η Q p₀ : ℝ) (z : PhaseSpace 1) :
    duffingStationaryPdfPhase α β η Q p₀ z =
      p₀ * Real.exp (-(2 * η / Q) * duffingHPhase α β z) := rfl

theorem duffingStationaryPdfPhase_comp_equiv (α β η Q p₀ : ℝ) (x : ℝ × ℝ) :
    duffingStationaryPdfPhase α β η Q p₀ (phaseSpace1Equiv x) =
      duffingStationaryPdf α β η Q p₀ x := rfl

theorem duffingStationaryPdf_pos (α β η Q : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (x : ℝ × ℝ) :
    0 < duffingStationaryPdf α β η Q p₀ x :=
  mul_pos hp₀ (Real.exp_pos _)

theorem duffingStationaryPdf_nonneg (α β η Q : ℝ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (x : ℝ × ℝ) :
    0 ≤ duffingStationaryPdf α β η Q p₀ x :=
  mul_nonneg hp₀ (Real.exp_pos _).le

/-- The exact exponential candidate `p₀ * exp(-(2 * η / Q) * H)` annihilates the Duffing FPKE
spatial operator everywhere on `PhaseSpace 1` whenever `Q ≠ 0`. -/
theorem duffingStationaryPdf_solves_fpke (α β η Q p₀ : ℝ) (hQ : Q ≠ 0) (z : PhaseSpace 1) :
    phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q)
      (duffingStationaryPdfPhase α β η Q p₀) z = 0 := by
  let ρ : ℝ → ℝ := fun E ↦ p₀ * Real.exp (-(2 * η / Q) * E)
  have hρ_cd : ContDiff ℝ 2 ρ := by
    unfold ρ
    fun_prop
  have hp_eq : duffingStationaryPdfPhase α β η Q p₀ = fun w ↦ ρ (duffingHPhase α β w) := rfl
  rw [hp_eq, duffing_fpke_reduction_comp α β η Q hρ_cd.contDiffAt]
  have hH_cd : ContDiff ℝ 2 (duffingHPhase α β) := duffingHPhase_contDiff α β
  have hp_cd : ContDiff ℝ 2 (fun w ↦ ρ (duffingHPhase α β w)) := hρ_cd.comp hH_cd
  have h_dp :
      partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w)) =
        fun w ↦ -(2 * η / Q) * (ρ (duffingHPhase α β w) * w.2 0) := by
    ext w
    have hρ_diff : DifferentiableAt ℝ ρ (duffingHPhase α β w) :=
      hρ_cd.contDiffAt.differentiableAt two_ne_zero
    have hH_diff : DifferentiableAt ℝ (duffingHPhase α β) w :=
      hH_cd.contDiffAt.differentiableAt two_ne_zero
    have hderiv_ρ : deriv ρ (duffingHPhase α β w) = -(2 * η / Q) * ρ (duffingHPhase α β w) := by
      have hline : HasDerivAt (fun E : ℝ ↦ -(2 * η / Q) * E) (-(2 * η / Q))
          (duffingHPhase α β w) := by
        simpa using (hasDerivAt_id (duffingHPhase α β w)).const_mul (-(2 * η / Q))
      have hexp : HasDerivAt ρ (p₀ * (Real.exp (-(2 * η / Q) * duffingHPhase α β w) *
          (-(2 * η / Q)))) (duffingHPhase α β w) :=
        hline.exp.const_mul p₀
      rw [hexp.deriv]
      dsimp [ρ]
      ring
    rw [partialDerivP_eq, phasePartialDeriv_comp_real (Sum.inr 0) hρ_diff hH_diff,
      ← partialDerivP_eq, hderiv_ρ, partialDerivP_duffingHPhase]
    ring
  rw [h_dp]
  have hmul_diff : DifferentiableAt ℝ (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) z := by
    have hp_diff : DifferentiableAt ℝ (fun w ↦ ρ (duffingHPhase α β w)) z :=
      hp_cd.contDiffAt.differentiableAt two_ne_zero
    have hw2_diff : DifferentiableAt ℝ (fun w : PhaseSpace 1 ↦ w.2 0) z := by fun_prop
    exact hp_diff.mul hw2_diff
  have hcm := phasePartialDeriv_const_mul (Sum.inr (0 : Fin 1)) (-(2 * η / Q)) hmul_diff
  change η * partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) z +
    (1 / 2 : ℝ) * Q * phasePartialDeriv (Sum.inr 0)
      (fun w ↦ -(2 * η / Q) * (ρ (duffingHPhase α β w) * w.2 0)) z = 0
  rw [hcm]
  change η * partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) z +
    (1 / 2 : ℝ) * Q * (-(2 * η / Q) *
      partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) z) = 0
  field_simp [hQ]
  ring

private lemma deriv_shift_zero {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ f (x + t)) 0 = deriv f x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hfx : HasDerivAt f (deriv f x) (x + 0) := by
    simpa using hf.hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t)) (deriv f x * 1) 0 := by
    simpa [Function.comp_def] using hfx.comp 0 hlin
  simpa using hcomp.deriv

/-- Every real number `h ≥ duffingPotential α β x₁` lies in the range of `duffingH α β`. -/
theorem mem_range_duffingH_of_le (α β : ℝ) {x₁ h : ℝ} (hle : duffingPotential α β x₁ ≤ h) :
    h ∈ Set.range (duffingH α β) := by
  refine ⟨(x₁, √(2 * (h - duffingPotential α β x₁))), ?_⟩
  have hnn : 0 ≤ 2 * (h - duffingPotential α β x₁) := by linarith
  rw [duffingH_eq_kinetic_add_potential, Real.sq_sqrt hnn]
  ring

/-- Every energy `h ≥ -α² / (4 * β)` lies in the range of `duffingH α β` when `α ≤ 0` and
`0 < β`. -/
theorem mem_range_duffingH_of_bimodal_ge {α β : ℝ} (hα : α ≤ 0) (hβ : 0 < β) {h : ℝ}
    (hle : -α ^ 2 / (4 * β) ≤ h) :
    h ∈ Set.range (duffingH α β) := by
  have hnn : 0 ≤ -α / β := div_nonneg (neg_nonneg.mpr hα) hβ.le
  refine mem_range_duffingH_of_le α β (x₁ := √(-α / β)) ?_
  have hsq : (√(-α / β)) ^ 2 = -α / β := Real.sq_sqrt hnn
  have hpot : duffingPotential α β (√(-α / β)) = -α ^ 2 / (4 * β) := by
    rw [duffingPotential_def]
    have h4 : (√(-α / β)) ^ 4 = (-α / β) ^ 2 := by
      calc
        (√(-α / β)) ^ 4 = ((√(-α / β)) ^ 2) ^ 2 := by ring
        _ = (-α / β) ^ 2 := by rw [hsq]
    rw [hsq, h4]
    field_simp [hβ.ne']
    ring
  linarith

/-- Integrating the reduced Duffing FPKE along `x₂` with vanishing flux at `+∞` forces the
velocity-momentum flux `η * p(x₁, x₂) * x₂ + (1 / 2) * Q * ∂p/∂x₂` to vanish everywhere. -/
theorem duffingStationary_flux_eq_zero {α β η Q : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hpde : ∀ x₁ x₂ : ℝ,
      η * deriv (fun y ↦ ρ (duffingH α β (x₁, y)) * y) x₂ +
        (1 / 2 : ℝ) * Q * deriv (deriv (fun y ↦ ρ (duffingH α β (x₁, y)))) x₂ = 0)
    (hdecay : ∀ x₁ : ℝ,
      Tendsto (fun x₂ ↦ η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂)
        atTop (𝓝 0)) :
    ∀ x₁ x₂ : ℝ,
      η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂ = 0 := by
  intro x₁ x₂
  let pslice : ℝ → ℝ := fun y ↦ ρ (duffingH α β (x₁, y))
  have hslice_cd : ContDiff ℝ 2 pslice := by
    have hH : ContDiff ℝ 2 (fun y : ℝ ↦ duffingH α β (x₁, y)) := by
      unfold duffingH
      fun_prop
    exact hρ.comp hH
  have hslice_diff : Differentiable ℝ pslice := hslice_cd.differentiable two_ne_zero
  have hderiv_diff : Differentiable ℝ (deriv pslice) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ pslice) := hslice_cd.fderiv_right (by norm_num)
    have hfdiff : Differentiable ℝ (fderiv ℝ pslice) := h1.differentiable one_ne_zero
    have hdp : deriv pslice = fun y ↦ fderiv ℝ pslice y 1 := by
      ext y
      simp
    rw [hdp]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiable.comp hfdiff
  have hflux_diff : Differentiable ℝ
      (fun y ↦ η * pslice y * y + (1 / 2 : ℝ) * Q * deriv pslice y) := by
    refine ((hslice_diff.const_mul η).mul differentiable_id).add ?_
    exact hderiv_diff.const_mul ((1 / 2 : ℝ) * Q)
  have hflux_deriv : ∀ y : ℝ,
      deriv (fun u ↦ η * pslice u * u + (1 / 2 : ℝ) * Q * deriv pslice u) y = 0 := by
    intro y
    have h1 : HasDerivAt (fun u ↦ η * (pslice u * u))
        (η * deriv (fun u ↦ pslice u * u) y) y := by
      have hd : DifferentiableAt ℝ (fun u ↦ pslice u * u) y :=
        (hslice_diff y).mul differentiableAt_id
      exact (hd.hasDerivAt).const_mul η
    have h2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * Q * deriv pslice u)
        ((1 / 2 : ℝ) * Q * deriv (deriv pslice) y) y :=
      (hderiv_diff y).hasDerivAt.const_mul ((1 / 2 : ℝ) * Q)
    have hfun : (fun u ↦ η * pslice u * u + (1 / 2 : ℝ) * Q * deriv pslice u) =
        fun u ↦ η * (pslice u * u) + (1 / 2 : ℝ) * Q * deriv pslice u := by
      ext u
      ring
    rw [hfun]
    have hsum : HasDerivAt (fun u ↦ η * (pslice u * u) + (1 / 2 : ℝ) * Q * deriv pslice u)
        (η * deriv (fun u ↦ pslice u * u) y + (1 / 2 : ℝ) * Q * deriv (deriv pslice) y) y :=
      h1.add h2
    rw [hsum.deriv]
    exact hpde x₁ y
  have hconst : ∀ y : ℝ,
      η * pslice y * y + (1 / 2 : ℝ) * Q * deriv pslice y =
        η * pslice x₂ * x₂ + (1 / 2 : ℝ) * Q * deriv pslice x₂ :=
    fun y ↦ is_const_of_deriv_eq_zero hflux_diff hflux_deriv y x₂
  have htend : Tendsto
      (fun _ : ℝ ↦ η * pslice x₂ * x₂ + (1 / 2 : ℝ) * Q * deriv pslice x₂)
      atTop (𝓝 0) := by
    have hfun :
        (fun _ : ℝ ↦ η * pslice x₂ * x₂ + (1 / 2 : ℝ) * Q * deriv pslice x₂) =
          fun y ↦ η * pslice y * y + (1 / 2 : ℝ) * Q * deriv pslice y :=
      funext fun y ↦ (hconst y).symm
    rw [hfun]
    exact hdecay x₁
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- From the vanishing flux identity, a `C²` profile `ρ` satisfies the first-order energy ODE
`η * ρ(h) + (1 / 2) * Q * ρ'(h) = 0` on the entire range of `duffingH α β`. -/
theorem duffingStationary_ode_on_range {α β η Q : ℝ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hflux : ∀ x₁ x₂ : ℝ,
      η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂ = 0) :
    ∀ h ∈ Set.range (duffingH α β), η * ρ h + (1 / 2 : ℝ) * Q * deriv ρ h = 0 := by
  have hρ_diff : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  have hρ'_cont : Continuous (deriv ρ) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
    have hdp : deriv ρ = fun h ↦ fderiv ℝ ρ h 1 := by
      ext h
      simp
    rw [hdp]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous).comp h1.continuous
  have hode_cont : Continuous (fun h : ℝ ↦ η * ρ h + (1 / 2 : ℝ) * Q * deriv ρ h) :=
    (continuous_const.mul hρ_diff.continuous).add (continuous_const.mul hρ'_cont)
  have hchain : ∀ x₁ x₂ : ℝ,
      (η * ρ (duffingH α β (x₁, x₂)) +
        (1 / 2 : ℝ) * Q * deriv ρ (duffingH α β (x₁, x₂))) * x₂ = 0 := by
    intro x₁ x₂
    have hinner : HasDerivAt (fun y : ℝ ↦ duffingH α β (x₁, y)) x₂ x₂ := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x₂ x₂ := by
        simpa using ((hasDerivAt_id x₂).pow 2).div_const 2
      have htot : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + α * x₁ ^ 2 / 2 + β * x₁ ^ 4 / 4)
          x₂ x₂ := by
        simpa using (hlin.add_const (α * x₁ ^ 2 / 2)).add_const (β * x₁ ^ 4 / 4)
      simpa [duffingH_def] using htot
    have hcomp : HasDerivAt (fun y ↦ ρ (duffingH α β (x₁, y)))
        (deriv ρ (duffingH α β (x₁, x₂)) * x₂) x₂ :=
      (hρ_diff (duffingH α β (x₁, x₂))).hasDerivAt.comp x₂ hinner
    have hval := hflux x₁ x₂
    rw [hcomp.deriv] at hval
    linarith
  intro h hh
  obtain ⟨⟨x₁, x₂⟩, hx⟩ := hh
  have hpot_le : duffingPotential α β x₁ ≤ h := by
    rw [← hx, duffingH_eq_kinetic_add_potential]
    linarith [sq_nonneg x₂]
  have hseq : ∀ n : ℕ,
      η * ρ (h + 1 / ((n : ℝ) + 1)) +
        (1 / 2 : ℝ) * Q * deriv ρ (h + 1 / ((n : ℝ) + 1)) = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    let y : ℝ := √(2 * (h + 1 / ((n : ℝ) + 1) - duffingPotential α β x₁))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    have hH_val : duffingH α β (x₁, y) = h + 1 / ((n : ℝ) + 1) := by
      rw [duffingH_eq_kinetic_add_potential]
      have hy_sq : y ^ 2 = 2 * (h + 1 / ((n : ℝ) + 1) - duffingPotential α β x₁) :=
        Real.sq_sqrt (by linarith)
      rw [hy_sq]
      ring
    have hprod := hchain x₁ y
    rw [hH_val] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right hy_pos.ne'
  have htend_arg : Tendsto (fun n : ℕ ↦ h + 1 / ((n : ℝ) + 1)) atTop (𝓝 h) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := h)).add ht1
  have htend_val :
      Tendsto (fun n : ℕ ↦ η * ρ (h + 1 / ((n : ℝ) + 1)) +
        (1 / 2 : ℝ) * Q * deriv ρ (h + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (η * ρ h + (1 / 2 : ℝ) * Q * deriv ρ h)) :=
    (hode_cont.continuousAt.tendsto).comp htend_arg
  have htend_zero :
      Tendsto (fun n : ℕ ↦ η * ρ (h + 1 / ((n : ℝ) + 1)) +
        (1 / 2 : ℝ) * Q * deriv ρ (h + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hfun :
        (fun n : ℕ ↦ η * ρ (h + 1 / ((n : ℝ) + 1)) +
          (1 / 2 : ℝ) * Q * deriv ρ (h + 1 / ((n : ℝ) + 1))) = fun _ ↦ (0 : ℝ) :=
      funext hseq
    rw [hfun]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique htend_val htend_zero

/-- Uniqueness of the `C²` Hamiltonian stationary profile: any `ρ ∘ duffingH α β` solving the
reduced Duffing FPKE with vanishing flux at `+∞` and `Q ≠ 0` satisfies the vanishing-flux
relation, the energy ODE `η ρ + (Q / 2) ρ' = 0` on `Set.range (duffingH α β)`, and the exact
exponential law `ρ h = ρ h₀ * exp(-(2 * η / Q) * (h - h₀))` on `Set.range (duffingH α β)`. -/
theorem duffingStationary_unique_of_comp_H {α β η Q : ℝ} (hQ : Q ≠ 0) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ)
    (hpde : ∀ x₁ x₂ : ℝ,
      η * deriv (fun y ↦ ρ (duffingH α β (x₁, y)) * y) x₂ +
        (1 / 2 : ℝ) * Q * deriv (deriv (fun y ↦ ρ (duffingH α β (x₁, y)))) x₂ = 0)
    (hdecay : ∀ x₁ : ℝ,
      Tendsto (fun x₂ ↦ η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂)
        atTop (𝓝 0)) :
    (∀ x₁ x₂ : ℝ,
      η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂ = 0) ∧
    (∀ h ∈ Set.range (duffingH α β), η * ρ h + (1 / 2 : ℝ) * Q * deriv ρ h = 0) ∧
    (∀ h ∈ Set.range (duffingH α β), ∀ h₀ ∈ Set.range (duffingH α β),
      ρ h = ρ h₀ * Real.exp (-(2 * η / Q) * (h - h₀))) := by
  have hflux := duffingStationary_flux_eq_zero hρ hpde hdecay
  have hode := duffingStationary_ode_on_range hρ hflux
  refine ⟨hflux, hode, fun h hh h₀ hh₀ ↦ ?_⟩
  have hρ_diff : Differentiable ℝ ρ := hρ.differentiable two_ne_zero
  let φ : ℝ → ℝ := fun t ↦ ρ t * Real.exp ((2 * η / Q) * (t - h₀))
  have hφ_diff : Differentiable ℝ φ := by
    refine hρ_diff.mul ?_
    exact ((differentiable_id.sub_const h₀).const_mul (2 * η / Q)).exp
  have hφ_deriv : ∀ t ∈ Set.range (duffingH α β), deriv φ t = 0 := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ (2 * η / Q) * (u - h₀)) (2 * η / Q) t := by
      simpa using ((hasDerivAt_id t).sub_const h₀).const_mul (2 * η / Q)
    have hprod : HasDerivAt φ
        (deriv ρ t * Real.exp ((2 * η / Q) * (t - h₀)) +
          ρ t * (Real.exp ((2 * η / Q) * (t - h₀)) * (2 * η / Q))) t :=
      (hρ_diff t).hasDerivAt.mul hlin.exp
    rw [hprod.deriv]
    have hode_t := hode t ht
    have hfactor : deriv ρ t + (2 * η / Q) * ρ t = 0 := by
      have hmul : (1 / 2 : ℝ) * Q * (deriv ρ t + (2 * η / Q) * ρ t) =
          η * ρ t + (1 / 2 : ℝ) * Q * deriv ρ t := by
        field_simp [hQ]
        ring
      rw [hode_t] at hmul
      have hhalfQ : (1 / 2 : ℝ) * Q ≠ 0 := mul_ne_zero (by norm_num) hQ
      exact (mul_eq_zero.mp hmul).resolve_left hhalfQ
    calc
      deriv ρ t * Real.exp ((2 * η / Q) * (t - h₀)) +
          ρ t * (Real.exp ((2 * η / Q) * (t - h₀)) * (2 * η / Q))
          = (deriv ρ t + (2 * η / Q) * ρ t) * Real.exp ((2 * η / Q) * (t - h₀)) := by ring
      _ = 0 := by rw [hfactor, zero_mul]
  obtain ⟨x, hx⟩ := hh
  obtain ⟨x₀, hx₀⟩ := hh₀
  have hIcc_range : Set.Icc (min h₀ h) (max h₀ h) ⊆ Set.range (duffingH α β) := by
    intro t ht
    rcases le_total h₀ h with hle | hle
    · rw [min_eq_left hle] at ht
      have hpot : duffingPotential α β x₀.1 ≤ t := by
        have hx₀' : duffingPotential α β x₀.1 ≤ h₀ := by
          rw [← hx₀, duffingH_eq_kinetic_add_potential]
          linarith [sq_nonneg x₀.2]
        exact hx₀'.trans ht.1
      exact mem_range_duffingH_of_le α β hpot
    · rw [min_eq_right hle] at ht
      have hpot : duffingPotential α β x.1 ≤ t := by
        have hx' : duffingPotential α β x.1 ≤ h := by
          rw [← hx, duffingH_eq_kinetic_add_potential]
          linarith [sq_nonneg x.2]
        exact hx'.trans ht.1
      exact mem_range_duffingH_of_le α β hpot
  have hbound : ∀ t ∈ Set.Icc (min h₀ h) (max h₀ h), ‖fderiv ℝ φ t‖ ≤ 0 := by
    intro t ht
    have ht' : deriv φ t = 0 := hφ_deriv t (hIcc_range ht)
    have hf0 : fderiv ℝ φ t = 0 := ContinuousLinearMap.ext_ring (by simp [ht'])
    simp [hf0]
  have hnorm_le : ‖φ h - φ h₀‖ ≤ 0 * ‖h - h₀‖ :=
    (convex_Icc (min h₀ h) (max h₀ h)).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ hφ_diff t) hbound
      ⟨min_le_left h₀ h, le_max_left h₀ h⟩ ⟨min_le_right h₀ h, le_max_right h₀ h⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm_le
  have hφ0 : φ h₀ = ρ h₀ := by simp [φ]
  rw [hφ0] at hnorm_le
  have hmul_exp :
      ρ h = (ρ h * Real.exp ((2 * η / Q) * (h - h₀))) * Real.exp (-(2 * η / Q) * (h - h₀)) := by
    rw [mul_assoc, ← Real.exp_add]
    have harg : (2 * η / Q) * (h - h₀) + -(2 * η / Q) * (h - h₀) = 0 := by ring
    rw [harg, Real.exp_zero, mul_one]
  calc
    ρ h = φ h * Real.exp (-(2 * η / Q) * (h - h₀)) := hmul_exp
    _ = ρ h₀ * Real.exp (-(2 * η / Q) * (h - h₀)) := by rw [hnorm_le]

/-- Phase-space FPKE uniqueness corollary: any `C²` function `ρ ∘ duffingHPhase α β` solving the
Duffing `phaseFpkeSpatialOp` with vanishing flux at `+∞` and `Q ≠ 0` equals
`duffingStationaryPdf α β η Q (ρ 0)` everywhere on `ℝ × ℝ`. -/
theorem duffingStationary_unique_eq_stationaryPdf {α β η Q : ℝ} (hQ : Q ≠ 0) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ)
    (hfpke : ∀ z : PhaseSpace 1,
      phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q)
        (fun w ↦ ρ (duffingHPhase α β w)) z = 0)
    (hdecay : ∀ x₁ : ℝ,
      Tendsto (fun x₂ ↦ η * ρ (duffingH α β (x₁, x₂)) * x₂ +
        (1 / 2 : ℝ) * Q * deriv (fun y ↦ ρ (duffingH α β (x₁, y))) x₂)
        atTop (𝓝 0)) :
    ∀ x : ℝ × ℝ, ρ (duffingH α β x) = duffingStationaryPdf α β η Q (ρ 0) x := by
  have hH_cd : ContDiff ℝ 2 (duffingHPhase α β) := duffingHPhase_contDiff α β
  have hp_cd : ContDiff ℝ 2 (fun w ↦ ρ (duffingHPhase α β w)) := hρ.comp hH_cd
  have hpde : ∀ x₁ x₂ : ℝ,
      η * deriv (fun y ↦ ρ (duffingH α β (x₁, y)) * y) x₂ +
        (1 / 2 : ℝ) * Q * deriv (deriv (fun y ↦ ρ (duffingH α β (x₁, y)))) x₂ = 0 := by
    intro x₁ x₂
    let z : ℝ → PhaseSpace 1 := fun y ↦ phaseSpace1Equiv (x₁, y)
    have hz_shift (y t : ℝ) : z (y + t) = z y + t • phaseBasisVec (Sum.inr (0 : Fin 1)) := by
      ext i
      · simp [z, phaseBasisVec_inr]
      · simp [z, phaseBasisVec_inr, Subsingleton.elim i 0]
    have hline_deriv (F : PhaseSpace 1 → ℝ) (y : ℝ) (hF : DifferentiableAt ℝ F (z y)) :
        partialDerivP 0 F (z y) = deriv (fun u ↦ F (z u)) y := by
      rw [partialDerivP_eq, phasePartialDeriv_eq_deriv_line hF]
      have hfun : (fun t : ℝ ↦ F (z y + t • phaseBasisVec (Sum.inr (0 : Fin 1)))) =
          fun t : ℝ ↦ F (z (y + t)) := funext fun t ↦ by rw [hz_shift]
      rw [hfun]
      have hFz : DifferentiableAt ℝ (fun u ↦ F (z u)) y := by
        have hz_diff : DifferentiableAt ℝ z y := by
          unfold z
          fun_prop
        exact hF.comp y hz_diff
      exact deriv_shift_zero hFz
    have h1_diff : DifferentiableAt ℝ (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) (z x₂) := by
      have hp_diff := hp_cd.contDiffAt.differentiableAt (x := z x₂) two_ne_zero
      have hw2_diff : DifferentiableAt ℝ (fun w : PhaseSpace 1 ↦ w.2 0) (z x₂) := by fun_prop
      exact hp_diff.mul hw2_diff
    have h1 :
        partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w) * w.2 0) (z x₂) =
          deriv (fun y ↦ ρ (duffingH α β (x₁, y)) * y) x₂ := by
      rw [hline_deriv _ x₂ h1_diff]
      have hfun : (fun u ↦ ρ (duffingHPhase α β (z u)) * (z u).2 0) =
          fun y ↦ ρ (duffingH α β (x₁, y)) * y := by
        ext u
        simp [z]
      rw [hfun]
    have hdp_eq : (fun y ↦ partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w)) (z y)) =
        deriv (fun y ↦ ρ (duffingH α β (x₁, y))) := by
      ext y
      have hp_diff := hp_cd.contDiffAt.differentiableAt (x := z y) two_ne_zero
      rw [hline_deriv _ y hp_diff]
      have hfun : (fun u ↦ ρ (duffingHPhase α β (z u))) =
          fun y ↦ ρ (duffingH α β (x₁, y)) := by
        ext u
        simp [z]
      rw [hfun]
    have h2_diff :
        DifferentiableAt ℝ (partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w))) (z x₂) :=
      phasePartialDeriv_differentiableAt (Sum.inr 0) hp_cd.contDiffAt
    have h2 :
        partialDerivP 0 (partialDerivP 0 (fun w ↦ ρ (duffingHPhase α β w))) (z x₂) =
          deriv (deriv (fun y ↦ ρ (duffingH α β (x₁, y)))) x₂ := by
      rw [hline_deriv _ x₂ h2_diff, hdp_eq]
    have hred := duffing_fpke_reduction_comp α β η Q (z := z x₂) hρ.contDiffAt
    rw [hfpke (z x₂)] at hred
    rw [h1, h2] at hred
    exact hred.symm
  have huniq := (duffingStationary_unique_of_comp_H hQ hρ hpde hdecay).2.2
  have h0 : (0 : ℝ) ∈ Set.range (duffingH α β) := ⟨(0, 0), by simp⟩
  intro x
  have hx : duffingH α β x ∈ Set.range (duffingH α β) := ⟨x, rfl⟩
  simpa [duffingStationaryPdf_def] using huniq (duffingH α β x) hx 0 h0

/-! ### Integrability and Normalization -/

/-- The one-dimensional potential Gibbs factor `exp(-c * V(x₁))` is integrable on `ℝ` for
`0 < c` and `0 < β`. -/
theorem exp_neg_duffingPotential_integrable {α β c : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Integrable (fun x₁ : ℝ ↦ Real.exp (-c * duffingPotential α β x₁)) := by
  let K : ℝ := (α - 2) ^ 2 / (4 * β)
  have hgauss : Integrable (fun x₁ : ℝ ↦ Real.exp (c * K) * Real.exp (-c * x₁ ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c * K))
  refine hgauss.mono' ((Continuous.aestronglyMeasurable (by unfold duffingPotential; fun_prop))) ?_
  refine ae_of_all _ fun x₁ ↦ ?_
  have hpot_lb : x₁ ^ 2 - K ≤ duffingPotential α β x₁ := by
    have hsq : 0 ≤ (β / 4) * (x₁ ^ 2 + (α - 2) / β) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : duffingPotential α β x₁ - (x₁ ^ 2 - K) =
        (β / 4) * (x₁ ^ 2 + (α - 2) / β) ^ 2 := by
      rw [duffingPotential_def]
      dsimp [K]
      field_simp [hβ.ne']
      ring
    linarith
  have hexp_le : Real.exp (-c * duffingPotential α β x₁) ≤
      Real.exp (c * K) * Real.exp (-c * x₁ ^ 2) := by
    calc
      Real.exp (-c * duffingPotential α β x₁)
          ≤ Real.exp (-c * (x₁ ^ 2 - K)) :=
            Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (c * K + -c * x₁ ^ 2) := by
            congr 1
            ring
      _ = Real.exp (c * K) * Real.exp (-c * x₁ ^ 2) := Real.exp_add _ _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hexp_le

/-- The Gibbs factor `exp(-(2 * η / Q) * H)` is integrable on `ℝ × ℝ` whenever `0 < η`, `0 < Q`,
and `0 < β`. -/
theorem exp_neg_duffingH_integrable {α β η Q : ℝ} (hη : 0 < η) (hQ : 0 < Q) (hβ : 0 < β) :
    Integrable (fun x : ℝ × ℝ ↦ Real.exp (-(2 * η / Q) * duffingH α β x)) := by
  have hc : 0 < 2 * η / Q := by positivity
  have hc2 : 0 < (2 * η / Q) / 2 := by positivity
  have hf₁ : Integrable (fun x₁ : ℝ ↦ Real.exp (-(2 * η / Q) * duffingPotential α β x₁)) :=
    exp_neg_duffingPotential_integrable hc hβ
  have hf₂ : Integrable (fun x₂ : ℝ ↦ Real.exp (-((2 * η / Q) / 2) * x₂ ^ 2)) :=
    integrable_exp_neg_mul_sq hc2
  have hprod :
      Integrable (fun x : ℝ × ℝ ↦
        Real.exp (-(2 * η / Q) * duffingPotential α β x.1) *
          Real.exp (-((2 * η / Q) / 2) * x.2 ^ 2)) := by
    rw [Measure.volume_eq_prod]
    exact hf₁.mul_prod hf₂
  have hfun :
      (fun x : ℝ × ℝ ↦ Real.exp (-(2 * η / Q) * duffingH α β x)) =
        fun x : ℝ × ℝ ↦
          Real.exp (-(2 * η / Q) * duffingPotential α β x.1) *
            Real.exp (-((2 * η / Q) / 2) * x.2 ^ 2) := by
    ext x
    rw [duffingH_eq_kinetic_add_potential, ← Real.exp_add]
    congr 1
    ring
  rwa [hfun]

/-- The stationary Duffing density `duffingStationaryPdf α β η Q p₀` is integrable on `ℝ × ℝ`
for all `0 < η`, `0 < Q`, `0 < β`, and any `p₀ : ℝ`. -/
theorem duffingStationaryPdf_integrable {α β η Q : ℝ} (p₀ : ℝ)
    (hη : 0 < η) (hQ : 0 < Q) (hβ : 0 < β) :
    Integrable (duffingStationaryPdf α β η Q p₀) := by
  have hfun : duffingStationaryPdf α β η Q p₀ =
      fun x : ℝ × ℝ ↦ p₀ * Real.exp (-(2 * η / Q) * duffingH α β x) := rfl
  rw [hfun]
  exact (exp_neg_duffingH_integrable (α := α) hη hQ hβ).const_mul p₀

/-- Whenever `0 < η`, `0 < Q`, and `0 < β`, there exists a positive normalization constant
`p₀ > 0` such that `duffingStationaryPdf α β η Q p₀` integrates to `1` over `ℝ × ℝ`. -/
theorem exists_normalized_duffingStationaryPdf {α β η Q : ℝ}
    (hη : 0 < η) (hQ : 0 < Q) (hβ : 0 < β) :
    ∃ p₀ > 0, ∫ x : ℝ × ℝ, duffingStationaryPdf α β η Q p₀ x = 1 := by
  let Z : ℝ := ∫ x : ℝ × ℝ, Real.exp (-(2 * η / Q) * duffingH α β x)
  have hInt : Integrable (fun x : ℝ × ℝ ↦ Real.exp (-(2 * η / Q) * duffingH α β x)) :=
    exp_neg_duffingH_integrable hη hQ hβ
  have hZ_pos : 0 < Z := integral_exp_pos hInt
  refine ⟨Z⁻¹, inv_pos.mpr hZ_pos, ?_⟩
  simp only [duffingStationaryPdf_def, integral_const_mul]
  exact inv_mul_cancel₀ hZ_pos.ne'

/-! ### Soft-Spring Bimodality and Benchmark Verification -/

/-- Algebraic completion-of-the-square identity for the Duffing Hamiltonian when `β ≠ 0`. -/
theorem duffingH_complete_square (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ × ℝ) :
    duffingH α β x = x.2 ^ 2 / 2 + (β / 4) * (x.1 ^ 2 + α / β) ^ 2 - α ^ 2 / (4 * β) := by
  rw [duffingH_def]
  field_simp [hβ]
  ring

theorem duffingDrift_bimodal_equilibria {α β : ℝ} (η : ℝ) (hα : α < 0) (hβ : 0 < β) :
    duffingDrift α β η (√(-α / β), 0) = (0, 0) ∧
      duffingDrift α β η (-√(-α / β), 0) = (0, 0) ∧
      duffingDrift α β η (0, 0) = (0, 0) := by
  have hnn : 0 ≤ -α / β := div_nonneg (neg_nonneg.mpr hα.le) hβ.le
  have hsq : (√(-α / β)) ^ 2 = -α / β := Real.sq_sqrt hnn
  have h3_pos : α * √(-α / β) + β * (√(-α / β)) ^ 3 = 0 := by
    calc
      α * √(-α / β) + β * (√(-α / β)) ^ 3
          = √(-α / β) * (α + β * (√(-α / β)) ^ 2) := by ring
      _ = √(-α / β) * (α + β * (-α / β)) := by rw [hsq]
      _ = 0 := by
            field_simp [hβ.ne']
            ring
  have h3_neg : α * (-√(-α / β)) + β * (-√(-α / β)) ^ 3 = 0 := by
    calc
      α * (-√(-α / β)) + β * (-√(-α / β)) ^ 3
          = -(α * √(-α / β) + β * (√(-α / β)) ^ 3) := by ring
      _ = 0 := by rw [h3_pos, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp [duffingDrift_def, h3_pos]
  · simp only [duffingDrift_def, mul_zero, sub_zero]
    exact Prod.ext rfl (by linarith [h3_neg])
  · simp [duffingDrift_def]

/-- When `α < 0` and `0 < β`, `duffingH α β` attains its strict global minimum `-α² / (4 * β)`
precisely at the two stable equilibria `(± √(-α / β), 0)`, whereas `(0, 0)` has strictly larger
energy `0 > -α² / (4 * β)`. -/
theorem duffingH_bimodal_min {α β : ℝ} (hα : α < 0) (hβ : 0 < β) :
    let r : ℝ := √(-α / β)
    let hmin : ℝ := -α ^ 2 / (4 * β)
    0 < r ∧
      duffingH α β (r, 0) = hmin ∧
      duffingH α β (-r, 0) = hmin ∧
      (∀ x : ℝ × ℝ, hmin ≤ duffingH α β x) ∧
      (∀ x : ℝ × ℝ, duffingH α β x = hmin ↔ x = (r, 0) ∨ x = (-r, 0)) ∧
      (∀ x : ℝ × ℝ, x ≠ (r, 0) → x ≠ (-r, 0) → hmin < duffingH α β x) ∧
      duffingH α β (0, 0) = 0 ∧
      hmin < duffingH α β (0, 0) := by
  intro r hmin
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hα) hβ)
  have hr_sq : r ^ 2 = -α / β := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hα.le) hβ.le)
  have hcs (x : ℝ × ℝ) :
      duffingH α β x - hmin = x.2 ^ 2 / 2 + (β / 4) * (x.1 ^ 2 - r ^ 2) ^ 2 := by
    rw [duffingH_complete_square α hβ.ne' x, hr_sq]
    dsimp [hmin]
    ring
  have hge (x : ℝ × ℝ) : hmin ≤ duffingH α β x := by
    have hnn : 0 ≤ x.2 ^ 2 / 2 + (β / 4) * (x.1 ^ 2 - r ^ 2) ^ 2 := by positivity
    linarith [hcs x]
  have hiff (x : ℝ × ℝ) : duffingH α β x = hmin ↔ x = (r, 0) ∨ x = (-r, 0) := by
    constructor
    · intro heq
      have hsum : x.2 ^ 2 / 2 + (β / 4) * (x.1 ^ 2 - r ^ 2) ^ 2 = 0 := by
        linarith [hcs x]
      have hx2_nn : 0 ≤ x.2 ^ 2 / 2 := by positivity
      have hx1_nn : 0 ≤ (β / 4) * (x.1 ^ 2 - r ^ 2) ^ 2 := by positivity
      have hx2 : x.2 ^ 2 / 2 = 0 := by linarith
      have hx1 : (β / 4) * (x.1 ^ 2 - r ^ 2) ^ 2 = 0 := by linarith
      have hx2_zero : x.2 = 0 := by nlinarith
      have hsq_zero : (x.1 ^ 2 - r ^ 2) ^ 2 = 0 :=
        (mul_eq_zero.mp hx1).resolve_left (by positivity)
      have hx1_sq : x.1 ^ 2 = r ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with h1 | h1
      · exact Or.inl (Prod.ext h1 hx2_zero)
      · exact Or.inr (Prod.ext h1 hx2_zero)
    · rintro (rfl | rfl)
      · linarith [hcs (r, 0)]
      · have h := hcs (-r, 0)
        simp only [neg_sq] at h
        linarith
  have hstrict (x : ℝ × ℝ) (h1 : x ≠ (r, 0)) (h2 : x ≠ (-r, 0)) : hmin < duffingH α β x :=
    lt_of_le_of_ne (hge x) fun heq ↦ by
      rcases (hiff x).mp heq.symm with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
  have h0_eq : duffingH α β (0, 0) = 0 := by simp [duffingH_def]
  have h0_lt : hmin < duffingH α β (0, 0) := by
    rw [h0_eq]
    dsimp [hmin]
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα.ne
    have hpos : 0 < α ^ 2 / (4 * β) := div_pos hα2 (by positivity)
    rw [neg_div]
    linarith
  refine ⟨hr_pos, (hiff (r, 0)).2 (Or.inl rfl), (hiff (-r, 0)).2 (Or.inr rfl),
    hge, hiff, hstrict, h0_eq, h0_lt⟩

/-- For `α < 0`, `0 < β`, `0 < η`, `0 < Q`, and `0 < p₀`, `duffingStationaryPdf α β η Q p₀`
attains its strict global maximum `p₀ * exp((η * α²) / (2 * β * Q))` precisely at the two
stable equilibria `(± √(-α / β), 0)`, and takes a strictly smaller value `p₀` at `(0, 0)`. -/
theorem duffingStationaryPdf_bimodal {α β η Q p₀ : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hη : 0 < η) (hQ : 0 < Q) (hp₀ : 0 < p₀) :
    let r : ℝ := √(-α / β)
    let pmax : ℝ := p₀ * Real.exp (η * α ^ 2 / (2 * β * Q))
    duffingStationaryPdf α β η Q p₀ (r, 0) = pmax ∧
      duffingStationaryPdf α β η Q p₀ (-r, 0) = pmax ∧
      (∀ x : ℝ × ℝ, duffingStationaryPdf α β η Q p₀ x ≤ pmax) ∧
      (∀ x : ℝ × ℝ, duffingStationaryPdf α β η Q p₀ x = pmax ↔ x = (r, 0) ∨ x = (-r, 0)) ∧
      (∀ x : ℝ × ℝ, x ≠ (r, 0) → x ≠ (-r, 0) → duffingStationaryPdf α β η Q p₀ x < pmax) ∧
      duffingStationaryPdf α β η Q p₀ (0, 0) = p₀ ∧
      duffingStationaryPdf α β η Q p₀ (0, 0) < pmax := by
  intro r pmax
  obtain ⟨_, hr1, hr2, hge, hiff, hstrict, h0_eq, h0_lt⟩ := duffingH_bimodal_min hα hβ
  have hexp_eq : -(2 * η / Q) * (-α ^ 2 / (4 * β)) = η * α ^ 2 / (2 * β * Q) := by
    field_simp [hβ.ne', hQ.ne']
    ring
  have hc_pos : 0 < 2 * η / Q := by positivity
  have hle (x : ℝ × ℝ) : duffingStationaryPdf α β η Q p₀ x ≤ pmax := by
    dsimp [duffingStationaryPdf, pmax]
    rw [← hexp_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp₀.le
    exact mul_le_mul_of_nonpos_left (hge x) (by linarith)
  have hmax_iff (x : ℝ × ℝ) :
      duffingStationaryPdf α β η Q p₀ x = pmax ↔ x = (r, 0) ∨ x = (-r, 0) := by
    change p₀ * Real.exp (-(2 * η / Q) * duffingH α β x) = pmax ↔ x = (r, 0) ∨ x = (-r, 0)
    dsimp [pmax]
    rw [← hexp_eq, mul_right_inj' hp₀.ne', Real.exp_eq_exp,
      mul_right_inj' (by linarith : -(2 * η / Q) ≠ 0)]
    exact hiff x
  have hmax_strict (x : ℝ × ℝ) (h1 : x ≠ (r, 0)) (h2 : x ≠ (-r, 0)) :
      duffingStationaryPdf α β η Q p₀ x < pmax := by
    dsimp [duffingStationaryPdf, pmax]
    rw [← hexp_eq]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hp₀
    exact mul_lt_mul_of_neg_left (hstrict x h1 h2) (by linarith)
  have h0_pdf : duffingStationaryPdf α β η Q p₀ (0, 0) = p₀ := by
    rw [duffingStationaryPdf_def, h0_eq, mul_zero, Real.exp_zero, mul_one]
  have h0_strict : duffingStationaryPdf α β η Q p₀ (0, 0) < pmax := by
    dsimp [duffingStationaryPdf, pmax]
    rw [← hexp_eq]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hp₀
    exact mul_lt_mul_of_neg_left h0_lt (by linarith)
  refine ⟨(hmax_iff (r, 0)).2 (Or.inl rfl), (hmax_iff (-r, 0)).2 (Or.inr rfl),
    hle, hmax_iff, hmax_strict, h0_pdf, h0_strict⟩

/-- Benchmark verification for the paper's Duffing parameters `Q = 1`, `η = 10`, `α = -1`, `β = 3`:
modes occur at `(± 1 / √3, 0)` with minimum energy `-1 / 12` and stationary exponent `5 / 3`. -/
theorem duffing_benchmark_bimodal {p₀ : ℝ} (hp₀ : 0 < p₀) :
    let m : ℝ := 1 / √3
    duffingH (-1) 3 (m, 0) = -1 / 12 ∧
      duffingH (-1) 3 (-m, 0) = -1 / 12 ∧
      duffingDrift (-1) 3 10 (m, 0) = (0, 0) ∧
      duffingDrift (-1) 3 10 (-m, 0) = (0, 0) ∧
      duffingStationaryPdf (-1) 3 10 1 p₀ (m, 0) = p₀ * Real.exp (5 / 3) ∧
      duffingStationaryPdf (-1) 3 10 1 p₀ (-m, 0) = p₀ * Real.exp (5 / 3) ∧
      (∀ x : ℝ × ℝ, duffingStationaryPdf (-1) 3 10 1 p₀ x ≤ p₀ * Real.exp (5 / 3)) ∧
      (∀ x : ℝ × ℝ, x ≠ (m, 0) → x ≠ (-m, 0) →
        duffingStationaryPdf (-1) 3 10 1 p₀ x < p₀ * Real.exp (5 / 3)) := by
  intro m
  have hr : √(-(-1 : ℝ) / 3) = m := by
    dsimp [m]
    rw [neg_neg, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hbm := duffingStationaryPdf_bimodal (α := -1) (β := 3) (η := 10) (Q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp₀
  have hH := duffingH_bimodal_min (α := -1) (β := 3) (by norm_num) (by norm_num)
  have heq := duffingDrift_bimodal_equilibria (α := -1) (β := 3) 10 (by norm_num) (by norm_num)
  have hhmin : -(-1 : ℝ) ^ 2 / (4 * 3) = -1 / 12 := by norm_num
  have hexp : (10 : ℝ) * (-1 : ℝ) ^ 2 / (2 * 3 * 1) = 5 / 3 := by norm_num
  rw [hr, hhmin] at hH
  rw [hr, hexp] at hbm
  rw [hr] at heq
  exact ⟨hH.2.1, hH.2.2.1, heq.1, heq.2.1, hbm.1, hbm.2.1, hbm.2.2.1, hbm.2.2.2.2.1⟩

/-! ### Source Discrepancy Counterexamples -/

/-- Erratum drift variant of the Duffing phase-space vector field including the deterministic `+ Q`
term in the momentum equation. -/
def duffingErratumDriftPhase (α β η Q : ℝ) (z : PhaseSpace 1) : PhaseSpace 1 :=
  (fun _ ↦ z.2 0, fun _ ↦ -(α * z.1 0 + β * (z.1 0) ^ 3) - η * z.2 0 + Q)

@[simp]
theorem duffingErratumDriftPhase_def (α β η Q : ℝ) (z : PhaseSpace 1) :
    duffingErratumDriftPhase α β η Q z =
      (fun _ ↦ z.2 0, fun _ ↦ -(α * z.1 0 + β * (z.1 0) ^ 3) - η * z.2 0 + Q) := rfl

/-- Including `+ Q` in the deterministic momentum drift shifts `phaseFpkeSpatialOp` by
`- Q * ∂p/∂p₀`. -/
theorem duffing_erratum_fpke_shift (α β η Q : ℝ) {p : PhaseSpace 1 → ℝ} {z : PhaseSpace 1}
    (hp : ContDiffAt ℝ 2 p z) :
    phaseFpkeSpatialOp (duffingErratumDriftPhase α β η Q) (duffingDiffusionPhase Q) p z =
      phaseFpkeSpatialOp (duffingDriftPhase α β η) (duffingDiffusionPhase Q) p z -
        Q * partialDerivP 0 p z := by
  have hp_diff : DifferentiableAt ℝ p z := hp.differentiableAt two_ne_zero
  have hvec : DifferentiableAt ℝ
      (fun w ↦ phaseVecComp (Sum.inr (0 : Fin 1)) (duffingDriftPhase α β η w)) z := by
    change DifferentiableAt ℝ (fun w ↦ (duffingDriftPhase α β η w).2 0) z
    simp only [duffingDriftPhase_def]
    fun_prop
  have hf_diff : DifferentiableAt ℝ
      (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (duffingDriftPhase α β η w)) z :=
    hp_diff.mul hvec
  have hQ_diff : DifferentiableAt ℝ (fun w ↦ Q * p w) z := hp_diff.const_mul Q
  have hinl :
      (fun w ↦ p w * phaseVecComp (Sum.inl (0 : Fin 1)) (duffingErratumDriftPhase α β η Q w)) =
        fun w ↦ p w * phaseVecComp (Sum.inl (0 : Fin 1)) (duffingDriftPhase α β η w) := by
    ext w
    change p w * (duffingErratumDriftPhase α β η Q w).1 0 =
      p w * (duffingDriftPhase α β η w).1 0
    rfl
  have hinr :
      (fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (duffingErratumDriftPhase α β η Q w)) =
        fun w ↦ p w * phaseVecComp (Sum.inr (0 : Fin 1)) (duffingDriftPhase α β η w) +
          Q * p w := by
    ext w
    change p w * (duffingErratumDriftPhase α β η Q w).2 0 =
      p w * (duffingDriftPhase α β η w).2 0 + Q * p w
    simp only [duffingErratumDriftPhase_def, duffingDriftPhase_def]
    ring
  have hdrift_eq :
      ∑ γ : Fin 1 ⊕ Fin 1,
        phasePartialDeriv γ
          (fun w ↦ p w * phaseVecComp γ (duffingErratumDriftPhase α β η Q w)) z =
      ∑ γ : Fin 1 ⊕ Fin 1,
        phasePartialDeriv γ (fun w ↦ p w * phaseVecComp γ (duffingDriftPhase α β η w)) z +
        Q * partialDerivP 0 p z := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      hinl, hinr, phasePartialDeriv_add (Sum.inr 0) hf_diff hQ_diff,
      phasePartialDeriv_const_mul (Sum.inr 0) Q hp_diff]
    change _ = _ + Q * phasePartialDeriv (Sum.inr 0) p z
    rw [add_assoc]
  rw [phaseFpkeSpatialOp_def, phaseFpkeSpatialOp_def, hdrift_eq]
  ring

/-- Counterexample showing that including `+ Q` in the deterministic Duffing drift causes the exact
stationary density `duffingStationaryPdfPhase α β 1 1 1` to fail the resulting FPKE at `(0, 1)`
with residual `2 * exp(-1) ≠ 0`. -/
theorem erratum_duffing_deterministic_Q_drift (α β : ℝ) :
    let z₁ : PhaseSpace 1 := (0, fun _ ↦ 1)
    phaseFpkeSpatialOp (duffingDriftPhase α β 1) (duffingDiffusionPhase 1)
        (duffingStationaryPdfPhase α β 1 1 1) z₁ = 0 ∧
      phaseFpkeSpatialOp (duffingErratumDriftPhase α β 1 1) (duffingDiffusionPhase 1)
        (duffingStationaryPdfPhase α β 1 1 1) z₁ = 2 * Real.exp (-1) ∧
      phaseFpkeSpatialOp (duffingErratumDriftPhase α β 1 1) (duffingDiffusionPhase 1)
        (duffingStationaryPdfPhase α β 1 1 1) z₁ ≠ 0 := by
  intro z₁
  let p := duffingStationaryPdfPhase α β 1 1 1
  have hp_cd : ContDiff ℝ 2 p := by
    unfold p duffingStationaryPdfPhase duffingStationaryPdf duffingH
    fun_prop
  have hsol := duffingStationaryPdf_solves_fpke α β 1 1 1 one_ne_zero z₁
  have hshift := duffing_erratum_fpke_shift α β 1 1 (z := z₁) hp_cd.contDiffAt
  have hp_line :
      (fun t : ℝ ↦ p (z₁ + t • phaseBasisVec (Sum.inr (0 : Fin 1)))) =
        fun t : ℝ ↦ Real.exp (-(1 + t) ^ 2) := by
    ext t
    simp only [p, duffingStationaryPdfPhase_def, duffingStationaryPdf_def, duffingH_def,
      phaseBasisVec_inr, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, Pi.add_apply,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, z₁]
    ring_nf
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 + t) ^ 2))
      (Real.exp (-(1 + (0 : ℝ)) ^ 2) * (-(2 * (1 + (0 : ℝ)) ^ 1 * 1))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    exact ((hlin.pow 2).neg).exp
  have hdp : partialDerivP 0 p z₁ = -(2 * Real.exp (-1)) := by
    have hp_diff : DifferentiableAt ℝ p z₁ := hp_cd.contDiffAt.differentiableAt two_ne_zero
    rw [partialDerivP_eq, phasePartialDeriv_eq_deriv_line hp_diff, hp_line, hderiv.deriv]
    ring_nf
  have herr_eq :
      phaseFpkeSpatialOp (duffingErratumDriftPhase α β 1 1) (duffingDiffusionPhase 1) p z₁ =
        2 * Real.exp (-1) := by
    rw [hshift, hsol, hdp]
    ring
  have herr_ne :
      phaseFpkeSpatialOp (duffingErratumDriftPhase α β 1 1) (duffingDiffusionPhase 1) p z₁ ≠ 0 := by
    rw [herr_eq]
    positivity
  exact ⟨hsol, herr_eq, herr_ne⟩

/-- Counterexample showing that `α * β < 0` with `η > 0` and `Q > 0` does not ensure a
normalizable stationary density: for `α = 1`, `β = -3`, `η = 10`, `Q = 1`, we have
`α * β = -3 < 0`, yet `exp(-20 * H(x₁, 0)) → +∞` as `x₁ → +∞` and
`duffingStationaryPdf 1 (-3) 10 1 1` is not integrable on `ℝ × ℝ`. -/
theorem erratum_duffing_soft_spring_sign :
    (1 : ℝ) * (-3 : ℝ) < 0 ∧
      (0 : ℝ) < 10 ∧
      (0 : ℝ) < 1 ∧
      Tendsto (fun x₁ : ℝ ↦ Real.exp (-20 * duffingH 1 (-3) (x₁, 0))) atTop atTop ∧
      ¬ Integrable (duffingStationaryPdf 1 (-3) 10 1 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have harg_lb : ∀ᶠ x₁ : ℝ in atTop, 5 * x₁ ^ 2 ≤ -20 * duffingH 1 (-3) (x₁, 0) := by
      refine eventually_atTop.2 ⟨1, fun x₁ hx₁ ↦ ?_⟩
      have hx1_sq : 1 ≤ x₁ ^ 2 := by nlinarith
      have hdiff : -20 * duffingH 1 (-3) (x₁, 0) - 5 * x₁ ^ 2 =
          15 * x₁ ^ 2 * (x₁ ^ 2 - 1) := by
        rw [duffingH_def]
        ring
      have hnn : 0 ≤ 15 * x₁ ^ 2 * (x₁ ^ 2 - 1) := by nlinarith
      linarith
    have htend_5x2 : Tendsto (fun x₁ : ℝ ↦ 5 * x₁ ^ 2) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
    exact Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop harg_lb htend_5x2)
  · intro hInt
    let S : Set (ℝ × ℝ) := Set.Ici (1 : ℝ) ×ˢ Set.Icc (-1 : ℝ) 1
    have hS_meas : MeasurableSet S := measurableSet_Ici.prod measurableSet_Icc
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ Real.exp (-5)) S := by
      refine hInt.integrableOn.mono' aestronglyMeasurable_const ?_
      refine ae_restrict_of_forall_mem hS_meas fun x hx ↦ ?_
      rcases hx with ⟨hx1, hx2_lo, hx2_hi⟩
      have hx1_ge : (1 : ℝ) ≤ x.1 := hx1
      have hx2_sq : x.2 ^ 2 ≤ 1 := by nlinarith
      have hx1_sq : 1 ≤ x.1 ^ 2 := by nlinarith
      have hH_le : duffingH 1 (-3) x ≤ 1 / 4 := by
        have hid : 1 / 4 - duffingH 1 (-3) x =
            (1 - x.2 ^ 2) / 2 + 3 * x.1 ^ 2 * (x.1 ^ 2 - 1) / 4 + (x.1 ^ 2 - 1) / 4 := by
          rw [duffingH_def]
          ring
        have hnn1 : 0 ≤ (1 - x.2 ^ 2) / 2 := by linarith
        have hnn2 : 0 ≤ 3 * x.1 ^ 2 * (x.1 ^ 2 - 1) / 4 := by positivity
        have hnn3 : 0 ≤ (x.1 ^ 2 - 1) / 4 := by linarith
        linarith
      have hexp_ge : Real.exp (-5) ≤ duffingStationaryPdf 1 (-3) 10 1 1 x := by
        simp only [duffingStationaryPdf_def, one_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hexp_ge
    rw [integrableOn_const_iff] at hconst_int
    rcases hconst_int with hzero | hfin
    · have hne : Real.exp (-5) ≠ 0 := (Real.exp_pos _).ne'
      simp [hne] at hzero
    · have hvol : (volume : Measure (ℝ × ℝ)) S = ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ici, Real.volume_Icc]
        exact ENNReal.top_mul (by norm_num)
      rw [hvol] at hfin
      exact lt_irrefl ⊤ hfin

end Papers.arxiv_2411_10900
