module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v3), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Papers.arxiv_2403_10251.OneElectronScattering
public import Papers.arxiv_2403_10251.TwoElectronScatteringDefs
public import Papers.arxiv_2403_10251.TwoElectronScatteringSlater
public import Papers.arxiv_2403_10251.TwoElectronScatteringKernel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proposition 3.2: Exact Time-Evolving Two-Electron Scattering Solutions

This module completes Proposition 3.2 of Nishino and Hatano (`arXiv:2403.10251v3`), proving that
`DoubleQuantumDot.twoElectronScatteringWavefunction` solves the two-electron time-dependent
Schrödinger equations for $\eta \neq 0$ away from resonance denominators (and for all
$k_1, k_2 \in \mathbb{R}$ when $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$), proves the Step 3
double-occupancy formula, and gives a compiling counterexample to the unedited expression
`\label{eq:2-state_GDQD_X}` when $U' \neq 0$.

## Main declarations

- `DoubleQuantumDot.twoElectronScatteringCorrSmooth`,
  `DoubleQuantumDot.twoElectronScatteringCorr_eq_smooth_of_neg`,
  `DoubleQuantumDot.twoElectronScatteringCorrSmooth_differentiable`,
  `DoubleQuantumDot.twoElectronScatteringCorrSmooth_zero`: smooth pre-step factor of
  $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(\tau)$, global differentiability, and vanishing at $0$.
- `DoubleQuantumDot.twoElectronScatteringCorr_ode`: forced scalar ODE
  $\mathrm{i}\partial_t X_\alpha(-t) - E_R^{(2)} X_\alpha(-t) =
  U' f^{\mathrm{Slater}}_{\alpha\overline{\alpha}}(t)$ for $t > 0$.
- `DoubleQuantumDot.twoElectronScatteringDoubleOcc_step3_eq`: Step 3 intermediate double-occupancy
  formula (lines 1439–1459, preceding `\label{eq:2-state_GDQD_f_1}`).
- `DoubleQuantumDot.twoElectronScatteringWavefunction_isSol`,
  `DoubleQuantumDot.twoElectronScatteringWavefunction_isSol_of_lt_gammaBar`,
  `exists_parallelDQD_twoElectronScatteringSol`: Proposition 3.2 exact Schrödinger solution
  theorems and parallel-DQD non-vacuity witness with $U' \neq 0$.
- `DoubleQuantumDot.twoElectronScatteringWavefunctionSource`,
  `DoubleQuantumDot.twoElectronScatteringCorr_sub_source`,
  `exists_parallelDQD_sourceCorr_not_isSol`: comparison with `\label{eq:2-state_GDQD_X}` and
  explicit parallel-DQD counterexample.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
  Proposition 3.2 (`\label{eq:2-scattering-state_GDQD_g}`–`\label{eq:2-state_GDQD_X}`,
  lines 1203–1288) and Step 3 proof (`\label{eq:2-state_GDQD_f_1}`, lines 1434–1470).

## Formalization Notes

In Eq. (`\label{eq:2-state_GDQD_X}`, lines 1248–1280 of `arXiv:2403.10251v3`), the first summand
$\frac{1}{2} Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}
(\mathrm{e}^{-\mathrm{i}(k_1+k_2)t} - \mathrm{e}^{-\mathrm{i}E_R^{(2)}t})$ inside
$\sum_P \mathrm{sgn}(P)$ is $P$-invariant and sums to $0$, whereas Step 3 (lines 1443–1448) and the
stationary limit (lines 1743–1747) use the $P$-dependent summand
$\frac{U'}{k_{P_1}+k_{P_2}-E_R^{(2)}} e_{\alpha, k_{P_1}}^{(\ell_{P_1})}
e_{\overline{\alpha}, k_{P_2}}^{(\ell_{P_2})}
(\mathrm{e}^{-\mathrm{i}(k_{P_1}+k_{P_2})t} - \mathrm{e}^{-\mathrm{i}E_R^{(2)}t})$; in the third
summand, $(\beta, s) \mapsto (\overline{\beta}, \overline{s})$ is an exact relabeling identity
(`DoubleQuantumDot.twoElectronScatteringCorr_sub_source`). Theorem
`exists_parallelDQD_sourceCorr_not_isSol` exhibits a parallel-coupled DQD ($\eta \neq 0$,
$|\mathrm{Re}(\eta)|/2 < \overline{\Gamma}$, $U' \neq 0$) on which the unedited expression fails
`IsTwoElectronSchrodingerSol`.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open DoubleQuantumDot (twoElectronSlaterWavefunction)

/-! ### Private calculus and three-sector algebraic helpers -/

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma conjCouplingY_def (dqd : DoubleQuantumDot) (l α : Fin 2) (s : BranchSign) :
    dqd.conjCouplingY l α s = (1 / dqd.etaSigned s) *
      (Complex.I * dqd.lambda α s.flip * star (dqd.v l α) -
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          star (dqd.v l (otherDot α))) := rfl

private lemma oneElectronStationaryDot_def (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℂ) :
    dqd.oneElectronStationaryDot l α k = (1 / Real.sqrt (2 * Real.pi)) *
      (((k - (dqd.epsD (otherDot α) : ℂ) +
            Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α))) /
        ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := rfl

private lemma interactionKernelLeadDot_eq
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m α : Fin 2) (x t : ℝ) :
    interactionKernelLeadDot dqd X m α x t =
      -(∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) * heavisideHalf x := rfl

private lemma interactionKernelDoubleOcc_eq (X : Fin 2 → ℝ → ℂ) (α β : Fin 2) (t : ℝ) :
    interactionKernelDoubleOcc X α β t = if α = β then 0 else X α (-t) := rfl

private lemma twoElectronStationaryZ_def
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α =
      ((dqd.uPrime : ℂ) / ((k₁ : ℂ) + k₂ - dqd.twoBodyResEnergy)) *
        (dqd.oneElectronStationaryDot l₁ α k₁ * dqd.oneElectronStationaryDot l₂ (otherDot α) k₂ -
          dqd.oneElectronStationaryDot l₂ α k₂ * dqd.oneElectronStationaryDot l₁ (otherDot α) k₁) :=
  rfl

private lemma perm_fin2_vec_add (k₁ k₂ : ℝ) (P : Equiv.Perm (Fin 2)) :
    (![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) = (k₁ : ℂ) + k₂ := by
  have hne : P 1 ≠ P 0 := P.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨P 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨P 1, rfl⟩ with h1 | h1 <;>
    first | exact absurd (h1.trans h0.symm) hne | simp [h0, h1, add_comm]

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm] using ((hasDerivAt_id (t : ℂ)).const_mul c |>.cexp).comp_ofReal

private lemma differentiable_cexp_mul_ofReal (c : ℂ) :
    Differentiable ℝ (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ))) :=
  fun τ ↦ (hasDerivAt_cexp_mul_ofReal c τ).differentiableAt

private noncomputable def expDiff (E2 ω : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * ((-τ : ℝ) : ℂ)) - Complex.exp (Complex.I * E2 * ((-τ : ℝ) : ℂ))

private lemma expDiff_hasDerivAt_ode (a E2 ω : ℂ) (t : ℝ) :
    ∃ dt : ℂ, HasDerivAt (fun τ : ℝ ↦ a * expDiff E2 ω τ) dt t ∧
      Complex.I * dt - E2 * (a * expDiff E2 ω t) =
        a * (ω - E2) * Complex.exp (-Complex.I * ω * (t : ℂ)) := by
  have hfun : (fun τ : ℝ ↦ a * expDiff E2 ω τ) = fun τ : ℝ ↦
      a * (Complex.exp ((-Complex.I * ω) * (τ : ℂ)) -
        Complex.exp ((-Complex.I * E2) * (τ : ℂ))) := by
    ext τ; simp only [expDiff, Complex.ofReal_neg]; congr 2 <;> congr 1 <;> ring
  refine ⟨_, hfun ▸ ((hasDerivAt_cexp_mul_ofReal (-Complex.I * ω) t).sub
    (hasDerivAt_cexp_mul_ofReal (-Complex.I * E2) t)).const_mul a, ?_⟩
  rw [congr_fun hfun t]
  linear_combination -a * (ω * Complex.exp ((-Complex.I * ω) * (t : ℂ)) -
    E2 * Complex.exp ((-Complex.I * E2) * (t : ℂ))) * Complex.I_sq

private noncomputable def branchDotCoeff
    (dqd : DoubleQuantumDot) (A : Fin 2 → ℂ) (γ : Fin 2) (s : BranchSign) : ℂ :=
  (1 / dqd.etaSigned s) * (dqd.lambda γ s.flip * A γ +
    Complex.I * (dqd.vPrimeDot γ - Complex.I * dqd.gamma γ (otherDot γ)) * A (otherDot γ))

private lemma oneElectronScatteringWavefunction_dot_eq
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) :
    (dqd.oneElectronScatteringWavefunction l k).dot α t =
      dqd.oneElectronStationaryDot l α k * Complex.exp (-Complex.I * k * t) +
        ∑ s : BranchSign, branchDotCoeff dqd (fun δ ↦ dqd.oneElectronStationaryDot l δ k) α s *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := rfl

private lemma branchDotCoeff_det_self
    (dqd : DoubleQuantumDot) (A₀ A₁ : Fin 2 → ℂ) (α : Fin 2) (s : BranchSign) :
    branchDotCoeff dqd A₀ α s * branchDotCoeff dqd A₁ (otherDot α) s -
      branchDotCoeff dqd A₁ α s * branchDotCoeff dqd A₀ (otherDot α) s = 0 := by
  simp only [branchDotCoeff, otherDot_otherDot, dqd.lambda_otherDot α s.flip, BranchSign.flip_flip]
  linear_combination -(1 / dqd.etaSigned s) ^ 2 * (A₀ α * A₁ (otherDot α) -
    A₁ α * A₀ (otherDot α)) * (dqd.lambda_mul_flip α s +
      (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
        (dqd.vPrimeDot (otherDot α) - Complex.I * dqd.gamma (otherDot α) α) * Complex.I_sq)

private lemma branchDotCoeff_ratio
    (dqd : DoubleQuantumDot) (B : Fin 2 → ℂ) (γ : Fin 2) (s : BranchSign) :
    Complex.I * dqd.lambda γ s * branchDotCoeff dqd B γ s =
      (dqd.vPrimeDot γ - Complex.I * dqd.gamma γ (otherDot γ)) *
        branchDotCoeff dqd B (otherDot γ) s := by
  simp only [branchDotCoeff, otherDot_otherDot, dqd.lambda_otherDot γ s.flip, BranchSign.flip_flip]
  linear_combination (1 / dqd.etaSigned s) * (Complex.I * B γ * dqd.lambda_mul_flip γ s +
    B (otherDot γ) * dqd.lambda γ s *
      (dqd.vPrimeDot γ - Complex.I * dqd.gamma γ (otherDot γ)) * Complex.I_sq)

private lemma branchDotCoeff_add_eq_neg
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l : Fin 2) (k : ℝ) (γ : Fin 2) :
    branchDotCoeff dqd (fun δ ↦ dqd.oneElectronStationaryDot l δ k) γ .pos +
      branchDotCoeff dqd (fun δ ↦ dqd.oneElectronStationaryDot l δ k) γ .neg =
      -dqd.oneElectronStationaryDot l γ k := by
  have h0 := (dqd.oneElectronScatteringWavefunction_initial hη l k).2 γ
  rw [oneElectronScatteringWavefunction_dot_eq] at h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sum_branchSign] at h0
  linear_combination h0

private lemma sum_fin2_otherDot (f : Fin 2 → ℂ) (α : Fin 2) :
    (∑ β : Fin 2, f β) = f α + f (otherDot α) := by fin_cases α <;> simp [add_comm]

private lemma cross_sector_coeff_eq
    (dqd : DoubleQuantumDot) (l₀ : Fin 2) (k₀ : ℂ)
    (hk_pos : k₀ ≠ dqd.oneBodyResEnergy .pos) (hk_neg : k₀ ≠ dqd.oneBodyResEnergy .neg)
    (B : Fin 2 → ℂ) (α : Fin 2) (s : BranchSign) :
    dqd.oneElectronStationaryDot l₀ α k₀ * branchDotCoeff dqd B (otherDot α) s -
      dqd.oneElectronStationaryDot l₀ (otherDot α) k₀ * branchDotCoeff dqd B α s =
      (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, dotSign α * dotSign β *
        ((Complex.I * dqd.conjCouplingY l₀ (otherDot β) s.flip) /
          (k₀ - dqd.oneBodyResEnergy s.flip)) * B β := by
  have hks : k₀ - dqd.oneBodyResEnergy s ≠ 0 := by cases s <;> exact sub_ne_zero.mpr ‹_›
  have hden : (k₀ - dqd.oneBodyResEnergy .pos) * (k₀ - dqd.oneBodyResEnergy .neg) =
      (k₀ - dqd.oneBodyResEnergy s) * (k₀ - dqd.oneBodyResEnergy s.flip) := by
    cases s <;> simp [mul_comm]
  set N : Fin 2 → ℂ := fun γ ↦
    (k₀ - (dqd.epsD (otherDot γ) : ℂ) +
        Complex.I * dqd.gamma (otherDot γ) (otherDot γ)) * star (dqd.v l₀ γ) +
      (dqd.vPrimeDot γ - Complex.I * dqd.gamma γ (otherDot γ)) * star (dqd.v l₀ (otherDot γ))
  have hnum : N α * branchDotCoeff dqd B (otherDot α) s -
        N (otherDot α) * branchDotCoeff dqd B α s =
      (k₀ - dqd.oneBodyResEnergy s) * (star (dqd.v l₀ α) * branchDotCoeff dqd B (otherDot α) s -
        star (dqd.v l₀ (otherDot α)) * branchDotCoeff dqd B α s) := by
    have hr1 := branchDotCoeff_ratio dqd B (otherDot α) s; rw [otherDot_otherDot] at hr1
    dsimp only [N]; rw [otherDot_otherDot]
    linear_combination
      star (dqd.v l₀ α) * branchDotCoeff dqd B (otherDot α) s *
          dqd.oneBodyResEnergy_eq_lambda (otherDot α) s -
        star (dqd.v l₀ (otherDot α)) * branchDotCoeff dqd B α s *
          dqd.oneBodyResEnergy_eq_lambda α s +
        star (dqd.v l₀ α) * hr1 - star (dqd.v l₀ (otherDot α)) * branchDotCoeff_ratio dqd B α s
  have hv_eq : star (dqd.v l₀ α) * branchDotCoeff dqd B (otherDot α) s -
        star (dqd.v l₀ (otherDot α)) * branchDotCoeff dqd B α s =
      Complex.I * dqd.conjCouplingY l₀ (otherDot α) s.flip * B α -
        Complex.I * dqd.conjCouplingY l₀ α s.flip * B (otherDot α) := by
    simp only [branchDotCoeff, conjCouplingY_def, otherDot_otherDot,
      dqd.etaSigned_flip, BranchSign.flip_flip, dqd.lambda_otherDot α s.flip,
      dqd.lambda_otherDot α s, one_div, inv_neg]
    ring_nf; simp only [Complex.I_sq]; ring
  have ha : ∀ γ : Fin 2, dqd.oneElectronStationaryDot l₀ γ k₀ =
      (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        (N γ / ((k₀ - dqd.oneBodyResEnergy s) * (k₀ - dqd.oneBodyResEnergy s.flip))) :=
    fun γ ↦ by rw [oneElectronStationaryDot_def, hden]
  rw [ha α, ha (otherDot α), sum_fin2_otherDot _ α]
  simp only [dotSign_mul_self, dotSign_otherDot, mul_neg, one_mul, neg_one_mul, otherDot_otherDot]
  trans (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
    ((N α * branchDotCoeff dqd B (otherDot α) s - N (otherDot α) * branchDotCoeff dqd B α s) /
      ((k₀ - dqd.oneBodyResEnergy s) * (k₀ - dqd.oneBodyResEnergy s.flip)))
  · ring
  · rw [hnum, mul_div_mul_left _ _ hks, hv_eq]; ring

private noncomputable def slaterSectorTerm
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α i j : Fin 2) (t : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  dqd.oneElectronStationaryDot (l i) α (k i) *
      dqd.oneElectronStationaryDot (l j) (otherDot α) (k j) *
      Complex.exp (-Complex.I * ((k i : ℂ) + (k j : ℂ)) * (t : ℂ)) +
    dqd.oneElectronStationaryDot (l i) α (k i) *
      dqd.oneElectronStationaryDot (l j) (otherDot α) (k j) *
      Complex.exp (-2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (t : ℂ)) +
    (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign, dotSign α * dotSign β *
      ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip) /
        ((k i : ℂ) - dqd.oneBodyResEnergy s.flip)) *
      dqd.oneElectronStationaryDot (l j) β (k j) *
      Complex.exp (-Complex.I * ((k i : ℂ) + dqd.oneBodyResEnergy s) * (t : ℂ))

private lemma slater_doubleOcc_three_sector_eq
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (hk_res : ∀ (i : Fin 2) (s : BranchSign), (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s)
    (α : Fin 2) (t : ℝ) :
    (twoElectronSlaterWavefunction
      (dqd.oneElectronScatteringWavefunction l₁ k₁)
      (dqd.oneElectronScatteringWavefunction l₂ k₂)).doubleOcc α (otherDot α) t =
      ∑ P : Equiv.Perm (Fin 2),
        (Equiv.Perm.sign P : ℂ) * slaterSectorTerm dqd l₁ l₂ k₁ k₂ α (P 0) (P 1) t := by
  set l : Fin 2 → Fin 2 := ![l₁, l₂]
  set k : Fin 2 → ℝ := ![k₁, k₂]
  set A : Fin 2 → Fin 2 → ℂ := fun i γ ↦ dqd.oneElectronStationaryDot (l i) γ (k i)
  set C : Fin 2 → Fin 2 → BranchSign → ℂ := fun i γ s ↦ branchDotCoeff dqd (A i) γ s
  set Ek : Fin 2 → ℂ := fun i ↦ Complex.exp (-Complex.I * (k i : ℂ) * (t : ℂ))
  set ER : BranchSign → ℂ := fun s ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (t : ℂ))
  have hdot : ∀ i γ, (dqd.oneElectronScatteringWavefunction (l i) (k i)).dot γ t =
      A i γ * Ek i + (C i γ .pos * ER .pos + C i γ .neg * ER .neg) := fun i γ ↦ by
    rw [oneElectronScatteringWavefunction_dot_eq, sum_branchSign]
  have hexp12 : ∀ i j : Fin 2,
      Complex.exp (-Complex.I * ((k i : ℂ) + (k j : ℂ)) * (t : ℂ)) = Ek i * Ek j :=
    fun i j ↦ by simp only [Ek, ← Complex.exp_add]; congr 1; ring
  have hexp_bar :
      Complex.exp (-2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (t : ℂ)) =
        ER .pos * ER .neg := by
    simp only [ER, ← Complex.exp_add]; congr 1
    have hsum := dqd.twoBodyResEnergy_eq_add
    rw [twoBodyResEnergy_eq] at hsum
    linear_combination -Complex.I * (t : ℂ) * hsum
  have hexp_kr : ∀ (i : Fin 2) (s : BranchSign),
      Complex.exp (-Complex.I * ((k i : ℂ) + dqd.oneBodyResEnergy s) * (t : ℂ)) = Ek i * ER s :=
    fun i s ↦ by simp only [Ek, ER, ← Complex.exp_add]; congr 1; ring
  have htt :
      (C 0 α .pos * ER .pos + C 0 α .neg * ER .neg) *
          (C 1 (otherDot α) .pos * ER .pos + C 1 (otherDot α) .neg * ER .neg) -
        (C 1 α .pos * ER .pos + C 1 α .neg * ER .neg) *
          (C 0 (otherDot α) .pos * ER .pos + C 0 (otherDot α) .neg * ER .neg) =
      (A 0 α * A 1 (otherDot α) - A 1 α * A 0 (otherDot α)) * (ER .pos * ER .neg) := by
    have hdp := branchDotCoeff_det_self dqd (A 0) (A 1) α .pos
    have hdn := branchDotCoeff_det_self dqd (A 0) (A 1) α .neg
    have hs0a := branchDotCoeff_add_eq_neg dqd hη (l 0) (k 0) α
    have hs0b := branchDotCoeff_add_eq_neg dqd hη (l 0) (k 0) (otherDot α)
    have hs1a := branchDotCoeff_add_eq_neg dqd hη (l 1) (k 1) α
    have hs1b := branchDotCoeff_add_eq_neg dqd hη (l 1) (k 1) (otherDot α)
    dsimp only [C, A] at hdp hdn hs0a hs0b hs1a hs1b ⊢
    linear_combination (ER .pos) ^ 2 * hdp + (ER .neg) ^ 2 * hdn +
      (ER .pos * ER .neg) * (hs0a * (C 1 (otherDot α) .pos + C 1 (otherDot α) .neg) -
        A 0 α * hs1b - hs1a * (C 0 (otherDot α) .pos + C 0 (otherDot α) .neg) +
        A 1 α * hs0b - hdp - hdn)
  have hcross : ∀ (i j : Fin 2) (s : BranchSign),
      (A i α * C j (otherDot α) s - A i (otherDot α) * C j α s) * (Ek i * ER s) =
        (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, dotSign α * dotSign β *
          ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip) /
            ((k i : ℂ) - dqd.oneBodyResEnergy s.flip)) * A j β * (Ek i * ER s) := fun i j s ↦ by
    rw [cross_sector_coeff_eq dqd (l i) (k i) (hk_res i .pos) (hk_res i .neg) (A j) α s,
      mul_assoc, Finset.sum_mul]
  rw [sum_perm_fin2 (fun i j ↦ slaterSectorTerm dqd l₁ l₂ k₁ k₂ α i j t)]
  simp only [DoubleQuantumDot.twoElectronSlaterWavefunction_doubleOcc, slaterSectorTerm]
  change (dqd.oneElectronScatteringWavefunction (l 0) (k 0)).dot α t *
      (dqd.oneElectronScatteringWavefunction (l 1) (k 1)).dot (otherDot α) t -
    (dqd.oneElectronScatteringWavefunction (l 1) (k 1)).dot α t *
      (dqd.oneElectronScatteringWavefunction (l 0) (k 0)).dot (otherDot α) t = _
  dsimp only [l, k] at hdot hexp12 hexp_kr hcross htt ⊢
  rw [hdot 0 α, hdot 1 (otherDot α), hdot 1 α, hdot 0 (otherDot α), hexp12 0 1, hexp12 1 0,
    hexp_bar]
  have hc01p := hcross 0 1 .pos; have hc01n := hcross 0 1 .neg
  have hc10p := hcross 1 0 .pos; have hc10n := hcross 1 0 .neg
  simp only [sum_branchSign, hexp_kr, sum_fin2] at hc01p hc01n hc10p hc10n ⊢
  dsimp only [A, l, k] at htt hc01p hc01n hc10p hc10n
  linear_combination htt + hc01p + hc01n - hc10p - hc10n

namespace DoubleQuantumDot

/-! ### Smooth pre-step extension and forced ODE for `twoElectronScatteringCorr` -/

/-- Smooth pre-step factor of `twoElectronScatteringCorr` without `heavisideZero (-τ)`. -/
noncomputable def twoElectronScatteringCorrSmooth
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
    (((dqd.uPrime : ℂ) / ((k (P 0) : ℂ) + (k (P 1) : ℂ) - dqd.twoBodyResEnergy)) *
        dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
        dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
        (Complex.exp (Complex.I * ((k (P 0) : ℂ) + (k (P 1) : ℂ)) * (τ : ℂ)) -
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) -
      dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
        dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
        (Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) +
      (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign, dotSign α * dotSign β *
        ((Complex.I * dqd.conjCouplingY (l (P 0)) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
          (((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
            ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
        dqd.oneElectronStationaryDot (l (P 1)) β (k (P 1)) *
        (Complex.exp (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s) * (τ : ℂ)) -
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))))

/-- For $\tau < 0$, `twoElectronScatteringCorr` coincides with
`twoElectronScatteringCorrSmooth`. -/
theorem twoElectronScatteringCorr_eq_smooth_of_neg
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) {τ : ℝ} (hτ : τ < 0) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ =
      dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α τ := by
  change (heavisideZero (-τ) : ℂ) * dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α τ = _
  rw [heavisideZero_pos (neg_pos.mpr hτ), Complex.ofReal_one, one_mul]

/-- Global real differentiability of `twoElectronScatteringCorrSmooth`. -/
theorem twoElectronScatteringCorrSmooth_differentiable
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    Differentiable ℝ (dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α) := by
  refine Differentiable.fun_sum fun P _ ↦ Differentiable.const_mul ?_ _
  refine (Differentiable.sub ?_ ?_).add (Differentiable.const_mul ?_ _)
  · exact ((differentiable_cexp_mul_ofReal _).sub
      (differentiable_cexp_mul_ofReal _)).const_mul _
  · exact ((differentiable_cexp_mul_ofReal _).sub
      (differentiable_cexp_mul_ofReal _)).const_mul _
  · exact Differentiable.fun_sum fun β _ ↦ Differentiable.fun_sum fun s _ ↦
      ((differentiable_cexp_mul_ofReal _).sub (differentiable_cexp_mul_ofReal _)).const_mul _

/-- `twoElectronScatteringCorrSmooth` vanishes at $\tau = 0$. -/
@[simp]
theorem twoElectronScatteringCorrSmooth_zero
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α 0 = 0 := by
  simp [twoElectronScatteringCorrSmooth]

private noncomputable def corrPermTerm
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α i j : Fin 2) (τ : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  ((dqd.uPrime : ℂ) / ((k i : ℂ) + (k j : ℂ) - dqd.twoBodyResEnergy)) *
      dqd.oneElectronStationaryDot (l i) α (k i) *
      dqd.oneElectronStationaryDot (l j) (otherDot α) (k j) *
      (Complex.exp (Complex.I * ((k i : ℂ) + (k j : ℂ)) * (τ : ℂ)) -
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) -
    dqd.oneElectronStationaryDot (l i) α (k i) *
      dqd.oneElectronStationaryDot (l j) (otherDot α) (k j) *
      (Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) +
    (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign, dotSign α * dotSign β *
      ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
        (((k i : ℂ) - dqd.oneBodyResEnergy s.flip) *
          ((k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
      dqd.oneElectronStationaryDot (l j) β (k j) *
      (Complex.exp (Complex.I * ((k i : ℂ) + dqd.oneBodyResEnergy s) * (τ : ℂ)) -
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ)))

private lemma corr_perm_term_ode
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (hk_u : ∀ (i : Fin 2) (s : BranchSign),
      (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s + dqd.uPrime)
    (hk12 : (k₁ : ℂ) + k₂ ≠ dqd.twoBodyResEnergy)
    (α i j : Fin 2) (hij : (![k₁, k₂] i : ℂ) + (![k₁, k₂] j : ℂ) = (k₁ : ℂ) + k₂) (t : ℝ) :
    ∃ dt : ℂ, HasDerivAt (fun τ : ℝ ↦ corrPermTerm dqd l₁ l₂ k₁ k₂ α i j (-τ)) dt t ∧
      Complex.I * dt - dqd.twoBodyResEnergy * corrPermTerm dqd l₁ l₂ k₁ k₂ α i j (-t) =
        (dqd.uPrime : ℂ) * slaterSectorTerm dqd l₁ l₂ k₁ k₂ α i j t := by
  set l : Fin 2 → Fin 2 := ![l₁, l₂]
  set k : Fin 2 → ℝ := ![k₁, k₂]
  set E2 : ℂ := dqd.twoBodyResEnergy
  set ωBar : ℂ := 2 * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar)
  set a2 : ℂ := dqd.oneElectronStationaryDot (l i) α (k i) *
    dqd.oneElectronStationaryDot (l j) (otherDot α) (k j)
  set c3 : Fin 2 → BranchSign → ℂ := fun β s ↦ dotSign α * dotSign β *
    ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
      (((k i : ℂ) - dqd.oneBodyResEnergy s.flip) *
        ((k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
    dqd.oneElectronStationaryDot (l j) β (k j)
  set r3 : Fin 2 → BranchSign → ℂ := fun β s ↦ dotSign α * dotSign β *
    ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip) /
      ((k i : ℂ) - dqd.oneBodyResEnergy s.flip)) * dqd.oneElectronStationaryDot (l j) β (k j) *
    Complex.exp (-Complex.I * ((k i : ℂ) + dqd.oneBodyResEnergy s) * (t : ℂ))
  obtain ⟨d1, hd1, ho1⟩ := expDiff_hasDerivAt_ode
    (((dqd.uPrime : ℂ) / ((k i : ℂ) + (k j : ℂ) - E2)) *
      dqd.oneElectronStationaryDot (l i) α (k i) *
      dqd.oneElectronStationaryDot (l j) (otherDot α) (k j)) E2 ((k i : ℂ) + (k j : ℂ)) t
  obtain ⟨d2, hd2, ho2⟩ := expDiff_hasDerivAt_ode a2 E2 ωBar t
  have h3 : ∀ (β : Fin 2) (s : BranchSign), ∃ d3 : ℂ,
      HasDerivAt (fun τ : ℝ ↦ c3 β s * expDiff E2 ((k i : ℂ) + dqd.oneBodyResEnergy s) τ) d3 t ∧
      Complex.I * d3 - E2 * (c3 β s * expDiff E2 ((k i : ℂ) + dqd.oneBodyResEnergy s) t) =
        (dqd.uPrime : ℂ) * r3 β s := fun β s ↦ by
    obtain ⟨d3, hd3, ho3⟩ := expDiff_hasDerivAt_ode (c3 β s) E2
      ((k i : ℂ) + dqd.oneBodyResEnergy s) t
    refine ⟨d3, hd3, ?_⟩
    have hdiff : (k i : ℂ) + dqd.oneBodyResEnergy s - E2 =
        (k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ) := by
      dsimp only [E2]; rw [dqd.twoBodyResEnergy_eq_add_branch s]; ring
    have hne : (k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ) ≠ 0 :=
      fun heq ↦ hk_u i s.flip (by linear_combination heq)
    rw [ho3, hdiff]; dsimp only [c3, r3]
    have hdiv : ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
          (((k i : ℂ) - dqd.oneBodyResEnergy s.flip) *
            ((k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
        ((k i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)) =
        (dqd.uPrime : ℂ) * ((Complex.I * dqd.conjCouplingY (l i) (otherDot β) s.flip) /
          ((k i : ℂ) - dqd.oneBodyResEnergy s.flip)) := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hne]; ring
    linear_combination (dotSign α * dotSign β * dqd.oneElectronStationaryDot (l j) β (k j) *
      Complex.exp (-Complex.I * ((k i : ℂ) + dqd.oneBodyResEnergy s) * (t : ℂ))) * hdiv
  choose d3 hd3 ho3 using h3
  have hd3_sum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun β _ ↦
    HasDerivAt.fun_sum (u := (Finset.univ : Finset BranchSign)) fun s _ ↦ hd3 β s).const_mul
    (1 / (Real.sqrt (2 * Real.pi) : ℂ))
  have hbar_arg : ∀ τ : ℝ,
      Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) *
          ((-τ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * E2 * ((-τ : ℝ) : ℂ)) = expDiff E2 ωBar τ := fun τ ↦ by
    simp only [expDiff, ωBar]; congr 2; ring
  refine ⟨(d1 - d2) + (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
    ∑ β : Fin 2, ∑ s : BranchSign, d3 β s, ?_, ?_⟩
  · refine ((hd1.sub hd2).add hd3_sum).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun τ ↦ ?_))
    dsimp only [corrPermTerm, a2, c3, E2, l, k] at hd1 hd2 hd3_sum ⊢; rw [hbar_arg τ]; rfl
  · have hne12 : (k i : ℂ) + (k j : ℂ) - E2 ≠ 0 := by rw [hij]; exact sub_ne_zero.mpr hk12
    have h1_simp := div_mul_cancel₀ (dqd.uPrime : ℂ) hne12
    have h2_diff : ωBar - E2 = -(dqd.uPrime : ℂ) := by
      simp only [ωBar, E2, twoBodyResEnergy_eq]; ring
    have hexp2 : Complex.exp (-Complex.I * ωBar * (t : ℂ)) =
        Complex.exp (-2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) *
          (t : ℂ)) := by simp only [ωBar]; congr 1; ring
    have h3_sum : Complex.I * ∑ β : Fin 2, ∑ s : BranchSign, d3 β s -
        E2 * ∑ β : Fin 2, ∑ s : BranchSign,
          c3 β s * expDiff E2 ((k i : ℂ) + dqd.oneBodyResEnergy s) t =
        (dqd.uPrime : ℂ) * ∑ β : Fin 2, ∑ s : BranchSign, r3 β s := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun s _ ↦ ho3 β s
    dsimp only [corrPermTerm, slaterSectorTerm]
    change _ - E2 * (_ - _ * (Complex.exp (2 * Complex.I * _ * ((-t : ℝ) : ℂ)) -
        Complex.exp (Complex.I * E2 * ((-t : ℝ) : ℂ))) + _) = _
    rw [hbar_arg t]; dsimp only [expDiff, a2, c3, r3, E2, l, k] at ho1 ho2 h3_sum h1_simp ⊢
    rw [h2_diff, hexp2] at ho2
    linear_combination
      ho1 + (dqd.oneElectronStationaryDot (![l₁, l₂] i) α (![k₁, k₂] i) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) (otherDot α) (![k₁, k₂] j) *
        Complex.exp (-Complex.I * ((![k₁, k₂] i : ℂ) + (![k₁, k₂] j : ℂ)) * (t : ℂ))) * h1_simp -
      ho2 + (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * h3_sum

/-- Forced scalar ODE satisfied by `twoElectronScatteringCorr` for $t > 0$:
$\mathrm{i}\partial_t X_\alpha(-t) - E_R^{(2)} X_\alpha(-t) =
U' f^{\mathrm{Slater}}_{\alpha\overline{\alpha}}(t)$. -/
theorem twoElectronScatteringCorr_ode
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (hk_res : ∀ (i : Fin 2) (s : BranchSign), (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s)
    (hk_u : ∀ (i : Fin 2) (s : BranchSign),
      (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s + dqd.uPrime)
    (hk12 : (k₁ : ℂ) + k₂ ≠ dqd.twoBodyResEnergy) (α : Fin 2) {t : ℝ} (ht : 0 < t) :
    ∃ xt : ℂ,
      HasDerivAt (fun τ : ℝ ↦ dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-τ)) xt t ∧
      Complex.I * xt - dqd.twoBodyResEnergy * dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-t) =
        (dqd.uPrime : ℂ) *
          (twoElectronSlaterWavefunction
            (dqd.oneElectronScatteringWavefunction l₁ k₁)
            (dqd.oneElectronScatteringWavefunction l₂ k₂)).doubleOcc α (otherDot α) t := by
  obtain ⟨dt01, hdt01, ho01⟩ := corr_perm_term_ode dqd l₁ l₂ k₁ k₂ hk_u hk12 α 0 1 rfl t
  obtain ⟨dt10, hdt10, ho10⟩ := corr_perm_term_ode dqd l₁ l₂ k₁ k₂ hk_u hk12 α 1 0
    (add_comm (k₂ : ℂ) k₁) t
  have hsmooth_eq : ∀ τ : ℝ, dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α (-τ) =
      corrPermTerm dqd l₁ l₂ k₁ k₂ α 0 1 (-τ) - corrPermTerm dqd l₁ l₂ k₁ k₂ α 1 0 (-τ) :=
    fun τ ↦ sum_perm_fin2 (fun i j ↦ corrPermTerm dqd l₁ l₂ k₁ k₂ α i j (-τ))
  have hd_smooth : HasDerivAt
      (fun τ : ℝ ↦ dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α (-τ)) (dt01 - dt10) t :=
    (hdt01.sub hdt10).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hsmooth_eq))
  have hev : (fun τ : ℝ ↦ dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-τ)) =ᶠ[nhds t]
      fun τ : ℝ ↦ dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α (-τ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    exact dqd.twoElectronScatteringCorr_eq_smooth_of_neg l₁ l₂ k₁ k₂ α (neg_lt_zero.mpr hτ)
  refine ⟨dt01 - dt10, hd_smooth.congr_of_eventuallyEq hev, ?_⟩
  rw [dqd.twoElectronScatteringCorr_eq_smooth_of_neg l₁ l₂ k₁ k₂ α (neg_lt_zero.mpr ht),
    hsmooth_eq t, slater_doubleOcc_three_sector_eq dqd hη l₁ l₂ k₁ k₂ hk_res α t,
    sum_perm_fin2 (fun i j ↦ slaterSectorTerm dqd l₁ l₂ k₁ k₂ α i j t)]
  linear_combination ho01 - ho10

/-! ### Step 3 intermediate double-occupancy formula -/

/-- Explicit permutation-sum representation for the double-occupancy amplitude
$f_{\alpha\overline{\alpha}, k_1 k_2}^{(\ell_1\ell_2)}(t)$ at $t \ge 0$ away from the one- and
two-body resonance denominators. -/
theorem twoElectronScatteringDoubleOcc_step3_eq
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (hk_res : ∀ (i : Fin 2) (s : BranchSign), (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s)
    (hk_u : ∀ (i : Fin 2) (s : BranchSign),
      (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s + dqd.uPrime)
    (hk12 : (k₁ : ℂ) + k₂ ≠ dqd.twoBodyResEnergy) (α : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α (otherDot α) t =
      let l : Fin 2 → Fin 2 := ![l₁, l₂]
      let k : Fin 2 → ℝ := ![k₁, k₂]
      ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        ((((k (P 0) : ℂ) + (k (P 1) : ℂ) -
              2 * (dqd.epsBar : ℂ) + 2 * Complex.I * (dqd.gammaBar : ℂ)) /
            ((k (P 0) : ℂ) + (k (P 1) : ℂ) - dqd.twoBodyResEnergy)) *
            dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
            dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
            (Complex.exp (-Complex.I * ((k (P 0) : ℂ) + (k (P 1) : ℂ)) * (t : ℂ)) -
              Complex.exp (-Complex.I * dqd.twoBodyResEnergy * (t : ℂ))) +
          (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2,
            dotSign α * dotSign β * dqd.oneElectronStationaryDot (l (P 1)) β (k (P 1)) *
              ∑ s : BranchSign,
                ((Complex.I * dqd.conjCouplingY (l (P 0)) (otherDot β) s.flip) /
                  ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ))) *
                  (Complex.exp (-Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s) *
                      (t : ℂ)) -
                    Complex.exp (-Complex.I * dqd.twoBodyResEnergy * (t : ℂ)))) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hinit := (dqd.twoElectronScatteringWavefunction_initial hη l₁ l₂ k₁ k₂).2.2 α (otherDot α)
    simp only [twoElectronScatteringWavefunction_doubleOcc] at hinit; rw [hinit]; simp
  · have hne : α ≠ otherDot α := (otherDot_ne α).symm
    have hdocc : dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α (otherDot α) t =
        (twoElectronSlaterWavefunction (dqd.oneElectronScatteringWavefunction l₁ k₁)
          (dqd.oneElectronScatteringWavefunction l₂ k₂)).doubleOcc α (otherDot α) t +
        dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α (-t) := by
      have hdecomp := congr_fun (congr_fun (congr_fun (congr_arg TwoElectronWavefunction.doubleOcc
        (twoElectronScatteringWavefunction_eq_slater_add_kernel dqd l₁ l₂ k₁ k₂)) α) (otherDot α)) t
      simpa only [twoElectronScatteringWavefunction_doubleOcc,
        TwoElectronWavefunction.add_doubleOcc, interactionKernelWavefunction_doubleOcc,
        interactionKernelDoubleOcc_eq, hne, ↓reduceIte,
        dqd.twoElectronScatteringCorr_eq_smooth_of_neg l₁ l₂ k₁ k₂ α (neg_lt_zero.mpr htpos)]
        using hdecomp
    have hsl0 : (twoElectronSlaterWavefunction (dqd.oneElectronScatteringWavefunction l₁ k₁)
          (dqd.oneElectronScatteringWavefunction l₂ k₂)).doubleOcc α (otherDot α) 0 = 0 := by
      simp [twoElectronSlaterWavefunction_doubleOcc,
        (dqd.oneElectronScatteringWavefunction_initial hη l₁ k₁).2 α,
        (dqd.oneElectronScatteringWavefunction_initial hη l₂ k₂).2 α]
    have hsec_t := slater_doubleOcc_three_sector_eq dqd hη l₁ l₂ k₁ k₂ hk_res α t
    have hsec_0 := slater_doubleOcc_three_sector_eq dqd hη l₁ l₂ k₁ k₂ hk_res α 0
    rw [hsl0] at hsec_0
    have hzero_mul : Complex.exp (-Complex.I * dqd.twoBodyResEnergy * (t : ℂ)) * 0 = 0 :=
      mul_zero _
    rw [hdocc, ← sub_zero ((twoElectronSlaterWavefunction _ _).doubleOcc α (otherDot α) t),
      ← hzero_mul, hsec_t, hsec_0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    change (∑ P : Equiv.Perm (Fin 2), _) + ∑ P : Equiv.Perm (Fin 2),
      (Equiv.Perm.sign P : ℂ) * corrPermTerm dqd l₁ l₂ k₁ k₂ α (P 0) (P 1) (-t) = _
    rw [← Finset.sum_add_distrib]
    have hfrac : ∀ {y d u : ℂ}, d ≠ 0 → d - u ≠ 0 → y / d + (y * u) / (d * (d - u)) = y / (d - u) :=
      fun hd hdu ↦ by field_simp [hd, hdu]; ring
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hne12 : (![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) - dqd.twoBodyResEnergy ≠ 0 := by
      rw [perm_fin2_vec_add k₁ k₂ P]; exact sub_ne_zero.mpr hk12
    have hc1 : 1 + (dqd.uPrime : ℂ) /
        ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) - dqd.twoBodyResEnergy) =
        ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) -
          2 * (dqd.epsBar : ℂ) + 2 * Complex.I * (dqd.gammaBar : ℂ)) /
        ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) - dqd.twoBodyResEnergy) := by
      rw [one_add_div hne12]; congr 1; rw [twoBodyResEnergy_eq]; ring
    have hc3 := fun (β : Fin 2) (s : BranchSign) ↦
      hfrac (y := Complex.I * dqd.conjCouplingY (![l₁, l₂] (P 0)) (otherDot β) s.flip)
        (sub_ne_zero.mpr (hk_res (P 0) s.flip))
        (u := (dqd.uPrime : ℂ)) (fun heq ↦ hk_u (P 0) s.flip (by linear_combination heq))
    simp only [slaterSectorTerm, corrPermTerm, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, Complex.ofReal_neg, mul_neg, neg_mul, sum_fin2, sum_branchSign]
    rw [← hc3 0 .pos, ← hc3 0 .neg, ← hc3 1 .pos, ← hc3 1 .neg]
    linear_combination (Equiv.Perm.sign P : ℂ) *
      dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
      dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1)) *
      (Complex.exp (-(Complex.I * ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ)) * (t : ℂ))) -
        Complex.exp (-(Complex.I * dqd.twoBodyResEnergy * (t : ℂ)))) * hc1

/-! ### Proposition 3.2: Main Schrödinger solution theorems -/

/-- For $\eta \neq 0$ and away from the one- and two-body resonance denominators,
`dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂` solves the two-electron time-dependent
Schrödinger equations. -/
theorem twoElectronScatteringWavefunction_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (hk_res : ∀ (i : Fin 2) (s : BranchSign), (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s)
    (hk_u : ∀ (i : Fin 2) (s : BranchSign),
      (![k₁, k₂] i : ℂ) ≠ dqd.oneBodyResEnergy s + dqd.uPrime)
    (hk12 : (k₁ : ℂ) + k₂ ≠ dqd.twoBodyResEnergy) :
    IsTwoElectronSchrodingerSol dqd (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂) := by
  rw [twoElectronScatteringWavefunction_eq_slater_add_kernel]
  exact slater_add_interactionKernel_isSol hη
    (dqd.oneElectronScatteringWavefunction_isSol hη l₁ k₁ (hk_res 0 .pos) (hk_res 0 .neg))
    (dqd.oneElectronScatteringWavefunction_isSol hη l₂ k₂ (hk_res 1 .pos) (hk_res 1 .neg))
    (fun α τ ↦ dqd.twoElectronScatteringCorr_otherDot l₁ l₂ k₁ k₂ α τ)
    (fun α _ hτ ↦ dqd.twoElectronScatteringCorr_nonneg l₁ l₂ k₁ k₂ α hτ)
    (fun α ↦ ⟨fun _ hτ ↦ dqd.twoElectronScatteringCorr_eq_smooth_of_neg l₁ l₂ k₁ k₂ α hτ,
      dqd.twoElectronScatteringCorrSmooth_differentiable l₁ l₂ k₁ k₂ α,
      dqd.twoElectronScatteringCorrSmooth_zero l₁ l₂ k₁ k₂ α⟩)
    (fun _ ht α ↦ dqd.twoElectronScatteringCorr_ode hη l₁ l₂ k₁ k₂ hk_res hk_u hk12 α ht)

/-- When $\eta \neq 0$ and $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$,
`dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂`
solves the two-electron time-dependent Schrödinger equations for all $\ell_1, \ell_2 \in
\mathrm{Fin}\,2$ and $k_1, k_2 \in \mathbb{R}$. -/
theorem twoElectronScatteringWavefunction_isSol_of_lt_gammaBar
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar)
    (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) :
    IsTwoElectronSchrodingerSol dqd (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂) := by
  have hgamma : 0 < dqd.gammaBar := lt_of_le_of_lt (by positivity) hdecay
  refine dqd.twoElectronScatteringWavefunction_isSol hη l₁ l₂ k₁ k₂ ?_ ?_ ?_
  · intro i s; fin_cases i <;> exact (dqd.oneBodyResEnergy_ne_of_lt_gammaBar s _ hdecay).symm
  · intro i s
    fin_cases i <;> exact (dqd.oneBodyResEnergy_add_uPrime_ne_of_lt_gammaBar s _ hdecay).symm
  · exact sub_ne_zero.mp (dqd.add_sub_twoBodyResEnergy_ne_zero_of_pos_gammaBar k₁ k₂ hgamma)

/-! ### Comparison with unedited `\label{eq:2-state_GDQD_X}` and source erratum -/

/-- Two-electron wavefunction constructed by substituting `twoElectronScatteringCorrSource` into
the interaction kernel. -/
noncomputable def twoElectronScatteringWavefunctionSource
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) : TwoElectronWavefunction :=
  twoElectronSlaterWavefunction
      (dqd.oneElectronScatteringWavefunction l₁ k₁)
      (dqd.oneElectronScatteringWavefunction l₂ k₂) +
    interactionKernelWavefunction dqd (dqd.twoElectronScatteringCorrSource l₁ l₂ k₁ k₂)

private lemma twoElectronScatteringCorr_eq_heaviside
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ =
      heavisideZero (-τ) * dqd.twoElectronScatteringCorrSmooth l₁ l₂ k₁ k₂ α τ := rfl

private lemma twoElectronScatteringCorrSource_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorrSource l₁ l₂ k₁ k₂ α τ =
      let l : Fin 2 → Fin 2 := ![l₁, l₂]
      let k : Fin 2 → ℝ := ![k₁, k₂]
      heavisideZero (-τ) * ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        ((1 / 2 : ℂ) * dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
            (Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (τ : ℂ)) -
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) -
          dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
            dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
            (Complex.exp
              (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) +
          (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign, dotSign α * dotSign β *
            ((Complex.I * dqd.conjCouplingY (l (P 0)) β s * (dqd.uPrime : ℂ)) /
              (((k (P 0) : ℂ) - dqd.oneBodyResEnergy s) *
                ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s - (dqd.uPrime : ℂ)))) *
            dqd.oneElectronStationaryDot (l (P 1)) (otherDot β) (k (P 1)) *
            (Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ)) -
              Complex.exp (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s.flip) * (τ : ℂ)))) :=
  rfl

/-- Exact difference between `twoElectronScatteringCorr` and `twoElectronScatteringCorrSource`:
the third summands match under $(\beta, s) \mapsto (\overline{\beta}, \overline{s})$, while the
$P$-invariant first summand of `twoElectronScatteringCorrSource` sums to zero over $P \in S_2$. -/
theorem twoElectronScatteringCorr_sub_source
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ -
        dqd.twoElectronScatteringCorrSource l₁ l₂ k₁ k₂ α τ =
      heavisideZero (-τ) * dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
        (Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (τ : ℂ)) -
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) := by
  rw [twoElectronScatteringCorr_eq_heaviside, twoElectronScatteringCorrSource_eq]
  dsimp only [twoElectronScatteringCorrSmooth]
  rw [← mul_sub, mul_assoc (heavisideZero (-τ) : ℂ)]; congr 1
  rw [sum_perm_fin2_apply, sum_perm_fin2_apply]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, sum_fin2, sum_branchSign, otherDot_zero,
    otherDot_one, dotSign_zero, dotSign_one, BranchSign.flip_pos, BranchSign.flip_neg,
    twoElectronStationaryZ_def]
  rw [add_comm (k₂ : ℂ) k₁]; ring

end DoubleQuantumDot

/-! ### Non-vacuity witness and compiling counterexample on `parallelDQD` -/

/-- Non-vacuity witness: a parallel-coupled DQD with $\eta \neq 0$, $U' \neq 0$, and
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$ admits exact time-evolving two-electron scattering
solutions for all incoming channels and real wavenumbers. -/
theorem exists_parallelDQD_twoElectronScatteringSol :
    ∃ dqd : DoubleQuantumDot,
      dqd.IsParallel ∧ dqd.eta ≠ 0 ∧ dqd.uPrime ≠ 0 ∧ |dqd.eta.re| / 2 < dqd.gammaBar ∧
        ∀ (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ),
          IsTwoElectronSchrodingerSol dqd (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂) := by
  let dqd := parallelDQD 1 (1 / 2) 1
  have hη : dqd.eta ≠ 0 := fun h ↦ by
    have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h; norm_num at heq
  have hdecay := parallelDQD_strict_decay 1 (1 / 2) 1 one_ne_zero (by norm_num)
  exact ⟨dqd, parallelDQD_isParallel 1 (1 / 2) 1, hη, one_ne_zero, hdecay,
    fun l₁ l₂ k₁ k₂ ↦ dqd.twoElectronScatteringWavefunction_isSol_of_lt_gammaBar hη hdecay
      l₁ l₂ k₁ k₂⟩

/-- Counterexample showing that on `parallelDQD 1 (1 / 2) 1` with $\ell_1 = \ell_2 = 0$,
$k_1 = 0$, and $k_2 = 1$, `twoElectronScatteringWavefunctionSource` fails
`IsTwoElectronSchrodingerSol`. -/
theorem exists_parallelDQD_sourceCorr_not_isSol :
    ∃ (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ),
      dqd.IsParallel ∧ dqd.eta ≠ 0 ∧ 0 < dqd.gammaBar ∧
      |dqd.eta.re| / 2 < dqd.gammaBar ∧ dqd.uPrime ≠ 0 ∧
      ¬ IsTwoElectronSchrodingerSol dqd
          (dqd.twoElectronScatteringWavefunctionSource l₁ l₂ k₁ k₂) := by
  let dqd := parallelDQD 1 (1 / 2) 1
  have hη : dqd.eta ≠ 0 := fun h ↦ by
    have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h; norm_num at heq
  have hgamma : 0 < dqd.gammaBar := by rw [parallelDQD_gammaBar]; norm_num
  have hdecay := parallelDQD_strict_decay 1 (1 / 2) 1 one_ne_zero (by norm_num)
  refine ⟨dqd, 0, 0, 0, 1, parallelDQD_isParallel 1 (1 / 2) 1, hη, hgamma, hdecay,
    one_ne_zero, fun hsrc ↦ ?_⟩
  have heps0 : dqd.epsD 0 = 1 / 2 := rfl
  have heps1 : dqd.epsD 1 = -(1 / 2) := rfl
  have hu : dqd.uPrime = 1 := rfl
  have hvp_raw : dqd.vPrime = 0 := rfl
  have hv_raw : ∀ m α : Fin 2, dqd.v m α = 1 := fun _ _ ↦ rfl
  have hv_star : ∀ m α : Fin 2, star (dqd.v m α) = 1 := fun m α ↦ by rw [hv_raw m α, star_one]
  have hepsBar : dqd.epsBar = 0 := by rw [dqd.epsBar_eq_alpha 0, otherDot_zero, heps0, heps1]; ring
  have hgammaBar : dqd.gammaBar = 1 := by rw [parallelDQD_gammaBar]; norm_num
  set ψΔ := dqd.twoElectronScatteringWavefunction 0 0 0 1 -
    dqd.twoElectronScatteringWavefunctionSource 0 0 0 1
  set ΔX : Fin 2 → ℝ → ℂ := fun β τ ↦ dqd.twoElectronScatteringCorr 0 0 0 1 β τ -
    dqd.twoElectronScatteringCorrSource 0 0 0 1 β τ
  have hΔ := sub_isTwoElectronSchrodingerSol
    (dqd.twoElectronScatteringWavefunction_isSol_of_lt_gammaBar hη hdecay 0 0 0 1) hsrc
  obtain ⟨ft, hft, hode⟩ := hΔ.doubleOcc_ode 1 one_pos 0
  simp only [otherDot_zero] at hft hode
  set Z0 : ℂ := dqd.twoElectronStationaryZ 0 0 0 1 0
  set E2 : ℂ := dqd.twoBodyResEnergy
  have hE2_val : E2 = 1 - 2 * Complex.I := by
    simp only [E2, twoBodyResEnergy_eq, hepsBar, hgammaBar, hu, Complex.ofReal_zero,
      Complex.ofReal_one]
    ring
  have hΔ_docc_pos : ∀ {τ : ℝ}, 0 < τ → ψΔ.doubleOcc 0 1 τ = Z0 * expDiff E2 1 τ :=
    fun {τ} hτ ↦ by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      dsimp only [ψΔ]
      rw [twoElectronScatteringWavefunction_eq_slater_add_kernel dqd 0 0 0 1,
        DoubleQuantumDot.twoElectronScatteringWavefunctionSource]
      simp only [add_sub_add_left_eq_sub, TwoElectronWavefunction.sub_doubleOcc,
        interactionKernelWavefunction_doubleOcc, interactionKernelDoubleOcc_eq, h01, ↓reduceIte]
      rw [dqd.twoElectronScatteringCorr_sub_source 0 0 0 1 0 (-τ), neg_neg, heavisideZero_pos hτ]
      simp [Z0, E2, expDiff]
  obtain ⟨dt, hdt, hdt_ode⟩ := expDiff_hasDerivAt_ode Z0 E2 1 1
  have hft_eq : ft = dt := hft.unique (hdt.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with τ hτ using hΔ_docc_pos hτ))
  have hlead0 : ∀ m β : Fin 2, ψΔ.leadDot m β 0 1 = (1 / 2 : ℂ) * Complex.I * ΔX β (-1) :=
    fun m β ↦ by
      dsimp only [ψΔ, ΔX]
      rw [twoElectronScatteringWavefunction_eq_slater_add_kernel dqd 0 0 0 1,
        DoubleQuantumDot.twoElectronScatteringWavefunctionSource]
      simp only [add_sub_add_left_eq_sub, TwoElectronWavefunction.sub_leadDot,
        interactionKernelWavefunction_leadDot, interactionKernelLeadDot_eq, zero_sub,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, heavisideHalf_zero,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hsum_y : (∑ s : BranchSign, dqd.couplingY m β s) = -Complex.I := by
        rw [dqd.sum_couplingY m β hη, hv_raw m (otherDot β), mul_one]
      calc _ = -(1 / 2 : ℂ) * ((∑ s : BranchSign, dqd.couplingY m β s) * ΔX β (-1)) := by
                simp only [sum_branchSign, ΔX]; ring
        _ = _ := by rw [hsum_y]; ring
  set W : ℂ := Z0 * expDiff E2 1 1
  have hsub1 : ΔX 1 (-1) = -W := by
    dsimp only [ΔX]; rw [dqd.twoElectronScatteringCorr_sub_source 0 0 0 1 1 (-1)]
    have hz1 : dqd.twoElectronStationaryZ 0 0 0 1 1 = -Z0 := by
      simpa [Z0] using dqd.twoElectronStationaryZ_otherDot 0 0 0 1 0
    rw [neg_neg, heavisideZero_pos one_pos, hz1]; simp [W, E2, expDiff]
  have hsub0 : ΔX 0 (-1) = W := by
    dsimp only [ΔX]; rw [dqd.twoElectronScatteringCorr_sub_source 0 0 0 1 0 (-1), neg_neg,
      heavisideZero_pos one_pos]; simp [W, Z0, E2, expDiff]
  have hode_zero : Complex.I * dt - E2 * W = 0 := by
    simp only [sum_fin2] at hode
    rw [hft_eq, hΔ_docc_pos one_pos, hlead0 0 1, hlead0 0 0, hlead0 1 1, hlead0 1 0,
      hsub1, hsub0, hepsBar, hu, hv_star 0 0, hv_star 0 1, hv_star 1 0, hv_star 1 1] at hode
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at hode
    rw [hE2_val]; linear_combination hode
  change Complex.I * dt - E2 * W = _ at hdt_ode; rw [hdt_ode] at hode_zero
  have h1E2 : (1 : ℂ) - E2 ≠ 0 := by
    rw [hE2_val]
    have h2I : (1 : ℂ) - (1 - 2 * Complex.I) = 2 * Complex.I := by ring
    rw [h2I]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hmul0 := (mul_eq_zero.mp hode_zero).resolve_right (Complex.exp_ne_zero _)
  have hZ0_eq_zero : Z0 = 0 := (mul_eq_zero.mp hmul0).resolve_right h1E2
  set D : ℝ → ℂ := fun k ↦
    ((k : ℂ) - dqd.oneBodyResEnergy .pos) * ((k : ℂ) - dqd.oneBodyResEnergy .neg)
  have hdot_eval : ∀ (α : Fin 2) (k : ℝ), dqd.oneElectronStationaryDot 0 α k =
      (1 / Real.sqrt (2 * Real.pi)) * (((k : ℂ) - (dqd.epsD (otherDot α) : ℂ)) / D k) :=
    fun α k ↦ by
      rw [oneElectronStationaryDot_def]
      have hg : ∀ β γ : Fin 2, dqd.gamma β γ = 1 :=
        fun β γ ↦ by simpa [dqd] using parallelDQD_gamma 1 (1 / 2) 1 β γ
      have hvp : dqd.vPrimeDot α = 0 := by
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
        · rw [dqd.vPrimeDot_zero, hvp_raw]
        · rw [dqd.vPrimeDot_one, hvp_raw, star_zero]
      rw [hg, hg, hvp, hv_star 0 α, hv_star 0 (otherDot α)]
      dsimp only [D]; congr 1; congr 1; ring
  have hD_ne : ∀ k : ℝ, D k ≠ 0 := fun k ↦
    mul_ne_zero (dqd.sub_oneBodyResEnergy_ne_zero_of_lt_gammaBar .pos k hdecay)
      (dqd.sub_oneBodyResEnergy_ne_zero_of_lt_gammaBar .neg k hdecay)
  have hdet_ne : dqd.oneElectronStationaryDot 0 0 (0 : ℝ) *
      dqd.oneElectronStationaryDot 0 1 (1 : ℝ) -
      dqd.oneElectronStationaryDot 0 0 (1 : ℝ) *
      dqd.oneElectronStationaryDot 0 1 (0 : ℝ) ≠ 0 := by
    rw [hdot_eval 0 0, hdot_eval 1 1, hdot_eval 0 1, hdot_eval 1 0, otherDot_zero, otherDot_one,
      heps0, heps1]
    have hpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hD0 := hD_ne 0; have hD1 := hD_ne 1
    push_cast
    have hfac : (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ((0 - -(1 / 2 : ℂ)) / D 0) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ((1 - (1 / 2 : ℂ)) / D 1)) -
        (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ((1 - -(1 / 2 : ℂ)) / D 1) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * ((0 - (1 / 2 : ℂ)) / D 0)) =
        1 / ((Real.sqrt (2 * Real.pi) : ℂ) ^ 2 * D 0 * D 1) := by field_simp [hpi, hD0, hD1]; ring
    rw [hfac]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hpi) hD0) hD1)
  have hZ0_ne : Z0 ≠ 0 := by
    simp only [Z0, twoElectronStationaryZ_def, otherDot_zero]
    rw [hu, Complex.ofReal_one, Complex.ofReal_zero, zero_add]
    exact mul_ne_zero (one_div_ne_zero h1E2) hdet_ne
  exact hZ0_ne hZ0_eq_zero

end Papers.arxiv_2403_10251
