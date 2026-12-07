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
public import Papers.arxiv_2403_10251.OneBodyResonantStates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Time-Evolving Two-Body Resonant States

This module formalizes Section 4.2 of Nishino and Hatano (`arXiv:2403.10251v3`), constructing the
time-evolving two-body resonant state for an initially doubly occupied open double quantum-dot
system, verifying that it solves the two-electron time-dependent Schrödinger equations with the
localized initial condition, establishing its causal decomposition into the two-body stationary
resonant state and its noninteracting ($U' = 0$) reduction to time-evolving one-body resonant
states, and proving causal compact support. ($L^2$-normalizability and exact probability
conservation are proved in `Papers.arxiv_2403_10251.TwoBodyResonantConservation`.)

## Main declarations

- `DoubleQuantumDot.twoBodyResonantLead`, `DoubleQuantumDot.twoBodyResonantLeadDot`,
  `DoubleQuantumDot.twoBodyResonantDoubleOcc`, `DoubleQuantumDot.twoBodyResonantWavefunction`:
  time-evolving two-body resonant state components $(g_{m_1 m_2}(x_1, x_2, t), e_{m,\alpha}(x, t),
  f_{\alpha\beta}(t))$ for $\eta \neq 0$.
- `DoubleQuantumDot.twoBodyResonantLead_eq_stationary`,
  `DoubleQuantumDot.twoBodyResonantLeadDot_eq_stationary`,
  `DoubleQuantumDot.twoBodyResonantDoubleOcc_eq_stationary`: causal factorization into the
  two-body stationary resonant state multiplied by $\e^{-\mathrm{i} E_R^{(2)} t}$ and causal
  step functions $\tilde{\theta}(t - x_j)$.
- `DoubleQuantumDot.twoBodyResonantLeadDot_of_uPrime_eq_zero`: reduction of $e_{m,\alpha}(x, t)$
  at $U' = 0$ to an antisymmetrized combination of two time-evolving one-body resonant states with
  energies $E_R^{(1)+}$ and $E_R^{(1)-}$.
- `DoubleQuantumDot.twoBodyResonantWavefunction_antisymm`,
  `DoubleQuantumDot.twoBodyResonantWavefunction_initial`,
  `DoubleQuantumDot.twoBodyResonantWavefunction_isSol`: verification of fermionic antisymmetry,
  localized double-occupancy initial conditions at $t = 0$, and the full two-electron
  time-dependent Schrödinger system for $\eta \neq 0$.
- `DoubleQuantumDot.twoBodyResonantLead_eq_zero_of_notMem_Ico`,
  `DoubleQuantumDot.twoBodyResonantLeadDot_eq_zero_of_notMem_Ico`,
  `DoubleQuantumDot.twoBodyResonantLead_eq_zero_of_notMem_Ioo`,
  `DoubleQuantumDot.twoBodyResonantLeadDot_eq_zero_of_notMem_Ioo`: causal compact support on
  $[0, t)^2$ and $[0, t)$ (and $(0, t)^2$, $(0, t)$ away from the junction).

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
  - Localized double-occupancy initial condition: lines 2070–2078.
  - Time-evolving two-body resonant state for $\eta \neq 0$: lines 2080–2118.
  - Causal compact support: lines 2319–2323.
  - Causal stationary resonant decomposition and $U' = 0$ reduction: lines 2328–2353.

## Formalization Notes

None. Because $\theta(0) = 1/2$ in the symmetric step function convention while
$\tilde{\theta}(0) = 0$, the exact support of $g_{m_1 m_2}(\cdot, \cdot, t)$ and
$e_{m,\alpha}(\cdot, t)$ is $[0, t)^2$ and $[0, t)$ (`Set.Ico 0 t`), agreeing with $(0, t)^2$
and $(0, t)$ (`Set.Ioo 0 t`) away from the dot junction $x_j = 0$ (and Lebesgue almost
everywhere). Both the `[0, t)` support lemmas and the `(0, t)` support lemmas away from $x_j = 0$
are provided.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Private algebraic and analytic helpers -/

private lemma one_div_I_eq_neg_I : (1 / Complex.I : ℂ) = -Complex.I := by
  rw [one_div, Complex.inv_I]

private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) := rfl

private lemma oneBodyStationaryResDot_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (α : Fin 2) :
    dqd.oneBodyStationaryResDot ψ s α =
      (1 / dqd.etaSigned s.flip) *
        (ψ α * dqd.lambda α s.flip +
          ψ (otherDot α) * Complex.I *
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α))) := rfl

private lemma oneBodyStationaryResLead_eq
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (s : BranchSign) (m : Fin 2) (x : ℝ) :
    dqd.oneBodyStationaryResLead ψ s m x =
      (∑ α : Fin 2, ψ (otherDot α) * dqd.couplingY m α s.flip) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy s * x) * heavisideHalf x := rfl

private lemma twoBodyStationaryResLead_eq
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) :
    dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ =
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            ((![x₁, x₂] (Q 1) : ℝ) - (![x₁, x₂] (Q 0) : ℝ)) +
            Complex.I * dqd.twoBodyResEnergy * (![x₁, x₂] (Q 0) : ℝ)) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma twoBodyStationaryResLeadDot_eq
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) :
    dqd.twoBodyStationaryResLeadDot m α x =
      dotSign α *
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x)) *
        heavisideHalf x := rfl

private lemma hasDerivAt_cexp_neg_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-c * (τ : ℂ)))
      (-c * Complex.exp (-c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -c * w) (-c) t := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul (-c)
  simpa [mul_comm] using hlin.cexp.comp_ofReal

private lemma eventuallyEq_heavisideZero_sub_const {t₀ c : ℝ} (h : t₀ - c ≠ 0) :
    (fun τ : ℝ ↦ heavisideZero (τ - c)) =ᶠ[nhds t₀] fun _ ↦ heavisideZero (t₀ - c) := by
  have hcont : ContinuousAt (fun τ : ℝ ↦ τ - c) t₀ :=
    (continuous_id.sub continuous_const).continuousAt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (hcont.eventually (eventuallyEq_heavisideZero_of_neg hlt)).mono fun τ hτ ↦ by
      change heavisideZero (τ - c) = heavisideZero (t₀ - c)
      rw [hτ, heavisideZero_neg hlt]
  · exact (hcont.eventually (eventuallyEq_heavisideZero_of_pos hgt)).mono fun τ hτ ↦ by
      change heavisideZero (τ - c) = heavisideZero (t₀ - c)
      rw [hτ, heavisideZero_pos hgt]

private lemma eventuallyEq_heavisideZero_const_sub {x₀ c : ℝ} (h : c - x₀ ≠ 0) :
    (fun y : ℝ ↦ heavisideZero (c - y)) =ᶠ[nhds x₀] fun _ ↦ heavisideZero (c - x₀) := by
  have hcont : ContinuousAt (fun y : ℝ ↦ c - y) x₀ :=
    (continuous_const.sub continuous_id).continuousAt
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (hcont.eventually (eventuallyEq_heavisideZero_of_neg hlt)).mono fun y hy ↦ by
      change heavisideZero (c - y) = heavisideZero (c - x₀)
      rw [hy, heavisideZero_neg hlt]
  · exact (hcont.eventually (eventuallyEq_heavisideZero_of_pos hgt)).mono fun y hy ↦ by
      change heavisideZero (c - y) = heavisideZero (c - x₀)
      rw [hy, heavisideZero_pos hgt]

private lemma heavisideHalf_add_of_mul_pos {y a : ℝ} (hy : 0 < y * (y + a)) :
    heavisideHalf (y + a) = heavisideHalf y := by
  rcases mul_pos_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [heavisideHalf_pos h2, heavisideHalf_pos h1]
  · rw [heavisideHalf_neg h2, heavisideHalf_neg h1]

private lemma step_causal_triangle_eq (a b t : ℝ) :
    heavisideZero (t - b) * heavisideHalf (b - a) =
      heavisideHalf (b - a) * heavisideZero (t - a) * heavisideZero (t - b) := by
  rcases le_or_gt t b with htb | htb
  · have htb' : t - b ≤ 0 := sub_nonpos.mpr htb
    simp [heavisideZero_nonpos htb']
  · have htb' : 0 < t - b := sub_pos.mpr htb
    rcases lt_or_ge b a with hba | hba
    · have hba' : b - a < 0 := sub_neg.mpr hba
      simp [heavisideHalf_neg hba']
    · have hta' : 0 < t - a := by linarith
      simp [heavisideZero_pos htb', heavisideZero_pos hta']

private lemma sum_star_v_mul_sum_v (dqd : DoubleQuantumDot) (e : Fin 2 → ℂ) (α : Fin 2) :
    (∑ m : Fin 2, star (dqd.v m α) * (∑ β : Fin 2, dqd.v m β * e β)) =
      2 * dqd.gamma α α * e α + 2 * dqd.gamma α (otherDot α) * e (otherDot α) := by
  simp only [gamma_eq, sum_fin2]
  fin_cases α <;> simp <;> ring

namespace DoubleQuantumDot

/-! ### Time-evolving two-body resonant state definitions -/

/-- Two-lead amplitude $g_{m_1 m_2}(x_1, x_2, t)$ of the time-evolving two-body resonant state for
$\eta \neq 0$:
$$g_{m_1 m_2}(x_1, x_2, t) = \mathrm{i}\sum_{Q, \alpha, s} (-1)^\alpha \mathrm{sgn}(Q)
v_{m_{Q_1}\alpha} y_{m_{Q_2}\alpha, s}
\e^{\mathrm{i} E_R^{(2)}(x_{Q_2} - t) - \mathrm{i} E_R^{(1)s}(x_{Q_2} - x_{Q_1})}
\tilde{\theta}(t - x_{Q_2}) \theta(x_{Q_2} - x_{Q_1}) \theta(x_{Q_1}).$$ -/
noncomputable def twoBodyResonantLead
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) : ℂ :=
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
    dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
      dqd.couplingY (m (Q 1)) α s *
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
        Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
      heavisideZero (t - x (Q 1)) * heavisideHalf (x (Q 1) - x (Q 0)) *
      heavisideHalf (x (Q 0))

/-- Mixed lead-dot amplitude $e_{m,\alpha}(x, t)$ of the time-evolving two-body resonant state for
$\eta \neq 0$:
$$e_{m,\alpha}(x, t) = (-1)^\alpha \sum_s y_{m\alpha, s}
\e^{\mathrm{i} E_R^{(2)}(x - t) - \mathrm{i} E_R^{(1)s} x}
\tilde{\theta}(t - x) \theta(x).$$ -/
noncomputable def twoBodyResonantLeadDot
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) : ℂ :=
  dotSign α *
    (∑ s : BranchSign, dqd.couplingY m α s *
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
        Complex.I * dqd.oneBodyResEnergy s * x)) *
    heavisideZero (t - x) * heavisideHalf x

/-- Double-occupancy amplitude $f_{\alpha\beta}(t) = f_{\alpha\beta, R}
\e^{-\mathrm{i} E_R^{(2)} t}$ of the time-evolving two-body resonant state. -/
noncomputable def twoBodyResonantDoubleOcc
    (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) : ℂ :=
  twoBodyStationaryResDoubleOcc α β * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)

/-- Time-evolving two-body resonant wavefunction $\Psi_R^{(2)}(t) =
(g_{m_1 m_2}(x_1, x_2, t), e_{m,\alpha}(x, t), f_{\alpha\beta}(t))$ for the initially doubly
occupied quantum-dot state. -/
noncomputable def twoBodyResonantWavefunction
    (dqd : DoubleQuantumDot) : TwoElectronWavefunction where
  lead := dqd.twoBodyResonantLead
  leadDot := dqd.twoBodyResonantLeadDot
  doubleOcc := dqd.twoBodyResonantDoubleOcc

@[simp, grind =]
theorem twoBodyResonantWavefunction_lead
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoBodyResonantWavefunction.lead m₁ m₂ x₁ x₂ t =
      dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t := rfl

@[simp, grind =]
theorem twoBodyResonantWavefunction_leadDot
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantWavefunction.leadDot m α x t =
      dqd.twoBodyResonantLeadDot m α x t := rfl

@[simp, grind =]
theorem twoBodyResonantWavefunction_doubleOcc
    (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) :
    dqd.twoBodyResonantWavefunction.doubleOcc α β t =
      dqd.twoBodyResonantDoubleOcc α β t := rfl

/-- Explicit defining formula for `twoBodyResonantLead`. -/
theorem twoBodyResonantLead_eq
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t =
      let m : Fin 2 → Fin 2 := ![m₁, m₂]
      let x : Fin 2 → ℝ := ![x₁, x₂]
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
          dqd.couplingY (m (Q 1)) α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
          heavisideZero (t - x (Q 1)) * heavisideHalf (x (Q 1) - x (Q 0)) *
          heavisideHalf (x (Q 0)) := rfl

/-- Explicit defining formula for `twoBodyResonantLeadDot`. -/
theorem twoBodyResonantLeadDot_eq
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDot m α x t =
      dotSign α *
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * x)) *
        heavisideZero (t - x) * heavisideHalf x := rfl

/-- Explicit defining formula for `twoBodyResonantDoubleOcc`. -/
theorem twoBodyResonantDoubleOcc_eq
    (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) :
    dqd.twoBodyResonantDoubleOcc α β t =
      twoBodyStationaryResDoubleOcc α β *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) := rfl

/-! ### Causal stationary resonant state decomposition and $U' = 0$ reduction -/

/-- Causal decomposition of the time-evolving two-lead resonant amplitude:
$$g_{m_1 m_2}(x_1, x_2, t) = g_{m_1 m_2, R}(x_1, x_2) \e^{-\mathrm{i} E_R^{(2)} t}
\tilde{\theta}(t - x_1) \tilde{\theta}(t - x_2).$$ -/
theorem twoBodyResonantLead_eq_stationary
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t =
      dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) *
        heavisideZero (t - x₁) * heavisideZero (t - x₂) := by
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  rw [twoBodyResonantLead_eq, twoBodyStationaryResLead_eq]
  set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
  set H : ℂ := (heavisideZero (t - x₁) : ℂ) * (heavisideZero (t - x₂) : ℂ)
  have hH_perm : ∀ Q : Equiv.Perm (Fin 2),
      (heavisideZero (t - x (Q 0)) : ℂ) * (heavisideZero (t - x (Q 1)) : ℂ) = H := by
    intro Q
    have h01 : Q 0 ≠ Q 1 := Q.injective.ne (by decide)
    rcases Fin.exists_fin_two.mp ⟨Q 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨Q 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · simp [H, x, h0, h1]
    · simp [H, x, h0, h1, mul_comm]
    · exact absurd (h0.trans h1.symm) h01
  have hstep : ∀ Q : Equiv.Perm (Fin 2),
      (heavisideZero (t - x (Q 1)) : ℂ) * (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ) =
        (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ) * H := by
    intro Q
    rw [← hH_perm Q, ← mul_assoc]
    have hs := congr_arg Complex.ofReal (step_causal_triangle_eq (x (Q 0)) (x (Q 1)) t)
    simpa [Complex.ofReal_mul] using hs
  have hexp : ∀ (Q : Equiv.Perm (Fin 2)) (s : BranchSign),
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) =
        Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
          (x (Q 1) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * x (Q 0)) * E := by
    intro Q s
    rw [← Complex.exp_add]
    congr 1
    have h2 := dqd.twoBodyResEnergy_eq_add_branch s
    linear_combination Complex.I * ((x (Q 1) : ℂ) - x (Q 0)) * h2
  calc
    Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
          dqd.couplingY (m (Q 1)) α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
          heavisideZero (t - x (Q 1)) * heavisideHalf (x (Q 1) - x (Q 0)) *
          heavisideHalf (x (Q 0))
      = Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          (dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
            dqd.couplingY (m (Q 1)) α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x (Q 1) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * x (Q 0)) *
            heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))) * (E * H) := by
        congr 1
        refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hexp Q s]
        have hs := hstep Q
        linear_combination
          (dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
            dqd.couplingY (m (Q 1)) α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x (Q 1) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * x (Q 0)) *
            E * (heavisideHalf (x (Q 0)) : ℂ)) * hs
    _ = (Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
            dqd.couplingY (m (Q 1)) α s *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              (x (Q 1) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * x (Q 0)) *
            heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))) *
          E * heavisideZero (t - x₁) * heavisideZero (t - x₂) := by
        simp_rw [← Finset.sum_mul, H]
        ring

/-- Causal decomposition of the time-evolving mixed lead-dot resonant amplitude:
$$e_{m,\alpha}(x, t) = e_{m,\alpha, R}(x) \e^{-\mathrm{i} E_R^{(2)} t} \tilde{\theta}(t - x).$$ -/
theorem twoBodyResonantLeadDot_eq_stationary
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDot m α x t =
      dqd.twoBodyStationaryResLeadDot m α x *
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) *
        heavisideZero (t - x) := by
  rw [twoBodyResonantLeadDot_eq, twoBodyStationaryResLeadDot_eq]
  have hexp : ∀ s : BranchSign,
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergy s * x) =
        Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x) *
          Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) := by
    intro s
    rw [← Complex.exp_add]
    congr 1
    have h2 := dqd.twoBodyResEnergy_eq_add_branch s
    linear_combination Complex.I * (x : ℂ) * h2
  simp_rw [hexp, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- Stationary factorization of the time-evolving double-occupancy amplitude:
$$f_{\alpha\beta}(t) = f_{\alpha\beta, R} \e^{-\mathrm{i} E_R^{(2)} t}.$$ -/
theorem twoBodyResonantDoubleOcc_eq_stationary
    (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) :
    dqd.twoBodyResonantDoubleOcc α β t =
      twoBodyStationaryResDoubleOcc α β * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) :=
  rfl

/-- Explicit expansion of $e_{m,\alpha}(x, t)$ at $U' = 0$ as a linear combination of products of
one-body resonant exponentials $\e^{\mathrm{i} E_R^{(1)\overline{s}}(x - t)}$ and
$\e^{-\mathrm{i} E_R^{(1)s} t}$. -/
theorem twoBodyResonantLeadDot_eq_exp_of_uPrime_eq_zero
    (dqd : DoubleQuantumDot) (hu : dqd.uPrime = 0) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDot m α x t =
      dotSign α *
        (dqd.couplingY m α .pos *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .neg * ((x : ℂ) - t)) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy .pos * t) +
          dqd.couplingY m α .neg *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy .pos * ((x : ℂ) - t)) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy .neg * t)) *
        heavisideZero (t - x) * heavisideHalf x := by
  dsimp only [twoBodyResonantLeadDot]
  rw [sum_branchSign]
  have h2 : dqd.twoBodyResEnergy =
      dqd.oneBodyResEnergy .pos + dqd.oneBodyResEnergy .neg := by
    rw [dqd.twoBodyResEnergy_eq_add, hu, Complex.ofReal_zero, add_zero]
  have hpos :
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergy .pos * x) =
        Complex.exp (Complex.I * dqd.oneBodyResEnergy .neg * ((x : ℂ) - t)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy .pos * t) := by
    rw [← Complex.exp_add, h2]
    congr 1
    ring
  have hneg :
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergy .neg * x) =
        Complex.exp (Complex.I * dqd.oneBodyResEnergy .pos * ((x : ℂ) - t)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy .neg * t) := by
    rw [← Complex.exp_add, h2]
    congr 1
    ring
  rw [hpos, hneg]
  ring

/-- Noninteracting ($U' = 0$) reduction of the time-evolving two-body lead-dot amplitude
$e_{m,\alpha}(x, t)$ to an antisymmetrized combination (Slater determinant) of the two
time-evolving one-body resonant states with resonance energies $E_R^{(1)+}$ and
$E_R^{(1)-}$:
$$e_{m,\alpha}(x, t) = g_m^{(1)}(x, t; \psi^{(0)}) e_\alpha^{(1)}(t; \psi^{(1)}) -
g_m^{(1)}(x, t; \psi^{(1)}) e_\alpha^{(1)}(t; \psi^{(0)}),$$
where $\psi^{(0)} = (1, 0)$ and $\psi^{(1)} = (0, 1)$. -/
private lemma stationary_slater_leadDot_coeff
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (m α : Fin 2) (s' s : BranchSign) :
    dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s α -
        dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s α =
      if s' = s.flip then dotSign α * dqd.couplingY m α s else 0 := by
  have hrel : ∀ (β : Fin 2) (r : BranchSign),
      dqd.couplingY m (otherDot β) r *
          (Complex.I * (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β))) =
        dqd.couplingY m β r * dqd.lambda β r := by
    intro β r
    have hc := dqd.couplingY_relation m β r hη
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      dqd.couplingY m (otherDot β) r *
          (Complex.I * (dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)))
        = -Complex.I * (-(dqd.vPrimeDot β - Complex.I * dqd.gamma β (otherDot β)) *
            dqd.couplingY m (otherDot β) r) := by ring
      _ = -Complex.I * (Complex.I * dqd.lambda β r * dqd.couplingY m β r) := by rw [hc]
      _ = -(Complex.I * Complex.I) * dqd.couplingY m β r * dqd.lambda β r := by ring
      _ = dqd.couplingY m β r * dqd.lambda β r := by rw [hI2]; ring
  have hinv : (1 / dqd.etaSigned s.flip) * dqd.etaSigned s.flip = 1 :=
    one_div_mul_cancel (dqd.etaSigned_ne_zero hη s.flip)
  have hbranch : ∀ β : Fin 2,
      (1 / dqd.etaSigned s.flip) * dqd.couplingY m β s'.flip *
          (dqd.lambda β s'.flip - dqd.lambda β s.flip) =
        if s' = s.flip then -dqd.couplingY m β s else 0 := by
    intro β
    cases s' <;> cases s <;> simp only [BranchSign.flip_pos, BranchSign.flip_neg,
      reduceCtorEq, ↓reduceIte, sub_self, mul_zero]
    · have hsub : dqd.lambda β .neg - dqd.lambda β .pos = dqd.etaSigned .neg :=
        dqd.lambda_sub_flip β .neg
      have hinv' : (1 / dqd.etaSigned .pos) * dqd.etaSigned .pos = 1 :=
        one_div_mul_cancel (dqd.etaSigned_ne_zero hη .pos)
      rw [hsub, etaSigned_neg, etaSigned_pos] at *
      linear_combination -dqd.couplingY m β .neg * hinv'
    · have hsub : dqd.lambda β .pos - dqd.lambda β .neg = dqd.etaSigned .pos :=
        dqd.lambda_sub_flip β .pos
      have hinv' : (1 / dqd.etaSigned .neg) * dqd.etaSigned .neg = 1 :=
        one_div_mul_cancel (dqd.etaSigned_ne_zero hη .neg)
      rw [hsub, etaSigned_pos, etaSigned_neg] at *
      linear_combination -dqd.couplingY m β .pos * hinv'
  induction α using Fin.cases with
  | zero =>
    have hcalc :
        dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s 0 -
            dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s 0 =
          (1 / dqd.etaSigned s.flip) * dqd.couplingY m 0 s'.flip *
            (dqd.lambda 0 s'.flip - dqd.lambda 0 s.flip) := by
      calc
        dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s 0 -
            dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s 0
          = (1 / dqd.etaSigned s.flip) *
              (dqd.couplingY m (otherDot 0) s'.flip *
                  (Complex.I * (dqd.vPrimeDot 0 - Complex.I * dqd.gamma 0 (otherDot 0))) -
                dqd.couplingY m 0 s'.flip * dqd.lambda 0 s.flip) := by
            simp only [oneBodyStationaryResDot_eq, otherDot_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
            ring
        _ = (1 / dqd.etaSigned s.flip) * dqd.couplingY m 0 s'.flip *
              (dqd.lambda 0 s'.flip - dqd.lambda 0 s.flip) := by
            rw [hrel 0 s'.flip]
            ring
    rw [hcalc, hbranch 0]
    split_ifs <;> simp [dotSign_zero]
  | succ i =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
    rw [h1]
    have hcalc :
        dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s 1 -
            dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s 1 =
          -((1 / dqd.etaSigned s.flip) * dqd.couplingY m 1 s'.flip *
            (dqd.lambda 1 s'.flip - dqd.lambda 1 s.flip)) := by
      calc
        dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s 1 -
            dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s 1
          = (1 / dqd.etaSigned s.flip) *
              (dqd.couplingY m 1 s'.flip * dqd.lambda 1 s.flip -
                dqd.couplingY m (otherDot 1) s'.flip *
                  (Complex.I * (dqd.vPrimeDot 1 - Complex.I * dqd.gamma 1 (otherDot 1)))) := by
            simp only [oneBodyStationaryResDot_eq, otherDot_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
            ring
        _ = -((1 / dqd.etaSigned s.flip) * dqd.couplingY m 1 s'.flip *
              (dqd.lambda 1 s'.flip - dqd.lambda 1 s.flip)) := by
            rw [hrel 1 s'.flip]
            ring
    rw [hcalc, hbranch 1]
    split_ifs <;> simp [dotSign_one]

/-- Noninteracting ($U' = 0$) reduction of the time-evolving two-body lead-dot amplitude
$e_{m,\alpha}(x, t)$ to an antisymmetrized combination (Slater determinant) of the two
time-evolving one-body resonant states with resonance energies $E_R^{(1)+}$ and
$E_R^{(1)-}$:
$$e_{m,\alpha}(x, t) = g_m^{(1)}(x, t; \psi^{(0)}) e_\alpha^{(1)}(t; \psi^{(1)}) -
g_m^{(1)}(x, t; \psi^{(1)}) e_\alpha^{(1)}(t; \psi^{(0)}),$$
where $\psi^{(0)} = (1, 0)$ and $\psi^{(1)} = (0, 1)$. -/
theorem twoBodyResonantLeadDot_of_uPrime_eq_zero
    (dqd : DoubleQuantumDot) (hu : dqd.uPrime = 0) (hη : dqd.eta ≠ 0)
    (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDot m α x t =
      dqd.oneBodyResonantLead ![1, 0] m x t * dqd.oneBodyResonantDot ![0, 1] α t -
        dqd.oneBodyResonantLead ![0, 1] m x t * dqd.oneBodyResonantDot ![1, 0] α t := by
  set E : BranchSign → ℂ := fun s' ↦
    Complex.exp (Complex.I * dqd.oneBodyResEnergy s' * ((x : ℂ) - t))
  set T : BranchSign → ℂ := fun s ↦ Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t)
  set H : ℂ := (heavisideZero (t - x) : ℂ) * (heavisideHalf x : ℂ)
  have hL : ∀ (ψ : Fin 2 → ℂ) (s' : BranchSign),
      dqd.oneBodyStationaryResLead ψ s' m x * T s' =
        (∑ β : Fin 2, ψ (otherDot β) * dqd.couplingY m β s'.flip) * E s' *
          heavisideHalf x := by
    intro ψ s'
    rw [oneBodyStationaryResLead_eq]
    dsimp only [E, T]
    rw [mul_right_comm _ (heavisideHalf x : ℂ) _, mul_assoc _ (Complex.exp _) (Complex.exp _),
      ← Complex.exp_add]
    congr 1
    congr 1
    congr 1
    ring
  have hL10 : dqd.oneBodyResonantLead ![1, 0] m x t =
      (∑ s' : BranchSign, dqd.couplingY m 1 s'.flip * E s') * H := by
    rw [dqd.oneBodyResonantLead_eq_sum_stationary]
    rw [sum_branchSign, hL ![1, 0] .pos, hL ![1, 0] .neg, sum_branchSign]
    simp only [sum_fin2, otherDot_zero, otherDot_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, zero_add]
    dsimp only [H]
    ring
  have hL01 : dqd.oneBodyResonantLead ![0, 1] m x t =
      (∑ s' : BranchSign, dqd.couplingY m 0 s'.flip * E s') * H := by
    rw [dqd.oneBodyResonantLead_eq_sum_stationary]
    rw [sum_branchSign, hL ![0, 1] .pos, hL ![0, 1] .neg, sum_branchSign]
    simp only [sum_fin2, otherDot_zero, otherDot_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, zero_mul, add_zero]
    dsimp only [H]
    ring
  have hprod :
      (∑ s' : BranchSign, dqd.couplingY m 1 s'.flip * E s') * H *
          (∑ s : BranchSign, dqd.oneBodyStationaryResDot ![0, 1] s α * T s) -
        (∑ s' : BranchSign, dqd.couplingY m 0 s'.flip * E s') * H *
          (∑ s : BranchSign, dqd.oneBodyStationaryResDot ![1, 0] s α * T s) =
      H * ∑ s' : BranchSign, ∑ s : BranchSign,
        (dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s α -
          dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s α) *
          (E s' * T s) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hrew :
      (∑ s' : BranchSign, ∑ s : BranchSign,
        (dqd.couplingY m 1 s'.flip * dqd.oneBodyStationaryResDot ![0, 1] s α -
          dqd.couplingY m 0 s'.flip * dqd.oneBodyStationaryResDot ![1, 0] s α) *
          (E s' * T s)) =
      dotSign α *
        (dqd.couplingY m α .pos * E .neg * T .pos +
          dqd.couplingY m α .neg * E .pos * T .neg) := by
    simp_rw [stationary_slater_leadDot_coeff dqd hη m α, sum_branchSign]
    simp only [BranchSign.flip_pos, BranchSign.flip_neg, reduceCtorEq, ↓reduceIte, zero_mul,
      add_zero, zero_add]
    ring
  rw [dqd.twoBodyResonantLeadDot_eq_exp_of_uPrime_eq_zero hu m α x t, hL10, hL01,
    dqd.oneBodyResonantDot_eq_sum_stationary, dqd.oneBodyResonantDot_eq_sum_stationary]
  change dotSign α *
      (dqd.couplingY m α .pos * E .neg * T .pos +
        dqd.couplingY m α .neg * E .pos * T .neg) *
      (heavisideZero (t - x) : ℂ) * (heavisideHalf x : ℂ) =
    (∑ s' : BranchSign, dqd.couplingY m 1 s'.flip * E s') * H *
        (∑ s : BranchSign, dqd.oneBodyStationaryResDot ![0, 1] s α * T s) -
      (∑ s' : BranchSign, dqd.couplingY m 0 s'.flip * E s') * H *
        (∑ s : BranchSign, dqd.oneBodyStationaryResDot ![1, 0] s α * T s)
  rw [hprod, hrew]
  dsimp only [H]
  ring

/-! ### Proposition 4.2 verification: antisymmetry, initial condition, and Schrödinger system -/

/-- Fermionic antisymmetry $g_{m_1 m_2}(x_1, x_2, t) = -g_{m_2 m_1}(x_2, x_1, t)$ and
$f_{\alpha\beta}(t) = -f_{\beta\alpha}(t)$ of the time-evolving two-body resonant wavefunction. -/
theorem twoBodyResonantWavefunction_antisymm (dqd : DoubleQuantumDot) :
    dqd.twoBodyResonantWavefunction.IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp only [twoBodyResonantWavefunction_lead, twoBodyResonantLead_eq_stationary]
    rw [dqd.twoBodyStationaryResLead_antisymm m₁ m₂ x₁ x₂]
    ring
  · simp only [twoBodyResonantWavefunction_doubleOcc, twoBodyResonantDoubleOcc]
    rw [twoBodyStationaryResDoubleOcc_antisymm α β]
    ring

/-- Localized double-occupancy initial conditions at $t = 0$:
$g_{m_1 m_2}(x_1, x_2, 0) = 0$, $e_{m,\alpha}(x, 0) = 0$, and
$f_{\alpha\overline{\alpha}}(0) = (-1)^{\overline{\alpha}}$. -/
theorem twoBodyResonantWavefunction_initial (dqd : DoubleQuantumDot) :
    (∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ, dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ 0 = 0) ∧
    (∀ m α : Fin 2, ∀ x : ℝ, dqd.twoBodyResonantLeadDot m α x 0 = 0) ∧
    (∀ α : Fin 2, dqd.twoBodyResonantDoubleOcc α (otherDot α) 0 = dotSign (otherDot α)) := by
  refine ⟨fun m₁ m₂ x₁ x₂ ↦ ?_, fun m α x ↦ ?_, fun α ↦ ?_⟩
  · rw [dqd.twoBodyResonantLead_eq_stationary]
    rcases lt_or_ge x₁ 0 with hx₁ | hx₁
    · rw [dqd.twoBodyStationaryResLead_siegert m₁ m₂ (Or.inl hx₁)]
      simp
    · have h0x₁ : 0 - x₁ ≤ 0 := by linarith
      rw [heavisideZero_nonpos h0x₁]
      simp
  · rw [dqd.twoBodyResonantLeadDot_eq_stationary]
    rcases lt_or_ge x 0 with hx | hx
    · rw [dqd.twoBodyStationaryResLeadDot_siegert m α hx]
      simp
    · have h0x : 0 - x ≤ 0 := by linarith
      rw [heavisideZero_nonpos h0x]
      simp
  · simp [twoBodyResonantDoubleOcc]

private lemma twoBodyResonantLead_matching_second
    (dqd : DoubleQuantumDot) {t x : ℝ} (ht : 0 < t) (hx0 : x ≠ 0) (m₁ m₂ : Fin 2) :
    ∃ g2Plus g2Minus : ℂ,
      Filter.Tendsto (fun y ↦ dqd.twoBodyResonantLead m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
      Filter.Tendsto (fun y ↦ dqd.twoBodyResonantLead m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
      g2Plus - g2Minus +
        Complex.I * ∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyResonantLeadDot m₁ α x t = 0 ∧
      dqd.twoBodyResonantLead m₁ m₂ x 0 t = (1 / 2 : ℂ) * (g2Plus + g2Minus) := by
  obtain ⟨gp, gm, hgp, hgm, hj, hmid⟩ := dqd.twoBodyStationaryResLead_matching m₁ m₂ hx0
  set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
  set H : ℂ := (heavisideZero (t - x) : ℂ)
  refine ⟨gp * E * H, gm * E * H, ?_, ?_, ?_, ?_⟩
  · have hlim : Filter.Tendsto
        (fun y ↦ dqd.twoBodyStationaryResLead m₁ m₂ x y * E * H * (heavisideZero (t - y) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (gp * E * H * 1)) := by
      have hstep : Filter.Tendsto (fun y : ℝ ↦ (heavisideZero (t - y) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        have hmem : Set.Iio t ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds ht
        filter_upwards [nhdsWithin_le_nhds hmem] with y hy
        have hty : 0 < t - y := sub_pos.mpr hy
        simp [heavisideZero_pos hty]
      exact (((hgp.mul_const E).mul_const H).mul hstep)
    rw [mul_one] at hlim
    refine hlim.congr' (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [dqd.twoBodyResonantLead_eq_stationary]
  · have hlim : Filter.Tendsto
        (fun y ↦ dqd.twoBodyStationaryResLead m₁ m₂ x y * E * H * (heavisideZero (t - y) : ℂ))
        (nhdsWithin 0 (Set.Iio 0)) (nhds (gm * E * H * 1)) := by
      have hstep : Filter.Tendsto (fun y : ℝ ↦ (heavisideZero (t - y) : ℂ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        have hmem : Set.Iio t ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds ht
        filter_upwards [nhdsWithin_le_nhds hmem] with y hy
        have hty : 0 < t - y := sub_pos.mpr hy
        simp [heavisideZero_pos hty]
      exact (((hgm.mul_const E).mul_const H).mul hstep)
    rw [mul_one] at hlim
    refine hlim.congr' (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [dqd.twoBodyResonantLead_eq_stationary]
  · have hsum :
        (∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyResonantLeadDot m₁ α x t) =
          (∑ α : Fin 2, dqd.v m₂ α * dqd.twoBodyStationaryResLeadDot m₁ α x) * (E * H) := by
      simp_rw [dqd.twoBodyResonantLeadDot_eq_stationary, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [E, H]
      ring
    rw [hsum]
    linear_combination (E * H) * hj
  · rw [dqd.twoBodyResonantLead_eq_stationary]
    have ht0 : 0 < t - 0 := by linarith
    simp only [heavisideZero_pos ht0, Complex.ofReal_one, mul_one, hmid]
    dsimp only [E, H]
    ring

/-- For $\eta \neq 0$, `dqd.twoBodyResonantWavefunction` is an exact solution of the two-electron
time-dependent Schrödinger equations. -/
theorem twoBodyResonantWavefunction_isSol
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) :
    IsTwoElectronSchrodingerSol dqd dqd.twoBodyResonantWavefunction where
  antisymm := dqd.twoBodyResonantWavefunction_antisymm
  lead_pde t _ m₁ m₂ x₁ x₂ hx10 hx20 hx12 hx1t hx2t := by
    obtain ⟨dg1, dg2, hdg1, hdg2, hpde⟩ :=
      dqd.twoBodyStationaryResLead_pde m₁ m₂ hx10 hx20 hx12
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set H₁ : ℂ := (heavisideZero (t - x₁) : ℂ)
    set H₂ : ℂ := (heavisideZero (t - x₂) : ℂ)
    set gR : ℂ := dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂
    refine ⟨dg1 * (E * H₁ * H₂), dg2 * (E * H₁ * H₂),
      -Complex.I * dqd.twoBodyResEnergy * gR * (E * H₁ * H₂), ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt
          (fun y₁ ↦ dqd.twoBodyStationaryResLead m₁ m₂ y₁ x₂ * (E * H₁ * H₂))
          (dg1 * (E * H₁ * H₂)) x₁ := hdg1.mul_const (E * H₁ * H₂)
      refine h1.congr_of_eventuallyEq ?_
      have htx1 : t - x₁ ≠ 0 := sub_ne_zero.mpr hx1t.symm
      filter_upwards [eventuallyEq_heavisideZero_const_sub htx1] with y₁ hy₁
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLead_eq_stationary]
      have hy₁C : (heavisideZero (t - y₁) : ℂ) = H₁ := by
        simp [H₁, hy₁]
      rw [hy₁C]
      dsimp only [E, H₂]
      ring
    · have h2 : HasDerivAt
          (fun y₂ ↦ dqd.twoBodyStationaryResLead m₁ m₂ x₁ y₂ * (E * H₁ * H₂))
          (dg2 * (E * H₁ * H₂)) x₂ := hdg2.mul_const (E * H₁ * H₂)
      refine h2.congr_of_eventuallyEq ?_
      have htx2 : t - x₂ ≠ 0 := sub_ne_zero.mpr hx2t.symm
      filter_upwards [eventuallyEq_heavisideZero_const_sub htx2] with y₂ hy₂
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLead_eq_stationary]
      have hy₂C : (heavisideZero (t - y₂) : ℂ) = H₂ := by
        simp [H₂, hy₂]
      rw [hy₂C]
      dsimp only [E, H₁]
      ring
    · have h3 : HasDerivAt
          (fun τ : ℝ ↦
            (gR * H₁ * H₂) * Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * τ))
          ((gR * H₁ * H₂) * (-(Complex.I * dqd.twoBodyResEnergy) *
            Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * t))) t :=
        (hasDerivAt_cexp_neg_mul (Complex.I * dqd.twoBodyResEnergy) t).const_mul (gR * H₁ * H₂)
      have h3' : HasDerivAt
          (fun τ : ℝ ↦
            (gR * H₁ * H₂) * Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * τ))
          (-Complex.I * dqd.twoBodyResEnergy * gR * (E * H₁ * H₂)) t := by
        convert h3 using 1
        dsimp only [E]
        rw [neg_mul]
        ring
      refine h3'.congr_of_eventuallyEq ?_
      have htx1 : t - x₁ ≠ 0 := sub_ne_zero.mpr hx1t.symm
      have htx2 : t - x₂ ≠ 0 := sub_ne_zero.mpr hx2t.symm
      filter_upwards [eventuallyEq_heavisideZero_sub_const htx1,
        eventuallyEq_heavisideZero_sub_const htx2] with τ hτ1 hτ2
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLead_eq_stationary]
      have hτ1C : (heavisideZero (τ - x₁) : ℂ) = H₁ := by simp [H₁, hτ1]
      have hτ2C : (heavisideZero (τ - x₂) : ℂ) = H₂ := by simp [H₂, hτ2]
      rw [hτ1C, hτ2C]
      dsimp only [gR]
      rw [neg_mul]
      ring
    · rw [one_div_I_eq_neg_I]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hleft :
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * gR * (E * H₁ * H₂)) =
            dqd.twoBodyResEnergy * gR * (E * H₁ * H₂) := by
        calc
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * gR * (E * H₁ * H₂))
            = -(Complex.I * Complex.I) * (dqd.twoBodyResEnergy * gR * (E * H₁ * H₂)) := by ring
          _ = dqd.twoBodyResEnergy * gR * (E * H₁ * H₂) := by rw [hI2]; ring
      rw [hleft]
      linear_combination (E * H₁ * H₂) * hpde
  lead_characteristic m₁ m₂ x₁ x₂ _ _ t _ a hx1a hx2a _ := by
    simp only [twoBodyResonantWavefunction_lead, twoBodyResonantLead]
    congr 1
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    have hq0 : (![x₁ + a, x₂ + a] (Q 0)) = (![x₁, x₂] (Q 0)) + a := by
      fin_cases Q <;> rfl
    have hq1 : (![x₁ + a, x₂ + a] (Q 1)) = (![x₁, x₂] (Q 1)) + a := by
      fin_cases Q <;> rfl
    have hmul : 0 < (![x₁, x₂] (Q 0)) * ((![x₁, x₂] (Q 0)) + a) := by
      fin_cases Q
      · exact hx1a
      · exact hx2a
    rw [hq0, hq1, heavisideHalf_add_of_mul_pos hmul]
    have hexp1 : ((![x₁, x₂] (Q 1) + a : ℝ) : ℂ) - ((t + a : ℝ) : ℂ) =
        ((![x₁, x₂] (Q 1) : ℂ) - t) := by
      push_cast; ring
    have hexp2 : ((![x₁, x₂] (Q 1) + a : ℝ) : ℂ) - ((![x₁, x₂] (Q 0) + a : ℝ) : ℂ) =
        ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0)) := by
      push_cast; ring
    have hs1 : (t + a) - (![x₁, x₂] (Q 1) + a) = t - ![x₁, x₂] (Q 1) := by ring
    have hs2 : (![x₁, x₂] (Q 1) + a) - (![x₁, x₂] (Q 0) + a) =
        ![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0) := by ring
    rw [hexp1, hexp2, hs1, hs2]
  lead_matching t ht x hx0 _ m₁ m₂ := by
    refine ⟨twoBodyResonantLead_matching_second dqd ht hx0 m₁ m₂, ?_⟩
    exact lead_matching_first_of_second dqd.twoBodyResonantWavefunction_antisymm
      (twoBodyResonantLead_matching_second dqd ht hx0 m₂ m₁)
  leadDot_pde t ht x hx0 hxt m α := by
    obtain ⟨de, gMinus, hde, hgMinus, hode⟩ := dqd.twoBodyStationaryResLeadDot_ode hη m α hx0
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set H : ℂ := (heavisideZero (t - x) : ℂ)
    set eR : Fin 2 → ℂ := fun γ ↦ dqd.twoBodyStationaryResLeadDot m γ x
    refine ⟨de * (E * H), -Complex.I * dqd.twoBodyResEnergy * eR α * (E * H), ?_, ?_, ?_⟩
    · have h1 : HasDerivAt
          (fun y ↦ dqd.twoBodyStationaryResLeadDot m α y * (E * H))
          (de * (E * H)) x := hde.mul_const (E * H)
      refine h1.congr_of_eventuallyEq ?_
      have htx : t - x ≠ 0 := sub_ne_zero.mpr hxt.symm
      filter_upwards [eventuallyEq_heavisideZero_const_sub htx] with y hy
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary]
      have hyC : (heavisideZero (t - y) : ℂ) = H := by simp [H, hy]
      rw [hyC]
      dsimp only [E]
      ring
    · have h2 : HasDerivAt
          (fun τ : ℝ ↦
            (eR α * H) * Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * τ))
          ((eR α * H) * (-(Complex.I * dqd.twoBodyResEnergy) *
            Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * t))) t :=
        (hasDerivAt_cexp_neg_mul (Complex.I * dqd.twoBodyResEnergy) t).const_mul (eR α * H)
      have h2' : HasDerivAt
          (fun τ : ℝ ↦
            (eR α * H) * Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * τ))
          (-Complex.I * dqd.twoBodyResEnergy * eR α * (E * H)) t := by
        convert h2 using 1
        dsimp only [E]
        rw [neg_mul]
        ring
      refine h2'.congr_of_eventuallyEq ?_
      have htx : t - x ≠ 0 := sub_ne_zero.mpr hxt.symm
      filter_upwards [eventuallyEq_heavisideZero_sub_const htx] with τ hτ
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary]
      have hτC : (heavisideZero (τ - x) : ℂ) = H := by simp [H, hτ]
      rw [hτC]
      dsimp only [eR]
      rw [neg_mul]
      ring
    · have hbdy : ∀ n : Fin 2,
          dqd.twoBodyResonantLead m n x 0 t =
            (gMinus n - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * eR β) * (E * H) := by
        intro n
        obtain ⟨gp, gm, _, hgm, hj, hmid⟩ := dqd.twoBodyStationaryResLead_matching m n hx0
        have hne : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Iio 0)) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
        have hgm_eq : gm = gMinus n := tendsto_nhds_unique hgm (hgMinus n)
        rw [hgm_eq] at hj hmid
        have hgp_eq : gp = gMinus n - Complex.I * ∑ β : Fin 2, dqd.v n β * eR β := by
          linear_combination hj
        rw [dqd.twoBodyResonantLead_eq_stationary]
        have ht0 : 0 < t - 0 := by linarith
        simp only [heavisideZero_pos ht0, Complex.ofReal_one, mul_one, hmid, hgp_eq]
        dsimp only [E, H]
        ring
      have hterm : ∀ n : Fin 2,
          star (dqd.v n α) *
              ((gMinus n - (1 / 2 : ℂ) * Complex.I * ∑ β : Fin 2, dqd.v n β * eR β) * (E * H)) =
            (star (dqd.v n α) * gMinus n -
              (1 / 2 : ℂ) * Complex.I *
                (star (dqd.v n α) * ∑ β : Fin 2, dqd.v n β * eR β)) * (E * H) :=
        fun n ↦ by ring
      have hsum :
          (∑ n : Fin 2, star (dqd.v n α) * dqd.twoBodyResonantLead m n x 0 t) =
            ((∑ n : Fin 2, star (dqd.v n α) * gMinus n) -
              Complex.I * dqd.gamma α α * eR α -
              Complex.I * dqd.gamma α (otherDot α) * eR (otherDot α)) * (E * H) := by
        calc
          (∑ n : Fin 2, star (dqd.v n α) * dqd.twoBodyResonantLead m n x 0 t)
            = ∑ n : Fin 2,
                (star (dqd.v n α) * gMinus n -
                  (1 / 2 : ℂ) * Complex.I *
                    (star (dqd.v n α) * ∑ β : Fin 2, dqd.v n β * eR β)) * (E * H) := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [hbdy n, hterm n]
          _ = ((∑ n : Fin 2, star (dqd.v n α) * gMinus n) -
                (1 / 2 : ℂ) * Complex.I *
                  ∑ n : Fin 2, star (dqd.v n α) * (∑ β : Fin 2, dqd.v n β * eR β)) *
                (E * H) := by
              simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = ((∑ n : Fin 2, star (dqd.v n α) * gMinus n) -
                (1 / 2 : ℂ) * Complex.I *
                  (2 * dqd.gamma α α * eR α +
                    2 * dqd.gamma α (otherDot α) * eR (otherDot α))) * (E * H) := by
              rw [sum_star_v_mul_sum_v dqd eR α]
          _ = ((∑ n : Fin 2, star (dqd.v n α) * gMinus n) -
                Complex.I * dqd.gamma α α * eR α -
                Complex.I * dqd.gamma α (otherDot α) * eR (otherDot α)) * (E * H) := by
              ring
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary, dqd.twoBodyResonantLeadDot_eq_stationary,
        hsum, one_div_I_eq_neg_I]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hleft :
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * eR α * (E * H)) =
            dqd.twoBodyResEnergy * eR α * (E * H) := by
        calc
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * eR α * (E * H))
            = -(Complex.I * Complex.I) * (dqd.twoBodyResEnergy * eR α * (E * H)) := by ring
          _ = dqd.twoBodyResEnergy * eR α * (E * H) := by rw [hI2]; ring
      rw [hleft]
      change dqd.twoBodyResEnergy * eR α * (E * H) =
        -Complex.I * (de * (E * H)) +
          (dqd.epsD α : ℂ) * (eR α * E * H) +
          ((∑ n : Fin 2, star (dqd.v n α) * gMinus n) -
            Complex.I * dqd.gamma α α * eR α -
            Complex.I * dqd.gamma α (otherDot α) * eR (otherDot α)) * (E * H) +
          dqd.vPrimeDot α * (eR (otherDot α) * E * H)
      linear_combination (E * H) * hode
  leadDot_matching t ht m α := by
    obtain ⟨ep, em, hep, hem, hj, hmid⟩ := dqd.twoBodyStationaryResLeadDot_matching hη m α
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    refine ⟨ep * E, em * E, ?_, ?_, ?_, ?_⟩
    · have hlim : Filter.Tendsto
          (fun x ↦ dqd.twoBodyStationaryResLeadDot m α x * E * (heavisideZero (t - x) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ep * E * 1)) := by
        have hstep : Filter.Tendsto (fun x : ℝ ↦ (heavisideZero (t - x) : ℂ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          refine tendsto_const_nhds.congr' ?_
          have hmem : Set.Iio t ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds ht
          filter_upwards [nhdsWithin_le_nhds hmem] with x hx
          have htx : 0 < t - x := sub_pos.mpr hx
          simp [heavisideZero_pos htx]
        exact ((hep.mul_const E).mul hstep)
      rw [mul_one] at hlim
      refine hlim.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary]
    · have hlim : Filter.Tendsto
          (fun x ↦ dqd.twoBodyStationaryResLeadDot m α x * E * (heavisideZero (t - x) : ℂ))
          (nhdsWithin 0 (Set.Iio 0)) (nhds (em * E * 1)) := by
        have hstep : Filter.Tendsto (fun x : ℝ ↦ (heavisideZero (t - x) : ℂ))
            (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
          refine tendsto_const_nhds.congr' ?_
          have hmem : Set.Iio t ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds ht
          filter_upwards [nhdsWithin_le_nhds hmem] with x hx
          have htx : 0 < t - x := sub_pos.mpr hx
          simp [heavisideZero_pos htx]
        exact ((hem.mul_const E).mul hstep)
      rw [mul_one] at hlim
      refine hlim.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary]
    · dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantDoubleOcc_eq_stationary]
      linear_combination E * hj
    · dsimp only [twoBodyResonantWavefunction]
      rw [dqd.twoBodyResonantLeadDot_eq_stationary]
      have ht0 : 0 < t - 0 := by linarith
      simp only [heavisideZero_pos ht0, Complex.ofReal_one, mul_one, hmid]
      ring
  doubleOcc_ode t ht α := by
    set E : ℂ := Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t)
    set f0 : ℂ := twoBodyStationaryResDoubleOcc α (otherDot α)
    refine ⟨-Complex.I * dqd.twoBodyResEnergy * (f0 * E), ?_, ?_⟩
    · have h1 : HasDerivAt
          (fun τ : ℝ ↦ f0 * Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * τ))
          (f0 * (-(Complex.I * dqd.twoBodyResEnergy) *
            Complex.exp (-(Complex.I * dqd.twoBodyResEnergy) * t))) t :=
        (hasDerivAt_cexp_neg_mul (Complex.I * dqd.twoBodyResEnergy) t).const_mul f0
      have h1' : HasDerivAt
          (fun τ : ℝ ↦ f0 * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * τ))
          (-Complex.I * dqd.twoBodyResEnergy * (f0 * E)) t := by
        convert h1 using 1
        · ext τ
          rw [neg_mul]
        · dsimp only [E]
          rw [neg_mul]
          ring
      exact h1'
    · have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hleft :
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * (f0 * E)) =
            dqd.twoBodyResEnergy * (f0 * E) := by
        calc
          Complex.I * (-Complex.I * dqd.twoBodyResEnergy * (f0 * E))
            = -(Complex.I * Complex.I) * (dqd.twoBodyResEnergy * (f0 * E)) := by ring
          _ = dqd.twoBodyResEnergy * (f0 * E) := by rw [hI2]; ring
      have hlead0 : ∀ m γ : Fin 2,
          dqd.twoBodyResonantLeadDot m γ 0 t =
            (1 / 2 : ℂ) * Complex.I * dqd.v m (otherDot γ) *
              twoBodyStationaryResDoubleOcc γ (otherDot γ) * E := by
        intro m γ
        rw [dqd.twoBodyResonantLeadDot_eq_stationary]
        have ht0 : 0 < t - 0 := by linarith
        simp only [heavisideZero_pos ht0, Complex.ofReal_one, mul_one]
        simp only [twoBodyStationaryResLeadDot_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          mul_one, heavisideHalf_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
        rw [dqd.sum_couplingY m γ hη, twoBodyStationaryResDoubleOcc_otherDot, dotSign_otherDot]
        dsimp only [E]
        rw [neg_mul]
        norm_cast
        ring
      have hanti : twoBodyStationaryResDoubleOcc (otherDot α) α = -f0 :=
        twoBodyStationaryResDoubleOcc_antisymm (otherDot α) α
      have hsum :
          (∑ m : Fin 2,
            (star (dqd.v m α) * dqd.twoBodyResonantLeadDot m (otherDot α) 0 t -
              star (dqd.v m (otherDot α)) * dqd.twoBodyResonantLeadDot m α 0 t)) =
            -2 * Complex.I * (dqd.gammaBar : ℂ) * (f0 * E) := by
        calc
          (∑ m : Fin 2,
            (star (dqd.v m α) * dqd.twoBodyResonantLeadDot m (otherDot α) 0 t -
              star (dqd.v m (otherDot α)) * dqd.twoBodyResonantLeadDot m α 0 t))
            = ∑ m : Fin 2,
                (-(1 / 2 : ℂ) * Complex.I *
                  (star (dqd.v m α) * dqd.v m α +
                    star (dqd.v m (otherDot α)) * dqd.v m (otherDot α)) * (f0 * E)) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hlead0 m (otherDot α), hlead0 m α, otherDot_otherDot, hanti]
              ring
          _ = -(1 / 2 : ℂ) * Complex.I *
                (∑ m : Fin 2, (star (dqd.v m α) * dqd.v m α +
                  star (dqd.v m (otherDot α)) * dqd.v m (otherDot α))) * (f0 * E) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = -(1 / 2 : ℂ) * Complex.I * (4 * (dqd.gammaBar : ℂ)) * (f0 * E) := by
              rw [dqd.gammaBar_eq_alpha α]
              simp only [gamma_eq, sum_fin2]
              induction α using Fin.cases with
              | zero => simp only [otherDot_zero]; ring
              | succ i =>
                have hi : i = 0 := Subsingleton.elim i 0
                subst hi
                have h1 : (Fin.succ 0 : Fin 2) = 1 := rfl
                rw [h1]
                simp only [otherDot_one]
                ring
          _ = -2 * Complex.I * (dqd.gammaBar : ℂ) * (f0 * E) := by ring
      dsimp only [twoBodyResonantWavefunction]
      rw [hleft, hsum]
      change dqd.twoBodyResEnergy * (f0 * E) =
        (2 * (dqd.epsBar : ℂ) + (dqd.uPrime : ℂ)) * (f0 * E) +
          -2 * Complex.I * (dqd.gammaBar : ℂ) * (f0 * E)
      rw [twoBodyResEnergy_eq]
      ring

/-! ### Causal compact support, $L^2$-normalizability, and probability conservation -/

/-- Causal compact support of the two-lead amplitude $g_{m_1 m_2}(\cdot, \cdot, t)$: because
$\theta(x) = 0$ for $x < 0$ and $\tilde{\theta}(t - x) = 0$ for $x \ge t$,
$g_{m_1 m_2}(x_1, x_2, t) = 0$ whenever $x_1 \notin [0, t)$ or $x_2 \notin [0, t)$. -/
theorem twoBodyResonantLead_eq_zero_of_notMem_Ico
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x₁ x₂ t : ℝ}
    (hx : x₁ ∉ Set.Ico 0 t ∨ x₂ ∉ Set.Ico 0 t) :
    dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t = 0 := by
  rw [dqd.twoBodyResonantLead_eq_stationary]
  rcases hx with hx₁ | hx₂
  · rcases lt_or_ge x₁ 0 with hlt | hge
    · rw [dqd.twoBodyStationaryResLead_siegert m₁ m₂ (Or.inl hlt)]
      simp
    · have htx : t - x₁ ≤ 0 := by
        by_contra h
        exact hx₁ ⟨hge, by linarith⟩
      rw [heavisideZero_nonpos htx]
      simp
  · rcases lt_or_ge x₂ 0 with hlt | hge
    · rw [dqd.twoBodyStationaryResLead_siegert m₁ m₂ (Or.inr hlt)]
      simp
    · have htx : t - x₂ ≤ 0 := by
        by_contra h
        exact hx₂ ⟨hge, by linarith⟩
      rw [heavisideZero_nonpos htx]
      simp

/-- Causal compact support of the mixed lead-dot amplitude $e_{m,\alpha}(\cdot, t)$:
$e_{m,\alpha}(x, t) = 0$ whenever $x \notin [0, t)$. -/
theorem twoBodyResonantLeadDot_eq_zero_of_notMem_Ico
    (dqd : DoubleQuantumDot) (m α : Fin 2) {x t : ℝ} (hx : x ∉ Set.Ico 0 t) :
    dqd.twoBodyResonantLeadDot m α x t = 0 := by
  rw [dqd.twoBodyResonantLeadDot_eq_stationary]
  rcases lt_or_ge x 0 with hlt | hge
  · rw [dqd.twoBodyStationaryResLeadDot_siegert m α hlt]
    simp
  · have htx : t - x ≤ 0 := by
      by_contra h
      exact hx ⟨hge, by linarith⟩
    rw [heavisideZero_nonpos htx]
    simp

/-- Away from the dot junction $x_1 = 0, x_2 = 0$, $g_{m_1 m_2}(x_1, x_2, t) = 0$ whenever
$x_1 \notin (0, t)$ or $x_2 \notin (0, t)$. -/
theorem twoBodyResonantLead_eq_zero_of_notMem_Ioo
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x₁ x₂ t : ℝ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx : x₁ ∉ Set.Ioo 0 t ∨ x₂ ∉ Set.Ioo 0 t) :
    dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t = 0 := by
  refine dqd.twoBodyResonantLead_eq_zero_of_notMem_Ico m₁ m₂ ?_
  rcases hx with h1 | h2
  · exact Or.inl fun h ↦ h1 ⟨lt_of_le_of_ne h.1 hx₁.symm, h.2⟩
  · exact Or.inr fun h ↦ h2 ⟨lt_of_le_of_ne h.1 hx₂.symm, h.2⟩

/-- Away from the dot junction $x = 0$, $e_{m,\alpha}(x, t) = 0$ whenever $x \notin (0, t)$. -/
theorem twoBodyResonantLeadDot_eq_zero_of_notMem_Ioo
    (dqd : DoubleQuantumDot) (m α : Fin 2) {x t : ℝ}
    (hx₀ : x ≠ 0) (hx : x ∉ Set.Ioo 0 t) :
    dqd.twoBodyResonantLeadDot m α x t = 0 := by
  refine dqd.twoBodyResonantLeadDot_eq_zero_of_notMem_Ico m α ?_
  exact fun h ↦ hx ⟨lt_of_le_of_ne h.1 hx₀.symm, h.2⟩

end DoubleQuantumDot

end Papers.arxiv_2403_10251
