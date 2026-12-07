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
public import Papers.arxiv_2403_10251.OneBodyResonantStates
public import Papers.arxiv_2403_10251.TwoBodyResonantStates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Existence and Survival Probabilities of Time-Evolving Resonant States

This module formalizes the general Section 4.3 formulas (`\label{sec:probabilities}`, lines
2360–2419 and 2520–2545) of Nishino and Hatano (`arXiv:2403.10251v3`):
- lead existence probability distributions $P_m^{(1)}(x, t)$ and
  $P_{m\mathrm{d}}^{(2)}(x, t)$,
- independence of $P_{m\mathrm{d}}^{(2)}(x, t)$ from the interdot Coulomb interaction $U'$,
- quantum-dot survival probabilities $Q^{(1)}(t)$ and
  $Q^{(2)}(t) = \e^{-4\overline{\Gamma}t}$,
- exceptional-point ($\eta = 0$) time-evolving two-body lead-dot wavefunction
  `DoubleQuantumDot.twoBodyResonantLeadDotEP` and `DoubleQuantumDot.twoBodyResonantWavefunctionEP`,
- symmetric normalized initial quantum-dot state `parallelSymmetricDotState`.

Closed-form hyperbolic, exceptional-point, and trigonometric expressions for the parallel-coupled
DQD across $\Gamma > |\epsilon|$, $\Gamma = |\epsilon|$, and $\Gamma < |\epsilon|$ are formalized
in `Papers.arxiv_2403_10251.ParallelDQDProbabilities`.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
  - General existence probabilities and $U'$-independence: lines 2370–2399.
  - General survival probabilities: lines 2520–2545.

## Formalization Notes

None. For $P_m^{(1)}(x, t)$ and $P_{m\mathrm{d}}^{(2)}(x, t)$, the general identities hold
everywhere on $\mathbb{R}^2$ with $(\tilde{\theta}(t - x) \theta(x))^2$ and simplify to
$\tilde{\theta}(t - x) \theta(x)$ away from the junction $x = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Private algebraic and complex-exponential helpers -/

private lemma oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma normSq_mul_cexp_ofReal_mul_I (z : ℂ) (θ : ℝ) :
    Complex.normSq (z * Complex.exp ((θ : ℂ) * Complex.I)) = Complex.normSq z := by
  have hexp : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [Complex.normSq_mul, hexp, mul_one]

private lemma normSq_cexp_ofReal_mul_I_mul (θ : ℝ) (z : ℂ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) * z) = Complex.normSq z := by
  rw [mul_comm, normSq_mul_cexp_ofReal_mul_I]

private lemma step_sq_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    (heavisideZero (t - x) * heavisideHalf x) ^ 2 =
      heavisideZero (t - x) * heavisideHalf x := by
  rcases le_or_gt t x with htx | htx
  · have htx' : t - x ≤ 0 := sub_nonpos.mpr htx
    simp [heavisideZero_nonpos htx']
  · have htx' : 0 < t - x := sub_pos.mpr htx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · simp [heavisideHalf_neg hx_neg]
    · simp [heavisideZero_pos htx', heavisideHalf_pos hx_pos]

private lemma oneBodyResonantLead_eq (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ)
    (m : Fin 2) (x t : ℝ) :
    dqd.oneBodyResonantLead ψ m x t =
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s.flip * ψ (otherDot α) *
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * (x - t))) *
        heavisideZero (t - x) * heavisideHalf x := rfl

private lemma oneBodyResonantDot_eq (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ)
    (α : Fin 2) (t : ℝ) :
    dqd.oneBodyResonantDot ψ α t =
      ∑ s : BranchSign,
        (1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) := rfl

namespace DoubleQuantumDot

/-! ### General existence and survival probability formulas -/

/-- General one-electron existence probability distribution
$P_m^{(1)}(x, t) = |g_m(x, t)|^2 = \bigl|\sum_{\alpha, s} y_{m\alpha, s} \psi_{\overline{\alpha}}
\e^{(\overline{\Gamma} + \eta_s / 2)(x - t)}\bigr|^2 (\tilde{\theta}(t - x)\theta(x))^2$. -/
theorem oneBodyResonant_leadExistenceProb
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) (x t : ℝ) :
    leadExistenceProb (dqd.oneBodyResonantWavefunction ψ) m x t =
      Complex.normSq (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s * ψ (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) *
        (heavisideZero (t - x) * heavisideHalf x) ^ 2 := by
  rw [leadExistenceProb_def, oneBodyResonantWavefunction_lead, oneBodyResonantLead_eq]
  have hsum :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s.flip * ψ (otherDot α) *
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s * ((x : ℂ) - t))) =
      Complex.exp (((dqd.epsBar * (x - t) : ℝ) : ℂ) * Complex.I) *
        ∑ α : Fin 2, ∑ s : BranchSign,
          dqd.couplingY m α s * ψ (otherDot α) *
            Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, sum_branchSign, sum_branchSign, add_comm]
    have hterm : ∀ s : BranchSign,
        dqd.couplingY m α s * ψ (otherDot α) *
            Complex.exp (Complex.I * dqd.oneBodyResEnergy s.flip * ((x : ℂ) - t)) =
          Complex.exp (((dqd.epsBar * (x - t) : ℝ) : ℂ) * Complex.I) *
            (dqd.couplingY m α s * ψ (otherDot α) *
              Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) := by
      intro s
      have hexp :
          Complex.exp (Complex.I * dqd.oneBodyResEnergy s.flip * ((x : ℂ) - t)) =
            Complex.exp (((dqd.epsBar * (x - t) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t)) := by
        rw [← Complex.exp_add]
        congr 1
        rw [oneBodyResEnergy_eq, etaSigned_flip]
        push_cast
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [hexp]
      ring
    have hpos : dqd.couplingY m α BranchSign.pos * ψ (otherDot α) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy BranchSign.neg * ((x : ℂ) - t)) =
      Complex.exp (((dqd.epsBar * (x - t) : ℝ) : ℂ) * Complex.I) *
        (dqd.couplingY m α BranchSign.pos * ψ (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned BranchSign.pos / 2) * ((x : ℂ) - t))) :=
      hterm .pos
    have hneg : dqd.couplingY m α BranchSign.neg * ψ (otherDot α) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergy BranchSign.pos * ((x : ℂ) - t)) =
      Complex.exp (((dqd.epsBar * (x - t) : ℝ) : ℂ) * Complex.I) *
        (dqd.couplingY m α BranchSign.neg * ψ (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned BranchSign.neg / 2) * ((x : ℂ) - t))) :=
      hterm .neg
    simp only [BranchSign.flip_pos, BranchSign.flip_neg]
    rw [hpos, hneg]
  rw [hsum, mul_assoc _ (heavisideZero (t - x) : ℂ) (heavisideHalf x), ← Complex.ofReal_mul,
    Complex.normSq_mul, normSq_cexp_ofReal_mul_I_mul, Complex.normSq_ofReal, ← sq]

/-- Away from the junction $x = 0$, the one-electron existence probability distribution satisfies
$P_m^{(1)}(x, t) = \bigl|\sum_{\alpha, s} y_{m\alpha, s} \psi_{\overline{\alpha}}
\e^{(\overline{\Gamma} + \eta_s / 2)(x - t)}\bigr|^2 \tilde{\theta}(t - x)\theta(x)$. -/
theorem oneBodyResonant_leadExistenceProb_of_ne_zero
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (m : Fin 2) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    leadExistenceProb (dqd.oneBodyResonantWavefunction ψ) m x t =
      Complex.normSq (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s * ψ (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) *
        heavisideZero (t - x) * heavisideHalf x := by
  rw [dqd.oneBodyResonant_leadExistenceProb ψ m x t, step_sq_eq_of_ne_zero hx t, ← mul_assoc]

/-- General two-electron mixed lead-dot existence probability distribution
$P_{m\mathrm{d}}^{(2)}(x, t) = \sum_\alpha |e_{m,\alpha}(x, t)|^2 =
\sum_\alpha \bigl|\sum_s y_{m\alpha, s}
\e^{(\overline{\Gamma} + \eta_s / 2)x - 2\overline{\Gamma} t}\bigr|^2
(\tilde{\theta}(t - x)\theta(x))^2$. -/
theorem twoBodyResonant_leadDotExistenceProb
    (dqd : DoubleQuantumDot) (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb dqd.twoBodyResonantWavefunction m x t =
      (∑ α : Fin 2, Complex.normSq (∑ s : BranchSign,
        dqd.couplingY m α s *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
            2 * (dqd.gammaBar : ℂ) * t))) *
        (heavisideZero (t - x) * heavisideHalf x) ^ 2 := by
  rw [leadDotExistenceProb_def]
  have hterm : ∀ α : Fin 2,
      Complex.normSq (dqd.twoBodyResonantWavefunction.leadDot m α x t) =
        Complex.normSq (∑ s : BranchSign,
          dqd.couplingY m α s *
            Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
              2 * (dqd.gammaBar : ℂ) * t)) *
          (heavisideZero (t - x) * heavisideHalf x) ^ 2 := by
    intro α
    rw [twoBodyResonantWavefunction_leadDot, dqd.twoBodyResonantLeadDot_eq]
    set θ₀ : ℝ := (2 * dqd.epsBar + dqd.uPrime) * (x - t) - dqd.epsBar * x
    have hinner :
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * x)) =
        Complex.exp ((θ₀ : ℂ) * Complex.I) *
          ∑ s : BranchSign, dqd.couplingY m α s *
            Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
              2 * (dqd.gammaBar : ℂ) * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hexp :
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
              Complex.I * dqd.oneBodyResEnergy s * x) =
            Complex.exp ((θ₀ : ℂ) * Complex.I) *
              Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
                2 * (dqd.gammaBar : ℂ) * t) := by
        rw [← Complex.exp_add]
        congr 1
        rw [twoBodyResEnergy_eq, oneBodyResEnergy_eq]
        dsimp only [θ₀]
        push_cast
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [hexp]
      ring
    have hsign : Complex.normSq (dotSign α) = 1 := by
      fin_cases α <;> simp
    have hmul :
        dotSign α *
            (Complex.exp ((θ₀ : ℂ) * Complex.I) *
              ∑ s : BranchSign, dqd.couplingY m α s *
                Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
                  2 * (dqd.gammaBar : ℂ) * t)) *
            (heavisideZero (t - x) : ℂ) * (heavisideHalf x : ℂ) =
          (dotSign α * Complex.exp ((θ₀ : ℂ) * Complex.I)) *
            ((∑ s : BranchSign, dqd.couplingY m α s *
                Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
                  2 * (dqd.gammaBar : ℂ) * t)) *
              ((heavisideZero (t - x) * heavisideHalf x : ℝ) : ℂ)) := by
      push_cast
      ring
    have hexp1 : Complex.normSq (Complex.exp ((θ₀ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        ← sq, ← sq, Real.cos_sq_add_sin_sq]
    rw [hinner, hmul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, hsign, one_mul,
      hexp1, one_mul, Complex.normSq_ofReal, ← sq]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Away from the junction $x = 0$, the two-electron lead-dot existence probability distribution
satisfies $P_{m\mathrm{d}}^{(2)}(x, t) = \sum_\alpha \bigl|\sum_s y_{m\alpha, s}
\e^{(\overline{\Gamma} + \eta_s / 2)x - 2\overline{\Gamma} t}\bigr|^2
\tilde{\theta}(t - x)\theta(x)$. -/
theorem twoBodyResonant_leadDotExistenceProb_of_ne_zero
    (dqd : DoubleQuantumDot) (m : Fin 2) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    leadDotExistenceProb dqd.twoBodyResonantWavefunction m x t =
      (∑ α : Fin 2, Complex.normSq (∑ s : BranchSign,
        dqd.couplingY m α s *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
            2 * (dqd.gammaBar : ℂ) * t))) *
        heavisideZero (t - x) * heavisideHalf x := by
  rw [dqd.twoBodyResonant_leadDotExistenceProb m x t, step_sq_eq_of_ne_zero hx t, ← mul_assoc]

/-- Independence of $P_{m\mathrm{d}}^{(2)}(x, t)$ from the interdot Coulomb interaction $U'$:
changing $U'$ leaves $P_{m\mathrm{d}}^{(2)}(x, t)$ invariant because $U'$
enters only the real part of $E_R^{(2)}$ and hence only an overall complex phase factor of
$e_{m,\alpha}(x, t)$. -/
theorem twoBodyResonant_leadDotExistenceProb_independent_uPrime
    (dqd : DoubleQuantumDot) (u₁ u₂ : ℝ) (m : Fin 2) (x t : ℝ) :
    leadDotExistenceProb ({ dqd with uPrime := u₁ }.twoBodyResonantWavefunction) m x t =
      leadDotExistenceProb ({ dqd with uPrime := u₂ }.twoBodyResonantWavefunction) m x t := by
  have h1 := ({ dqd with uPrime := u₁ }).twoBodyResonant_leadDotExistenceProb m x t
  have h2 := ({ dqd with uPrime := u₂ }).twoBodyResonant_leadDotExistenceProb m x t
  have hgBar : ({ dqd with uPrime := u₁ } : DoubleQuantumDot).gammaBar = dqd.gammaBar := rfl
  have hetaS : ({ dqd with uPrime := u₁ } : DoubleQuantumDot).etaSigned = dqd.etaSigned := rfl
  have hy : ({ dqd with uPrime := u₁ } : DoubleQuantumDot).couplingY = dqd.couplingY := rfl
  have hgBar2 : ({ dqd with uPrime := u₂ } : DoubleQuantumDot).gammaBar = dqd.gammaBar := rfl
  have hetaS2 : ({ dqd with uPrime := u₂ } : DoubleQuantumDot).etaSigned = dqd.etaSigned := rfl
  have hy2 : ({ dqd with uPrime := u₂ } : DoubleQuantumDot).couplingY = dqd.couplingY := rfl
  rw [h1, h2, hy, hgBar, hetaS, hy2, hgBar2, hetaS2]

/-- General one-electron quantum-dot survival probability
$Q^{(1)}(t) = \sum_\alpha |e_\alpha(t)|^2 =
\sum_\alpha \bigl|\sum_s \frac{1}{\eta_{\overline{s}}} \bigl(\lambda_{\alpha, \overline{s}}
\psi_\alpha + \mathrm{i}(v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}})
\psi_{\overline{\alpha}}\bigr) \e^{-(\overline{\Gamma} - \eta_s / 2)t}\bigr|^2$. -/
theorem oneBodyResonant_survivalProb
    (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ) (t : ℝ) :
    oneElectronSurvivalProb (dqd.oneBodyResonantWavefunction ψ) t =
      ∑ α : Fin 2, Complex.normSq (∑ s : BranchSign,
        (1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) *
          Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t)) := by
  rw [oneElectronSurvivalProb_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [oneBodyResonantWavefunction_dot, oneBodyResonantDot_eq]
  have hinner :
      (∑ s : BranchSign,
        (1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t)) =
      Complex.exp (((-(dqd.epsBar * t) : ℝ) : ℂ) * Complex.I) *
        ∑ s : BranchSign,
          (1 / dqd.etaSigned s.flip) *
            (dqd.lambda α s.flip * ψ α +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                ψ (otherDot α)) *
            Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hexp :
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * t) =
          Complex.exp (((-(dqd.epsBar * t) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t) := by
      rw [← Complex.exp_add]
      congr 1
      rw [oneBodyResEnergy_eq]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hexp]
    ring
  rw [hinner, normSq_cexp_ofReal_mul_I_mul]

/-- General two-electron double-occupancy survival probability
$Q^{(2)}(t) = |f_{12}(t)|^2 = \e^{-4\overline{\Gamma} t}$. -/
theorem twoBodyResonant_survivalProb (dqd : DoubleQuantumDot) (t : ℝ) :
    twoElectronSurvivalProb dqd.twoBodyResonantWavefunction t =
      Real.exp (-4 * dqd.gammaBar * t) := by
  rw [twoElectronSurvivalProb_def, twoBodyResonantWavefunction_doubleOcc,
    dqd.twoBodyResonantDoubleOcc_eq]
  have h01 : twoBodyStationaryResDoubleOcc 0 1 = 1 := by
    simpa [otherDot_zero, dotSign_one] using twoBodyStationaryResDoubleOcc_otherDot 0
  rw [h01, one_mul]
  have hexp :
      -Complex.I * dqd.twoBodyResEnergy * t =
        ((-2 * dqd.gammaBar * t : ℝ) : ℂ) +
          ((-(2 * dqd.epsBar * t + dqd.uPrime * t) : ℝ) : ℂ) * Complex.I := by
    rw [twoBodyResEnergy_eq]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hexpI :
      Complex.normSq (Complex.exp (((-(2 * dqd.epsBar * t + dqd.uPrime * t) : ℝ) : ℂ) *
        Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [hexp, Complex.exp_add, Complex.normSq_mul, hexpI, mul_one,
    ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
  ring_nf

/-! ### Exceptional-point ($\eta = 0$) two-body resonant wavefunction -/

/-- Exceptional-point ($\eta = 0$) time-evolving two-body two-lead wavefunction
$g_{m_1 m_2}^{\mathrm{EP}}(x_1, x_2, t)$, obtained as the $\eta \to 0$ limit of
`twoBodyResonantLead`. -/
noncomputable def twoBodyResonantLeadEP
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) : ℂ :=
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2,
    dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α *
      (((Complex.I * dqd.lambdaZero α * dqd.v (m (Q 1)) (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v (m (Q 1)) α) *
          ((x (Q 1) : ℂ) - x (Q 0))) -
        Complex.I * dqd.v (m (Q 1)) (otherDot α)) *
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x (Q 1) : ℂ) - t) -
        Complex.I * dqd.oneBodyResEnergyZero * ((x (Q 1) : ℂ) - x (Q 0))) *
      heavisideZero (t - x (Q 1)) * heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))

/-- Exceptional-point ($\eta = 0$) time-evolving two-body mixed lead-dot wavefunction
$e_{m,\alpha}^{\mathrm{EP}}(x, t) = (-1)^\alpha \bigl[\bigl(\mathrm{i}\lambda_\alpha^0
v_{m\overline{\alpha}} + (v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}})v_{m\alpha}
\bigr) x - \mathrm{i} v_{m\overline{\alpha}}\bigr]
\e^{\mathrm{i} E_R^{(2)}(x - t) - \mathrm{i} E_R^{(1)0} x}
\tilde{\theta}(t - x)\theta(x)$, obtained as the $\eta \to 0$ limit of `twoBodyResonantLeadDot`. -/
noncomputable def twoBodyResonantLeadDotEP
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) : ℂ :=
  dotSign α *
    ((Complex.I * dqd.lambdaZero α * dqd.v m (otherDot α) +
        (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) * (x : ℂ) -
      Complex.I * dqd.v m (otherDot α)) *
    Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
      Complex.I * dqd.oneBodyResEnergyZero * x) *
    heavisideZero (t - x) * heavisideHalf x

/-- Exceptional-point ($\eta = 0$) time-evolving two-body resonant wavefunction
$(g_{m_1 m_2}^{\mathrm{EP}}, e_{m,\alpha}^{\mathrm{EP}}, f_{\alpha\beta})$. -/
noncomputable def twoBodyResonantWavefunctionEP
    (dqd : DoubleQuantumDot) : TwoElectronWavefunction where
  lead := dqd.twoBodyResonantLeadEP
  leadDot := dqd.twoBodyResonantLeadDotEP
  doubleOcc := dqd.twoBodyResonantDoubleOcc

@[simp, grind =]
theorem twoBodyResonantWavefunctionEP_lead
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoBodyResonantWavefunctionEP.lead m₁ m₂ x₁ x₂ t =
      dqd.twoBodyResonantLeadEP m₁ m₂ x₁ x₂ t := rfl

@[simp, grind =]
theorem twoBodyResonantWavefunctionEP_leadDot
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantWavefunctionEP.leadDot m α x t =
      dqd.twoBodyResonantLeadDotEP m α x t := rfl

@[simp, grind =]
theorem twoBodyResonantWavefunctionEP_doubleOcc
    (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) :
    dqd.twoBodyResonantWavefunctionEP.doubleOcc α β t =
      dqd.twoBodyResonantDoubleOcc α β t := rfl

end DoubleQuantumDot

/-- Symmetric normalized initial quantum-dot state $\psi_0 = \psi_1 = 1 / \sqrt{2}$ on both
quantum dots. -/
noncomputable def parallelSymmetricDotState : Fin 2 → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)

@[simp]
theorem parallelSymmetricDotState_apply (α : Fin 2) :
    parallelSymmetricDotState α = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl

theorem sum_normSq_parallelSymmetricDotState :
    Complex.normSq (parallelSymmetricDotState 0) +
      Complex.normSq (parallelSymmetricDotState 1) = 1 := by
  simp only [parallelSymmetricDotState_apply, Complex.normSq_ofReal, one_div]
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end Papers.arxiv_2403_10251
