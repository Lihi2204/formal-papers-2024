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

public import Papers.arxiv_2403_10251.ExistenceSurvivalProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Parallel-Coupled DQD Existence and Survival Probabilities Across Parameter Regimes

This module formalizes the closed-form hyperbolic ($\Gamma > |\epsilon|$), exceptional-point
polynomial ($\Gamma = |\epsilon|$), and trigonometric ($\Gamma < |\epsilon|$) expressions for
the one- and two-electron lead existence probabilities $P_m^{(1)}(x, t)$,
$P_{m\mathrm{d}}^{(2)}(x, t)$ and the one-electron quantum-dot survival probability $Q^{(1)}(t)$ in
the symmetric parallel-coupled double quantum-dot (DQD) configuration (Section 4.3, lines
2420–2581 of `arXiv:2403.10251v1`).

## Main declarations

- `parallelDQD_oneBody_existenceProb_gt`, `parallelDQD_oneBody_existenceProb_eq`,
  `parallelDQD_oneBody_existenceProb_lt`: exact parallel-DQD formulas for $P_m^{(1)}(x, t)$ on
  $0 < x < t$.
- `parallelDQD_twoBody_existenceProb_gt`, `parallelDQD_twoBody_existenceProb_eq`,
  `parallelDQD_twoBody_existenceProb_lt`: exact parallel-DQD formulas for
  $P_{m\mathrm{d}}^{(2)}(x, t)$ on $0 < x < t$.
- `parallelDQD_oneBody_survivalProb_gt`, `parallelDQD_oneBody_survivalProb_eq`,
  `parallelDQD_oneBody_survivalProb_lt`: exact parallel-DQD formulas for $Q^{(1)}(t)$.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - Parallel-DQD existence probabilities: lines 2420–2474.
  - Parallel-DQD one-electron survival probability: lines
    2546–2581.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

/-! ### Private definitional equations and complex-trigonometric helpers -/

private lemma epsBar_eq (dqd : DoubleQuantumDot) :
    dqd.epsBar = (dqd.epsD 0 + dqd.epsD 1) / 2 := rfl

private lemma deltaEps_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaEps α = dqd.epsD α - dqd.epsD (otherDot α) := rfl

private lemma deltaGamma_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.deltaGamma α = (dqd.gamma α α - dqd.gamma (otherDot α) (otherDot α)).re := rfl

private lemma eta_eq (dqd : DoubleQuantumDot) :
    dqd.eta = Complex.sqrt dqd.etaSq := rfl

private lemma lambda_eq (dqd : DoubleQuantumDot) (α : Fin 2) (s : BranchSign) :
    dqd.lambda α s =
      (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α + dqd.etaSigned s) := rfl

private lemma lambdaZero_eq (dqd : DoubleQuantumDot) (α : Fin 2) :
    dqd.lambdaZero α = (1 / 2 : ℂ) * (Complex.I * dqd.deltaEps α + dqd.deltaGamma α) := rfl

private lemma oneBodyResEnergyZero_eq (dqd : DoubleQuantumDot) :
    dqd.oneBodyResEnergyZero = dqd.epsBar - Complex.I * dqd.gammaBar := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) := rfl

private lemma oneBodyResonantLeadEP_eq (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ)
    (m : Fin 2) (x t : ℝ) :
    dqd.oneBodyResonantLeadEP ψ m x t =
      Complex.I *
        (∑ α : Fin 2, dqd.v m α *
          ((dqd.lambdaZero α * ψ α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              ψ (otherDot α)) * ((t : ℂ) - x) - ψ α)) *
        Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * (x - t)) *
        heavisideZero (t - x) * heavisideHalf x := rfl

private lemma oneBodyResonantDotEP_eq (dqd : DoubleQuantumDot) (ψ : Fin 2 → ℂ)
    (α : Fin 2) (t : ℝ) :
    dqd.oneBodyResonantDotEP ψ α t =
      -((dqd.lambdaZero α * ψ α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            ψ (otherDot α)) * (t : ℂ) - ψ α) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t) := rfl

private lemma twoBodyResonantLeadDotEP_eq
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x t : ℝ) :
    dqd.twoBodyResonantLeadDotEP m α x t =
      dotSign α *
        ((Complex.I * dqd.lambdaZero α * dqd.v m (otherDot α) +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) * (x : ℂ) -
          Complex.I * dqd.v m (otherDot α)) *
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
          Complex.I * dqd.oneBodyResEnergyZero * x) *
        heavisideZero (t - x) * heavisideHalf x := rfl

private lemma normSq_cexp_ofReal_mul_I (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    ← sq, ← sq, Real.cos_sq_add_sin_sq]

private lemma complex_sqrt_neg_ofReal {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : ‖-(r : ℂ)‖ = r := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [hnorm]
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    le_refl, ↓reduceIte, one_mul]
  rw [show (r + -r) / 2 = 0 by ring, show (r - -r) / 2 = r by ring]
  simp [mul_comm Complex.I]

private lemma parallelDQD_epsD_zero (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).epsD 0 = eps := rfl

private lemma parallelDQD_epsD_one (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).epsD 1 = -eps := rfl

private lemma parallelDQD_epsBar (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).epsBar = 0 := by
  rw [epsBar_eq, parallelDQD_epsD_zero, parallelDQD_epsD_one]
  ring

private lemma parallelDQD_vPrime (v eps uPrime : ℝ) :
    (parallelDQD v eps uPrime).vPrime = 0 := rfl

private lemma parallelDQD_vPrimeDot (v eps uPrime : ℝ) (α : Fin 2) :
    (parallelDQD v eps uPrime).vPrimeDot α = 0 := by
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · rw [DoubleQuantumDot.vPrimeDot_zero, parallelDQD_vPrime]
  · rw [DoubleQuantumDot.vPrimeDot_one, parallelDQD_vPrime, star_zero]

private lemma parallelDQD_eta_eq_zero_of_abs (v eps uPrime : ℝ) (heq : v ^ 2 = |eps|) :
    (parallelDQD v eps uPrime).eta = 0 :=
  (parallelDQD_eta_eq_zero_iff v eps uPrime).mpr <| by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring
      _ = |eps| ^ 2 := by rw [heq]
      _ = eps ^ 2 := sq_abs eps

private lemma parallelDQD_deltaEps (v eps uPrime : ℝ) (α : Fin 2) :
    (parallelDQD v eps uPrime).deltaEps α = 2 * (parallelDQD v eps uPrime).epsD α := by
  rw [deltaEps_eq]
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · rw [otherDot_zero, parallelDQD_epsD_zero, parallelDQD_epsD_one]
    ring
  · rw [otherDot_one, parallelDQD_epsD_one, parallelDQD_epsD_zero]
    ring

private lemma parallelDQD_deltaGamma (v eps uPrime : ℝ) (α : Fin 2) :
    (parallelDQD v eps uPrime).deltaGamma α = 0 := by
  rw [deltaGamma_eq, parallelDQD_gamma, parallelDQD_gamma, sub_self, Complex.zero_re]

private lemma parallelDQD_eta_of_gt (v eps uPrime : ℝ) (h : |eps| < v ^ 2) :
    (parallelDQD v eps uPrime).eta = (2 * Real.sqrt (v ^ 4 - eps ^ 2) : ℂ) :=
  parallelDQD_eta_of_le v eps uPrime h.le

private lemma parallelDQD_eta_of_lt (v eps uPrime : ℝ) (h : v ^ 2 < |eps|) :
    (parallelDQD v eps uPrime).eta = Complex.I * (2 * Real.sqrt (eps ^ 2 - v ^ 4) : ℂ) := by
  have hnonneg : 0 ≤ eps ^ 2 - v ^ 4 := by
    have hsq : (v ^ 2) ^ 2 ≤ eps ^ 2 := by
      rw [← sq_abs eps]
      exact sq_le_sq' (by linarith [sq_nonneg v]) h.le
    linarith
  rw [eta_eq, parallelDQD_etaSq]
  have h4 : (4 * ((v ^ 4 - eps ^ 2 : ℝ) : ℂ)) = -((4 * (eps ^ 2 - v ^ 4) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h4, complex_sqrt_neg_ofReal (by positivity)]
  congr 1
  rw [show (4 : ℝ) * (eps ^ 2 - v ^ 4) = 2 ^ 2 * (eps ^ 2 - v ^ 4) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  push_cast
  ring

private lemma sinh_cosh_combination (A B w : ℂ) :
    ((A + B) * Complex.exp w - (A - B) * Complex.exp (-w)) / 2 =
      A * Complex.sinh w + B * Complex.cosh w := by
  rw [Complex.sinh, Complex.cosh]
  ring

private lemma sin_cos_combination (A B w : ℂ) :
    ((A + Complex.I * B) * Complex.exp (Complex.I * w) -
        (A - Complex.I * B) * Complex.exp (-Complex.I * w)) / (2 * Complex.I) =
      A * Complex.sin w + B * Complex.cos w := by
  rw [Complex.sin, Complex.cos]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hexp_p : Complex.exp (w * Complex.I) = Complex.exp (Complex.I * w) := by
    rw [mul_comm]
  have hexp_n : Complex.exp (-w * Complex.I) = Complex.exp (-Complex.I * w) := by
    congr 1
    ring
  rw [hexp_p, hexp_n]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp only [hI2]
  ring

private lemma parallelDQD_branch_pair_hyperbolic
    (v eps : ℝ) (hgt : |eps| < v ^ 2) (c : ℝ) (w : ℝ) :
    let Gamma : ℝ := v ^ 2
    let etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
    ((1 / (etaR : ℂ)) * (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) - (etaR : ℂ))) *
        (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (((etaR / 2 : ℝ) : ℂ) * (w : ℂ)) +
      (1 / (-(etaR : ℂ))) * (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) + (etaR : ℂ))) *
        (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (w : ℂ)))) =
    Complex.I * (v : ℂ) * ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) *
      Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (w : ℂ)) -
      Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (w : ℂ))) := by
  set Gamma : ℝ := v ^ 2
  set etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
  have hsub : 0 < Gamma ^ 2 - eps ^ 2 := by
    have hsq : eps ^ 2 < Gamma ^ 2 := by
      rw [← sq_abs eps]
      exact sq_lt_sq' (by linarith [abs_nonneg eps]) hgt
    linarith
  have hetaR_pos : 0 < etaR := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have hetaC : (etaR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hetaR_pos.ne'
  have hsc := sinh_cosh_combination
    (2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) (-1)
    (((etaR / 2 : ℝ) : ℂ) * (w : ℂ))
  calc
    ((1 / (etaR : ℂ)) * (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) - (etaR : ℂ))) *
        (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (((etaR / 2 : ℝ) : ℂ) * (w : ℂ)) +
      (1 / (-(etaR : ℂ))) * (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) + (etaR : ℂ))) *
        (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (w : ℂ))))
      = Complex.I * (v : ℂ) * ((((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) + (-1)) *
            Complex.exp (((etaR / 2 : ℝ) : ℂ) * (w : ℂ)) -
          ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) - (-1)) *
            Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (w : ℂ)))) / 2) := by
        field_simp [hetaC]
        ring_nf
    _ = Complex.I * (v : ℂ) * ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) *
          Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (w : ℂ)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (w : ℂ))) := by
        rw [hsc]
        ring

private lemma parallelDQD_branch_pair_trig
    (v eps : ℝ) (hlt : v ^ 2 < |eps|) (c : ℝ) (w : ℝ) :
    let Gamma : ℝ := v ^ 2
    let zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
    ((1 / (Complex.I * (zeta : ℂ))) *
        (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) - Complex.I * (zeta : ℂ))) *
          (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))) +
      (1 / (-(Complex.I * (zeta : ℂ)))) *
        (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) + Complex.I * (zeta : ℂ))) *
          (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ)))) =
    Complex.I * (v : ℂ) * ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) *
      Complex.sin (((zeta / 2 : ℝ) : ℂ) * (w : ℂ)) -
      Complex.cos (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))) := by
  set Gamma : ℝ := v ^ 2
  set zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
  have hsub : 0 < eps ^ 2 - Gamma ^ 2 := by
    have hsq : Gamma ^ 2 < eps ^ 2 := by
      rw [← sq_abs eps]
      exact sq_lt_sq' (by linarith [sq_nonneg v]) hlt
    linarith
  have hzeta_pos : 0 < zeta := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have hzetaC : (zeta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzeta_pos.ne'
  have hsc := sin_cos_combination
    (2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) (-1)
    (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))
  calc
    ((1 / (Complex.I * (zeta : ℂ))) *
        (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) - Complex.I * (zeta : ℂ))) *
          (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))) +
      (1 / (-(Complex.I * (zeta : ℂ)))) *
        (Complex.I * ((1 / 2 : ℂ) * (Complex.I * (2 * (c : ℂ)) + Complex.I * (zeta : ℂ))) *
          (v : ℂ) - Complex.I * (Gamma : ℂ) * (v : ℂ)) *
        Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))))
      = Complex.I * (v : ℂ) * ((((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) +
            Complex.I * (-1)) *
            Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))) -
          ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) - Complex.I * (-1)) *
            Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (w : ℂ)))) /
          (2 * Complex.I)) := by
        field_simp [hzetaC, Complex.I_ne_zero]
        ring_nf
    _ = Complex.I * (v : ℂ) * ((2 * (Complex.I * (c : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) *
          Complex.sin (((zeta / 2 : ℝ) : ℂ) * (w : ℂ)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * (w : ℂ))) := by
        rw [hsc]
        ring

/-! ### Parallel-coupled DQD one-electron existence probability $P_m^{(1)}(x, t)$ -/

/-- Parallel-coupled DQD one-electron existence probability $P_m^{(1)}(x, t)$ for
$\Gamma > |\epsilon|$ and $0 < x < t$:
$$P_m^{(1)}(x, t) = 2 \Bigl|\frac{2\Gamma}{\eta} \sinh\Bigl(\frac{\eta}{2}(t - x)\Bigr) -
\cosh\Bigl(\frac{\eta}{2}(t - x)\Bigr)\Bigr|^2 \Gamma \e^{-2\Gamma(t - x)},$$
where $\Gamma = v^2$ and $\eta = 2\sqrt{\Gamma^2 - \epsilon^2}$. -/
theorem parallelDQD_oneBody_existenceProb_gt
    (v eps uPrime : ℝ) (hgt : |eps| < v ^ 2)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let Gamma : ℝ := v ^ 2
    let etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
    leadExistenceProb ((parallelDQD v eps uPrime).oneBodyResonantWavefunction
      parallelSymmetricDotState) m x t =
      2 * Complex.normSq (((2 * Gamma / etaR) * Real.sinh ((etaR / 2) * (t - x)) -
        Real.cosh ((etaR / 2) * (t - x)) : ℝ)) *
        Gamma * Real.exp (-2 * Gamma * (t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
  have hetaR_pos : 0 < etaR := by
    have hsub : 0 < Gamma ^ 2 - eps ^ 2 := by
      have hsq : eps ^ 2 < Gamma ^ 2 := by
        rw [← sq_abs eps]
        exact sq_lt_sq' (by linarith [abs_nonneg eps]) hgt
      linarith
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have heta_eq : dqd.eta = (etaR : ℂ) := by
    have h0 := parallelDQD_eta_of_gt v eps uPrime hgt
    dsimp only [dqd, etaR]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [dqd.oneBodyResonant_leadExistenceProb_of_ne_zero parallelSymmetricDotState m hx.ne' t,
    heavisideZero_pos htx, heavisideHalf_pos hx, mul_one, mul_one]
  have hsum_y : ∀ s : BranchSign,
      (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
          (Complex.I * ((dqd.etaSigned s.flip - 2 * (Gamma : ℂ)) / dqd.etaSigned s)) := by
    intro s
    rw [sum_fin2]
    dsimp only [dqd]
    simp only [couplingY_eq, otherDot_zero, otherDot_one, parallelDQD_vPrimeDot,
      parallelDQD_gamma, zero_sub, parallelSymmetricDotState_apply]
    have hv_eq : (parallelDQD v eps uPrime).v m 0 = (v : ℂ) ∧
        (parallelDQD v eps uPrime).v m 1 = (v : ℂ) := ⟨rfl, rfl⟩
    have hlam0 : (parallelDQD v eps uPrime).lambda 0 s.flip =
        (1 / 2 : ℂ) * (Complex.I * (2 * (eps : ℂ)) +
          (parallelDQD v eps uPrime).etaSigned s.flip) := by
      rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_zero]
      simp
    have hlam1 : (parallelDQD v eps uPrime).lambda 1 s.flip =
        (1 / 2 : ℂ) * (Complex.I * (-2 * (eps : ℂ)) +
          (parallelDQD v eps uPrime).etaSigned s.flip) := by
      rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_one]
      simp
    rw [hv_eq.1, hv_eq.2, hlam0, hlam1]
    dsimp only [Gamma]
    push_cast
    ring
  have hamp :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s * parallelSymmetricDotState (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
        Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
        (((2 * (Gamma : ℂ) / (etaR : ℂ)) *
            Complex.sinh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) := by
    rw [Finset.sum_comm]
    have hs : ∀ s : BranchSign,
        (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) =
        (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α)) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t)) := by
      intro s
      rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, sum_branchSign, hsum_y .pos, hsum_y .neg]
    have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
      rw [parallelDQD_gammaBar]
    have hpos_exp :
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned .pos / 2) * ((x : ℂ) - t)) =
          Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) := by
      rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
      congr 1
      push_cast
      ring
    have hneg_exp :
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned .neg / 2) * ((x : ℂ) - t)) =
          Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            Complex.exp (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) := by
      rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
      congr 1
      push_cast
      ring
    rw [hpos_exp, hneg_exp, BranchSign.flip_pos, BranchSign.flip_neg,
      DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
    have hsc := sinh_cosh_combination (2 * (Gamma : ℂ) / (etaR : ℂ)) (-1)
      (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))
    have hetaC : (etaR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hetaR_pos.ne'
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
            (Complex.I * ((-(etaR : ℂ) - 2 * (Gamma : ℂ)) / (etaR : ℂ))) *
            (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
              Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)))) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
            (Complex.I * (((etaR : ℂ) - 2 * (Gamma : ℂ)) / -(etaR : ℂ))) *
            (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
              Complex.exp (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)))
        = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
            Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            ((((2 * (Gamma : ℂ) / (etaR : ℂ)) + (-1)) *
                Complex.exp (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
              ((2 * (Gamma : ℂ) / (etaR : ℂ)) - (-1)) *
                Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)))) / 2) * 2 := by
          field_simp [hetaC]
          ring
      _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
            Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            (((2 * (Gamma : ℂ) / (etaR : ℂ)) *
                Complex.sinh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
              Complex.cosh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) := by
          rw [hsc]
          ring
  rw [hamp]
  have hnorm_sc :
      Complex.normSq (((2 * (Gamma : ℂ) / (etaR : ℂ)) *
          Complex.sinh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
        Complex.cosh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) =
      4 * Complex.normSq (((2 * Gamma / etaR) * Real.sinh ((etaR / 2) * (t - x)) -
        Real.cosh ((etaR / 2) * (t - x)) : ℝ)) := by
    have heq :
        ((2 * (Gamma : ℂ) / (etaR : ℂ)) *
            Complex.sinh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2 =
        (2 : ℂ) * (((2 * Gamma / etaR) * Real.sinh ((etaR / 2) * (t - x)) -
          Real.cosh ((etaR / 2) * (t - x)) : ℝ) : ℂ) := by
      have harg : (((etaR / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) =
          (((etaR / 2 * (t - x) : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [harg, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
      push_cast
      ring
    have h2 : Complex.normSq (2 : ℂ) = 4 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal]
      norm_num
    rw [heq, Complex.normSq_mul, h2]
  have hexp_re :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x)))) =
        Real.exp (-2 * Gamma * (t - x)) := by
    have harg : -((Gamma : ℂ) * ((t : ℂ) - x)) = (((-Gamma * (t - x) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hpref :
      Complex.normSq (((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I) = Gamma / 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one, one_div, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
    dsimp only [Gamma]
    ring
  rw [Complex.normSq_mul, Complex.normSq_mul, hpref, hexp_re, hnorm_sc]
  ring

/-- Parallel-coupled DQD one-electron existence probability $P_m^{(1)}(x, t)$ at the exceptional
point $\Gamma = |\epsilon|$ for $0 < x < t$:
$$P_m^{(1)}(x, t) = 2 \bigl|\Gamma(t - x) - 1\bigr|^2 \Gamma \e^{-2\Gamma(t - x)}.$$ -/
theorem parallelDQD_oneBody_existenceProb_eq
    (v eps uPrime : ℝ) (heq : v ^ 2 = |eps|)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    dqd.eta = 0 ∧
      IsOneElectronSchrodingerSol dqd
        (dqd.oneBodyResonantWavefunctionEP parallelSymmetricDotState) ∧
      leadExistenceProb (dqd.oneBodyResonantWavefunctionEP parallelSymmetricDotState) m x t =
        2 * Complex.normSq (((Gamma * (t - x) - 1 : ℝ) : ℂ)) *
          Gamma * Real.exp (-2 * Gamma * (t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  have heta0 : dqd.eta = 0 := parallelDQD_eta_eq_zero_of_abs v eps uPrime heq
  refine ⟨heta0, dqd.oneBodyResonantWavefunctionEP_isSol heta0 parallelSymmetricDotState, ?_⟩
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [leadExistenceProb_def, DoubleQuantumDot.oneBodyResonantWavefunctionEP_lead,
    oneBodyResonantLeadEP_eq, heavisideZero_pos htx, heavisideHalf_pos hx]
  have hsum :
      (∑ α : Fin 2, dqd.v m α *
        ((dqd.lambdaZero α * parallelSymmetricDotState α +
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            parallelSymmetricDotState (otherDot α)) * ((t : ℂ) - x) -
          parallelSymmetricDotState α)) =
      (v : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (2 * (((Gamma * (t - x) - 1 : ℝ) : ℂ))) := by
    rw [sum_fin2]
    dsimp only [dqd]
    simp only [parallelDQD_vPrimeDot, parallelDQD_gamma, zero_sub, parallelSymmetricDotState_apply]
    have hv_eq : (parallelDQD v eps uPrime).v m 0 = (v : ℂ) ∧
        (parallelDQD v eps uPrime).v m 1 = (v : ℂ) := ⟨rfl, rfl⟩
    have hlam0 : (parallelDQD v eps uPrime).lambdaZero 0 = Complex.I * (eps : ℂ) := by
      rw [lambdaZero_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_zero]
      simp
      ring
    have hlam1 : (parallelDQD v eps uPrime).lambdaZero 1 = -Complex.I * (eps : ℂ) := by
      rw [lambdaZero_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_one]
      simp
      ring
    rw [hv_eq.1, hv_eq.2, hlam0, hlam1]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp only [Gamma]
    push_cast
    ring_nf
    simp only [hI2]
    ring
  have hexp :
      Complex.exp (Complex.I * dqd.oneBodyResEnergyZero * ((x : ℂ) - t)) =
        Complex.exp (((-Gamma * (t - x) : ℝ) : ℂ)) := by
    congr 1
    have hE0 : dqd.oneBodyResEnergyZero = -Complex.I * (Gamma : ℂ) := by
      rw [oneBodyResEnergyZero_eq, parallelDQD_epsBar, parallelDQD_gammaBar]
      simp [Gamma]
    rw [hE0]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have h2 : Complex.normSq (2 : ℂ) = 4 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal]
    norm_num
  rw [hsum, hexp]
  simp only [Complex.ofReal_one, mul_one, Complex.normSq_mul, Complex.normSq_I, one_mul,
    Complex.normSq_ofReal, h2, ← Complex.ofReal_exp]
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num), ← Real.exp_add,
    show -Gamma * (t - x) + -Gamma * (t - x) = -2 * Gamma * (t - x) by dsimp only [Gamma]; ring]
  dsimp only [Gamma]
  ring

/-- Parallel-coupled DQD one-electron existence probability $P_m^{(1)}(x, t)$ for
$\Gamma < |\epsilon|$ and $0 < x < t$:
$$P_m^{(1)}(x, t) = 2 \Bigl|\frac{2\Gamma}{\zeta} \sin\Bigl(\frac{\zeta}{2}(t - x)\Bigr) -
\cos\Bigl(\frac{\zeta}{2}(t - x)\Bigr)\Bigr|^2 \Gamma \e^{-2\Gamma(t - x)},$$
where $\Gamma = v^2$ and $\zeta = 2\sqrt{\epsilon^2 - \Gamma^2}$. -/
theorem parallelDQD_oneBody_existenceProb_lt
    (v eps uPrime : ℝ) (hlt : v ^ 2 < |eps|)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let Gamma : ℝ := v ^ 2
    let zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
    leadExistenceProb ((parallelDQD v eps uPrime).oneBodyResonantWavefunction
      parallelSymmetricDotState) m x t =
      2 * Complex.normSq (((2 * Gamma / zeta) * Real.sin ((zeta / 2) * (t - x)) -
        Real.cos ((zeta / 2) * (t - x)) : ℝ)) *
        Gamma * Real.exp (-2 * Gamma * (t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
  have hzeta_pos : 0 < zeta := by
    have hsub : 0 < eps ^ 2 - Gamma ^ 2 := by
      have hsq : Gamma ^ 2 < eps ^ 2 := by
        rw [← sq_abs eps]
        exact sq_lt_sq' (by linarith [sq_nonneg v]) hlt
      linarith
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have heta_eq : dqd.eta = Complex.I * (zeta : ℂ) := by
    have h0 := parallelDQD_eta_of_lt v eps uPrime hlt
    dsimp only [dqd, zeta]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [dqd.oneBodyResonant_leadExistenceProb_of_ne_zero parallelSymmetricDotState m hx.ne' t,
    heavisideZero_pos htx, heavisideHalf_pos hx, mul_one, mul_one]
  have hsum_y : ∀ s : BranchSign,
      (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
          (Complex.I * ((dqd.etaSigned s.flip - 2 * (Gamma : ℂ)) / dqd.etaSigned s)) := by
    intro s
    rw [sum_fin2]
    dsimp only [dqd]
    simp only [couplingY_eq, otherDot_zero, otherDot_one, parallelDQD_vPrimeDot,
      parallelDQD_gamma, zero_sub, parallelSymmetricDotState_apply]
    have hv_eq : (parallelDQD v eps uPrime).v m 0 = (v : ℂ) ∧
        (parallelDQD v eps uPrime).v m 1 = (v : ℂ) := ⟨rfl, rfl⟩
    have hlam0 : (parallelDQD v eps uPrime).lambda 0 s.flip =
        (1 / 2 : ℂ) * (Complex.I * (2 * (eps : ℂ)) +
          (parallelDQD v eps uPrime).etaSigned s.flip) := by
      rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_zero]
      simp
    have hlam1 : (parallelDQD v eps uPrime).lambda 1 s.flip =
        (1 / 2 : ℂ) * (Complex.I * (-2 * (eps : ℂ)) +
          (parallelDQD v eps uPrime).etaSigned s.flip) := by
      rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma, parallelDQD_epsD_one]
      simp
    rw [hv_eq.1, hv_eq.2, hlam0, hlam1]
    dsimp only [Gamma]
    push_cast
    ring
  have hamp :
      (∑ α : Fin 2, ∑ s : BranchSign,
        dqd.couplingY m α s * parallelSymmetricDotState (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
        Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
        (((2 * (Gamma : ℂ) / (zeta : ℂ)) *
            Complex.sin (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) := by
    rw [Finset.sum_comm]
    have hs : ∀ s : BranchSign,
        (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t))) =
        (∑ α : Fin 2, dqd.couplingY m α s * parallelSymmetricDotState (otherDot α)) *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * ((x : ℂ) - t)) := by
      intro s
      rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hs s, sum_branchSign, hsum_y .pos, hsum_y .neg]
    have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
      rw [parallelDQD_gammaBar]
    have hpos_exp :
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned .pos / 2) * ((x : ℂ) - t)) =
          Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) := by
      rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
      congr 1
      push_cast
      ring
    have hneg_exp :
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned .neg / 2) * ((x : ℂ) - t)) =
          Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) := by
      rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
      congr 1
      push_cast
      ring
    rw [hpos_exp, hneg_exp, BranchSign.flip_pos, BranchSign.flip_neg,
      DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
    have hsc := sin_cos_combination (2 * (Gamma : ℂ) / (zeta : ℂ)) (-1)
      (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))
    have hzetaC : (zeta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzeta_pos.ne'
    calc
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
            (Complex.I *
              ((-(Complex.I * (zeta : ℂ)) - 2 * (Gamma : ℂ)) / (Complex.I * (zeta : ℂ)))) *
            (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
              Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)))) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) *
            (Complex.I * ((Complex.I * (zeta : ℂ) - 2 * (Gamma : ℂ)) /
              (-(Complex.I * (zeta : ℂ))))) *
            (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
              Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))))
        = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
            Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            ((((2 * (Gamma : ℂ) / (zeta : ℂ)) + Complex.I * (-1)) *
                Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) -
              ((2 * (Gamma : ℂ) / (zeta : ℂ)) - Complex.I * (-1)) *
                Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)))) /
              (2 * Complex.I)) * 2 := by
          field_simp [hzetaC, Complex.I_ne_zero]
          ring
      _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I *
            Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x))) *
            (((2 * (Gamma : ℂ) / (zeta : ℂ)) *
                Complex.sin (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
              Complex.cos (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) := by
          rw [hsc]
          ring
  rw [hamp]
  have hnorm_sc :
      Complex.normSq (((2 * (Gamma : ℂ) / (zeta : ℂ)) *
          Complex.sin (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
        Complex.cos (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2) =
      4 * Complex.normSq (((2 * Gamma / zeta) * Real.sin ((zeta / 2) * (t - x)) -
        Real.cos ((zeta / 2) * (t - x)) : ℝ)) := by
    have heq :
        ((2 * (Gamma : ℂ) / (zeta : ℂ)) *
            Complex.sin (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x))) * 2 =
        (2 : ℂ) * (((2 * Gamma / zeta) * Real.sin ((zeta / 2) * (t - x)) -
          Real.cos ((zeta / 2) * (t - x)) : ℝ) : ℂ) := by
      have harg : (((zeta / 2 : ℝ) : ℂ) * ((t : ℂ) - x)) =
          (((zeta / 2 * (t - x) : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      push_cast
      ring
    have h2 : Complex.normSq (2 : ℂ) = 4 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.normSq_ofReal]
      norm_num
    rw [heq, Complex.normSq_mul, h2]
  have hexp_re :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * ((t : ℂ) - x)))) =
        Real.exp (-2 * Gamma * (t - x)) := by
    have harg : -((Gamma : ℂ) * ((t : ℂ) - x)) = (((-Gamma * (t - x) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hpref :
      Complex.normSq (((1 / Real.sqrt 2 : ℝ) : ℂ) * (v : ℂ) * Complex.I) = Gamma / 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one, one_div, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
    dsimp only [Gamma]
    ring
  rw [Complex.normSq_mul, Complex.normSq_mul, hpref, hexp_re, hnorm_sc]
  ring

/-! ### Parallel-coupled DQD two-electron lead-dot existence probability
$P_{m\mathrm{d}}^{(2)}(x, t)$ -/

/-- Parallel-coupled DQD two-electron lead-dot existence probability
$P_{m\mathrm{d}}^{(2)}(x, t)$ for $\Gamma > |\epsilon|$ and $0 < x < t$:
$$P_{m\mathrm{d}}^{(2)}(x, t) =
\sum_\alpha \Bigl|\frac{2(\mathrm{i}\epsilon_{\mathrm{d}\alpha} - \Gamma)}{\eta}
\sinh\Bigl(\frac{\eta}{2} x\Bigr) - \cosh\Bigl(\frac{\eta}{2} x\Bigr)\Bigr|^2
\Gamma \e^{-2\Gamma(2t - x)}.$$ -/
theorem parallelDQD_twoBody_existenceProb_gt
    (v eps uPrime : ℝ) (hgt : |eps| < v ^ 2)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    let etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
    leadDotExistenceProb dqd.twoBodyResonantWavefunction m x t =
      (∑ α : Fin 2, Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) *
          Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)))) *
        Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
  have heta_eq : dqd.eta = (etaR : ℂ) := by
    have h0 := parallelDQD_eta_of_gt v eps uPrime hgt
    dsimp only [dqd, etaR]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [dqd.twoBodyResonant_leadDotExistenceProb_of_ne_zero m hx.ne' t,
    heavisideZero_pos htx, heavisideHalf_pos hx, mul_one, mul_one]
  have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
    rw [parallelDQD_gammaBar]
  have hexp_common :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ)))) =
        Real.exp (-2 * Gamma * (2 * t - x)) := by
    have harg : -((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ)) =
        (((-Gamma * (2 * t - x) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hterm : ∀ α : Fin 2,
      Complex.normSq (∑ s : BranchSign, dqd.couplingY m α s *
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
          2 * (dqd.gammaBar : ℂ) * t)) =
      Complex.normSq ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) *
        Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)) -
        Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ))) *
        Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
    intro α
    have hinner :
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
            2 * (dqd.gammaBar : ℂ) * t)) =
        Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
          (Complex.I * (v : ℂ) *
            ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (etaR : ℂ)) *
              Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)) -
              Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)))) := by
      rw [sum_branchSign]
      dsimp only [dqd]
      simp only [couplingY_eq, parallelDQD_vPrimeDot, parallelDQD_gamma, zero_sub]
      have hv_eq : (parallelDQD v eps uPrime).v m (otherDot α) = (v : ℂ) ∧
          (parallelDQD v eps uPrime).v m α = (v : ℂ) := by
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hlam_pos : (parallelDQD v eps uPrime).lambda α BranchSign.pos.flip =
          (1 / 2 : ℂ) *
            (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) - (etaR : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_pos, heta_eq]
        simp
        ring
      have hlam_neg : (parallelDQD v eps uPrime).lambda α BranchSign.neg.flip =
          (1 / 2 : ℂ) *
            (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) + (etaR : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_neg, heta_eq]
        simp
      have hexp_p :
          Complex.exp ((((parallelDQD v eps uPrime).gammaBar : ℂ) +
              (parallelDQD v eps uPrime).etaSigned .pos / 2) * (x : ℂ) -
              2 * ((parallelDQD v eps uPrime).gammaBar : ℂ) * t) =
            Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
              Complex.exp (((etaR / 2 : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
        congr 1
        push_cast
        ring
      have hexp_n :
          Complex.exp ((((parallelDQD v eps uPrime).gammaBar : ℂ) +
              (parallelDQD v eps uPrime).etaSigned .neg / 2) * (x : ℂ) -
              2 * ((parallelDQD v eps uPrime).gammaBar : ℂ) * t) =
            Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
              Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
        congr 1
        push_cast
        ring
      rw [hv_eq.1, hv_eq.2, hexp_p, hexp_n, hlam_pos, hlam_neg,
        DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
      rw [show (v : ℂ) ^ 2 = (Gamma : ℂ) by dsimp only [Gamma]; push_cast; rfl]
      rw [← parallelDQD_branch_pair_hyperbolic v eps hgt ((parallelDQD v eps uPrime).epsD α) x]
      ring
    rw [hinner, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      one_mul, hexp_common, Complex.normSq_ofReal]
    dsimp only [Gamma]
    ring
  simp_rw [hterm, ← Finset.sum_mul]

/-- Parallel-coupled DQD two-electron lead-dot existence probability
$P_{m\mathrm{d}}^{(2)}(x, t)$ at the exceptional point $\Gamma = |\epsilon|$ for $0 < x < t$:
$$P_{m\mathrm{d}}^{(2)}(x, t) =
\sum_\alpha \bigl|(\mathrm{i}\epsilon_{\mathrm{d}\alpha} - \Gamma) x - 1\bigr|^2
\Gamma \e^{-2\Gamma(2t - x)}.$$ -/
theorem parallelDQD_twoBody_existenceProb_eq
    (v eps uPrime : ℝ) (heq : v ^ 2 = |eps|)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    dqd.eta = 0 ∧
      leadDotExistenceProb dqd.twoBodyResonantWavefunctionEP m x t =
        (∑ α : Fin 2,
          Complex.normSq ((Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) * (x : ℂ) - 1)) *
          Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  have heta0 : dqd.eta = 0 := parallelDQD_eta_eq_zero_of_abs v eps uPrime heq
  refine ⟨heta0, ?_⟩
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [leadDotExistenceProb_def]
  have hterm : ∀ α : Fin 2,
      Complex.normSq (dqd.twoBodyResonantWavefunctionEP.leadDot m α x t) =
        Complex.normSq ((Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) * (x : ℂ) - 1) *
          Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
    intro α
    rw [DoubleQuantumDot.twoBodyResonantWavefunctionEP_leadDot,
      twoBodyResonantLeadDotEP_eq, heavisideZero_pos htx, heavisideHalf_pos hx]
    have hv_eq : dqd.v m (otherDot α) = (v : ℂ) ∧ dqd.v m α = (v : ℂ) := by
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> exact ⟨rfl, rfl⟩
    have hlam0 : dqd.lambdaZero α = Complex.I * (dqd.epsD α : ℂ) := by
      rw [lambdaZero_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma]
      simp
      ring
    have hexp :
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergyZero * x) =
          Complex.exp (((-Gamma * (2 * t - x) : ℝ) : ℂ)) *
            Complex.exp (((uPrime * (x - t) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hu : dqd.uPrime = uPrime := rfl
      rw [twoBodyResEnergy_eq, oneBodyResEnergyZero_eq, parallelDQD_epsBar, parallelDQD_gammaBar,
        hu]
      dsimp only [Gamma]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    have hlin :
        ((Complex.I * dqd.lambdaZero α * dqd.v m (otherDot α) +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) * (x : ℂ) -
          Complex.I * dqd.v m (otherDot α)) =
        Complex.I * (v : ℂ) *
          ((Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) * (x : ℂ) - 1) := by
      dsimp only [dqd] at hlam0 hv_eq ⊢
      rw [hv_eq.1, hv_eq.2, hlam0, parallelDQD_vPrimeDot, parallelDQD_gamma]
      dsimp only [Gamma]
      push_cast
      ring
    have hsign : Complex.normSq (dotSign α) = 1 := by
      rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> simp
    rw [hlin, hexp]
    simp only [Complex.ofReal_one, mul_one, Complex.normSq_mul, hsign, one_mul,
      Complex.normSq_I, Complex.normSq_ofReal, normSq_cexp_ofReal_mul_I, ← Complex.ofReal_exp]
    rw [← Real.exp_add]
    dsimp only [Gamma]
    ring_nf
  simp_rw [hterm, ← Finset.sum_mul]

/-- Parallel-coupled DQD two-electron lead-dot existence probability
$P_{m\mathrm{d}}^{(2)}(x, t)$ for $\Gamma < |\epsilon|$ and $0 < x < t$:
$$P_{m\mathrm{d}}^{(2)}(x, t) =
\sum_\alpha \Bigl|\frac{2(\mathrm{i}\epsilon_{\mathrm{d}\alpha} - \Gamma)}{\zeta}
\sin\Bigl(\frac{\zeta}{2} x\Bigr) - \cos\Bigl(\frac{\zeta}{2} x\Bigr)\Bigr|^2
\Gamma \e^{-2\Gamma(2t - x)}.$$ -/
theorem parallelDQD_twoBody_existenceProb_lt
    (v eps uPrime : ℝ) (hlt : v ^ 2 < |eps|)
    (m : Fin 2) {x t : ℝ} (hx : 0 < x) (hxt : x < t) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    let zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
    leadDotExistenceProb dqd.twoBodyResonantWavefunction m x t =
      (∑ α : Fin 2, Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) *
          Complex.sin (((zeta / 2 : ℝ) : ℂ) * (x : ℂ)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * (x : ℂ)))) *
        Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
  have heta_eq : dqd.eta = Complex.I * (zeta : ℂ) := by
    have h0 := parallelDQD_eta_of_lt v eps uPrime hlt
    dsimp only [dqd, zeta]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  have htx : 0 < t - x := sub_pos.mpr hxt
  rw [dqd.twoBodyResonant_leadDotExistenceProb_of_ne_zero m hx.ne' t,
    heavisideZero_pos htx, heavisideHalf_pos hx, mul_one, mul_one]
  have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
    rw [parallelDQD_gammaBar]
  have hexp_common :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ)))) =
        Real.exp (-2 * Gamma * (2 * t - x)) := by
    have harg : -((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ)) =
        (((-Gamma * (2 * t - x) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hterm : ∀ α : Fin 2,
      Complex.normSq (∑ s : BranchSign, dqd.couplingY m α s *
        Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
          2 * (dqd.gammaBar : ℂ) * t)) =
      Complex.normSq ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) *
        Complex.sin (((zeta / 2 : ℝ) : ℂ) * (x : ℂ)) -
        Complex.cos (((zeta / 2 : ℝ) : ℂ) * (x : ℂ))) *
        Gamma * Real.exp (-2 * Gamma * (2 * t - x)) := by
    intro α
    have hinner :
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (((dqd.gammaBar : ℂ) + dqd.etaSigned s / 2) * (x : ℂ) -
            2 * (dqd.gammaBar : ℂ) * t)) =
        Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
          (Complex.I * (v : ℂ) *
            ((2 * (Complex.I * (dqd.epsD α : ℂ) - (Gamma : ℂ)) / (zeta : ℂ)) *
              Complex.sin (((zeta / 2 : ℝ) : ℂ) * (x : ℂ)) -
              Complex.cos (((zeta / 2 : ℝ) : ℂ) * (x : ℂ)))) := by
      rw [sum_branchSign]
      dsimp only [dqd]
      simp only [couplingY_eq, parallelDQD_vPrimeDot, parallelDQD_gamma, zero_sub]
      have hv_eq : (parallelDQD v eps uPrime).v m (otherDot α) = (v : ℂ) ∧
          (parallelDQD v eps uPrime).v m α = (v : ℂ) := by
        rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;> exact ⟨rfl, rfl⟩
      have hlam_pos : (parallelDQD v eps uPrime).lambda α BranchSign.pos.flip =
          (1 / 2 : ℂ) * (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) -
            Complex.I * (zeta : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_pos, heta_eq]
        simp
        ring
      have hlam_neg : (parallelDQD v eps uPrime).lambda α BranchSign.neg.flip =
          (1 / 2 : ℂ) * (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) +
            Complex.I * (zeta : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_neg, heta_eq]
        simp
      have hexp_p :
          Complex.exp ((((parallelDQD v eps uPrime).gammaBar : ℂ) +
              (parallelDQD v eps uPrime).etaSigned .pos / 2) * (x : ℂ) -
              2 * ((parallelDQD v eps uPrime).gammaBar : ℂ) * t) =
            Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
        congr 1
        push_cast
        ring
      have hexp_n :
          Complex.exp ((((parallelDQD v eps uPrime).gammaBar : ℂ) +
              (parallelDQD v eps uPrime).etaSigned .neg / 2) * (x : ℂ) -
              2 * ((parallelDQD v eps uPrime).gammaBar : ℂ) * t) =
            Complex.exp (-((Gamma : ℂ) * ((2 * t - x : ℝ) : ℂ))) *
              Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
        congr 1
        push_cast
        ring
      rw [hv_eq.1, hv_eq.2, hexp_p, hexp_n, hlam_pos, hlam_neg,
        DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
      rw [show (v : ℂ) ^ 2 = (Gamma : ℂ) by dsimp only [Gamma]; push_cast; rfl]
      rw [← parallelDQD_branch_pair_trig v eps hlt ((parallelDQD v eps uPrime).epsD α) x]
      ring
    rw [hinner, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      one_mul, hexp_common, Complex.normSq_ofReal]
    dsimp only [Gamma]
    ring
  simp_rw [hterm, ← Finset.sum_mul]

/-! ### Parallel-coupled DQD one-electron survival probability $Q^{(1)}(t)$ -/

/-- Parallel-coupled DQD one-electron survival probability $Q^{(1)}(t)$ for $\Gamma > |\epsilon|$:
$$Q^{(1)}(t) = \frac{1}{2} \sum_\alpha \Bigl|
\frac{2(\mathrm{i}\epsilon_{\mathrm{d}\alpha} + \Gamma)}{\eta}
\sinh\Bigl(\frac{\eta}{2} t\Bigr) - \cosh\Bigl(\frac{\eta}{2} t\Bigr)\Bigr|^2
\e^{-2\Gamma t}.$$ -/
theorem parallelDQD_oneBody_survivalProb_gt
    (v eps uPrime : ℝ) (hgt : |eps| < v ^ 2) (t : ℝ) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    let etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
    oneElectronSurvivalProb (dqd.oneBodyResonantWavefunction parallelSymmetricDotState) t =
      (1 / 2 : ℝ) * (∑ α : Fin 2, Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
          Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)))) *
        Real.exp (-2 * Gamma * t) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set etaR : ℝ := 2 * Real.sqrt (Gamma ^ 2 - eps ^ 2)
  have hsub : 0 < Gamma ^ 2 - eps ^ 2 := by
    have hsq : eps ^ 2 < Gamma ^ 2 := by
      rw [← sq_abs eps]
      exact sq_lt_sq' (by linarith [abs_nonneg eps]) hgt
    linarith
  have hetaR_pos : 0 < etaR := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have hetaC : (etaR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hetaR_pos.ne'
  have heta_eq : dqd.eta = (etaR : ℂ) := by
    have h0 := parallelDQD_eta_of_gt v eps uPrime hgt
    dsimp only [dqd, etaR]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  rw [dqd.oneBodyResonant_survivalProb parallelSymmetricDotState t]
  have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
    rw [parallelDQD_gammaBar]
  have hexp_common :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * (t : ℂ)))) = Real.exp (-2 * Gamma * t) := by
    have harg : -((Gamma : ℂ) * (t : ℂ)) = (((-Gamma * t : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hterm : ∀ α : Fin 2,
      Complex.normSq (∑ s : BranchSign,
        (1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * parallelSymmetricDotState α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              parallelSymmetricDotState (otherDot α)) *
          Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t)) =
      (1 / 2 : ℝ) * Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
          Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) -
          Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) *
        Real.exp (-2 * Gamma * t) := by
    intro α
    have hinner :
        (∑ s : BranchSign,
          (1 / dqd.etaSigned s.flip) *
            (dqd.lambda α s.flip * parallelSymmetricDotState α +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                parallelSymmetricDotState (otherDot α)) *
            Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
          (-(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
            Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) +
            Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) := by
      rw [sum_branchSign]
      dsimp only [dqd]
      simp only [parallelDQD_vPrimeDot, parallelDQD_gamma, zero_sub,
        parallelSymmetricDotState_apply]
      have hlam_pos : (parallelDQD v eps uPrime).lambda α BranchSign.pos.flip =
          (1 / 2 : ℂ) *
            (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) - (etaR : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_pos, heta_eq]
        simp
        ring
      have hlam_neg : (parallelDQD v eps uPrime).lambda α BranchSign.neg.flip =
          (1 / 2 : ℂ) *
            (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) + (etaR : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_neg, heta_eq]
        simp
      have hexp_p :
          Complex.exp (-(((parallelDQD v eps uPrime).gammaBar : ℂ) -
              (parallelDQD v eps uPrime).etaSigned .pos / 2) * t) =
            Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              Complex.exp (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
        congr 1
        push_cast
        ring
      have hexp_n :
          Complex.exp (-(((parallelDQD v eps uPrime).gammaBar : ℂ) -
              (parallelDQD v eps uPrime).etaSigned .neg / 2) * t) =
            Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
        congr 1
        push_cast
        ring
      have hsc := sinh_cosh_combination
        (2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) (-1)
        (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [hexp_p, hexp_n, hlam_pos, hlam_neg, BranchSign.flip_pos, BranchSign.flip_neg,
        DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
      calc
        _ = -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              ((((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) + (-1)) *
                  Complex.exp (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) -
                ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) - (-1)) *
                  Complex.exp (-(((etaR / 2 : ℝ) : ℂ) * (t : ℂ)))) / 2)) := by
            dsimp only [dqd, Gamma]
            push_cast
            field_simp [hetaC]
            ring_nf
            simp only [hI2]
            ring
        _ = _ := by
            rw [hsc]
            ring
    have hneg_sq :
        Complex.normSq (-(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
            Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) +
            Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) =
          Complex.normSq ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
            Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) -
            Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) := by
      have heq :
          -(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
              Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) +
              Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) =
            -((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (etaR : ℂ)) *
              Complex.sinh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ)) -
              Complex.cosh (((etaR / 2 : ℝ) : ℂ) * (t : ℂ))) := by ring
      rw [heq, Complex.normSq_neg]
    rw [hinner, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hexp_common, hneg_sq,
      one_div, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Parallel-coupled DQD one-electron survival probability $Q^{(1)}(t)$ at the exceptional point
$\Gamma = |\epsilon|$:
$$Q^{(1)}(t) = \frac{1}{2} \sum_\alpha \bigl|(\mathrm{i}\epsilon_{\mathrm{d}\alpha} + \Gamma)t - 1
\bigr|^2 \e^{-2\Gamma t}.$$ -/
theorem parallelDQD_oneBody_survivalProb_eq
    (v eps uPrime : ℝ) (heq : v ^ 2 = |eps|) (t : ℝ) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    dqd.eta = 0 ∧
      IsOneElectronSchrodingerSol dqd
        (dqd.oneBodyResonantWavefunctionEP parallelSymmetricDotState) ∧
      oneElectronSurvivalProb (dqd.oneBodyResonantWavefunctionEP parallelSymmetricDotState) t =
        (1 / 2 : ℝ) * (∑ α : Fin 2,
          Complex.normSq ((Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) * (t : ℂ) - 1)) *
          Real.exp (-2 * Gamma * t) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  have heta0 : dqd.eta = 0 := parallelDQD_eta_eq_zero_of_abs v eps uPrime heq
  refine ⟨heta0, dqd.oneBodyResonantWavefunctionEP_isSol heta0 parallelSymmetricDotState, ?_⟩
  rw [oneElectronSurvivalProb_def]
  have hexp :
      Complex.normSq (Complex.exp (-Complex.I * dqd.oneBodyResEnergyZero * t)) =
        Real.exp (-2 * Gamma * t) := by
    have hE0 : dqd.oneBodyResEnergyZero = -Complex.I * (Gamma : ℂ) := by
      rw [oneBodyResEnergyZero_eq, parallelDQD_epsBar, parallelDQD_gammaBar]
      simp [Gamma]
    have harg : -Complex.I * dqd.oneBodyResEnergyZero * t = (((-Gamma * t : ℝ) : ℂ)) := by
      rw [hE0]
      push_cast
      ring_nf
      simp [Complex.I_sq]
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hterm : ∀ α : Fin 2,
      Complex.normSq ((dqd.oneBodyResonantWavefunctionEP parallelSymmetricDotState).dot α t) =
        (1 / 2 : ℝ) *
          Complex.normSq ((Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) * (t : ℂ) - 1) *
          Real.exp (-2 * Gamma * t) := by
    intro α
    rw [DoubleQuantumDot.oneBodyResonantWavefunctionEP_dot, oneBodyResonantDotEP_eq]
    have hlam0 : dqd.lambdaZero α = Complex.I * (dqd.epsD α : ℂ) := by
      rw [lambdaZero_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma]
      simp
      ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hlin :
        -((dqd.lambdaZero α * parallelSymmetricDotState α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              parallelSymmetricDotState (otherDot α)) * (t : ℂ) -
          parallelSymmetricDotState α) =
        -((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) * (t : ℂ) - 1) := by
      dsimp only [dqd] at hlam0 ⊢
      rw [hlam0, parallelDQD_vPrimeDot, parallelDQD_gamma]
      simp_rw [parallelSymmetricDotState_apply]
      dsimp only [Gamma]
      push_cast
      ring_nf
      simp only [hI2]
      ring
    rw [hlin, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal,
      hexp, one_div, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Parallel-coupled DQD one-electron survival probability $Q^{(1)}(t)$ for $\Gamma < |\epsilon|$:
$$Q^{(1)}(t) = \frac{1}{2} \sum_\alpha \Bigl|
\frac{2(\mathrm{i}\epsilon_{\mathrm{d}\alpha} + \Gamma)}{\zeta}
\sin\Bigl(\frac{\zeta}{2} t\Bigr) - \cos\Bigl(\frac{\zeta}{2} t\Bigr)\Bigr|^2
\e^{-2\Gamma t}.$$ -/
theorem parallelDQD_oneBody_survivalProb_lt
    (v eps uPrime : ℝ) (hlt : v ^ 2 < |eps|) (t : ℝ) :
    let dqd : DoubleQuantumDot := parallelDQD v eps uPrime
    let Gamma : ℝ := v ^ 2
    let zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
    oneElectronSurvivalProb (dqd.oneBodyResonantWavefunction parallelSymmetricDotState) t =
      (1 / 2 : ℝ) * (∑ α : Fin 2, Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
          Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)))) *
        Real.exp (-2 * Gamma * t) := by
  dsimp only
  set dqd : DoubleQuantumDot := parallelDQD v eps uPrime
  set Gamma : ℝ := v ^ 2
  set zeta : ℝ := 2 * Real.sqrt (eps ^ 2 - Gamma ^ 2)
  have hsub : 0 < eps ^ 2 - Gamma ^ 2 := by
    have hsq : Gamma ^ 2 < eps ^ 2 := by
      rw [← sq_abs eps]
      exact sq_lt_sq' (by linarith [sq_nonneg v]) hlt
    linarith
  have hzeta_pos : 0 < zeta := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsub)
  have hzetaC : (zeta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzeta_pos.ne'
  have heta_eq : dqd.eta = Complex.I * (zeta : ℂ) := by
    have h0 := parallelDQD_eta_of_lt v eps uPrime hlt
    dsimp only [dqd, zeta]
    rw [h0, show v ^ 4 = Gamma ^ 2 by dsimp only [Gamma]; ring]
    push_cast
    rfl
  rw [dqd.oneBodyResonant_survivalProb parallelSymmetricDotState t]
  have hgb : (dqd.gammaBar : ℂ) = (Gamma : ℂ) := by
    rw [parallelDQD_gammaBar]
  have hexp_common :
      Complex.normSq (Complex.exp (-((Gamma : ℂ) * (t : ℂ)))) = Real.exp (-2 * Gamma * t) := by
    have harg : -((Gamma : ℂ) * (t : ℂ)) = (((-Gamma * t : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have hterm : ∀ α : Fin 2,
      Complex.normSq (∑ s : BranchSign,
        (1 / dqd.etaSigned s.flip) *
          (dqd.lambda α s.flip * parallelSymmetricDotState α +
            Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              parallelSymmetricDotState (otherDot α)) *
          Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t)) =
      (1 / 2 : ℝ) * Complex.normSq
        ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
          Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) -
          Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) *
        Real.exp (-2 * Gamma * t) := by
    intro α
    have hinner :
        (∑ s : BranchSign,
          (1 / dqd.etaSigned s.flip) *
            (dqd.lambda α s.flip * parallelSymmetricDotState α +
              Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                parallelSymmetricDotState (otherDot α)) *
            Complex.exp (-((dqd.gammaBar : ℂ) - dqd.etaSigned s / 2) * t)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
          (-(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
            Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) +
            Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) := by
      rw [sum_branchSign]
      dsimp only [dqd]
      simp only [parallelDQD_vPrimeDot, parallelDQD_gamma, zero_sub,
        parallelSymmetricDotState_apply]
      have hlam_pos : (parallelDQD v eps uPrime).lambda α BranchSign.pos.flip =
          (1 / 2 : ℂ) * (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) -
            Complex.I * (zeta : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_pos, heta_eq]
        simp
        ring
      have hlam_neg : (parallelDQD v eps uPrime).lambda α BranchSign.neg.flip =
          (1 / 2 : ℂ) * (Complex.I * (2 * ((parallelDQD v eps uPrime).epsD α : ℂ)) +
            Complex.I * (zeta : ℂ)) := by
        rw [lambda_eq, parallelDQD_deltaEps, parallelDQD_deltaGamma,
          DoubleQuantumDot.etaSigned_flip, DoubleQuantumDot.etaSigned_neg, heta_eq]
        simp
      have hexp_p :
          Complex.exp (-(((parallelDQD v eps uPrime).gammaBar : ℂ) -
              (parallelDQD v eps uPrime).etaSigned .pos / 2) * t) =
            Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_pos, heta_eq]
        congr 1
        push_cast
        ring
      have hexp_n :
          Complex.exp (-(((parallelDQD v eps uPrime).gammaBar : ℂ) -
              (parallelDQD v eps uPrime).etaSigned .neg / 2) * t) =
            Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add, hgb, DoubleQuantumDot.etaSigned_neg, heta_eq]
        congr 1
        push_cast
        ring
      have hsc := sin_cos_combination
        (2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) (-1)
        (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [hexp_p, hexp_n, hlam_pos, hlam_neg, BranchSign.flip_pos, BranchSign.flip_neg,
        DoubleQuantumDot.etaSigned_pos, DoubleQuantumDot.etaSigned_neg, heta_eq]
      calc
        _ = -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((Gamma : ℂ) * (t : ℂ))) *
              ((((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) +
                  Complex.I * (-1)) *
                  Complex.exp (Complex.I * (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) -
                ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) -
                  Complex.I * (-1)) *
                  Complex.exp (-Complex.I * (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)))) /
                (2 * Complex.I))) := by
            dsimp only [dqd, Gamma]
            push_cast
            field_simp [hzetaC, Complex.I_ne_zero]
            ring_nf
            simp only [hI2]
            ring
        _ = _ := by
            rw [hsc]
            ring
    have hneg_sq :
        Complex.normSq (-(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
            Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) +
            Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) =
          Complex.normSq ((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
            Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) -
            Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) := by
      have heq :
          -(2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
              Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) +
              Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) =
            -((2 * (Complex.I * (dqd.epsD α : ℂ) + (Gamma : ℂ)) / (zeta : ℂ)) *
              Complex.sin (((zeta / 2 : ℝ) : ℂ) * (t : ℂ)) -
              Complex.cos (((zeta / 2 : ℝ) : ℂ) * (t : ℂ))) := by ring
      rw [heq, Complex.normSq_neg]
    rw [hinner, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hexp_common, hneg_sq,
      one_div, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

end Papers.arxiv_2403_10251
