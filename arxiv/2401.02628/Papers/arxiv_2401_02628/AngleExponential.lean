module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.NonlocalNonlinearity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Linearized Plate Operator, Mean Energy, and Angle Exponential

This module formalizes the linearized plate operator $\mathcal{L}(\varepsilon, \omega, u)$,
the mean energy constant $\iota(u)$, and the Banach algebra exponential $\exp(w)$ in
$H^{\rho, s}_\varphi$ from Section 3.1 of
`arXiv:2401.02628v3`:
1. The linearized plate operator $\mathcal{L}(\varepsilon, \omega, u) =
   \mathrm{D}\mathcal{F}(\varepsilon, \omega, u)$ (`\label{linearized}`, lines 314–325).
2. The mean energy constant $\iota(u) = \frac{\alpha}{(2\pi)^\nu} \int_{\mathbb{T}^\nu}
   b(\varphi)\,\mathrm{d}\varphi$ (`\eqref{coe}`, Proposition 3.1(i), line 430).
3. The Banach algebra exponential $\exp(w)$ in $H^{\rho, s}_\varphi$ together with its
   directional derivative identity $(\omega \cdot \nabla_\varphi)\exp(w) = \exp(w) \star
   (\omega \cdot \nabla_\varphi w)$ (lines 434, 477–482).

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 314–485):
- `\label{linearized}` (lines 314–325): `linearizedBeamOp`, `linearizedBeamOp_apply`,
  `hasFDerivAt_beamNonlinearOp`.
- Proposition 3.1(i), `\label{coe}` (lines 353–356, 430): `meanEnergy`, `meanEnergy_def`,
  `ofReal_meanEnergy`, `meanEnergy_nonneg`, `abs_meanEnergy_le`, `energyAngle_inclusion`,
  `meanEnergy_inclusion`.
- Banach algebra exponential (lines 434, 477–482): `anglePow`, `angleExp`, `norm_angleExp_le`,
  `norm_angleExp_sub_one_le`, `mulAngle_angleExp_neg`, `mulAngle_neg_angleExp`,
  `summable_angle_conv_pair`, `summable_angleZeroMean_conv_pair`,
  `omegaDerivAngle_mulAngle`, `inclusionAngle_angleExp`, `omegaDerivAngle_angleExp`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — Linearized operator $\mathcal{L}(\varepsilon,\omega,u)$ -/

section LinearizedOperator

/-- Linearized beam operator $\mathcal{L}(\varepsilon,\omega,u) :
\widetilde{H}^{\rho,s+4}_0 \to \widetilde{H}^{\rho,s}_0$ given by
$\mathcal{L}(\varepsilon,\omega,u) h = \mathcal{L}_{\varepsilon,\omega} h +
\varepsilon^{2p} \alpha \mathrm{D}F(u)[h]$ (`\label{linearized}`, lines 314–325). -/
noncomputable def linearizedBeamOp {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  constBeamOp lam mu ε ω + (ε ^ (2 * p) * α) • beamNonlinDeriv hρ hs lam ω u

lemma linearizedBeamOp_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    linearizedBeamOp hρ hs lam mu α p ε ω u =
      constBeamOp lam mu ε ω + (ε ^ (2 * p) * α) • beamNonlinDeriv hρ hs lam ω u := by
  rfl

/-- Explicit expansion of `linearizedBeamOp` into differential, energy, and remainder terms
(`\label{linearized}`, lines 319–325). -/
theorem linearizedBeamOp_apply {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    linearizedBeamOp hρ hs lam mu α p ε ω u h =
      (omegaDerivSqZeroMean ω) (inclusionZeroMean le_rfl (by linarith) h) +
        lam • spatialBiharmZeroMean h -
        mu • spatialLapZeroMean (inclusionZeroMean le_rfl (by linarith) h) +
        ε • (omegaDerivZeroMean ω) (inclusionZeroMean le_rfl (by linarith) h) +
        (ε ^ (2 * p) * α) •
          (smulAngleZeroMean hρ hs
              (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
              ((omegaDerivZeroMean ω) (inclusionZeroMean le_rfl (by linarith) h)) +
            beamRemainderOp hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h)) := by
  ext ⟨k, j⟩
  rw [linearizedBeamOp_def, add_apply, smul_apply,
    BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_smul,
    coeff_constBeamOp_diagBeamSymbol lam mu p, beamNonlinDeriv_apply]
  simp only [BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_sub,
    BeamZeroMeanSpace.coeff_smul, diagBeamSymbol_def, coeff_omegaDerivSqZeroMean,
    coeff_spatialBiharmZeroMean, coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean,
    coeff_inclusionZeroMean]
  push_cast
  ring

/-- Fréchet differentiability of $\mathcal{F}(\varepsilon,\omega,\cdot) :
\widetilde{H}^{\rho,s+4}_0 \to \widetilde{H}^{\rho,s}_0$ with derivative
$\mathrm{D}\mathcal{F}(\varepsilon,\omega,u) = \mathcal{L}(\varepsilon,\omega,u)$
(line 317). -/
theorem hasFDerivAt_beamNonlinearOp {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (lam mu α p ε : ℝ)
    (g : BeamZeroMeanSpace ν d ρ s) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    HasFDerivAt (beamNonlinearOp hρ hs lam mu α p ε ω g)
      (linearizedBeamOp hρ hs lam mu α p ε ω u) u := by
  have hfn : beamNonlinearOp hρ hs lam mu α p ε ω g =
      fun v ↦ (constBeamOp lam mu ε ω v + (ε ^ (2 * p) * α) • beamNonlin hρ hs lam ω v) -
        (ε ^ (2 - p)) • g := by
    ext v : 1
    exact beamNonlinearOp_def hρ hs lam mu α p ε ω g v
  rw [hfn]
  exact (((constBeamOp lam mu ε ω).hasFDerivAt).add
    ((hasFDerivAt_beamNonlin hρ hs lam hω u).const_smul (ε ^ (2 * p) * α))).sub_const _

end LinearizedOperator

/-! ### Part 2 — Mean energy constant $\iota(u)$ (`\eqref{coe}`, line 430) -/

section MeanEnergy

/-- Mean energy constant $\iota(u) = \frac{\alpha}{(2\pi)^\nu} \int_{\mathbb{T}^\nu}
b(\varphi)\,\mathrm{d}\varphi = \alpha\,\mathrm{Re}((b(u))_0)$ (line 430). -/
noncomputable def meanEnergy {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) : ℝ :=
  α * ((energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).coeff 0).re

lemma meanEnergy_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    meanEnergy hρ hs lam α ω u =
      α * ((energyAngle hρ hs lam ω
        (inclusionZeroMean le_rfl (by linarith) u)).coeff 0).re := by
  rfl

/-- Complex coercion of `meanEnergy` equals $\alpha (b(u))_0$. -/
lemma ofReal_meanEnergy {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    (meanEnergy hρ hs lam α ω u : ℂ) =
      (α : ℂ) * (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).coeff 0 := by
  rw [meanEnergy_def, Complex.ofReal_mul]
  congr 1
  have hconj := (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).conj_symm 0
  rw [neg_zero, Complex.star_def] at hconj
  exact Complex.conj_eq_iff_re.mp hconj.symm

/-- Nonnegativity $\iota(u) \ge 0$ when $\lambda \ge 0$ and $\alpha \ge 0$. -/
theorem meanEnergy_nonneg {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    0 ≤ meanEnergy hρ hs lam α ω u :=
  mul_nonneg hα
    (coeff_energyAngle_zero_re_nonneg hρ hs hlam ω (inclusionZeroMean le_rfl (by linarith) u))

/-- Proposition 3.1(i) (`\eqref{coe}`, line 355):
$|\iota(u)| \le |\alpha| C_E(\nu, d, s, \lambda) \|u\|_{\rho,s+4}^2$. -/
theorem abs_meanEnergy_le {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam α : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    |meanEnergy hρ hs lam α ω u| ≤ |α| * energyInnerConst ν d s lam * ‖u‖ ^ 2 := by
  rw [meanEnergy_def, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  have hbd := BeamAngleSpace.norm_coeff_le
    (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)) 0
  simp only [intL1Norm_zero, Nat.cast_zero, mul_zero, Real.exp_zero, angleBracket_zero,
    Real.one_rpow, mul_one] at hbd
  exact (Complex.abs_re_le_norm _).trans
    (hbd.trans (norm_energyAngle_of_add_four_le hρ hs lam hω u))

/-- `energyAngle` commutes with `inclusionAngle` and `inclusionZeroMean`. -/
theorem energyAngle_inclusion {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 2)) :
    inclusionAngle hρ_le hs_le (energyAngle hρ hs lam ω u) =
      energyAngle hρ' hs' lam ω (inclusionZeroMean hρ_le (by linarith) u) := by
  ext k
  simp only [energyAngle_def, energyInnerAngle_def, coeff_inclusionAngle,
    BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul, coeff_spatialInnerAngle,
    coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]

/-- `meanEnergy` is invariant under `inclusionZeroMean`. -/
theorem meanEnergy_inclusion {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    meanEnergy hρ' hs' lam α ω (inclusionZeroMean hρ_le (by linarith) u) =
      meanEnergy hρ hs lam α ω u := by
  rw [meanEnergy_def, meanEnergy_def]
  have h1 : (energyAngle hρ' hs' lam ω
        (inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (s' := s' + 4) hρ_le (by linarith) u))).coeff 0 =
      (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).coeff 0 := by
    simp [energyAngle_def, energyInnerAngle_def, coeff_spatialInnerAngle,
      coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
  rw [h1]

end MeanEnergy

/-! ### Part 3 — Banach algebra exponential $\exp(w)$ in $H^{\rho,s}_\varphi$ -/

section AngleExponential

/-- The algebra constant $C_{\mathrm{alg},\varphi}(\nu, s) \ge 1$. -/
lemma one_le_angleAlgConst {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) :
    1 ≤ angleAlgConst ν s := by
  have hsum : 1 ≤ ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s)) := by
    have h0 : angleBracket (0 : Fin ν → ℤ) ^ (-(2 * s)) ≤
        ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s)) :=
      Summable.le_tsum (summable_angleBracket_rpow_neg hs) 0 fun _ _ ↦
        Real.rpow_nonneg (angleBracket_pos _).le _
    simpa [angleBracket_zero] using h0
  have hsqrt : 1 ≤ Real.sqrt (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) := Real.sqrt_le_sqrt hsum
  have hpow : (1 : ℝ) ≤ 2 ^ (s + 1) :=
    Real.one_le_rpow one_le_two (by linarith [show (0 : ℝ) ≤ (ν : ℝ) / 2 by positivity])
  rw [angleAlgConst_def]
  nlinarith

/-- Banach algebra powers $w^{\star n} \in H^{\rho,s}_\varphi$. -/
noncomputable def anglePow {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) : ℕ → BeamAngleSpace ν ρ s
  | 0 => oneAngle
  | n + 1 => mulAngle hρ hs (anglePow hρ hs w n) w

@[simp]
lemma anglePow_zero {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) : anglePow hρ hs w 0 = oneAngle := by
  rfl

@[simp]
lemma anglePow_succ {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) (n : ℕ) :
    anglePow hρ hs w (n + 1) = mulAngle hρ hs (anglePow hρ hs w n) w := by
  rfl

/-- Norm bound $\|w^{\star n}\|_{\varphi,\rho,s} \le (C_\varphi \|w\|_{\varphi,\rho,s})^n$. -/
theorem norm_anglePow_le {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) (n : ℕ) :
    ‖anglePow hρ hs w n‖ ≤ (angleAlgConst ν s * ‖w‖) ^ n := by
  induction n with
  | zero => simp [norm_oneAngle]
  | succ n ih =>
    calc ‖anglePow hρ hs w (n + 1)‖
        ≤ angleAlgConst ν s * ‖anglePow hρ hs w n‖ * ‖w‖ := norm_mulAngle_le hρ hs _ w
      _ ≤ angleAlgConst ν s * (angleAlgConst ν s * ‖w‖) ^ n * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ih (angleAlgConst_pos hs).le) (norm_nonneg w)
      _ = (angleAlgConst ν s * ‖w‖) ^ (n + 1) := by ring

private lemma summable_norm_angleExp {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    Summable fun n : ℕ ↦ ‖((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (angleAlgConst ν s * ‖w‖))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_anglePow_le hρ hs w n) (by positivity)

/-- Summability of the exponential series $\sum_{n=0}^\infty \frac{1}{n!} w^{\star n}$
in $H^{\rho,s}_\varphi$. -/
theorem summable_angleExp {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n :=
  (summable_norm_angleExp hρ hs w).of_norm

/-- Exponential map $\exp(w) = \sum_{n=0}^\infty \frac{1}{n!} w^{\star n} \in
H^{\rho,s}_\varphi$ (lines 434, 477). -/
noncomputable def angleExp {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) : BeamAngleSpace ν ρ s :=
  ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n

lemma angleExp_def {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    angleExp hρ hs w = ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n := by
  rfl

/-- Upper bound $\|\exp(w)\|_{\varphi,\rho,s} \le \exp(C_\varphi \|w\|_{\varphi,\rho,s})$. -/
theorem norm_angleExp_le {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    ‖angleExp hρ hs w‖ ≤ Real.exp (angleAlgConst ν s * ‖w‖) := by
  have hsum_n := summable_norm_angleExp hρ hs w
  rw [angleExp_def]
  calc ‖∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n‖
      ≤ ∑' n : ℕ, ‖((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs w n‖ :=
        norm_tsum_le_tsum_norm hsum_n
    _ ≤ ∑' n : ℕ, (angleAlgConst ν s * ‖w‖) ^ n / (Nat.factorial n : ℝ) :=
        Summable.tsum_le_tsum (fun n ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_anglePow_le hρ hs w n) (by positivity))
          hsum_n (Real.summable_pow_div_factorial _)
    _ = Real.exp (angleAlgConst ν s * ‖w‖) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]

/-- Deviation bound $\|\exp(w) - 1\|_{\varphi,\rho,s} \le C_\varphi \|w\|_{\varphi,\rho,s}
\exp(C_\varphi \|w\|_{\varphi,\rho,s})$ (lines 479–482). -/
theorem norm_angleExp_sub_one_le {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    ‖angleExp hρ hs w - oneAngle‖ ≤
      angleAlgConst ν s * ‖w‖ * Real.exp (angleAlgConst ν s * ‖w‖) := by
  have hsum := summable_angleExp hρ hs w
  have hsplit : angleExp hρ hs w - oneAngle =
      ∑' n : ℕ, ((Nat.factorial (n + 1) : ℝ)⁻¹) • anglePow hρ hs w (n + 1) := by
    rw [angleExp_def, hsum.tsum_eq_zero_add]
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hshift_n : Summable fun n : ℕ ↦
      ‖((Nat.factorial (n + 1) : ℝ)⁻¹) • anglePow hρ hs w (n + 1)‖ :=
    (summable_nat_add_iff 1).mpr (summable_norm_angleExp hρ hs w)
  let x : ℝ := angleAlgConst ν s * ‖w‖
  have hx : 0 ≤ x := mul_nonneg (angleAlgConst_pos hs).le (norm_nonneg w)
  have hterm : ∀ n : ℕ,
      ‖((Nat.factorial (n + 1) : ℝ)⁻¹) • anglePow hρ hs w (n + 1)‖ ≤
      x * (x ^ n / (Nat.factorial n : ℝ)) := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : (Nat.factorial (n + 1) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    calc (Nat.factorial (n + 1) : ℝ)⁻¹ * ‖anglePow hρ hs w (n + 1)‖
        ≤ (Nat.factorial n : ℝ)⁻¹ * x ^ (n + 1) :=
          mul_le_mul hfac (norm_anglePow_le hρ hs w (n + 1)) (norm_nonneg _) (by positivity)
      _ = x * (x ^ n / (Nat.factorial n : ℝ)) := by rw [pow_succ']; ring
  calc ‖∑' n : ℕ, ((Nat.factorial (n + 1) : ℝ)⁻¹) • anglePow hρ hs w (n + 1)‖
      ≤ ∑' n : ℕ, ‖((Nat.factorial (n + 1) : ℝ)⁻¹) • anglePow hρ hs w (n + 1)‖ :=
        norm_tsum_le_tsum_norm hshift_n
    _ ≤ ∑' n : ℕ, x * (x ^ n / (Nat.factorial n : ℝ)) :=
        Summable.tsum_le_tsum hterm hshift_n ((Real.summable_pow_div_factorial x).mul_left x)
    _ = x * Real.exp x := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]

private noncomputable def mulAngleLeftCLM {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) : BeamAngleSpace ν ρ s →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun b ↦ mulAngle hρ hs a b
       map_add' := mulAngle_add_right hρ hs a
       map_smul' := fun r b ↦ mulAngle_smul_right hρ hs r a b } :
      BeamAngleSpace ν ρ s →ₗ[ℝ] BeamAngleSpace ν ρ s)
    (angleAlgConst ν s * ‖a‖)
    (fun b ↦ norm_mulAngle_le hρ hs a b)

/-- Right convolution multiplication operator $a \mapsto a \star b$ on $H^{\rho,s}_\varphi$. -/
noncomputable def mulAngleRightCLM {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν ρ s) : BeamAngleSpace ν ρ s →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun a ↦ mulAngle hρ hs a b
       map_add' := fun a₁ a₂ ↦ mulAngle_add_left hρ hs a₁ a₂ b
       map_smul' := fun r a ↦ mulAngle_smul_left hρ hs r a b } :
      BeamAngleSpace ν ρ s →ₗ[ℝ] BeamAngleSpace ν ρ s)
    (angleAlgConst ν s * ‖b‖)
    (fun a ↦ (norm_mulAngle_le hρ hs a b).trans_eq (by ring))

@[simp]
lemma mulAngleRightCLM_apply {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (b a : BeamAngleSpace ν ρ s) :
    mulAngleRightCLM hρ hs b a = mulAngle hρ hs a b := by
  rfl

private lemma anglePow_add {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w₁ w₂ : BeamAngleSpace ν ρ s) (n : ℕ) :
    ((Nat.factorial n : ℝ)⁻¹) • anglePow hρ hs (w₁ + w₂) n =
      ∑ m ∈ Finset.range (n + 1),
        mulAngle hρ hs (((Nat.factorial m : ℝ)⁻¹) • anglePow hρ hs w₁ m)
          (((Nat.factorial (n - m) : ℝ)⁻¹) • anglePow hρ hs w₂ (n - m)) := by
  have hbinom : anglePow hρ hs (w₁ + w₂) n =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) •
          mulAngle hρ hs (anglePow hρ hs w₁ m) (anglePow hρ hs w₂ (n - m)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [anglePow_succ, ih]
      have hmul_sum :
          mulAngle hρ hs
            (∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℝ) •
                mulAngle hρ hs (anglePow hρ hs w₁ m) (anglePow hρ hs w₂ (n - m)))
            (w₁ + w₂) =
          (∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℝ) •
                mulAngle hρ hs (anglePow hρ hs w₁ (m + 1)) (anglePow hρ hs w₂ (n - m))) +
            (∑ m ∈ Finset.range (n + 1),
              (Nat.choose n m : ℝ) •
                mulAngle hρ hs (anglePow hρ hs w₁ m) (anglePow hρ hs w₂ (n + 1 - m))) := by
        change (mulAngleRightCLM hρ hs (w₁ + w₂)) _ = _
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [mulAngleRightCLM_apply, mulAngle_add_right, mulAngle_smul_left, mulAngle_smul_left]
        refine congr_arg₂ (fun x y : BeamAngleSpace ν ρ s ↦ x + y) ?_ ?_
        · congr 1
          rw [mulAngle_assoc, mulAngle_comm hρ hs (anglePow hρ hs w₂ (n - m)) w₁,
            ← mulAngle_assoc, ← anglePow_succ]
        · congr 1
          rw [mulAngle_assoc, Nat.sub_add_comm hm_le, ← anglePow_succ]
      rw [hmul_sum, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right,
        Nat.choose_self, Nat.sub_self, Nat.sub_zero]
      have hrhs :
          (∑ m ∈ Finset.range (n + 1 + 1),
            (Nat.choose (n + 1) m : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ m) (anglePow hρ hs w₂ (n + 1 - m))) =
          ((∑ m ∈ Finset.range n,
            (Nat.choose (n + 1) (m + 1) : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ (m + 1))
                (anglePow hρ hs w₂ (n + 1 - (m + 1)))) +
            (Nat.choose (n + 1) (n + 1) : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ (n + 1))
                (anglePow hρ hs w₂ (n + 1 - (n + 1)))) +
          (Nat.choose (n + 1) 0 : ℝ) •
            mulAngle hρ hs (anglePow hρ hs w₁ 0) (anglePow hρ hs w₂ (n + 1 - 0)) := by
        rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
      rw [hrhs, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero]
      have hmid :
          (∑ m ∈ Finset.range n,
            (Nat.choose (n + 1) (m + 1) : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ (m + 1))
                (anglePow hρ hs w₂ (n + 1 - (m + 1)))) =
          (∑ m ∈ Finset.range n,
            (Nat.choose n m : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ (m + 1)) (anglePow hρ hs w₂ (n - m))) +
          (∑ m ∈ Finset.range n,
            (Nat.choose n (m + 1) : ℝ) •
              mulAngle hρ hs (anglePow hρ hs w₁ (m + 1)) (anglePow hρ hs w₂ (n - m))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Nat.choose_succ_succ, Nat.cast_add, add_smul, Nat.succ_sub_succ]
      rw [hmid]
      simp only [Nat.cast_one, one_smul, Nat.succ_sub_succ]
      ac_rfl
  rw [hbinom, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [mulAngle_smul_left, mulAngle_smul_right, smul_smul, smul_smul]
  congr 1
  have hfac : (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hnm_ne : (Nat.factorial (n - m) : ℝ) ≠ 0 := by positivity
  rw [← hfac]
  field_simp [hm_ne, hnm_ne]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm_le))

/-- Multiplicative inverse property $\exp(w) \star \exp(-w) = 1$ in $H^{\rho,s}_\varphi$. -/
theorem mulAngle_angleExp_neg {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs (angleExp hρ hs w) (angleExp hρ hs (-w)) = oneAngle := by
  let a : ℕ → BeamAngleSpace ν ρ s := fun m ↦ ((Nat.factorial m : ℝ)⁻¹) • anglePow hρ hs w m
  let b : ℕ → BeamAngleSpace ν ρ s := fun k ↦ ((Nat.factorial k : ℝ)⁻¹) • anglePow hρ hs (-w) k
  set C : ℝ := angleAlgConst ν s
  have hC : 0 ≤ C := (angleAlgConst_pos hs).le
  have ha := summable_angleExp hρ hs w
  have hb := summable_angleExp hρ hs (-w)
  have ha_n : Summable fun m : ℕ ↦ ‖a m‖ := summable_norm_angleExp hρ hs w
  have hb_n : Summable fun k : ℕ ↦ ‖b k‖ := summable_norm_angleExp hρ hs (-w)
  have hprod : Summable fun p : ℕ × ℕ ↦ mulAngle hρ hs (a p.1) (b p.2) := by
    refine Summable.of_norm_bounded
      (g := fun p : ℕ × ℕ ↦ (C * ‖a p.1‖) * ‖b p.2‖)
      ((ha_n.mul_left C).mul_of_nonneg hb_n
        (fun _ ↦ mul_nonneg hC (norm_nonneg _)) (fun _ ↦ norm_nonneg _))
      fun p ↦ norm_mulAngle_le hρ hs (a p.1) (b p.2)
  have hstep1 : mulAngle hρ hs (∑' m, a m) (∑' k, b k) =
      ∑' p : ℕ × ℕ, mulAngle hρ hs (a p.1) (b p.2) := by
    change (mulAngleRightCLM hρ hs (∑' k, b k)) (∑' m, a m) = _
    rw [(mulAngleRightCLM hρ hs (∑' k, b k)).map_tsum ha, hprod.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    exact (mulAngleLeftCLM hρ hs (a m)).map_tsum hb
  let e : (Σ n : ℕ, Finset.range (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, m, _⟩ ↦ (m, n - m)
      invFun := fun ⟨m, k⟩ ↦
        ⟨m + k, m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right m k))⟩
      left_inv := fun ⟨n, m, hm⟩ ↦ by
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        ext
        · exact Nat.add_sub_of_le hm_le
        · rfl
      right_inv := fun ⟨m, k⟩ ↦ by ext <;> simp }
  rw [angleExp_def, angleExp_def, hstep1, ← e.tsum_eq]
  have hzero : ∀ n : ℕ,
      (∑ m : Finset.range (n + 1), mulAngle hρ hs (a m.1) (b (n - m.1))) =
        if n = 0 then oneAngle else 0 := fun n ↦ by
    rw [Finset.sum_coe_sort (Finset.range (n + 1))
      (fun m ↦ mulAngle hρ hs (a m) (b (n - m))), ← anglePow_add hρ hs w (-w) n, add_neg_cancel]
    cases n with
    | zero => simp
    | succ n =>
      have hp0 : anglePow hρ hs (0 : BeamAngleSpace ν ρ s) (n + 1) = 0 := by
        ext k; simp [anglePow_succ, coeff_mulAngle]
      rw [hp0, smul_zero, ite_eq_right (Nat.succ_ne_zero n)]
  have hrow : ∀ n : ℕ,
      Summable fun m : Finset.range (n + 1) ↦ mulAngle hρ hs (a m.1) (b (n - m.1)) :=
    fun _ ↦ (hasSum_fintype _).summable
  calc ∑' c : Σ n : ℕ, Finset.range (n + 1), mulAngle hρ hs (a (e c).1) (b (e c).2)
      = ∑' n : ℕ,
          ∑' m : Finset.range (n + 1), mulAngle hρ hs (a m.1) (b (n - m.1)) :=
        Summable.tsum_sigma' hrow (e.summable_iff.mpr hprod)
    _ = ∑' n : ℕ,
          ∑ m : Finset.range (n + 1), mulAngle hρ hs (a m.1) (b (n - m.1)) :=
        tsum_congr fun n ↦ tsum_fintype _
    _ = ∑' n : ℕ, if n = 0 then oneAngle else 0 := tsum_congr hzero
    _ = oneAngle := tsum_ite_eq 0 (fun _ : ℕ ↦ oneAngle)

/-- Commuted inverse identity $\exp(-w) \star \exp(w) = 1$ in $H^{\rho,s}_\varphi$. -/
theorem mulAngle_neg_angleExp {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs (angleExp hρ hs (-w)) (angleExp hρ hs w) = oneAngle := by
  rw [mulAngle_comm, mulAngle_angleExp_neg]

/-- Summability of the convolution product $l \mapsto a_{k-l} b_l$ for elements of
$H^{\rho,s}_\varphi$. -/
theorem summable_angle_conv_pair {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a b : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    Summable fun l : Fin ν → ℤ ↦ a.coeff (k - l) * b.coeff l := by
  have hs_nn : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) ν]
  have h_l2 : ∀ u : BeamAngleSpace ν ρ s, Summable fun m : Fin ν → ℤ ↦ ‖u.coeff m‖ ^ 2 :=
    fun u ↦ u.summable_norm_sq.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ by
      have hw1 : 1 ≤ Real.exp (2 * ρ * (intL1Norm m : ℝ)) * angleBracket m ^ (2 * s) :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ) (Nat.cast_nonneg _)))
          (Real.one_le_rpow (one_le_angleBracket m) (by positivity))
      rw [mul_assoc]
      exact le_mul_of_one_le_right (sq_nonneg _) hw1
  have ha_shift : Summable fun l : Fin ν → ℤ ↦ ‖a.coeff (k - l)‖ ^ 2 := by
    simpa only [Equiv.subLeft_apply] using
      (show Summable fun l : Fin ν → ℤ ↦ ‖a.coeff ((Equiv.subLeft k) l)‖ ^ 2 from
        (Equiv.subLeft k).summable_iff.mpr (h_l2 a))
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((ha_shift.add (h_l2 b)).div_const 2)).of_norm
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a.coeff (k - l)‖ - ‖b.coeff l‖)]

/-- Summability of the convolution product $l \mapsto a_{k-l} w_{l,j}$ between
$H^{\rho,s}_\varphi$ and $\widetilde{H}^{\rho,s}_0$. -/
theorem summable_angleZeroMean_conv_pair {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    Summable fun l : Fin ν → ℤ ↦ a.coeff (k - l) * w.coeff (l, j) := by
  have hs_nn : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) ν]
  have ha_l2 : Summable fun l : Fin ν → ℤ ↦ ‖a.coeff (k - l)‖ ^ 2 := by
    have ha0 : Summable fun m : Fin ν → ℤ ↦ ‖a.coeff m‖ ^ 2 :=
      a.summable_norm_sq.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ by
        have hw1 : 1 ≤ Real.exp (2 * ρ * (intL1Norm m : ℝ)) * angleBracket m ^ (2 * s) :=
          one_le_mul_of_one_le_of_one_le
            (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ) (Nat.cast_nonneg _)))
            (Real.one_le_rpow (one_le_angleBracket m) (by positivity))
        rw [mul_assoc]
        exact le_mul_of_one_le_right (sq_nonneg _) hw1
    simpa only [Equiv.subLeft_apply] using
      (show Summable fun l : Fin ν → ℤ ↦ ‖a.coeff ((Equiv.subLeft k) l)‖ ^ 2 from
        (Equiv.subLeft k).summable_iff.mpr ha0)
  have hw_l2 : Summable fun l : Fin ν → ℤ ↦ ‖w.coeff (l, j)‖ ^ 2 := by
    have hinj : Function.Injective (fun l : Fin ν → ℤ ↦ (l, j)) :=
      fun _ _ hq ↦ (Prod.mk.inj hq).1
    refine (w.summable_norm_sq.comp_injective hinj).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun l ↦ ?_
    dsimp only [Function.comp_apply]
    have hexp : 1 ≤ Real.exp (2 * ρ * ((intL1Norm l : ℝ) + spatialFreqNorm j)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ)
        (add_nonneg (Nat.cast_nonneg _) (spatialFreqNorm_nonneg _)))
    have hbr : 1 ≤ spatiotemporalBracket l j ^ (2 * s) :=
      Real.one_le_rpow (one_le_spatiotemporalBracket l j) (by positivity)
    have hw1 : 1 ≤ Real.exp (2 * ρ * ((intL1Norm l : ℝ) + spatialFreqNorm j)) *
        spatiotemporalBracket l j ^ (2 * s) :=
      one_le_mul_of_one_le_of_one_le hexp hbr
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) hw1
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((ha_l2.add hw_l2).div_const 2)).of_norm
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a.coeff (k - l)‖ - ‖w.coeff (l, j)‖)]

/-- Leibniz product rule for $\omega \cdot \nabla_\varphi$ on `mulAngle`. -/
theorem omegaDerivAngle_mulAngle {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (a b : BeamAngleSpace ν ρ (s + 1)) :
    omegaDerivAngle ω (mulAngle hρ (by linarith) a b) =
      mulAngle hρ hs (omegaDerivAngle ω a) (inclusionAngle le_rfl (by linarith) b) +
        mulAngle hρ hs (inclusionAngle le_rfl (by linarith) a) (omegaDerivAngle ω b) := by
  ext k
  rw [BeamAngleSpace.coeff_add, coeff_omegaDerivAngle, coeff_mulAngle, coeff_mulAngle,
    coeff_mulAngle]
  have h1 := summable_angle_conv_pair hρ hs (omegaDerivAngle ω a)
    (inclusionAngle le_rfl (by linarith) b) k
  have h2 := summable_angle_conv_pair hρ hs (inclusionAngle le_rfl (by linarith) a)
    (omegaDerivAngle ω b) k
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  simp only [coeff_omegaDerivAngle, coeff_inclusionAngle]
  have hfp : (freqPairing k ω.ofLp : ℂ) =
      (freqPairing (k - l) ω.ofLp : ℂ) + (freqPairing l ω.ofLp : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      sub_add_cancel]
  rw [hfp]; ring

private lemma inclusionAngle_anglePow {ν : ℕ} {ρ s ρ' s' : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hρ' : 0 ≤ ρ') (hs' : (ν : ℝ) / 2 < s') (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (w : BeamAngleSpace ν ρ s) (n : ℕ) :
    inclusionAngle hρ_le hs_le (anglePow hρ hs w n) =
      anglePow hρ' hs' (inclusionAngle hρ_le hs_le w) n := by
  induction n with
  | zero => ext k; simp [anglePow_zero]
  | succ n ih =>
    ext k
    rw [anglePow_succ, coeff_inclusionAngle, coeff_mulAngle, anglePow_succ, coeff_mulAngle]
    refine tsum_congr fun l ↦ ?_
    have h1 : (anglePow hρ hs w n).coeff (k - l) =
        (anglePow hρ' hs' (inclusionAngle hρ_le hs_le w) n).coeff (k - l) := by
      rw [← ih, coeff_inclusionAngle]
    rw [h1, coeff_inclusionAngle]

/-- Compatibility of `angleExp` with `inclusionAngle`. -/
theorem inclusionAngle_angleExp {ν : ℕ} {ρ s ρ' s' : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hρ' : 0 ≤ ρ') (hs' : (ν : ℝ) / 2 < s') (hρ_le : ρ' ≤ ρ) (hs_le : s' ≤ s)
    (w : BeamAngleSpace ν ρ s) :
    inclusionAngle hρ_le hs_le (angleExp hρ hs w) =
      angleExp hρ' hs' (inclusionAngle hρ_le hs_le w) := by
  have hsum := summable_angleExp hρ hs w
  rw [angleExp_def, (inclusionAngle hρ_le hs_le).map_tsum hsum, angleExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, inclusionAngle_anglePow hρ hs hρ' hs' hρ_le hs_le w n]

private lemma omegaDerivAngle_anglePow {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (w : BeamAngleSpace ν ρ (s + 1)) (n : ℕ) :
    omegaDerivAngle ω (anglePow hρ (by linarith) w (n + 1)) =
      ((n + 1 : ℝ)) •
        mulAngle hρ hs (anglePow hρ hs (inclusionAngle le_rfl (by linarith) w) n)
          (omegaDerivAngle ω w) := by
  induction n with
  | zero => simp [anglePow_succ, anglePow_zero, mulAngle_one_left]
  | succ n ih =>
    rw [anglePow_succ, omegaDerivAngle_mulAngle hρ hs ω, ih,
      inclusionAngle_anglePow hρ (by linarith) hρ hs le_rfl (by linarith) w (n + 1),
      mulAngle_smul_left, mulAngle_assoc,
      mulAngle_comm hρ hs (omegaDerivAngle ω w) (inclusionAngle le_rfl (by linarith) w),
      ← mulAngle_assoc, ← anglePow_succ]
    push_cast
    module

/-- Derivative identity $(\omega \cdot \nabla_\varphi) \exp(w) = \exp(w) \star
(\omega \cdot \nabla_\varphi w)$ on $H^{\rho, s+1}_\varphi$. -/
theorem omegaDerivAngle_angleExp {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (w : BeamAngleSpace ν ρ (s + 1)) :
    omegaDerivAngle ω (angleExp hρ (by linarith) w) =
      mulAngle hρ hs (angleExp hρ hs (inclusionAngle le_rfl (by linarith) w))
        (omegaDerivAngle ω w) := by
  have hsum := summable_angleExp hρ (by linarith) w
  have hsum' : Summable fun n : ℕ ↦
      (omegaDerivAngle ω) ((Nat.factorial n : ℝ)⁻¹ • anglePow hρ (by linarith) w n) :=
    hsum.map (omegaDerivAngle ω) (omegaDerivAngle ω).continuous
  rw [angleExp_def, (omegaDerivAngle ω).map_tsum hsum, hsum'.tsum_eq_zero_add]
  have h0 : omegaDerivAngle ω ((Nat.factorial 0 : ℝ)⁻¹ • anglePow hρ (by linarith) w 0) = 0 := by
    ext k
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, anglePow_zero, one_smul,
      coeff_omegaDerivAngle, coeff_oneAngle, mul_ite, mul_one, mul_zero,
      BeamAngleSpace.coeff_zero, ite_eq_right_iff]
    rintro rfl
    simp
  rw [h0, zero_add, angleExp_def]
  change _ = (mulAngleRightCLM hρ hs (omegaDerivAngle ω w))
    (∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) •
      anglePow hρ hs (inclusionAngle le_rfl (by linarith) w) n)
  rw [(mulAngleRightCLM hρ hs (omegaDerivAngle ω w)).map_tsum
    (summable_angleExp hρ hs (inclusionAngle le_rfl (by linarith) w))]
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, omegaDerivAngle_anglePow hρ hs ω w n, smul_smul]
  have hfac : ((Nat.factorial (n + 1) : ℝ)⁻¹) * (n + 1 : ℝ) = (Nat.factorial n : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hfn]
  rw [hfac, mulAngleRightCLM_apply, mulAngle_smul_left]

end AngleExponential

end Papers.arxiv_2401_02628
