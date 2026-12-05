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

public import Papers.arxiv_2401_02628.AngleExponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Diophantine Gauge Transformation for the Linearized Nonlocal Plate Operator

This module formalizes Part 4 of Section 3.1 (`\label{prop:change}`, `\label{c}`–`\eqref{d}`) of
`arXiv:2401.02628v3`, importing Parts 1–3 (`linearizedBeamOp`, `meanEnergy`, `angleExp`, and their
APIs) from `AngleExponential`:
- Part 4 (`GaugeReduction`): the Diophantine gauge transformation $\mathcal{A}, \mathcal{A}^{-1}$
  on $\widetilde{H}^{\rho, s}_0$ and its anisotropic lift on `BeamAnisoSpace`
  (Proposition 3.1(ii), `\eqref{c}`–`\eqref{d}`). Part 5 (`ConjugationRemainder`, remainder
  estimates and the conjugation identity) lives in `LinearizedConjugation`.

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 358–495):
- Proposition 3.1(ii), `\label{b}` (lines 358–364, 428–435, 476–495):
  `gaugeSourceAngle`, `gaugeExponentConst`, `gaugeExponent`, `gaugeFactor`, `gaugeFactorInv`,
  `norm_gaugeFactor_sub_one_le`, `smulAngleZeroMeanCLM`, `smulAngleZeroMean_mulAngle`,
  `gaugeMultOp`, `gaugeMultInvOp`, `smulAngleAniso`, `gaugeMultAnisoOp`, `gaugeMultAnisoInvOp`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 4 — Diophantine gauge transformation $\mathcal{A}, \mathcal{A}^{-1}$ -/

section GaugeReduction

/-- Zero-mean angle source $\iota(u) - \alpha b(u) \in H^{\rho, s + \tau + 2}_\varphi$
(`main.tex` line 434). -/
noncomputable def gaugeSourceAngle {ν d : ℕ} {ρ s τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) : BeamAngleSpace ν ρ (s + τ + 2) :=
  meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) • oneAngle -
    α • energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
      (inclusionZeroMean le_rfl (by linarith) u)

lemma gaugeSourceAngle_def {ν d : ℕ} {ρ s τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeSourceAngle hρ hs hτ lam α ω u =
      meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) • oneAngle -
        α • energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
          (inclusionZeroMean le_rfl (by linarith) u) := by
  rfl

@[simp, grind =]
lemma coeff_gaugeSourceAngle {ν d : ℕ} {ρ s τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (k : Fin ν → ℤ) :
    (gaugeSourceAngle hρ hs hτ lam α ω u).coeff k =
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) : ℂ) *
          (if k = 0 then 1 else 0) -
        (α : ℂ) *
          (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
            (inclusionZeroMean le_rfl (by linarith) u)).coeff k := by
  simp [gaugeSourceAngle_def]

/-- The $0$-th Fourier coefficient of `gaugeSourceAngle` vanishes (line 428). -/
theorem coeff_gaugeSourceAngle_zero {ν d : ℕ} {ρ s τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    (gaugeSourceAngle hρ hs hτ lam α ω u).coeff 0 = 0 := by
  rw [coeff_gaugeSourceAngle, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
    ofReal_meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)]
  have heq : (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
        (inclusionZeroMean le_rfl (by linarith) u)).coeff 0 =
      (energyAngle hρ hs lam ω
        (inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u))).coeff 0 := by
    simp [energyAngle_def, energyInnerAngle_def, coeff_spatialInnerAngle,
      coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
  rw [heq, sub_self]

/-- Constant governing the Sobolev norm of `gaugeExponent`. -/
noncomputable def gaugeExponentConst (ν d : ℕ) (s τ lam α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |α| * (energyInnerConst ν d s lam + energyInnerConst ν d (s + τ + 2) lam)

lemma gaugeExponentConst_def (ν d : ℕ) (s τ lam α : ℝ) :
    gaugeExponentConst ν d s τ lam α =
      (1 / 2 : ℝ) * |α| *
        (energyInnerConst ν d s lam + energyInnerConst ν d (s + τ + 2) lam) := by
  rfl

lemma gaugeExponentConst_nonneg {ν : ℕ} (d : ℕ) {s τ : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) :
    0 ≤ gaugeExponentConst ν d s τ lam α := by
  rw [gaugeExponentConst_def]
  have h1 := (energyInnerConst_pos d hs lam).le
  have h2 := (energyInnerConst_pos d (by linarith : (ν : ℝ) / 2 < s + τ + 2) lam).le
  positivity

/-- Norm bound $\|\iota(u) - \alpha b(u)\|_{\varphi,\rho,s+\tau+2} \le
2 \mathrm{gaugeExponentConst} \cdot \|u\|^2$. -/
theorem norm_gaugeSourceAngle_le {ν d : ℕ} {ρ s τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    ‖gaugeSourceAngle hρ hs hτ lam α ω u‖ ≤
      2 * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
  rw [gaugeSourceAngle_def, gaugeExponentConst_def]
  have h1 : ‖meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) •
        (oneAngle : BeamAngleSpace ν ρ (s + τ + 2))‖ ≤
      |α| * energyInnerConst ν d s lam * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_oneAngle, mul_one]
    refine (abs_meanEnergy_le hρ hs lam α hω _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusionZeroMean_le le_rfl (by linarith) u) 2)
      (mul_nonneg (abs_nonneg α) (energyInnerConst_pos d hs lam).le)
  have h2 : ‖α • energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
        (inclusionZeroMean le_rfl (by linarith) u)‖ ≤
      |α| * energyInnerConst ν d (s + τ + 2) lam * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    refine (norm_energyAngle_le hρ (by linarith) lam hω _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusionZeroMean_le le_rfl (by linarith) u) 2)
      (energyInnerConst_pos d (by linarith : (ν : ℝ) / 2 < s + τ + 2) lam).le
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Exponential gauge exponent $w = \frac{1}{2} \varepsilon^{2p} (\omega \cdot \nabla_\varphi)^{-1}
(\iota(u) - \alpha b(u)) \in H^{\rho, s+2}_\varphi$ (line 434). -/
noncomputable def gaugeExponent {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAngleSpace ν ρ (s + 2) :=
  ((1 / 2 : ℝ) * ε ^ (2 * p)) •
    omegaInvAngle ω hdio (inclusionAngle le_rfl (by linarith) (gaugeSourceAngle hρ hs hτ lam α ω u))

lemma gaugeExponent_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeExponent hρ hs hτ lam α p ε ω hdio u =
      ((1 / 2 : ℝ) * ε ^ (2 * p)) •
        omegaInvAngle ω hdio
          (inclusionAngle le_rfl (by linarith) (gaugeSourceAngle hρ hs hτ lam α ω u)) := by
  rfl

@[simp, grind =]
lemma coeff_gaugeExponent {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (k : Fin ν → ℤ) :
    (gaugeExponent hρ hs hτ lam α p ε ω hdio u).coeff k =
      if k = 0 then 0 else
        (((1 / 2 : ℝ) * ε ^ (2 * p) : ℝ) : ℂ) *
          ((gaugeSourceAngle hρ hs hτ lam α ω u).coeff k /
            (Complex.I * (freqPairing k ω.ofLp : ℂ))) := by
  rw [gaugeExponent_def, BeamAngleSpace.coeff_smul, coeff_omegaInvAngle, coeff_inclusionAngle]
  split_ifs with hk
  · simp
  · rfl

/-- Norm bound $\|w\|_{\varphi,\rho,s+2} \le \delta^{2p} \gamma C \|u\|_{\rho,s+\tau+6}^2$
for `gaugeExponent`. -/
theorem norm_gaugeExponent_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖ ≤
      δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  have hεp : ε ^ (2 * p) ≤ δ ^ (2 * p) :=
    Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
  rw [gaugeExponent_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hinv := (norm_omegaInvAngle_le ω hdio
      (inclusionAngle (ρ' := ρ) (s' := s + 2 + τ) le_rfl (by linarith)
        (gaugeSourceAngle hρ hs hτ lam α ω u))).trans
    (mul_le_mul_of_nonneg_left
      ((norm_inclusionAngle_le le_rfl (by linarith) _).trans
        (norm_gaugeSourceAngle_le hρ hs hτ lam α hω u))
      hγ_pos.le)
  calc 1 / 2 * ε ^ (2 * p) *
        ‖omegaInvAngle ω hdio
          (inclusionAngle le_rfl (by linarith) (gaugeSourceAngle hρ hs hτ lam α ω u))‖
      ≤ 1 / 2 * δ ^ (2 * p) * (γ * (2 * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hεp (by norm_num)) hinv (norm_nonneg _)
          (by positivity)
    _ = δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by ring

/-- Gauge multiplier $\beta(\varphi) = \exp(w) \in H^{\rho, s+2}_\varphi$ (line 434). -/
noncomputable def gaugeFactor {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAngleSpace ν ρ (s + 2) :=
  angleExp hρ (by linarith) (gaugeExponent hρ hs hτ lam α p ε ω hdio u)

lemma gaugeFactor_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeFactor hρ hs hτ lam α p ε ω hdio u =
      angleExp hρ (by linarith) (gaugeExponent hρ hs hτ lam α p ε ω hdio u) := by
  rfl

/-- Inverse gauge multiplier $\beta^{-1}(\varphi) = \exp(-w) \in H^{\rho, s+2}_\varphi$. -/
noncomputable def gaugeFactorInv {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAngleSpace ν ρ (s + 2) :=
  angleExp hρ (by linarith) (-gaugeExponent hρ hs hτ lam α p ε ω hdio u)

lemma gaugeFactorInv_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeFactorInv hρ hs hτ lam α p ε ω hdio u =
      angleExp hρ (by linarith) (-gaugeExponent hρ hs hτ lam α p ε ω hdio u) := by
  rfl

/-- Multiplicative inverse identity $\beta \star \beta^{-1} = 1$ in $H^{\rho, s+2}_\varphi$. -/
theorem mulAngle_gaugeFactor_gaugeFactorInv {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    mulAngle hρ (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)
      (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u) = oneAngle := by
  rw [gaugeFactor_def, gaugeFactorInv_def]
  exact mulAngle_angleExp_neg hρ (by linarith) _

/-- Commuted inverse identity $\beta^{-1} \star \beta = 1$ in $H^{\rho, s+2}_\varphi$. -/
theorem mulAngle_gaugeFactorInv_gaugeFactor {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    mulAngle hρ (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)
      (gaugeFactor hρ hs hτ lam α p ε ω hdio u) = oneAngle := by
  rw [mulAngle_comm, mulAngle_gaugeFactor_gaugeFactorInv]

/-- Deviation bound $\|\beta - 1\|_{\varphi,\rho,s+2} \le 3 C_\varphi(s+2) K \delta^{2p} \gamma
\|u\|_{\rho,s+\tau+6}^2$ (`\eqref{b}`, line 493). -/
theorem norm_gaugeFactor_sub_one_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p)
    (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    ‖gaugeFactor hρ hs hτ lam α p ε ω hdio u - oneAngle‖ ≤
      3 * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α *
        δ ^ (2 * p) * γ * ‖u‖ ^ 2 := by
  have hs₂ : (ν : ℝ) / 2 < s + 2 := by linarith
  have hw := norm_gaugeExponent_le hρ hs hτ lam α p hp hδ hε hω hdio u
  have hA : 0 ≤ angleAlgConst ν (s + 2) := (angleAlgConst_pos hs₂).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have hγ : 0 ≤ γ := (zero_lt_one.trans hdio.1).le
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hx1 : angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖ ≤ 1 := by
    calc angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖
        ≤ angleAlgConst ν (s + 2) *
            (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw hA
      _ = (δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α) *
            ‖u‖ ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall hu2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hexp3 : Real.exp (angleAlgConst ν (s + 2) *
      ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖) ≤ 3 :=
    (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
  have hnn : 0 ≤ angleAlgConst ν (s + 2) *
      (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2) :=
    mul_nonneg hA (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ) hK)
      (sq_nonneg _))
  rw [gaugeFactor_def]
  calc ‖angleExp hρ hs₂ (gaugeExponent hρ hs hτ lam α p ε ω hdio u) - oneAngle‖
      ≤ angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖ *
          Real.exp (angleAlgConst ν (s + 2) *
            ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖) :=
        norm_angleExp_sub_one_le hρ hs₂ _
    _ ≤ (angleAlgConst ν (s + 2) *
          (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2)) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw hA) hexp3 (Real.exp_nonneg _) hnn
    _ = 3 * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α *
          δ ^ (2 * p) * γ * ‖u‖ ^ 2 := by ring

private lemma gaugeExponent_alg_norm_le_one {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p)
    (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖ ≤ 1 := by
  have hs₂ : (ν : ℝ) / 2 < s + 2 := by linarith
  have hw := norm_gaugeExponent_le hρ hs hτ lam α p hp hδ hε hω hdio u
  have hA : 0 ≤ angleAlgConst ν (s + 2) := (angleAlgConst_pos hs₂).le
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  calc angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖
      ≤ (δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α) *
          ‖u‖ ^ 2 := by
        calc angleAlgConst ν (s + 2) * ‖gaugeExponent hρ hs hτ lam α p ε ω hdio u‖
            ≤ angleAlgConst ν (s + 2) *
                (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hw hA
          _ = _ := by ring
    _ ≤ 1 * 1 := mul_le_mul hsmall hu2 (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Uniform norm bound $\|\beta\|_{\varphi,\rho,s+2} \le 3$ under smallness. -/
theorem norm_gaugeFactor_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    ‖gaugeFactor hρ hs hτ lam α p ε ω hdio u‖ ≤ 3 := by
  have hx1 := gaugeExponent_alg_norm_le_one hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall
  rw [gaugeFactor_def]
  exact (norm_angleExp_le hρ (by linarith) _).trans
    ((Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9]))

/-- Uniform norm bound $\|\beta^{-1}\|_{\varphi,\rho,s+2} \le 3$ under smallness. -/
theorem norm_gaugeFactorInv_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    ‖gaugeFactorInv hρ hs hτ lam α p ε ω hdio u‖ ≤ 3 := by
  have hx1 := gaugeExponent_alg_norm_le_one hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall
  rw [gaugeFactorInv_def]
  refine (norm_angleExp_le hρ (by linarith) _).trans ?_
  rw [norm_neg]
  exact (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])

/-- Continuous linear multiplication by $a \in H^{\rho,s}_\varphi$ on
$\widetilde{H}^{\rho,s}_0$. -/
noncomputable def smulAngleZeroMeanCLM {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a : BeamAngleSpace ν ρ s) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦ smulAngleZeroMean hρ hs a h
       map_add' := fun h₁ h₂ ↦ smulAngleZeroMean_add_right hρ hs a h₁ h₂
       map_smul' := fun r h ↦ smulAngleZeroMean_smul_right hρ hs r a h } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    (angleAlgConst ν s * ‖a‖)
    (fun h ↦ norm_smulAngleZeroMean_le hρ hs a h)

@[simp]
lemma smulAngleZeroMeanCLM_apply {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (h : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMeanCLM hρ hs a h = smulAngleZeroMean hρ hs a h := by
  rfl

/-- Associativity $a \cdot (b \cdot w) = (a \star b) \cdot w$ for the module action
$H^{\rho,s}_\varphi \times \widetilde{H}^{\rho,s}_0 \to \widetilde{H}^{\rho,s}_0$. -/
theorem smulAngleZeroMean_mulAngle {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a b : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (smulAngleZeroMean hρ hs b w) =
      smulAngleZeroMean hρ hs (mulAngle hρ hs a b) w := by
  have hs_nn : 0 ≤ s := by linarith [show (0 : ℝ) ≤ (ν : ℝ) / 2 by positivity]
  have heval_a : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ),
      (smulAngleZeroMean hρ hs a (smulAngleZeroMean hρ hs b w)).coeff (k, j) =
        ∑' l : Fin ν → ℤ, a.coeff (k - l) *
          (∑' m : Fin ν → ℤ, b.coeff (l - m) * w.coeff (m, j)) := fun k j ↦ by
    rw [coeff_smulAngleZeroMean]
    exact tsum_congr fun l ↦ by rw [coeff_smulAngleZeroMean]
  have heval_b : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ),
      (smulAngleZeroMean hρ hs (mulAngle hρ hs a b) w).coeff (k, j) =
        ∑' m : Fin ν → ℤ,
          (∑' r : Fin ν → ℤ, a.coeff (k - m - r) * b.coeff r) * w.coeff (m, j) := fun k j ↦ by
    rw [coeff_smulAngleZeroMean]
    exact tsum_congr fun m ↦ by rw [coeff_mulAngle]
  have ha_all : Summable fun m : Fin ν → ℤ ↦ ‖a.coeff m‖ ^ 2 :=
    a.summable_norm_sq.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ by
      have hw1 : 1 ≤ Real.exp (2 * ρ * (intL1Norm m : ℝ)) * angleBracket m ^ (2 * s) :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ) (Nat.cast_nonneg _)))
          (Real.one_le_rpow (one_le_angleBracket m) (by positivity))
      nlinarith [sq_nonneg ‖a.coeff m‖]
  have hb_l1 : Summable fun r : Fin ν → ℤ ↦ ‖b.coeff r‖ := by
    have hb_l2 : Summable fun r : Fin ν → ℤ ↦ ‖b.coeff r‖ ^ 2 * angleBracket r ^ (2 * s) :=
      b.summable_norm_sq.of_nonneg_of_le
        (fun r ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (angleBracket_pos r).le _))
        fun r ↦ by
          have hw1 : 1 ≤ Real.exp (2 * ρ * (intL1Norm r : ℝ)) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ) (Nat.cast_nonneg _))
          have hpos : 0 ≤ ‖b.coeff r‖ ^ 2 * angleBracket r ^ (2 * s) :=
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (angleBracket_pos r).le _)
          nlinarith
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((hb_l2.add (summable_angleBracket_rpow_neg hs)).div_const 2)
    have hbr1 : ‖b.coeff r‖ = (‖b.coeff r‖ * angleBracket r ^ s) * angleBracket r ^ (-s) := by
      rw [mul_assoc, ← Real.rpow_add (angleBracket_pos r), add_neg_cancel, Real.rpow_zero, mul_one]
    have hbr_sq1 : (‖b.coeff r‖ * angleBracket r ^ s) ^ 2 =
        ‖b.coeff r‖ ^ 2 * angleBracket r ^ (2 * s) := by
      rw [mul_pow, ← Real.rpow_natCast (angleBracket r ^ s) 2,
        ← Real.rpow_mul (angleBracket_pos r).le]
      congr 1; ring_nf
    have hbr_sq2 : (angleBracket r ^ (-s)) ^ 2 = angleBracket r ^ (-(2 * s)) := by
      rw [← Real.rpow_natCast (angleBracket r ^ (-s)) 2,
        ← Real.rpow_mul (angleBracket_pos r).le]
      congr 1; ring_nf
    have hnonneg_sq := sq_nonneg (‖b.coeff r‖ * angleBracket r ^ s - angleBracket r ^ (-s))
    have hexpand : (‖b.coeff r‖ * angleBracket r ^ s - angleBracket r ^ (-s)) ^ 2 =
        ‖b.coeff r‖ ^ 2 * angleBracket r ^ (2 * s) + angleBracket r ^ (-(2 * s)) -
          2 * ‖b.coeff r‖ := by
      calc (‖b.coeff r‖ * angleBracket r ^ s - angleBracket r ^ (-s)) ^ 2
          = (‖b.coeff r‖ * angleBracket r ^ s) ^ 2 + (angleBracket r ^ (-s)) ^ 2 -
              2 * ((‖b.coeff r‖ * angleBracket r ^ s) * angleBracket r ^ (-s)) := by ring
        _ = ‖b.coeff r‖ ^ 2 * angleBracket r ^ (2 * s) + angleBracket r ^ (-(2 * s)) -
              2 * ‖b.coeff r‖ := by rw [hbr_sq1, hbr_sq2, ← hbr1]
    linarith
  ext ⟨k, j⟩
  have hw_l2 : Summable fun m : Fin ν → ℤ ↦ ‖w.coeff (m, j)‖ ^ 2 := by
    have hinj : Function.Injective (fun m : Fin ν → ℤ ↦ (m, j)) :=
      fun _ _ hq ↦ (Prod.mk.inj hq).1
    refine (w.summable_norm_sq.comp_injective hinj).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hw1 : 1 ≤ Real.exp (2 * ρ * ((intL1Norm m : ℝ) + spatialFreqNorm j)) *
        spatiotemporalBracket m j ^ (2 * s) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hρ)
          (add_nonneg (Nat.cast_nonneg _) (spatialFreqNorm_nonneg _))))
        (Real.one_le_rpow (one_le_spatiotemporalBracket m j) (by positivity))
    nlinarith [sq_nonneg ‖w.coeff (m, j)‖]
  let eshear : (Fin ν → ℤ) × (Fin ν → ℤ) ≃ (Fin ν → ℤ) × (Fin ν → ℤ) :=
    (Equiv.prodShear (Equiv.refl (Fin ν → ℤ)) fun m : Fin ν → ℤ ↦ Equiv.addLeft m).trans
      (Equiv.prodComm (Fin ν → ℤ) (Fin ν → ℤ))
  have ha_shift_b : Summable fun q : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      ‖a.coeff (k - (q.1 + q.2))‖ ^ 2 * ‖b.coeff q.2‖ := by
    let eswap : (Fin ν → ℤ) × (Fin ν → ℤ) ≃ (Fin ν → ℤ) × (Fin ν → ℤ) :=
      { toFun := fun q ↦ (k - (q.1 + q.2), q.2)
        invFun := fun q ↦ (k - (q.1 + q.2), q.2)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by dsimp; abel) rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by dsimp; abel) rfl }
    rw [← eswap.summable_iff]
    convert ha_all.mul_of_nonneg hb_l1 (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_nonneg _) using 1
    ext ⟨u, r⟩
    have hid : k - (k - (u + r) + r) = u := by ext i; dsimp; abel
    simp [eswap, hid]
  have hsum_mr : Summable fun q : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      ‖a.coeff (k - (q.1 + q.2)) * b.coeff q.2 * w.coeff (q.1, j)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      ((ha_shift_b.add (hw_l2.mul_of_nonneg hb_l1 (fun _ ↦ sq_nonneg _)
        (fun _ ↦ norm_nonneg _))).div_const 2)
    rw [norm_mul, norm_mul]
    have hsq : ‖a.coeff (k - (q.1 + q.2))‖ * ‖w.coeff (q.1, j)‖ ≤
        (‖a.coeff (k - (q.1 + q.2))‖ ^ 2 + ‖w.coeff (q.1, j)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖a.coeff (k - (q.1 + q.2))‖ - ‖w.coeff (q.1, j)‖)]
    have hmul := mul_le_mul_of_nonneg_right hsq (norm_nonneg (b.coeff q.2))
    linarith [show ‖a.coeff (k - (q.1 + q.2))‖ * ‖b.coeff q.2‖ * ‖w.coeff (q.1, j)‖ =
      ‖a.coeff (k - (q.1 + q.2))‖ * ‖w.coeff (q.1, j)‖ * ‖b.coeff q.2‖ by ring,
      show (‖a.coeff (k - (q.1 + q.2))‖ ^ 2 + ‖w.coeff (q.1, j)‖ ^ 2) / 2 * ‖b.coeff q.2‖ =
      (‖a.coeff (k - (q.1 + q.2))‖ ^ 2 * ‖b.coeff q.2‖ +
        ‖w.coeff (q.1, j)‖ ^ 2 * ‖b.coeff q.2‖) / 2 by ring]
  have hsum_mr_c := hsum_mr.of_norm
  have hsum_lm_c : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      a.coeff (k - p.1) * (b.coeff (p.1 - p.2) * w.coeff (p.2, j)) := by
    rw [← eshear.summable_iff]
    convert hsum_mr_c using 1
    ext ⟨m, r⟩; simp [eshear, mul_assoc]
  rw [heval_a, heval_b]
  calc ∑' l : Fin ν → ℤ, a.coeff (k - l) *
          (∑' m : Fin ν → ℤ, b.coeff (l - m) * w.coeff (m, j))
      = ∑' l : Fin ν → ℤ, ∑' m : Fin ν → ℤ,
          a.coeff (k - l) * (b.coeff (l - m) * w.coeff (m, j)) :=
        tsum_congr fun l ↦ tsum_mul_left.symm
    _ = ∑' p : (Fin ν → ℤ) × (Fin ν → ℤ),
          a.coeff (k - p.1) * (b.coeff (p.1 - p.2) * w.coeff (p.2, j)) :=
        (Summable.tsum_prod hsum_lm_c).symm
    _ = ∑' q : (Fin ν → ℤ) × (Fin ν → ℤ),
          a.coeff (k - (q.1 + q.2)) * b.coeff q.2 * w.coeff (q.1, j) := by
        rw [← eshear.tsum_eq]
        refine tsum_congr fun ⟨m, r⟩ ↦ ?_
        simp [eshear, mul_assoc]
    _ = ∑' m : Fin ν → ℤ, ∑' r : Fin ν → ℤ,
          a.coeff (k - (m + r)) * b.coeff r * w.coeff (m, j) :=
        Summable.tsum_prod hsum_mr_c
    _ = ∑' m : Fin ν → ℤ,
          (∑' r : Fin ν → ℤ, a.coeff (k - m - r) * b.coeff r) * w.coeff (m, j) :=
        tsum_congr fun m ↦ by
          rw [← tsum_mul_right]
          exact tsum_congr fun r ↦ by rw [sub_sub]

/-- Gauge multiplication operator $\mathcal{A} : \widetilde{H}^{\rho, s}_0 \to_L
\widetilde{H}^{\rho, s}_0$, $h \mapsto \beta h$ (line 382). -/
noncomputable def gaugeMultOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  smulAngleZeroMeanCLM hρ hs
    (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u))

lemma gaugeMultOp_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeMultOp hρ hs hτ lam α p ε ω hdio u =
      smulAngleZeroMeanCLM hρ hs
        (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

@[simp]
lemma gaugeMultOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamZeroMeanSpace ν d ρ s) :
    gaugeMultOp hρ hs hτ lam α p ε ω hdio u h =
      smulAngleZeroMean hρ hs
        (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) h := by
  rfl

/-- Inverse gauge multiplication operator $\mathcal{A}^{-1} : \widetilde{H}^{\rho, s}_0 \to_L
\widetilde{H}^{\rho, s}_0$, $h \mapsto \beta^{-1} h$ (line 387). -/
noncomputable def gaugeMultInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  smulAngleZeroMeanCLM hρ hs
    (inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u))

lemma gaugeMultInvOp_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u =
      smulAngleZeroMeanCLM hρ hs
        (inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

@[simp]
lemma gaugeMultInvOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamZeroMeanSpace ν d ρ s) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h =
      smulAngleZeroMean hρ hs
        (inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u))
        h := by
  rfl

/-- Right inverse identity $\mathcal{A}(\mathcal{A}^{-1} h) = h$ on
$\widetilde{H}^{\rho, s}_0$. -/
theorem gaugeMultOp_gaugeMultInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamZeroMeanSpace ν d ρ s) :
    gaugeMultOp hρ hs hτ lam α p ε ω hdio u
      (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h) = h := by
  rw [gaugeMultOp_apply, gaugeMultInvOp_apply, smulAngleZeroMean_mulAngle,
    gaugeFactor_def, gaugeFactorInv_def,
    inclusionAngle_angleExp hρ (by linarith) hρ hs le_rfl (by linarith),
    inclusionAngle_angleExp hρ (by linarith) hρ hs le_rfl (by linarith),
    map_neg, mulAngle_angleExp_neg, smulAngleZeroMean_one]

/-- Left inverse identity $\mathcal{A}^{-1}(\mathcal{A} h) = h$ on
$\widetilde{H}^{\rho, s}_0$. -/
theorem gaugeMultInvOp_gaugeMultOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamZeroMeanSpace ν d ρ s) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
      (gaugeMultOp hρ hs hτ lam α p ε ω hdio u h) = h := by
  rw [gaugeMultInvOp_apply, gaugeMultOp_apply, smulAngleZeroMean_mulAngle,
    gaugeFactor_def, gaugeFactorInv_def,
    inclusionAngle_angleExp hρ (by linarith) hρ hs le_rfl (by linarith),
    inclusionAngle_angleExp hρ (by linarith) hρ hs le_rfl (by linarith),
    map_neg, mulAngle_neg_angleExp, smulAngleZeroMean_one]

/-- Proposition 3.1(ii) (`\eqref{c}`, line 360):
$\|\mathcal{A} h\|_{\rho, s} \le 3 C_\varphi(s) \|h\|_{\rho, s}$. -/
theorem norm_gaugeMultOp_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamZeroMeanSpace ν d ρ s) :
    ‖gaugeMultOp hρ hs hτ lam α p ε ω hdio u h‖ ≤ 3 * angleAlgConst ν s * ‖h‖ := by
  have hβ : ‖inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (gaugeFactor hρ hs hτ lam α p ε ω hdio u)‖ ≤ 3 :=
    (norm_inclusionAngle_le le_rfl (by linarith) _).trans
      (norm_gaugeFactor_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall)
  rw [gaugeMultOp_apply]
  calc ‖smulAngleZeroMean hρ hs _ h‖
      ≤ angleAlgConst ν s *
          ‖inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
            (gaugeFactor hρ hs hτ lam α p ε ω hdio u)‖ * ‖h‖ :=
        norm_smulAngleZeroMean_le hρ hs _ h
    _ ≤ angleAlgConst ν s * 3 * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ (angleAlgConst_pos hs).le) (norm_nonneg h)
    _ = 3 * angleAlgConst ν s * ‖h‖ := by ring

/-- Proposition 3.1(ii) (`\eqref{d}`, line 362):
$\|\mathcal{A}^{-1} h\|_{\rho, s} \le 3 C_\varphi(s) \|h\|_{\rho, s}$. -/
theorem norm_gaugeMultInvOp_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamZeroMeanSpace ν d ρ s) :
    ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h‖ ≤ 3 * angleAlgConst ν s * ‖h‖ := by
  have hβinv : ‖inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)‖ ≤ 3 :=
    (norm_inclusionAngle_le le_rfl (by linarith) _).trans
      (norm_gaugeFactorInv_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall)
  rw [gaugeMultInvOp_apply]
  calc ‖smulAngleZeroMean hρ hs _ h‖
      ≤ angleAlgConst ν s *
          ‖inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
            (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)‖ * ‖h‖ :=
        norm_smulAngleZeroMean_le hρ hs _ h
    _ ≤ angleAlgConst ν s * 3 * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβinv (angleAlgConst_pos hs).le) (norm_nonneg h)
    _ = 3 * angleAlgConst ν s * ‖h‖ := by ring

/-! #### Anisotropic multiplication lift on `BeamAnisoSpace` -/

private lemma aniso_leibniz_coeff {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (a : BeamAngleSpace ν ρ (s + 1))
    (h : BeamAnisoSpace ν d ω ρ s) (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    let a₀ := inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a
    let w₀ := smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)
    let wLap := smulAngleZeroMean hρ hs a₀ (anisoLap h)
    let wOm := smulAngleZeroMean hρ hs (omegaDerivAngle ω a) (anisoToZeroMean h) +
      smulAngleZeroMean hρ hs a₀ (anisoOmegaDeriv h)
    (-((spatialFreqSq j : ℝ) : ℂ) * w₀.coeff (k, j) = wLap.coeff (k, j)) ∧
      (Complex.I * (freqPairing k ω.ofLp : ℂ) * w₀.coeff (k, j) = wOm.coeff (k, j)) := by
  intro a₀ w₀ wLap wOm
  constructor
  · simp only [w₀, wLap, coeff_smulAngleZeroMean, coeff_anisoLap, coeff_anisoToZeroMean,
      ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_; ring
  · simp only [w₀, wOm, BeamZeroMeanSpace.coeff_add, coeff_smulAngleZeroMean]
    have h1 := summable_angleZeroMean_conv_pair hρ hs (omegaDerivAngle ω a) (anisoToZeroMean h) k j
    have h2 := summable_angleZeroMean_conv_pair hρ hs a₀ (anisoOmegaDeriv h) k j
    rw [← h1.tsum_add h2, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    simp only [a₀, coeff_omegaDerivAngle, coeff_anisoToZeroMean, coeff_anisoOmegaDeriv,
      coeff_inclusionAngle]
    have hfp : (freqPairing k ω.ofLp : ℂ) =
        (freqPairing (k - l) ω.ofLp : ℂ) + (freqPairing l ω.ofLp : ℂ) := by
      rw [← Complex.ofReal_add]
      congr 1
      simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
        sub_add_cancel]
    rw [hfp]; ring

private lemma aniso_conv_l2_and_sq {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 1))
    (h : BeamAnisoSpace ν d ω ρ s) :
    let a₀ := inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a
    let w₀ := smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)
    (Memℓp (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      w₀.coeff p * ((Real.sqrt (1 + spatialFreqSq p.2 ^ 2 + freqPairing p.1 ω.ofLp ^ 2) *
        spaceWeight ρ s p : ℝ) : ℂ)) 2) ∧
    (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖w₀.coeff p * (anisoWeight ω ρ s p : ℂ)‖ ^ 2 ≤
        (3 * angleAlgConst ν s * ‖a‖ * ‖h‖) ^ 2) := by
  intro a₀ w₀
  set wLap := smulAngleZeroMean hρ hs a₀ (anisoLap h)
  set wOm := smulAngleZeroMean hρ hs (omegaDerivAngle ω a) (anisoToZeroMean h) +
    smulAngleZeroMean hρ hs a₀ (anisoOmegaDeriv h)
  have hp_w₀ : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖w₀.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert w₀.summable_norm_sq using 1; ext p; rw [spaceWeight_sq]; ring
  have hp_wLap : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖wLap.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert wLap.summable_norm_sq using 1; ext p; rw [spaceWeight_sq]; ring
  have hp_wOm : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖wOm.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert wOm.summable_norm_sq using 1; ext p; rw [spaceWeight_sq]; ring
  have hterm_eq : ∀ p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖w₀.coeff p * (anisoWeight ω ρ s p : ℂ)‖ ^ 2 =
        ‖w₀.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 +
          ‖wLap.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 +
          ‖wOm.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := fun ⟨k, j⟩ ↦ by
    have hleib := aniso_leibniz_coeff hρ hs ω a h k j
    have hlap_n : ‖wLap.coeff (k, j)‖ ^ 2 = spatialFreqSq j ^ 2 * ‖w₀.coeff (k, j)‖ ^ 2 := by
      rw [← hleib.1, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (spatialFreqSq_nonneg j), mul_pow]
    have hom_n : ‖wOm.coeff (k, j)‖ ^ 2 =
        freqPairing k ω.ofLp ^ 2 * ‖w₀.coeff (k, j)‖ ^ 2 := by
      rw [← hleib.2, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (spaceWeight_pos ρ s (k, j)).le), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), hlap_n, hom_n]
    ring
  have hsum_aniso : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖w₀.coeff p * (anisoWeight ω ρ s p : ℂ)‖ ^ 2 := by
    convert (hp_w₀.add hp_wLap).add hp_wOm using 1; ext p; exact hterm_eq p
  have hmem : Memℓp (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      w₀.coeff p * ((Real.sqrt (1 + spatialFreqSq p.2 ^ 2 + freqPairing p.1 ω.ofLp ^ 2) *
        spaceWeight ρ s p : ℝ) : ℂ)) 2 :=
    memℓp_gen (by simpa [ENNReal.toReal_ofNat] using hsum_aniso)
  refine ⟨hmem, ?_⟩
  have hnorm_eq : ∀ u : BeamZeroMeanSpace ν d ρ s,
      (∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖u.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2) = ‖u‖ ^ 2 :=
    fun u ↦ by
      rw [BeamZeroMeanSpace.norm_sq_eq_tsum]
      refine tsum_congr fun p ↦ ?_
      rw [spaceWeight_sq]
      ring
  have hC : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have ha₀_norm : ‖a₀‖ ≤ ‖a‖ := norm_inclusionAngle_le le_rfl (by linarith) a
  have hw0_bd : ‖w₀‖ ≤ angleAlgConst ν s * ‖a‖ * ‖h‖ :=
    (norm_smulAngleZeroMean_le hρ hs a₀ (anisoToZeroMean h)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ha₀_norm hC) (norm_anisoToZeroMean_le h)
        (norm_nonneg _) (mul_nonneg hC (norm_nonneg a)))
  have hwLap_bd : ‖wLap‖ ≤ angleAlgConst ν s * ‖a‖ * ‖h‖ :=
    (norm_smulAngleZeroMean_le hρ hs a₀ (anisoLap h)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ha₀_norm hC) (norm_anisoLap_le h)
        (norm_nonneg _) (mul_nonneg hC (norm_nonneg a)))
  have hwOm_bd : ‖wOm‖ ≤ 2 * (angleAlgConst ν s * ‖a‖ * ‖h‖) := by
    have h1 := (norm_smulAngleZeroMean_le hρ hs (omegaDerivAngle ω a) (anisoToZeroMean h)).trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_omegaDerivAngle_le_of_hasUnitFreqBound hω a) hC)
        (norm_anisoToZeroMean_le h) (norm_nonneg _) (mul_nonneg hC (norm_nonneg a)))
    have h2 := (norm_smulAngleZeroMean_le hρ hs a₀ (anisoOmegaDeriv h)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ha₀_norm hC) (norm_anisoOmegaDeriv_le h)
        (norm_nonneg _) (mul_nonneg hC (norm_nonneg a)))
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_eq :
      (∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖w₀.coeff p * (anisoWeight ω ρ s p : ℂ)‖ ^ 2) =
        ‖w₀‖ ^ 2 + ‖wLap‖ ^ 2 + ‖wOm‖ ^ 2 := by
    rw [← hnorm_eq w₀, ← hnorm_eq wLap, ← hnorm_eq wOm, ← hp_w₀.tsum_add hp_wLap,
      ← (hp_w₀.add hp_wLap).tsum_add hp_wOm]
    exact tsum_congr hterm_eq
  rw [hsum_eq]
  have hA_nn : 0 ≤ angleAlgConst ν s * ‖a‖ * ‖h‖ :=
    mul_nonneg (mul_nonneg hC (norm_nonneg a)) (norm_nonneg h)
  have hs0 := pow_le_pow_left₀ (norm_nonneg _) hw0_bd 2
  have hsLap := pow_le_pow_left₀ (norm_nonneg _) hwLap_bd 2
  have hsOm := pow_le_pow_left₀ (norm_nonneg _) hwOm_bd 2
  nlinarith [sq_nonneg (angleAlgConst ν s * ‖a‖ * ‖h‖)]

/-- Anisotropic angle multiplication $H^{\rho, s+1}_\varphi \times \mathrm{BeamAnisoSpace} \to_L
\mathrm{BeamAnisoSpace}$ (`Proposition 3.1(ii)` lift). -/
noncomputable def smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (a : BeamAngleSpace ν ρ (s + 1)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  let a₀ := inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        { coeff := (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).coeff
          conj_symm := (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).conj_symm
          zero_spatial_mean := (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).zero_spatial_mean
          mem_aniso_l2 := (aniso_conv_l2_and_sq hρ hs hω a h).1 }
       map_add' := fun h₁ h₂ ↦ by
         ext p
         have hadd : (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean (h₁ + h₂))).coeff p =
             (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h₁) +
               smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h₂)).coeff p := by
           rw [map_add, smulAngleZeroMean_add_right]
         simpa only [BeamAnisoSpace.coeff_add, BeamZeroMeanSpace.coeff_add] using hadd
       map_smul' := fun r h ↦ by
         ext p
         have hsm : (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean (r • h))).coeff p =
             (r • smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).coeff p := by
           rw [map_smul, smulAngleZeroMean_smul_right]
         simpa only [BeamAnisoSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul,
           RingHom.id_apply] using hsm } :
      BeamAnisoSpace ν d ω ρ s →ₗ[ℝ] BeamAnisoSpace ν d ω ρ s)
    (3 * angleAlgConst ν s * ‖a‖) fun h ↦ by
      set v : BeamAnisoSpace ν d ω ρ s :=
        ⟨(smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).coeff,
          (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).conj_symm,
          (smulAngleZeroMean hρ hs a₀ (anisoToZeroMean h)).zero_spatial_mean,
          (aniso_conv_l2_and_sq hρ hs hω a h).1⟩
      change ‖BeamAnisoSpace.toLpHom v‖ ≤ 3 * angleAlgConst ν s * ‖a‖ * ‖h‖
      have hC : 0 ≤ 3 * angleAlgConst ν s * ‖a‖ * ‖h‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (angleAlgConst_pos hs).le) (norm_nonneg a))
          (norm_nonneg h)
      refine (sq_le_sq₀ (norm_nonneg _) hC).mp ?_
      have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hts := lp.norm_rpow_eq_tsum hp2 (BeamAnisoSpace.toLpHom v)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
      rw [hts]
      exact (aniso_conv_l2_and_sq hρ hs hω a h).2

lemma smulAngleAniso_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 1))
    (h : BeamAnisoSpace ν d ω ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (smulAngleAniso hρ hs hω a h).coeff p =
      (smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) a) (anisoToZeroMean h)).coeff
        p := by
  rfl

@[simp, grind =]
lemma coeff_smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 1))
    (h : BeamAnisoSpace ν d ω ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (smulAngleAniso hρ hs hω a h).coeff p =
      ∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * h.coeff (l, p.2) := by
  rw [smulAngleAniso_def, coeff_smulAngleZeroMean]
  simp

@[simp]
theorem anisoToZeroMean_smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (a : BeamAngleSpace ν ρ (s + 1)) (h : BeamAnisoSpace ν d ω ρ s) :
    anisoToZeroMean (smulAngleAniso hρ hs hω a h) =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) a) (anisoToZeroMean h) := by
  ext p; simp

/-- Anisotropic multiplication bound $\|a h\|_{\mathrm{aniso}} \le
3 C_{\mathrm{alg},\varphi}(\nu, s) \|a\|_{\varphi,\rho,s+1} \|h\|_{\mathrm{aniso}}$. -/
theorem norm_smulAngleAniso_le {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 1))
    (h : BeamAnisoSpace ν d ω ρ s) :
    ‖smulAngleAniso hρ hs hω a h‖ ≤ 3 * angleAlgConst ν s * ‖a‖ * ‖h‖ := by
  have hC : 0 ≤ 3 * angleAlgConst ν s * ‖a‖ * ‖h‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (angleAlgConst_pos hs).le) (norm_nonneg a))
      (norm_nonneg h)
  refine (sq_le_sq₀ (norm_nonneg _) hC).mp ?_
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hts := lp.norm_rpow_eq_tsum hp2 (BeamAnisoSpace.toLpHom (smulAngleAniso hρ hs hω a h))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts
  change ‖BeamAnisoSpace.toLpHom (smulAngleAniso hρ hs hω a h)‖ ^ 2 ≤ _
  rw [hts]
  exact (aniso_conv_l2_and_sq hρ hs hω a h).2

/-- Anisotropic gauge multiplication operator $\mathcal{A}_{\mathrm{aniso}} :
\mathrm{BeamAnisoSpace} \to_L \mathrm{BeamAnisoSpace}$. -/
noncomputable def gaugeMultAnisoOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  smulAngleAniso hρ hs hω
    (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u))

lemma gaugeMultAnisoOp_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u =
      smulAngleAniso hρ hs hω
        (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

@[simp]
lemma gaugeMultAnisoOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamAnisoSpace ν d ω ρ s) :
    gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h =
      smulAngleAniso hρ hs hω
        (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) h := by
  rfl

/-- Anisotropic inverse gauge multiplication operator $\mathcal{A}_{\mathrm{aniso}}^{-1} :
\mathrm{BeamAnisoSpace} \to_L \mathrm{BeamAnisoSpace}$. -/
noncomputable def gaugeMultAnisoInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  smulAngleAniso hρ hs hω
    (inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u))

lemma gaugeMultAnisoInvOp_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u =
      smulAngleAniso hρ hs hω
        (inclusionAngle le_rfl (by linarith)
          (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

@[simp]
lemma gaugeMultAnisoInvOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamAnisoSpace ν d ω ρ s) :
    gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u h =
      smulAngleAniso hρ hs hω
        (inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u))
        h := by
  rfl

/-- Right inverse identity $\mathcal{A}_{\mathrm{aniso}}(\mathcal{A}_{\mathrm{aniso}}^{-1} h) =
h$ on `BeamAnisoSpace`. -/
theorem gaugeMultAnisoOp_gaugeMultAnisoInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamAnisoSpace ν d ω ρ s) :
    gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u
      (gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u h) = h := by
  apply injective_anisoToZeroMean
  rw [gaugeMultAnisoOp_apply, gaugeMultAnisoInvOp_apply, anisoToZeroMean_smulAngleAniso,
    anisoToZeroMean_smulAngleAniso]
  have h1 : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) =
      inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u) := by
    ext k; simp
  have h2 : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)) =
      inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u) := by
    ext k; simp
  rw [h1, h2]
  exact gaugeMultOp_gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u (anisoToZeroMean h)

/-- Left inverse identity $\mathcal{A}_{\mathrm{aniso}}^{-1}(\mathcal{A}_{\mathrm{aniso}} h) =
h$ on `BeamAnisoSpace`. -/
theorem gaugeMultAnisoInvOp_gaugeMultAnisoOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamAnisoSpace ν d ω ρ s) :
    gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u
      (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h) = h := by
  apply injective_anisoToZeroMean
  rw [gaugeMultAnisoInvOp_apply, gaugeMultAnisoOp_apply, anisoToZeroMean_smulAngleAniso,
    anisoToZeroMean_smulAngleAniso]
  have h1 : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) =
      inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u) := by
    ext k; simp
  have h2 : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
        (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)) =
      inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u) := by
    ext k; simp
  rw [h1, h2]
  exact gaugeMultInvOp_gaugeMultOp hρ hs hτ lam α p ε ω hdio u (anisoToZeroMean h)

/-- Anisotropic gauge operator bound $\|\mathcal{A}_{\mathrm{aniso}} h\|_{\mathrm{aniso}} \le
9 C_\varphi(s) \|h\|_{\mathrm{aniso}}$. -/
theorem norm_gaugeMultAnisoOp_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamAnisoSpace ν d ω ρ s) :
    ‖gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h‖ ≤ 9 * angleAlgConst ν s * ‖h‖ := by
  have hβ : ‖inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
      (gaugeFactor hρ hs hτ lam α p ε ω hdio u)‖ ≤ 3 :=
    (norm_inclusionAngle_le le_rfl (by linarith) _).trans
      (norm_gaugeFactor_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall)
  rw [gaugeMultAnisoOp_apply]
  calc ‖smulAngleAniso hρ hs hω _ h‖
      ≤ 3 * angleAlgConst ν s *
          ‖inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
            (gaugeFactor hρ hs hτ lam α p ε ω hdio u)‖ * ‖h‖ :=
        norm_smulAngleAniso_le hρ hs hω _ h
    _ ≤ 3 * angleAlgConst ν s * 3 * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ (mul_nonneg (by norm_num) (angleAlgConst_pos hs).le))
          (norm_nonneg h)
    _ = 9 * angleAlgConst ν s * ‖h‖ := by ring

/-- Anisotropic inverse gauge operator bound $\|\mathcal{A}_{\mathrm{aniso}}^{-1}
h\|_{\mathrm{aniso}} \le 9 C_\varphi(s) \|h\|_{\mathrm{aniso}}$. -/
theorem norm_gaugeMultAnisoInvOp_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamAnisoSpace ν d ω ρ s) :
    ‖gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u h‖ ≤ 9 * angleAlgConst ν s * ‖h‖ := by
  have hβinv : ‖inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
      (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)‖ ≤ 3 :=
    (norm_inclusionAngle_le le_rfl (by linarith) _).trans
      (norm_gaugeFactorInv_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall)
  rw [gaugeMultAnisoInvOp_apply]
  calc ‖smulAngleAniso hρ hs hω _ h‖
      ≤ 3 * angleAlgConst ν s *
          ‖inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith)
            (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)‖ * ‖h‖ :=
        norm_smulAngleAniso_le hρ hs hω _ h
    _ ≤ 3 * angleAlgConst ν s * 3 * ‖h‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβinv (mul_nonneg (by norm_num) (angleAlgConst_pos hs).le))
          (norm_nonneg h)
    _ = 9 * angleAlgConst ν s * ‖h‖ := by ring

end GaugeReduction

end Papers.arxiv_2401_02628
