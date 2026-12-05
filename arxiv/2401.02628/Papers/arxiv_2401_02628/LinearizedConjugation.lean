module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.LinearizedReducibility

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conjugation Remainder and Linearized Plate Operator Reducibility

This module formalizes Part 5 of Section 3.1 of `arXiv:2401.02628v3`, building on the Diophantine
gauge transformation $\mathcal{A}, \mathcal{A}^{-1}$ from `LinearizedReducibility`:
- The sharp anisotropic conjugation remainder $\tilde{\mathcal{R}}_{\mathrm{aniso}}$
  (`reducedRemainderOpAniso`, `norm_reducedRemainderOpAniso_le`).
- The $1$-derivative-loss Sobolev remainder $\tilde{\mathcal{R}}$
  (`reducedRemainderOp`, `reducedRemainderOp_eq_aniso`, `norm_reducedRemainderOp_le`).
- The exact conjugation identities
  $\mathcal{A}^{-1}(\mathcal{L}(\varepsilon, \omega, u) \mathcal{A} h) = \mathcal{D} h +
  \tilde{\mathcal{R}} h$ (`reducibleLinearizedOp_sobolev_apply`, `reducibleLinearizedOp_apply`).

## Main declarations

- `reducedRemainderAngle`, `reducedRemainderDw0`, `reducedRemainderD2w0`
- `reducedRemainderAngleOfV`, `norm_reducedRemainderAngleOfV_le`
- `reducedRemainderConst`, `reducedRemainderConst_pos`
- `smulAngleAnisoToZeroMean`, `anisoToZeroMean_gaugeMultAnisoOp`,
  `anisoToZeroMean_gaugeMultAnisoInvOp`, `gaugeMultAnisoOp_zeroMeanToAniso`
- `reducedRemainderOpAniso`, `norm_reducedRemainderOpAniso_le`
- `reducedRemainderOp`, `reducedRemainderOp_eq_aniso`, `norm_reducedRemainderOp_le`
- `reducibleLinearizedOp_sobolev_apply`, `reducibleLinearizedOp_apply`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 336–526):
- Proposition 3.1(iii), `\label{R2}` (lines 341–349, 366–370,
  389–438, 497–525): `reducedRemainderAngle`, `reducedRemainderDw0`, `reducedRemainderD2w0`,
  `reducedRemainderAngleOfV`, `reducedRemainderConst`, `reducedRemainderOpAniso`,
  `norm_reducedRemainderOpAniso_le`, `reducedRemainderOp`, `reducedRemainderOp_eq_aniso`,
  `norm_reducedRemainderOp_le`, `reducibleLinearizedOp_sobolev_apply`,
  `reducibleLinearizedOp_apply`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 5 — Conjugation remainder $\tilde{\mathcal{R}}$ and conjugation identity -/

section ConjugationRemainder

/-- Auxiliary angle-space remainder polynomial
$(\omega \cdot \nabla_\varphi w)^2 + (\omega \cdot \nabla_\varphi)^2 w +
\varepsilon (\omega \cdot \nabla_\varphi w) +
\varepsilon^{2p} \alpha b(\varphi) (\omega \cdot \nabla_\varphi w)$
(`\eqref{E:R12}`, lines 415–417). -/
noncomputable def reducedRemainderAngle {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (α p ε : ℝ) (dw₀ d2w₀ b₀ : BeamAngleSpace ν ρ s) :
    BeamAngleSpace ν ρ s :=
  (mulAngle hρ hs dw₀ dw₀ + d2w₀) + ε • dw₀ + (ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀

lemma reducedRemainderAngle_def {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (α p ε : ℝ) (dw₀ d2w₀ b₀ : BeamAngleSpace ν ρ s) :
    reducedRemainderAngle hρ hs α p ε dw₀ d2w₀ b₀ =
      (mulAngle hρ hs dw₀ dw₀ + d2w₀) + ε • dw₀ +
        (ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀ := by
  rfl

/-- First angle derivative $\omega \cdot \nabla_\varphi w \in H^{\rho, s}_\varphi$ of
`gaugeExponent`. -/
noncomputable def reducedRemainderDw0 {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) : BeamAngleSpace ν ρ s :=
  let w₂ := gaugeExponent hρ hs hτ lam α p ε ω hdio u
  let dw₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) w₂)
  inclusionAngle le_rfl (by linarith) dw₁

lemma reducedRemainderDw0_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u =
      inclusionAngle le_rfl (by linarith)
        (omegaDerivAngle (s := s + 1) ω
          (inclusionAngle le_rfl (by linarith)
            (gaugeExponent hρ hs hτ lam α p ε ω hdio u))) := by
  rfl

/-- Second angle derivative $(\omega \cdot \nabla_\varphi)^2 w \in H^{\rho, s}_\varphi$ of
`gaugeExponent`. -/
noncomputable def reducedRemainderD2w0 {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) : BeamAngleSpace ν ρ s :=
  let w₂ := gaugeExponent hρ hs hτ lam α p ε ω hdio u
  let dw₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) w₂)
  omegaDerivAngle ω dw₁

lemma reducedRemainderD2w0_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderD2w0 hρ hs hτ lam α p ε ω hdio u =
      omegaDerivAngle ω
        (omegaDerivAngle (s := s + 1) ω
          (inclusionAngle le_rfl (by linarith)
            (gaugeExponent hρ hs hτ lam α p ε ω hdio u))) := by
  rfl

private lemma norm_reducedRemainderDw0_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p)
    (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    ‖reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u‖ ≤
      δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
  rw [reducedRemainderDw0_def]
  refine ((norm_inclusionAngle_le le_rfl (by linarith) _).trans
    ((norm_omegaDerivAngle_le_of_hasUnitFreqBound hω _).trans
      (norm_inclusionAngle_le le_rfl (by linarith) _))).trans ?_
  exact norm_gaugeExponent_le hρ hs hτ lam α p hp hδ hε hω hdio u

private lemma norm_reducedRemainderD2w0_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p)
    (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    ‖reducedRemainderD2w0 hρ hs hτ lam α p ε ω hdio u‖ ≤
      δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
  rw [reducedRemainderD2w0_def]
  refine ((norm_omegaDerivAngle_le_of_hasUnitFreqBound hω _).trans
    ((norm_omegaDerivAngle_le_of_hasUnitFreqBound hω _).trans
      (norm_inclusionAngle_le le_rfl (by linarith) _))).trans ?_
  exact norm_gaugeExponent_le hρ hs hτ lam α p hp hδ hε hω hdio u

/-- Conjugated remainder multiplication coefficient in $H^{\rho, s}_\varphi$ evaluated at
$u \in \widetilde{H}^{\rho, s + \tau + 6}_0$. -/
noncomputable def reducedRemainderAngleOfV {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) : BeamAngleSpace ν ρ s :=
  reducedRemainderAngle hρ hs α p ε
    (reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u)
    (reducedRemainderD2w0 hρ hs hτ lam α p ε ω hdio u)
    (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))

lemma reducedRemainderAngleOfV_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u =
      reducedRemainderAngle hρ hs α p ε
        (reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u)
        (reducedRemainderD2w0 hρ hs hτ lam α p ε ω hdio u)
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)) := by
  rfl

private lemma norm_reducedRemainderAngle_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ) (hγ : 1 < γ)
    {u : BeamZeroMeanSpace ν d ρ (s + τ + 6)} (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν s *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    {dw₀ d2w₀ b₀ : BeamAngleSpace ν ρ s}
    (hdw₀ : ‖dw₀‖ ≤ δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2)
    (hd2w₀ : ‖d2w₀‖ ≤ δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2)
    (hb₀ : ‖b₀‖ ≤ energyInnerConst ν d s lam * ‖u‖ ^ 2) :
    ‖reducedRemainderAngle hρ hs α p ε dw₀ d2w₀ b₀‖ ≤
      δ ^ (2 * p) * γ *
        (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) *
        ‖u‖ ^ 2 := by
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hε1 : ε ≤ 1 := (le_of_mem_dampingInterval hε).trans hδ1
  have hεp : ε ^ (2 * p) ≤ δ ^ (2 * p) :=
    Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have hE : 0 ≤ energyInnerConst ν d s lam := (energyInnerConst_pos d hs lam).le
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hAdw : angleAlgConst ν s * ‖dw₀‖ ≤ 1 := by
    calc angleAlgConst ν s * ‖dw₀‖
        ≤ angleAlgConst ν s *
            (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hdw₀ hA
      _ = (δ ^ (2 * p) * γ * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α) *
            ‖u‖ ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall hu2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 : ‖mulAngle hρ hs dw₀ dw₀‖ ≤
      δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
    calc ‖mulAngle hρ hs dw₀ dw₀‖
        ≤ angleAlgConst ν s * ‖dw₀‖ * ‖dw₀‖ := norm_mulAngle_le hρ hs dw₀ dw₀
      _ ≤ 1 * ‖dw₀‖ := mul_le_mul_of_nonneg_right hAdw (norm_nonneg _)
      _ = ‖dw₀‖ := one_mul _
      _ ≤ δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := hdw₀
  have h3 : ‖ε • dw₀‖ ≤
      δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε_pos.le]
    calc ε * ‖dw₀‖
        ≤ 1 * (δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2) :=
          mul_le_mul hε1 hdw₀ (norm_nonneg _) zero_le_one
      _ = δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 := one_mul _
  have h4 : ‖(ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀‖ ≤
      δ ^ (2 * p) * γ * (|α| * energyInnerConst ν d s lam) * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
    have hmul : ‖mulAngle hρ hs b₀ dw₀‖ ≤ energyInnerConst ν d s lam * ‖u‖ ^ 2 := by
      calc ‖mulAngle hρ hs b₀ dw₀‖
          ≤ angleAlgConst ν s * ‖b₀‖ * ‖dw₀‖ := norm_mulAngle_le hρ hs b₀ dw₀
        _ = ‖b₀‖ * (angleAlgConst ν s * ‖dw₀‖) := by ring
        _ ≤ ‖b₀‖ * 1 := mul_le_mul_of_nonneg_left hAdw (norm_nonneg _)
        _ = ‖b₀‖ := mul_one _
        _ ≤ energyInnerConst ν d s lam * ‖u‖ ^ 2 := hb₀
    have hδγ : ε ^ (2 * p) ≤ δ ^ (2 * p) * γ :=
      hεp.trans (le_mul_of_one_le_right (Real.rpow_nonneg hδ.le _) hγ.le)
    calc ε ^ (2 * p) * |α| * ‖mulAngle hρ hs b₀ dw₀‖
        ≤ (δ ^ (2 * p) * γ) * |α| * (energyInnerConst ν d s lam * ‖u‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hδγ (abs_nonneg _)) hmul (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le) (abs_nonneg _))
      _ = δ ^ (2 * p) * γ * (|α| * energyInnerConst ν d s lam) * ‖u‖ ^ 2 := by ring
  rw [reducedRemainderAngle_def]
  have htri : ‖(mulAngle hρ hs dw₀ dw₀ + d2w₀) + ε • dw₀ +
        (ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀‖ ≤
      ‖mulAngle hρ hs dw₀ dw₀‖ + ‖d2w₀‖ + ‖ε • dw₀‖ +
        ‖(ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀‖ := by
    linarith [norm_add_le ((mulAngle hρ hs dw₀ dw₀ + d2w₀) + ε • dw₀)
        ((ε ^ (2 * p) * α) • mulAngle hρ hs b₀ dw₀),
      norm_add_le (mulAngle hρ hs dw₀ dw₀ + d2w₀) (ε • dw₀),
      norm_add_le (mulAngle hρ hs dw₀ dw₀) d2w₀]
  calc _ ≤ _ := htri
    _ ≤ δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 +
          δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 +
          δ ^ (2 * p) * γ * gaugeExponentConst ν d s τ lam α * ‖u‖ ^ 2 +
          δ ^ (2 * p) * γ * (|α| * energyInnerConst ν d s lam) * ‖u‖ ^ 2 :=
        add_le_add (add_le_add (add_le_add h1 hd2w₀) h3) h4
    _ = _ := by ring

/-- Norm estimate for `reducedRemainderAngleOfV` (`Proposition 3.1(iii)`, lines 505–524). -/
theorem norm_reducedRemainderAngleOfV_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * angleAlgConst ν s *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    ‖reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u‖ ≤
      δ ^ (2 * p) * γ *
        (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) *
        ‖u‖ ^ 2 := by
  rw [reducedRemainderAngleOfV_def]
  have hb₀ : ‖energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)‖ ≤
      energyInnerConst ν d s lam * ‖u‖ ^ 2 :=
    (norm_energyAngle_le hρ hs lam hω _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusionZeroMean_le le_rfl (by linarith) u) 2)
        (energyInnerConst_pos d hs lam).le)
  exact norm_reducedRemainderAngle_le hρ hs hτ lam α p hp hδ hδ1 hε hdio.1 hu hsmall
    (norm_reducedRemainderDw0_le hρ hs hτ lam α p hp hδ hε hω hdio u)
    (norm_reducedRemainderD2w0_le hρ hs hτ lam α p hp hδ hε hω hdio u) hb₀

/-- Universal Sobolev constant $\tilde{K}(\nu, d, s, \tau, \lambda, \alpha)$ in Proposition
3.1(iii) (`\eqref{R2}`, line 368). -/
noncomputable def reducedRemainderConst (ν d : ℕ) (s τ lam α : ℝ) : ℝ :=
  54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam +
    angleAlgConst ν s *
      (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam)

lemma reducedRemainderConst_def (ν d : ℕ) (s τ lam α : ℝ) :
    reducedRemainderConst ν d s τ lam α =
      54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam +
        angleAlgConst ν s *
          (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) := by
  rfl

/-- Strict positivity of `reducedRemainderConst` for $s > \nu / 2$ and $\tau \ge 0$. -/
theorem reducedRemainderConst_pos {ν : ℕ} (d : ℕ) {s τ : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α : ℝ) : 0 < reducedRemainderConst ν d s τ lam α := by
  rw [reducedRemainderConst_def]
  have hA := angleAlgConst_pos hs
  have hE := energyInnerConst_pos d hs lam
  have hK := gaugeExponentConst_nonneg d hs hτ lam α
  have h1 : 0 < 54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam := by
    positivity
  have h2 : 0 ≤ angleAlgConst ν s *
      (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) :=
    mul_nonneg hA.le (add_nonneg (mul_nonneg (by norm_num) hK) (mul_nonneg (abs_nonneg α) hE.le))
  linarith

/-- Continuous linear angle multiplication `BeamAnisoSpace →L[ℝ] BeamZeroMeanSpace` obtained by
composing `smulAngleZeroMeanCLM` with `anisoToZeroMean`. -/
noncomputable def smulAngleAnisoToZeroMean {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (ω : EuclideanSpace ℝ (Fin ν)) (a : BeamAngleSpace ν ρ s) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  (smulAngleZeroMeanCLM hρ hs a).comp anisoToZeroMean

@[simp]
lemma smulAngleAnisoToZeroMean_apply {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (a : BeamAngleSpace ν ρ s)
    (h : BeamAnisoSpace ν d ω ρ s) :
    smulAngleAnisoToZeroMean hρ hs ω a h = smulAngleZeroMean hρ hs a (anisoToZeroMean h) := by
  simp [smulAngleAnisoToZeroMean]

/-- Compatibility of `anisoToZeroMean` with `gaugeMultAnisoOp`. -/
theorem anisoToZeroMean_gaugeMultAnisoOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamAnisoSpace ν d ω ρ s) :
    anisoToZeroMean (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h) =
      gaugeMultOp hρ hs hτ lam α p ε ω hdio u (anisoToZeroMean h) := by
  ext q
  simp [gaugeMultAnisoOp_apply, gaugeMultOp_apply]

/-- Compatibility of `anisoToZeroMean` with `gaugeMultAnisoInvOp`. -/
theorem anisoToZeroMean_gaugeMultAnisoInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamAnisoSpace ν d ω ρ s) :
    anisoToZeroMean (gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u h) =
      gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u (anisoToZeroMean h) := by
  ext q
  simp [gaugeMultAnisoInvOp_apply, gaugeMultInvOp_apply]

/-- Compatibility of `gaugeMultAnisoOp` with `zeroMeanToAniso`. -/
theorem gaugeMultAnisoOp_zeroMeanToAniso {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamZeroMeanSpace ν d ρ (s + 2)) :
    gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u (zeroMeanToAniso hω h) =
      zeroMeanToAniso hω
        (smulAngleZeroMean hρ (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u) h) := by
  apply injective_anisoToZeroMean
  ext q
  simp [gaugeMultAnisoOp_apply]

/-- Sharp anisotropic conjugated remainder operator
$\tilde{\mathcal{R}}_{\mathrm{aniso}} : \mathrm{BeamAnisoSpace}\,\nu\,d\,\omega\,\rho\,s \to_L
\widetilde{H}^{\rho, s}_0$ (`Proposition 3.1(iii)`, `\eqref{E:R12}`, lines 415–417). -/
noncomputable def reducedRemainderOpAniso {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  (ε ^ (2 * p) * α) •
    ((gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u).comp
      ((beamRemainderOpAniso hρ hs lam ω u₄).comp
        (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u))) +
    smulAngleAnisoToZeroMean hρ hs ω (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)

lemma reducedRemainderOpAniso_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u =
      (ε ^ (2 * p) * α) •
        ((gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u).comp
          ((beamRemainderOpAniso hρ hs lam ω
            (inclusionZeroMean le_rfl (by linarith) u)).comp
            (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u))) +
        smulAngleAnisoToZeroMean hρ hs ω
          (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u) := by
  rfl

@[simp]
lemma reducedRemainderOpAniso_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamAnisoSpace ν d ω ρ s) :
    reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u h =
      (ε ^ (2 * p) * α) •
        gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
          (beamRemainderOpAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
            (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h)) +
        smulAngleZeroMean hρ hs (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)
          (anisoToZeroMean h) := by
  simp [reducedRemainderOpAniso_def]

private lemma small_left_of_max {ν d : ℕ} {s τ δ γ p lam α : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (hδ : 0 < δ) (hγ : 1 < γ)
    (hsmall : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    δ ^ (2 * p) * γ * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hK := gaugeExponentConst_nonneg d hs hτ lam α
  have hδγ : 0 ≤ δ ^ (2 * p) * γ :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_lt_one.trans hγ).le
  calc δ ^ (2 * p) * γ * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α
      ≤ δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
          gaugeExponentConst ν d s τ lam α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hδγ) hK
    _ ≤ 1 := hsmall

private lemma small_right_of_max {ν d : ℕ} {s τ δ γ p lam α : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (hδ : 0 < δ) (hγ : 1 < γ)
    (hsmall : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1) :
    δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hK := gaugeExponentConst_nonneg d hs hτ lam α
  have hδγ : 0 ≤ δ ^ (2 * p) * γ :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_lt_one.trans hγ).le
  calc δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α
      ≤ δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
          gaugeExponentConst ν d s τ lam α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hδγ) hK
    _ ≤ 1 := hsmall

/-- Sharp anisotropic remainder estimate (`Proposition 3.1(iii)`, `\eqref{R2}`, line 368):
$\|\tilde{\mathcal{R}}_{\mathrm{aniso}} h\|_{\rho, s} \le
\delta^{2p} \gamma \tilde{K} \|u\|^2_{\rho, s+\tau+6} \|h\|_{\mathrm{aniso}}$. -/
theorem norm_reducedRemainderOpAniso_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamAnisoSpace ν d ω ρ s) :
    ‖reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u h‖ ≤
      δ ^ (2 * p) * γ * reducedRemainderConst ν d s τ lam α * ‖u‖ ^ 2 * ‖h‖ := by
  have hsmall_s := small_left_of_max hs hτ hδ hdio.1 hsmall
  have hsmall_s2 := small_right_of_max hs hτ hδ hdio.1 hsmall
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hεp : ε ^ (2 * p) ≤ δ ^ (2 * p) :=
    Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hE : 0 ≤ energyInnerConst ν d s lam := (energyInnerConst_pos d hs lam).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  have hu₄ : ‖u₄‖ ≤ ‖u‖ := norm_inclusionZeroMean_le le_rfl (by linarith) u
  have hA_h := norm_gaugeMultAnisoOp_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall_s2 h
  have hR_h := norm_beamRemainderOpAniso_le hρ hs lam hω u₄
    (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h)
  have hAinv := norm_gaugeMultInvOp_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall_s2
    (beamRemainderOpAniso hρ hs lam ω u₄ (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h))
  have h1 : ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
      (beamRemainderOpAniso hρ hs lam ω u₄
        (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h))‖ ≤
      54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
    calc _ ≤ 3 * angleAlgConst ν s *
            ‖beamRemainderOpAniso hρ hs lam ω u₄
              (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h)‖ := hAinv
      _ ≤ 3 * angleAlgConst ν s *
            (2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u₄‖ ^ 2 *
              ‖gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h‖) :=
          mul_le_mul_of_nonneg_left hR_h (by positivity)
      _ ≤ 3 * angleAlgConst ν s *
            (2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 2 *
              (9 * angleAlgConst ν s * ‖h‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₄ 2)
                (mul_nonneg (mul_nonneg zero_le_two hA) hE))
              hA_h (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA) hE) (sq_nonneg _)))
            (by positivity)
      _ = 54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by ring
  have hterm1 : ‖(ε ^ (2 * p) * α) •
      gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (beamRemainderOpAniso hρ hs lam ω u₄
          (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u h))‖ ≤
      δ ^ (2 * p) * γ *
        (54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam) *
        ‖u‖ ^ 2 * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
    have hδγ : ε ^ (2 * p) * |α| ≤ δ ^ (2 * p) * γ * (|α| + 1) :=
      mul_le_mul (hεp.trans (le_mul_of_one_le_right (Real.rpow_nonneg hδ.le _) hdio.1.le))
        (by linarith [abs_nonneg α]) (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le)
    calc ε ^ (2 * p) * |α| * ‖_‖
        ≤ (δ ^ (2 * p) * γ * (|α| + 1)) *
            (54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖) :=
          mul_le_mul hδγ h1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le) (by positivity))
      _ = _ := by ring
  have hrem := norm_reducedRemainderAngleOfV_le hρ hs hτ lam α p hp hδ hδ1 hε hω hdio u hu
    hsmall_s
  have hterm2 : ‖smulAngleZeroMean hρ hs (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)
      (anisoToZeroMean h)‖ ≤
      δ ^ (2 * p) * γ *
        (angleAlgConst ν s *
          (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam)) *
        ‖u‖ ^ 2 * ‖h‖ := by
    calc _ ≤ angleAlgConst ν s *
            ‖reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u‖ *
            ‖anisoToZeroMean h‖ := norm_smulAngleZeroMean_le hρ hs _ _
      _ ≤ angleAlgConst ν s *
            (δ ^ (2 * p) * γ *
              (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) *
              ‖u‖ ^ 2) * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrem hA) (norm_anisoToZeroMean_le h)
            (norm_nonneg _)
            (mul_nonneg hA (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _)
              hγ_pos.le) (add_nonneg (mul_nonneg (by norm_num) hK)
              (mul_nonneg (abs_nonneg α) hE))) (sq_nonneg _)))
      _ = _ := by ring
  rw [reducedRemainderOpAniso_apply, reducedRemainderConst_def]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = _ := by ring

private lemma angleAlgConst_add_one_le {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) :
    angleAlgConst ν (s + 1) ≤ 2 * angleAlgConst ν s := by
  have hs1 : (ν : ℝ) / 2 < s + 1 := by linarith
  have hle : (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * (s + 1)))) ≤
      ∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)) :=
    Summable.tsum_le_tsum
      (fun l ↦ Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket l) (by linarith))
      (summable_angleBracket_rpow_neg hs1) (summable_angleBracket_rpow_neg hs)
  rw [angleAlgConst_def, angleAlgConst_def, show s + 1 + 1 = (s + 1) + 1 by ring,
    Real.rpow_add two_pos, Real.rpow_one]
  calc (2 ^ (s + 1) * 2) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * (s + 1))))
      ≤ (2 ^ (s + 1) * 2) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)
    _ = 2 * (2 ^ (s + 1) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)))) := by ring

/-- $1$-derivative-loss Sobolev conjugated remainder operator
$\tilde{\mathcal{R}} : \widetilde{H}^{\rho, s + 1}_0 \to_L \widetilde{H}^{\rho, s}_0$
(`\eqref{E:R12}`, lines 415–417). -/
noncomputable def reducedRemainderOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    BeamZeroMeanSpace ν d ρ (s + 1) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  let β₁ : BeamAngleSpace ν ρ (s + 1) :=
    inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)
  let gaugeOne : BeamZeroMeanSpace ν d ρ (s + 1) →L[ℝ] BeamZeroMeanSpace ν d ρ (s + 1) :=
    smulAngleZeroMeanCLM hρ (by linarith) β₁
  (ε ^ (2 * p) * α) •
    ((gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u).comp
      ((beamRemainderOp hρ hs lam ω u₄).comp gaugeOne)) +
    (smulAngleZeroMeanCLM hρ hs (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)).comp
      (inclusionZeroMean le_rfl (by linarith))

lemma reducedRemainderOp_def {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderOp hρ hs hτ lam α p ε ω hdio u =
      (ε ^ (2 * p) * α) •
        ((gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u).comp
          ((beamRemainderOp hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).comp
            (smulAngleZeroMeanCLM hρ (by linarith)
              (inclusionAngle le_rfl (by linarith)
                (gaugeFactor hρ hs hτ lam α p ε ω hdio u))))) +
        (smulAngleZeroMeanCLM hρ hs
          (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)).comp
          (inclusionZeroMean le_rfl (by linarith)) := by
  rfl

@[simp]
lemma reducedRemainderOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h =
      (ε ^ (2 * p) * α) •
        gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
          (beamRemainderOp hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
            (smulAngleZeroMean hρ (by linarith)
              (inclusionAngle le_rfl (by linarith)
                (gaugeFactor hρ hs hτ lam α p ε ω hdio u)) h)) +
        smulAngleZeroMean hρ hs (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)
          (inclusionZeroMean le_rfl (by linarith) h) := by
  simp [reducedRemainderOp_def]

private lemma beamRemainderOp_eq_beamRemainderOpAniso_of_coeff {ν d : ℕ} {ρ s : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4))
    (w₁ : BeamZeroMeanSpace ν d ρ (s + 1)) (wA : BeamAnisoSpace ν d ω ρ s)
    (hcoeff : ∀ p, w₁.coeff p = wA.coeff p) :
    beamRemainderOp hρ hs lam ω u w₁ = beamRemainderOpAniso hρ hs lam ω u wA := by
  rw [beamRemainderOp_apply, beamRemainderOpAniso_apply]
  have heq : energyInnerAngleOne hρ hs lam ω u w₁ =
      energyInnerAngleAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) wA := by
    ext k
    simp only [energyInnerAngleOne_apply, energyInnerAngleAniso_apply, BeamAngleSpace.coeff_add,
      BeamAngleSpace.coeff_smul, coeff_spatialInnerAngle, coeff_spatialBiharmZeroMean,
      coeff_spatialLapZeroMean, coeff_anisoLap, coeff_anisoOmegaDeriv, coeff_omegaDerivZeroMean,
      coeff_inclusionZeroMean]
    refine congrArg₂ (· + ·) (congrArg _ (congrArg _ (tsum_congr fun p ↦ ?_)))
      (congrArg _ (tsum_congr fun p ↦ ?_))
    · rw [hcoeff, spatialFreqSq_neg]
      push_cast
      ring
    · rw [hcoeff]
  rw [heq]

/-- Compatibility between `reducedRemainderOp` and `reducedRemainderOpAniso` on
$\widetilde{H}^{\rho, s + 2}_0$. -/
theorem reducedRemainderOp_eq_aniso {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h : BeamZeroMeanSpace ν d ρ (s + 2)) :
    reducedRemainderOp hρ hs hτ lam α p ε ω hdio u (inclusionZeroMean le_rfl (by linarith) h) =
      reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u (zeroMeanToAniso hω h) := by
  rw [reducedRemainderOp_apply, reducedRemainderOpAniso_apply]
  have hincl : inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith)
      (inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h) =
      anisoToZeroMean (zeroMeanToAniso hω h) := by
    ext q; simp
  have hrem : beamRemainderOp hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
        (smulAngleZeroMean hρ (by linarith)
          (inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u))
          (inclusionZeroMean le_rfl (by linarith) h)) =
      beamRemainderOpAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
        (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u (zeroMeanToAniso hω h)) := by
    refine beamRemainderOp_eq_beamRemainderOpAniso_of_coeff hρ hs lam ω _ _ _ fun q ↦ ?_
    simp [gaugeMultAnisoOp_apply]
  rw [hincl, hrem]

/-- Norm estimate for the $1$-derivative-loss Sobolev remainder `reducedRemainderOp`. -/
theorem norm_reducedRemainderOp_le {ν d : ℕ} {ρ s γ τ δ ε : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    ‖reducedRemainderOp hρ hs hτ lam α p ε ω hdio u h‖ ≤
      δ ^ (2 * p) * γ * reducedRemainderConst ν d s τ lam α * ‖u‖ ^ 2 * ‖h‖ := by
  have hsmall_s := small_left_of_max hs hτ hδ hdio.1 hsmall
  have hsmall_s2 := small_right_of_max hs hτ hδ hdio.1 hsmall
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hεp : ε ^ (2 * p) ≤ δ ^ (2 * p) :=
    Real.rpow_le_rpow hε_pos.le (le_of_mem_dampingInterval hε) (by linarith)
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hE : 0 ≤ energyInnerConst ν d s lam := (energyInnerConst_pos d hs lam).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  have hu₄ : ‖u₄‖ ≤ ‖u‖ := norm_inclusionZeroMean_le le_rfl (by linarith) u
  let β₁ : BeamAngleSpace ν ρ (s + 1) :=
    inclusionAngle le_rfl (by linarith) (gaugeFactor hρ hs hτ lam α p ε ω hdio u)
  have hβ₁ : ‖β₁‖ ≤ 3 := (norm_inclusionAngle_le le_rfl (by linarith) _).trans
    (norm_gaugeFactor_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall_s2)
  have hgauge_h : ‖smulAngleZeroMean hρ (by linarith : (ν : ℝ) / 2 < s + 1) β₁ h‖ ≤
      9 * angleAlgConst ν s * ‖h‖ := by
    have hA1 : 0 ≤ angleAlgConst ν (s + 1) := (angleAlgConst_pos (by linarith)).le
    calc ‖smulAngleZeroMean hρ (by linarith : (ν : ℝ) / 2 < s + 1) β₁ h‖
        ≤ angleAlgConst ν (s + 1) * ‖β₁‖ * ‖h‖ := norm_smulAngleZeroMean_le hρ _ β₁ h
      _ ≤ (2 * angleAlgConst ν s) * 3 * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (angleAlgConst_add_one_le hs) hβ₁ (norm_nonneg _)
              (mul_nonneg zero_le_two hA))
            (norm_nonneg h)
      _ ≤ 9 * angleAlgConst ν s * ‖h‖ := by
          nlinarith [mul_nonneg hA (norm_nonneg h)]
  have hR_h := norm_beamRemainderOp_le hρ hs lam hω u₄ (smulAngleZeroMean hρ (by linarith) β₁ h)
  have hAinv := norm_gaugeMultInvOp_le hρ hs hτ lam α p hp hδ hε hω hdio u hu hsmall_s2
    (beamRemainderOp hρ hs lam ω u₄ (smulAngleZeroMean hρ (by linarith) β₁ h))
  have h1 : ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
      (beamRemainderOp hρ hs lam ω u₄ (smulAngleZeroMean hρ (by linarith) β₁ h))‖ ≤
      54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
    calc _ ≤ 3 * angleAlgConst ν s *
            ‖beamRemainderOp hρ hs lam ω u₄ (smulAngleZeroMean hρ (by linarith) β₁ h)‖ := hAinv
      _ ≤ 3 * angleAlgConst ν s *
            (2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u₄‖ ^ 2 *
              ‖smulAngleZeroMean hρ (by linarith) β₁ h‖) :=
          mul_le_mul_of_nonneg_left hR_h (by positivity)
      _ ≤ 3 * angleAlgConst ν s *
            (2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 2 *
              (9 * angleAlgConst ν s * ‖h‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₄ 2)
                (mul_nonneg (mul_nonneg zero_le_two hA) hE))
              hgauge_h (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA) hE) (sq_nonneg _)))
            (by positivity)
      _ = 54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by ring
  have hterm1 : ‖(ε ^ (2 * p) * α) •
      gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (beamRemainderOp hρ hs lam ω u₄ (smulAngleZeroMean hρ (by linarith) β₁ h))‖ ≤
      δ ^ (2 * p) * γ *
        (54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam) *
        ‖u‖ ^ 2 * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
    have hδγ : ε ^ (2 * p) * |α| ≤ δ ^ (2 * p) * γ * (|α| + 1) :=
      mul_le_mul (hεp.trans (le_mul_of_one_le_right (Real.rpow_nonneg hδ.le _) hdio.1.le))
        (by linarith [abs_nonneg α]) (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le)
    calc ε ^ (2 * p) * |α| * ‖_‖
        ≤ (δ ^ (2 * p) * γ * (|α| + 1)) *
            (54 * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖) :=
          mul_le_mul hδγ h1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le) (by positivity))
      _ = _ := by ring
  have hrem := norm_reducedRemainderAngleOfV_le hρ hs hτ lam α p hp hδ hδ1 hε hω hdio u hu
    hsmall_s
  have hterm2 : ‖smulAngleZeroMean hρ hs (reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u)
      (inclusionZeroMean le_rfl (by linarith) h)‖ ≤
      δ ^ (2 * p) * γ *
        (angleAlgConst ν s *
          (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam)) *
        ‖u‖ ^ 2 * ‖h‖ := by
    calc _ ≤ angleAlgConst ν s *
            ‖reducedRemainderAngleOfV hρ hs hτ lam α p ε ω hdio u‖ *
            ‖inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h‖ :=
          norm_smulAngleZeroMean_le hρ hs _ _
      _ ≤ angleAlgConst ν s *
            (δ ^ (2 * p) * γ *
              (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) *
              ‖u‖ ^ 2) * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrem hA)
            (norm_inclusionZeroMean_le le_rfl (by linarith) h) (norm_nonneg _)
            (mul_nonneg hA (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _)
              hγ_pos.le) (add_nonneg (mul_nonneg (by norm_num) hK)
              (mul_nonneg (abs_nonneg α) hE))) (sq_nonneg _)))
      _ = _ := by ring
  rw [reducedRemainderOp_apply, reducedRemainderConst_def]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = _ := by ring

private lemma reducedRemainderDw0_eq {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) :
    reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u =
      ((1 / 2 : ℝ) * ε ^ (2 * p)) •
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) • oneAngle -
          α • energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)) := by
  ext k
  rw [reducedRemainderDw0_def]
  simp only [coeff_inclusionAngle, coeff_omegaDerivAngle, coeff_gaugeExponent,
    BeamAngleSpace.coeff_smul, BeamAngleSpace.coeff_sub, coeff_oneAngle]
  by_cases hk : k = 0
  · subst hk
    rw [freqPairing_def]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
      mul_zero, ↓reduceIte, zero_mul, ↓reduceIte, mul_one]
    rw [ofReal_meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)]
    have heq : (energyAngle hρ hs lam ω
          (inclusionZeroMean le_rfl (by linarith)
            (inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u))).coeff 0 =
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).coeff 0 := by
      simp [energyAngle_def, energyInnerAngle_def, coeff_spatialInnerAngle,
        coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
    rw [heq, sub_self, mul_zero]
  · simp only [hk, ↓reduceIte, coeff_gaugeSourceAngle, mul_zero, zero_sub]
    have hne : Complex.I * (freqPairing k ω.ofLp : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hdio.freqPairing_ne_zero hk))
    have hmul : Complex.I * (freqPairing k ω.ofLp : ℂ) *
          ((((1 / 2 : ℝ) * ε ^ (2 * p) : ℝ) : ℂ) *
            (-((α : ℂ) *
              (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
                (inclusionZeroMean le_rfl (by linarith) u)).coeff k) /
              (Complex.I * (freqPairing k ω.ofLp : ℂ)))) =
        (((1 / 2 : ℝ) * ε ^ (2 * p) : ℝ) : ℂ) *
          (-((α : ℂ) *
            (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
              (inclusionZeroMean le_rfl (by linarith) u)).coeff k)) := by
      calc _ = (((1 / 2 : ℝ) * ε ^ (2 * p) : ℝ) : ℂ) *
              ((Complex.I * (freqPairing k ω.ofLp : ℂ)) *
                ((-((α : ℂ) *
                  (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
                    (inclusionZeroMean le_rfl (by linarith) u)).coeff k)) /
                  (Complex.I * (freqPairing k ω.ofLp : ℂ)))) := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hne]
    have heq : (energyAngle (s := s + τ + 2) hρ (by linarith) lam ω
          (inclusionZeroMean le_rfl (by linarith) u)).coeff k =
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)).coeff k := by
      simp [energyAngle_def, energyInnerAngle_def, coeff_spatialInnerAngle,
        coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
    rw [hmul, heq]

private lemma spatialBiharm_smulAngle {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (β : BeamAngleSpace ν ρ s) (h htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (hhtilde : inclusionZeroMean le_rfl (by linarith) htilde =
      smulAngleZeroMean hρ hs β (inclusionZeroMean le_rfl (by linarith) h)) :
    spatialBiharmZeroMean htilde = smulAngleZeroMean hρ hs β (spatialBiharmZeroMean h) := by
  ext ⟨k, j⟩
  have hc : htilde.coeff (k, j) = ∑' l : Fin ν → ℤ, β.coeff (k - l) * h.coeff (l, j) := by
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hhtilde
    simpa [coeff_smulAngleZeroMean] using h1
  rw [coeff_spatialBiharmZeroMean, hc, coeff_smulAngleZeroMean, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [coeff_spatialBiharmZeroMean]
  ring

private lemma spatialLap_smulAngle {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (β : BeamAngleSpace ν ρ s) (h htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (hhtilde : inclusionZeroMean le_rfl (by linarith) htilde =
      smulAngleZeroMean hρ hs β (inclusionZeroMean le_rfl (by linarith) h)) :
    spatialLapZeroMean (inclusionZeroMean (s' := s + 2) le_rfl (by linarith) htilde) =
      smulAngleZeroMean hρ hs β
        (spatialLapZeroMean (inclusionZeroMean (s' := s + 2) le_rfl (by linarith) h)) := by
  ext ⟨k, j⟩
  have hc : htilde.coeff (k, j) = ∑' l : Fin ν → ℤ, β.coeff (k - l) * h.coeff (l, j) := by
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hhtilde
    simpa [coeff_smulAngleZeroMean] using h1
  rw [coeff_spatialLapZeroMean, coeff_inclusionZeroMean, hc, coeff_smulAngleZeroMean,
    ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [coeff_spatialLapZeroMean, coeff_inclusionZeroMean]
  ring

private lemma omegaDerivZeroMean_smulAngle {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (ω : EuclideanSpace ℝ (Fin ν)) (β : BeamAngleSpace ν ρ (s + 1))
    (h htilde : BeamZeroMeanSpace ν d ρ (s + 1))
    (hhtilde : inclusionZeroMean le_rfl (by linarith) htilde =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β)
        (inclusionZeroMean le_rfl (by linarith) h)) :
    omegaDerivZeroMean ω htilde =
      smulAngleZeroMean hρ hs (omegaDerivAngle ω β) (inclusionZeroMean le_rfl (by linarith) h) +
        smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β)
          (omegaDerivZeroMean ω h) := by
  ext ⟨k, j⟩
  have hc : htilde.coeff (k, j) = ∑' l : Fin ν → ℤ, β.coeff (k - l) * h.coeff (l, j) := by
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hhtilde
    simpa [coeff_smulAngleZeroMean] using h1
  rw [BeamZeroMeanSpace.coeff_add, coeff_omegaDerivZeroMean, hc, coeff_smulAngleZeroMean,
    coeff_smulAngleZeroMean]
  have h1 := summable_angleZeroMean_conv_pair hρ hs (omegaDerivAngle ω β)
    (inclusionZeroMean le_rfl (by linarith) h) k j
  have h2 := summable_angleZeroMean_conv_pair hρ hs (inclusionAngle le_rfl (by linarith) β)
    (omegaDerivZeroMean ω h) k j
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  simp only [coeff_omegaDerivAngle, coeff_inclusionAngle, coeff_inclusionZeroMean,
    coeff_omegaDerivZeroMean]
  have hfp : (freqPairing k ω.ofLp : ℂ) =
      (freqPairing (k - l) ω.ofLp : ℂ) + (freqPairing l ω.ofLp : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      sub_add_cancel]
  rw [hfp]; ring

private lemma omegaDerivSq_gaugeMult {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (β₁ dw₁ : BeamAngleSpace ν ρ (s + 1))
    (hdβ₁ : omegaDerivAngle ω β₁ =
      mulAngle hρ hs (inclusionAngle le_rfl (by linarith) β₁)
        (inclusionAngle le_rfl (by linarith) dw₁))
    (h htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (hhtilde : inclusionZeroMean le_rfl (by linarith) htilde =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β₁)
        (inclusionZeroMean le_rfl (by linarith) h)) :
    let β₀ := inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) β₁
    let dw₀ := inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) dw₁
    let d2w₀ := omegaDerivAngle ω dw₁
    omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) htilde) =
      smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ (mulAngle hρ hs dw₀ dw₀ + d2w₀))
          (inclusionZeroMean le_rfl (by linarith) h) +
        (2 : ℝ) • smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀)
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) +
        smulAngleZeroMean hρ hs β₀
          (omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) := by
  intro β₀ dw₀ d2w₀
  let h₂ : BeamZeroMeanSpace ν d ρ (s + 2) := inclusionZeroMean le_rfl (by linarith) h
  let h₁ : BeamZeroMeanSpace ν d ρ (s + 1) := inclusionZeroMean le_rfl (by linarith) h
  let h₀ : BeamZeroMeanSpace ν d ρ s := inclusionZeroMean le_rfl (by linarith) h
  let ht₂ : BeamZeroMeanSpace ν d ρ (s + 2) := inclusionZeroMean le_rfl (by linarith) htilde
  let ht₁ : BeamZeroMeanSpace ν d ρ (s + 1) := inclusionZeroMean le_rfl (by linarith) htilde
  have hinc_h1 : inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h₁ = h₀ := by
    ext q; simp [h₁, h₀]
  have hht₁ : inclusionZeroMean le_rfl (by linarith) ht₁ =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β₁)
        (inclusionZeroMean le_rfl (by linarith) h₁) := by
    ext q
    simpa [ht₁, h₁, coeff_inclusionZeroMean] using
      congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff q) hhtilde
  have hd_ht₁ : omegaDerivZeroMean ω ht₁ =
      smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀) h₀ +
        smulAngleZeroMean hρ hs β₀ (omegaDerivZeroMean ω h₁) := by
    rw [omegaDerivZeroMean_smulAngle hρ hs ω β₁ h₁ ht₁ hht₁, hdβ₁, hinc_h1]
  have hd_ht₂' :
      inclusionZeroMean (s' := s) (s := s + 1) le_rfl (by linarith)
        (omegaDerivZeroMean (ρ := ρ) (s := s + 1) ω
          (inclusionZeroMean le_rfl (by linarith) ht₂ : BeamZeroMeanSpace ν d ρ (s + 1 + 1))) =
      smulAngleZeroMean hρ hs β₀ (omegaDerivZeroMean ω h₁ + smulAngleZeroMean hρ hs dw₀ h₀) := by
    ext ⟨k, j⟩
    have hstep := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hd_ht₁
    simp only [ht₁, ht₂, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean] at hstep ⊢
    rw [hstep, smulAngleZeroMean_add_right, smulAngleZeroMean_mulAngle, add_comm]
  ext ⟨k, j⟩
  have hstep := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hd_ht₂'
  simp only [coeff_inclusionZeroMean, coeff_omegaDerivZeroMean] at hstep
  let z₁ : BeamZeroMeanSpace ν d ρ (s + 1) :=
    omegaDerivZeroMean (s := s + 1) ω (inclusionZeroMean le_rfl (by linarith) h₂) +
      smulAngleZeroMean hρ (by linarith) dw₁ h₁
  have hd_z₁ : omegaDerivZeroMean ω z₁ =
      omegaDerivZeroMean ω
        (omegaDerivZeroMean (s := s + 1) ω (inclusionZeroMean le_rfl (by linarith) h₂)) +
        smulAngleZeroMean hρ hs d2w₀ h₀ +
        smulAngleZeroMean hρ hs dw₀ (omegaDerivZeroMean ω h₁) := by
    ext ⟨l, j'⟩
    have hztmp : inclusionZeroMean le_rfl (by linarith)
        (smulAngleZeroMean hρ (by linarith) dw₁ h₁) =
        smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) dw₁)
          (inclusionZeroMean le_rfl (by linarith) h₁) := by
      ext q; simp
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (l, j'))
      (omegaDerivZeroMean_smulAngle hρ hs ω dw₁ h₁
        (smulAngleZeroMean hρ (by linarith) dw₁ h₁) hztmp)
    simp only [z₁, (omegaDerivZeroMean ω).map_add, BeamZeroMeanSpace.coeff_add]
    rw [h1]
    simp only [BeamZeroMeanSpace.coeff_add, hinc_h1, dw₀, d2w₀, add_assoc]
  let zt₁ : BeamZeroMeanSpace ν d ρ (s + 1) := smulAngleZeroMean hρ (by linarith) β₁ z₁
  have hzt₁_eq : inclusionZeroMean le_rfl (by linarith) zt₁ =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β₁)
        (inclusionZeroMean le_rfl (by linarith) z₁) := by
    ext q; simp [zt₁]
  have hz₁_fold : inclusionZeroMean (s' := s) le_rfl (by linarith) z₁ =
      omegaDerivZeroMean ω h₁ + smulAngleZeroMean hρ hs dw₀ h₀ := by
    ext q
    simp [z₁, h₂, h₁, h₀, dw₀]
  have hd_b : Complex.I * (freqPairing k ω.ofLp : ℂ) *
      (smulAngleZeroMean hρ hs β₀
        (omegaDerivZeroMean ω h₁ + smulAngleZeroMean hρ hs dw₀ h₀)).coeff (k, j) =
      (smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀)
        (omegaDerivZeroMean ω h₁ + smulAngleZeroMean hρ hs dw₀ h₀)).coeff (k, j) +
      (smulAngleZeroMean hρ hs β₀ (omegaDerivZeroMean ω z₁)).coeff (k, j) := by
    have h1 := omegaDerivZeroMean_smulAngle hρ hs ω β₁ z₁ zt₁ hzt₁_eq
    rw [hdβ₁, hz₁_fold] at h1
    exact congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) h1
  have h2_eq : omegaDerivZeroMean ω
      (omegaDerivZeroMean (s := s + 1) ω (inclusionZeroMean le_rfl (by linarith) h₂)) =
      omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) h) := by
    ext q
    rw [omegaDerivSqZeroMean_eq_comp]
    simp [h₂]
  have hcomb :
      (smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀)
          (omegaDerivZeroMean ω h₁ + smulAngleZeroMean hρ hs dw₀ h₀) +
        smulAngleZeroMean hρ hs β₀
          (omegaDerivZeroMean ω
              (omegaDerivZeroMean (s := s + 1) ω (inclusionZeroMean le_rfl (by linarith) h₂)) +
            smulAngleZeroMean hρ hs d2w₀ h₀ +
            smulAngleZeroMean hρ hs dw₀ (omegaDerivZeroMean ω h₁))) =
      smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ (mulAngle hρ hs dw₀ dw₀ + d2w₀))
          (inclusionZeroMean le_rfl (by linarith) h) +
        (2 : ℝ) • smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀)
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) +
        smulAngleZeroMean hρ hs β₀
          (omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) := by
    rw [h2_eq, smulAngleZeroMean_add_right, smulAngleZeroMean_add_right,
      smulAngleZeroMean_add_right, mulAngle_add_right, smulAngleZeroMean_add_left,
      smulAngleZeroMean_mulAngle, smulAngleZeroMean_mulAngle, smulAngleZeroMean_mulAngle,
      mulAngle_assoc]
    change _ = _ + (2 : ℝ) • smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀)
        (omegaDerivZeroMean ω h₁) + _
    module
  conv_lhs => rw [omegaDerivSqZeroMean_eq_comp]
  change Complex.I * (freqPairing k ω.ofLp : ℂ) *
    (Complex.I * (freqPairing k ω.ofLp : ℂ) * ht₂.coeff (k, j)) = _
  rw [hstep, hd_b, hd_z₁, ← BeamZeroMeanSpace.coeff_add, hcomb]

private lemma smulAngleZeroMean_sub_left' {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a₁ a₂ : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs (a₁ - a₂) w =
      smulAngleZeroMean hρ hs a₁ w - smulAngleZeroMean hρ hs a₂ w := by
  rw [sub_eq_add_neg, smulAngleZeroMean_add_left, ← neg_one_smul ℝ a₂,
    smulAngleZeroMean_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma smulAngleZeroMean_sub_right {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a : BeamAngleSpace ν ρ s) (w₁ w₂ : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (w₁ - w₂) =
      smulAngleZeroMean hρ hs a w₁ - smulAngleZeroMean hρ hs a w₂ := by
  rw [sub_eq_add_neg, smulAngleZeroMean_add_right, ← neg_one_smul ℝ w₂,
    smulAngleZeroMean_smul_right, neg_one_smul, sub_eq_add_neg]

/-- Exact Sobolev conjugation identity (`Proposition 3.1`):
$\mathcal{A}^{-1}(\mathcal{L}(\varepsilon, \omega, u) \tilde{h}) =
\mathcal{D} h + \tilde{\mathcal{R}} h$ for $\tilde{h} = \mathcal{A} h$. -/
theorem reducibleLinearizedOp_sobolev_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (h htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (hhtilde : inclusionZeroMean (s' := s) le_rfl (by linarith) htilde =
      gaugeMultOp hρ hs hτ lam α p ε ω hdio u
        (inclusionZeroMean (s' := s) le_rfl (by linarith) h)) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (linearizedBeamOp hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde) =
      diagBeamOp lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) h +
        reducedRemainderOp hρ hs hτ lam α p ε ω hdio u
          (inclusionZeroMean le_rfl (by linarith) h) := by
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  let w₂ : BeamAngleSpace ν ρ (s + 2) := gaugeExponent hρ hs hτ lam α p ε ω hdio u
  let w₁ : BeamAngleSpace ν ρ (s + 1) := inclusionAngle le_rfl (by linarith) w₂
  let β₂ : BeamAngleSpace ν ρ (s + 2) := gaugeFactor hρ hs hτ lam α p ε ω hdio u
  let β₁ : BeamAngleSpace ν ρ (s + 1) := inclusionAngle le_rfl (by linarith) β₂
  let β₀ : BeamAngleSpace ν ρ s := inclusionAngle le_rfl (by linarith) β₂
  let βinv₀ : BeamAngleSpace ν ρ s :=
    inclusionAngle le_rfl (by linarith) (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u)
  let dw₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) w₂)
  let dw₀ : BeamAngleSpace ν ρ s := reducedRemainderDw0 hρ hs hτ lam α p ε ω hdio u
  let d2w₀ : BeamAngleSpace ν ρ s := reducedRemainderD2w0 hρ hs hτ lam α p ε ω hdio u
  let b₀ : BeamAngleSpace ν ρ s :=
    energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u₄)
  let h₂ : BeamZeroMeanSpace ν d ρ (s + 2) := inclusionZeroMean le_rfl (by linarith) h
  let h₁ : BeamZeroMeanSpace ν d ρ (s + 1) := inclusionZeroMean le_rfl (by linarith) h
  let h₀ : BeamZeroMeanSpace ν d ρ s := inclusionZeroMean le_rfl (by linarith) h
  let ht₁ : BeamZeroMeanSpace ν d ρ (s + 1) := inclusionZeroMean le_rfl (by linarith) htilde
  have hβ₀_eq : inclusionAngle le_rfl (by linarith) β₁ = β₀ := by ext k; simp [β₁, β₀]
  have hdw₀_eq : inclusionAngle le_rfl (by linarith) dw₁ = dw₀ := by rfl
  have hdβ₁ : omegaDerivAngle ω β₁ = mulAngle hρ hs β₀ dw₀ := by
    have hβ₁_exp : β₁ = angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1) w₁ := by
      dsimp only [β₁, β₂]
      rw [gaugeFactor_def]
      exact inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ
        (by linarith : (ν : ℝ) / 2 < s + 1) le_rfl (by linarith) w₂
    have hβ₀_exp : angleExp hρ hs (inclusionAngle le_rfl (by linarith) w₁) = β₀ := by
      rw [← inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1) hρ hs le_rfl
        (by linarith) w₁, ← hβ₁_exp, hβ₀_eq]
    have hdw_eq : omegaDerivAngle ω w₁ = dw₀ := by
      ext k; simp [dw₀, reducedRemainderDw0_def, w₁, w₂]
    rw [hβ₁_exp, omegaDerivAngle_angleExp hρ hs ω w₁, hβ₀_exp, hdw_eq]
  have hhtilde' : inclusionZeroMean le_rfl (by linarith) htilde =
      smulAngleZeroMean hρ hs β₀ h₀ := by
    simpa [gaugeMultOp_apply] using hhtilde
  have hinc_h1 : inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) h₁ = h₀ := by
    ext q; simp [h₁, h₀]
  have hht₁ : inclusionZeroMean le_rfl (by linarith) ht₁ =
      smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) β₁)
        (inclusionZeroMean le_rfl (by linarith) h₁) := by
    ext q
    simpa [ht₁, h₁, h₀, hβ₀_eq] using
      congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff q) hhtilde'
  have hd_ht₁ : omegaDerivZeroMean ω ht₁ =
      smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀) h₀ +
        smulAngleZeroMean hρ hs β₀ (omegaDerivZeroMean ω h₁) := by
    have h1 := omegaDerivZeroMean_smulAngle hρ hs ω β₁ h₁ ht₁ hht₁
    rwa [hdβ₁, hβ₀_eq, hinc_h1] at h1
  have hd2_ht₂ : omegaDerivSqZeroMean ω (inclusionZeroMean le_rfl (by linarith) htilde) =
      smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ (mulAngle hρ hs dw₀ dw₀ + d2w₀)) h₀ +
        (2 : ℝ) • smulAngleZeroMean hρ hs (mulAngle hρ hs β₀ dw₀) (omegaDerivZeroMean ω h₁) +
        smulAngleZeroMean hρ hs β₀ (omegaDerivSqZeroMean ω h₂) := by
    have h1 := omegaDerivSq_gaugeMult hρ hs ω β₁ dw₁
      (by simpa [hβ₀_eq, hdw₀_eq] using hdβ₁) h htilde (by simpa [hβ₀_eq] using hhtilde')
    simpa [hβ₀_eq, hdw₀_eq, d2w₀, reducedRemainderD2w0_def] using h1
  have hbih : spatialBiharmZeroMean htilde =
      smulAngleZeroMean hρ hs β₀ (spatialBiharmZeroMean h) :=
    spatialBiharm_smulAngle hρ hs β₀ h htilde hhtilde'
  have hlap : spatialLapZeroMean (inclusionZeroMean (s' := s + 2) le_rfl (by linarith) htilde) =
      smulAngleZeroMean hρ hs β₀ (spatialLapZeroMean h₂) :=
    spatialLap_smulAngle hρ hs β₀ h htilde hhtilde'
  have ht₁_eq : ht₁ = smulAngleZeroMean hρ (by linarith) β₁ h₁ := by
    ext ⟨k, j⟩
    have h1 := congr_arg (fun z : BeamZeroMeanSpace ν d ρ s ↦ z.coeff (k, j)) hhtilde'
    simpa [ht₁, h₁, h₀, β₁, β₀, coeff_smulAngleZeroMean] using h1
  have hβ1 : mulAngle hρ hs βinv₀ β₀ = oneAngle := by
    dsimp only [βinv₀, β₀, β₂]
    rw [gaugeFactorInv_def, gaugeFactor_def,
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ hs le_rfl (by linarith),
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ hs le_rfl (by linarith),
      map_neg]
    exact mulAngle_neg_angleExp hρ hs _
  have hcancel_first :
      (2 : ℝ) • smulAngleZeroMean hρ hs dw₀ (omegaDerivZeroMean ω h₁) +
        (ε ^ (2 * p) * α) • smulAngleZeroMean hρ hs b₀ (omegaDerivZeroMean ω h₁) =
      (ε ^ (2 * p) * meanEnergy hρ hs lam α ω u₄) • omegaDerivZeroMean ω h₁ := by
    have hdw_eq : dw₀ = ((1 / 2 : ℝ) * ε ^ (2 * p)) •
        (meanEnergy hρ hs lam α ω u₄ • oneAngle - α • b₀) := by
      have hu4_eq : (inclusionZeroMean (s' := s + 2) le_rfl (by linarith) u₄) =
          inclusionZeroMean le_rfl (by linarith) u := by ext q; simp [u₄]
      have hme_eq : meanEnergy hρ hs lam α ω u₄ =
          meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) := rfl
      have hb₀_eq : b₀ = energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) := by
        dsimp only [b₀]
        rw [hu4_eq]
      rw [hme_eq, hb₀_eq]
      exact reducedRemainderDw0_eq hρ hs hτ lam α p ε ω hdio u
    rw [hdw_eq, smulAngleZeroMean_smul_left, smulAngleZeroMean_sub_left',
      smulAngleZeroMean_smul_left, smulAngleZeroMean_smul_left, smulAngleZeroMean_one]
    module
  have hconj_lin :
      gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
          (linearizedBeamOp hρ hs lam mu α p ε ω u₄ htilde) =
        smulAngleZeroMean hρ hs (mulAngle hρ hs dw₀ dw₀ + d2w₀) h₀ +
          (2 : ℝ) • smulAngleZeroMean hρ hs dw₀ (omegaDerivZeroMean ω h₁) +
          omegaDerivSqZeroMean ω h₂ + lam • spatialBiharmZeroMean h -
          mu • spatialLapZeroMean h₂ +
          ε • (smulAngleZeroMean hρ hs dw₀ h₀ + omegaDerivZeroMean ω h₁) +
          (ε ^ (2 * p) * α) •
            ((smulAngleZeroMean hρ hs (mulAngle hρ hs b₀ dw₀) h₀ +
                smulAngleZeroMean hρ hs b₀ (omegaDerivZeroMean ω h₁)) +
              gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u (beamRemainderOp hρ hs lam ω u₄ ht₁)) := by
    rw [linearizedBeamOp_apply, gaugeMultInvOp_apply]
    change smulAngleZeroMean hρ hs βinv₀ _ = _
    rw [hd2_ht₂, hbih, hlap, hd_ht₁]
    simp only [smulAngleZeroMean_add_right, smulAngleZeroMean_sub_right,
      smulAngleZeroMean_smul_right,
      smulAngleZeroMean_mulAngle, ← mulAngle_assoc, hβ1, mulAngle_one_left, smulAngleZeroMean_one]
    have hb_fold :
        energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u₄) = b₀ := rfl
    have hht₁_fold : inclusionZeroMean (s' := s + 1) le_rfl (by linarith) htilde = ht₁ := rfl
    have hb_term2 : mulAngle hρ hs (mulAngle hρ hs βinv₀ b₀) β₀ = b₀ := by
      rw [mulAngle_comm hρ hs βinv₀ b₀, mulAngle_assoc, hβ1, mulAngle_one_right]
    have hginv : smulAngleZeroMean hρ hs βinv₀ (beamRemainderOp hρ hs lam ω u₄ ht₁) =
        gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u (beamRemainderOp hρ hs lam ω u₄ ht₁) := by
      dsimp only [βinv₀]
      exact (gaugeMultInvOp_apply hρ hs hτ lam α p ε ω hdio u _).symm
    rw [hb_fold, hht₁_fold, hb_term2, hginv]
  rw [hconj_lin, diagBeamOp_eq_sum, reducedRemainderOp_apply, ← ht₁_eq]
  change _ =
    ((omegaDerivSqZeroMean ω h₂ + lam • spatialBiharmZeroMean h - mu • spatialLapZeroMean h₂ +
        ε • omegaDerivZeroMean ω h₁ +
        (ε ^ (2 * p) * meanEnergy hρ hs lam α ω u₄) • omegaDerivZeroMean ω h₁) +
      ((ε ^ (2 * p) * α) •
          gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u (beamRemainderOp hρ hs lam ω u₄ ht₁) +
        smulAngleZeroMean hρ hs (reducedRemainderAngle hρ hs α p ε dw₀ d2w₀ b₀) h₀))
  have hrem_poly : smulAngleZeroMean hρ hs (reducedRemainderAngle hρ hs α p ε dw₀ d2w₀ b₀) h₀ =
      smulAngleZeroMean hρ hs (mulAngle hρ hs dw₀ dw₀ + d2w₀) h₀ +
        ε • smulAngleZeroMean hρ hs dw₀ h₀ +
        (ε ^ (2 * p) * α) • smulAngleZeroMean hρ hs (mulAngle hρ hs b₀ dw₀) h₀ := by
    rw [reducedRemainderAngle_def, smulAngleZeroMean_add_left, smulAngleZeroMean_add_left,
      smulAngleZeroMean_smul_left, smulAngleZeroMean_smul_left]
  rw [hrem_poly, ← hcancel_first]
  module

/-- Exact anisotropic conjugation identity (`Proposition 3.1`, lines 342–345):
$\mathcal{A}^{-1}(\mathcal{L}(\varepsilon, \omega, u) \tilde{h}) =
\mathcal{D} h + \tilde{\mathcal{R}}_{\mathrm{aniso}} h$ for $\tilde{h} = \mathcal{A} h$. -/
theorem reducibleLinearizedOp_apply {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (h htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (hhtilde : inclusionZeroMean (s' := s) le_rfl (by linarith) htilde =
      gaugeMultOp hρ hs hτ lam α p ε ω hdio u
        (inclusionZeroMean (s' := s) le_rfl (by linarith) h)) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (linearizedBeamOp hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde) =
      diagBeamOp lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) h +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
          (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h)) := by
  have hincl : inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h =
      inclusionZeroMean le_rfl (by linarith)
        (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h) := by
    ext q; simp
  rw [reducibleLinearizedOp_sobolev_apply hρ hs hτ lam mu α p ε ω hdio u h htilde hhtilde, hincl,
    reducedRemainderOp_eq_aniso hρ hs hτ lam α p ε hω hdio u]

end ConjugationRemainder

end Papers.arxiv_2401_02628
