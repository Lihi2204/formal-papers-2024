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

public import Papers.arxiv_2401_02628.LinearizedConjugation
public import Papers.arxiv_2401_02628.ReducedInvertibility
public import Papers.arxiv_2401_02628.TruncatedInvertibility

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Invertibility of the Full Linearized Plate Operator

This module imports `ReducedInvertibility` (`Lemma 3.5`) and formalizes
graph-domain conjugation and `Proposition 3.6` of
`arXiv:2401.02628v3` (`main.tex`, lines 676–706):

1. **Graph-domain conjugation**:
   Extending $\mathcal{L}(\varepsilon,\omega,u)$ to `BeamAnisoSpace ∩ InDiagBeamDomain`
   (`linearizedBeamGraphApply`) yields exact forward and backward conjugation identities with the
   gauge transformations $\mathcal{A}, \mathcal{A}^{-1}$.
2. **Invertibility of $\mathcal{L}(\varepsilon,\omega,u)$ (`Proposition 3.6`)**:
   Composing $\mathcal{L}^{-1}(\varepsilon,\omega,u) = \mathcal{A} \circ
   \tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) \circ \mathcal{A}^{-1}$ (`invLinearizedOp`,
   `invLinearizedOpAniso`) yields
   $\|\mathcal{L}^{-1}(\varepsilon,\omega,u) h\|_{\rho,s} \le
   K_1(\nu, s, \lambda, \mu) \delta^{-1} \|h\|_{\rho,s}$, exact right inverse on
   `BeamZeroMeanSpace ν d ρ s`, and unconditional left inverse on both
   `BeamAnisoSpace ∩ InDiagBeamDomain` and `BeamZeroMeanSpace ν d ρ (s + 4)`
   (`prop_3_6_linearized_invertibility`).

## Main declarations

- `linearizedBeamGraphApply`, `linearizedBeamGraphApply_zeroMeanToAniso`,
  `inDiagBeamDomain_gaugeMultAnisoOp`, `inDiagBeamDomain_gaugeMultAnisoInvOp`,
  `reducibleLinearizedGraphApply_forward`, `linearizedBeamGraphApply_gaugeMultAnisoOp`,
  `reducibleLinearizedGraphApply_backward`
- `linearizedInvConst`, `linearizedAnisoInvConst`, `invLinearizedOpAniso`, `invLinearizedOp`,
  `norm_invLinearizedOp_le`, `opNorm_invLinearizedOp_le`, `norm_invLinearizedOpAniso_le`,
  `inDiagBeamDomain_invLinearizedOp`, `linearizedBeamGraphApply_invLinearizedOp`,
  `linearizedBeamOp_eq_of_invLinearizedOp_eq`, `invLinearizedOpAniso_linearizedBeamGraphApply`,
  `invLinearizedOp_linearizedBeamGraphApply`, `invLinearizedOp_linearizedBeamOp`,
  `prop_3_6_linearized_invertibility`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 676–706):
- Graph-domain conjugation (`Proposition 3.1` on `BeamAnisoSpace ∩ InDiagBeamDomain`):
  `linearizedBeamGraphApply`, `reducibleLinearizedGraphApply_forward`,
  `linearizedBeamGraphApply_gaugeMultAnisoOp`, `reducibleLinearizedGraphApply_backward`.
- `Proposition 3.6` (`\label{le:L}`, lines 678–704): `linearizedInvConst`,
  `invLinearizedOp`, `norm_invLinearizedOp_le`, `linearizedBeamGraphApply_invLinearizedOp`,
  `invLinearizedOp_linearizedBeamOp`, `prop_3_6_linearized_invertibility`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Graph-domain conjugation for $\mathcal{L}(\varepsilon,\omega,u)$ -/

section GraphConjugation

/-- Maximal graph-domain action of the full linearized plate operator
$\mathcal{L}(\varepsilon, \omega, u) h = \mathcal{L}_{\varepsilon,\omega} h +
\varepsilon^{2p} \alpha\,\mathrm{D}F(u)[h]$ on
`BeamAnisoSpace ν d ω ρ s ∩ InDiagBeamDomain lam mu p ε ω 0 ρ s`. -/
noncomputable def linearizedBeamGraphApply {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s)
    (hh : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean h)) :
    BeamZeroMeanSpace ν d ρ s :=
  diagBeamGraphApply lam mu p ε ω 0 (anisoToZeroMean h) hh +
    (ε ^ (2 * p) * α) • beamNonlinDerivAniso hρ hs lam ω u h

lemma linearizedBeamGraphApply_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4))
    (h : BeamAnisoSpace ν d ω ρ s)
    (hh : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean h)) :
    linearizedBeamGraphApply hρ hs lam mu α p ε ω u h hh =
      diagBeamGraphApply lam mu p ε ω 0 (anisoToZeroMean h) hh +
        (ε ^ (2 * p) * α) • beamNonlinDerivAniso hρ hs lam ω u h := by
  rfl

/-- Every $h \in \widetilde{H}^{\rho, s+4}_0$ lies in `InDiagBeamDomain` for $\iota = 0$ after
anisotropic embedding. -/
theorem inDiagBeamDomain_zero_zeroMeanToAniso {ν d : ℕ} {ρ s : ℝ} (lam mu p ε : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    InDiagBeamDomain lam mu p ε ω 0 ρ s
      (anisoToZeroMean (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h))) := by
  have heq : anisoToZeroMean (zeroMeanToAniso hω
      (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h)) =
      inclusionZeroMean le_rfl (by linarith) h := by
    ext q; simp
  rw [heq]
  exact inDiagBeamDomain_inclusionZeroMean lam mu p ε ω 0 h

/-- On $\widetilde{H}^{\rho, s+4}_0$, `linearizedBeamGraphApply` agrees with `linearizedBeamOp`. -/
@[simp]
theorem linearizedBeamGraphApply_zeroMeanToAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    linearizedBeamGraphApply hρ hs lam mu α p ε ω u
        (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h))
        (inDiagBeamDomain_zero_zeroMeanToAniso lam mu p ε hω h) =
      linearizedBeamOp hρ hs lam mu α p ε ω u h := by
  rw [linearizedBeamGraphApply_def, linearizedBeamOp_def, add_apply,
    smul_apply, beamNonlinDeriv_eq_aniso hρ hs lam hω u h]
  congr 1
  ext q
  simp [coeff_constBeamOp_diagBeamSymbol lam mu p]

private lemma anisoOmegaDeriv_smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (a : BeamAngleSpace ν ρ (s + 1)) (w : BeamAnisoSpace ν d ω ρ s) :
    anisoOmegaDeriv (smulAngleAniso hρ hs hω a w) =
      smulAngleZeroMean hρ hs (omegaDerivAngle ω a) (anisoToZeroMean w) +
        smulAngleZeroMean hρ hs (inclusionAngle le_rfl (by linarith) a) (anisoOmegaDeriv w) := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_add, coeff_anisoOmegaDeriv, coeff_smulAngleAniso,
    coeff_smulAngleZeroMean, coeff_smulAngleZeroMean]
  have h1 := summable_angleZeroMean_conv_pair hρ hs (omegaDerivAngle ω a) (anisoToZeroMean w) k j
  have h2 := summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a) (anisoOmegaDeriv w) k j
  rw [← h1.tsum_add h2, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  simp only [coeff_omegaDerivAngle, coeff_anisoToZeroMean, coeff_inclusionAngle,
    coeff_anisoOmegaDeriv]
  have hfp : (freqPairing k ω.ofLp : ℂ) =
      (freqPairing (k - l) ω.ofLp : ℂ) + (freqPairing l ω.ofLp : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      sub_add_cancel]
  rw [hfp]
  ring

private noncomputable def smulAngleDiagBeamRhs {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (a : BeamAngleSpace ν ρ (s + 2)) (ι₁ ι₂ : ℝ) (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω ι₁ ρ s (anisoToZeroMean w)) :
    BeamZeroMeanSpace ν d ρ s :=
  let a₀ : BeamAngleSpace ν ρ s := inclusionAngle le_rfl (by linarith) a
  let da₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) a)
  let da₀ : BeamAngleSpace ν ρ s := inclusionAngle le_rfl (by linarith) da₁
  let d2a₀ : BeamAngleSpace ν ρ s := omegaDerivAngle (s := s) ω da₁
  smulAngleZeroMean hρ hs a₀ (diagBeamGraphApply lam mu p ε ω ι₁ (anisoToZeroMean w) hw) +
    smulAngleZeroMean hρ hs d2a₀ (anisoToZeroMean w) +
    (2 : ℝ) • smulAngleZeroMean hρ hs da₀ (anisoOmegaDeriv w) +
    ε • smulAngleZeroMean hρ hs da₀ (anisoToZeroMean w) +
    (ε ^ (2 * p) * ι₂) • smulAngleZeroMean hρ hs da₀ (anisoToZeroMean w) +
    (ε ^ (2 * p) * (ι₂ - ι₁)) • smulAngleZeroMean hρ hs a₀ (anisoOmegaDeriv w)

private lemma diagBeamGraphApply_smulAngleAniso_aux {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 2)) (ι₁ ι₂ : ℝ)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω ι₁ ρ s (anisoToZeroMean w))
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    (smulAngleDiagBeamRhs hρ hs lam mu p ε ω a ι₁ ι₂ w hw).coeff (k, j) =
      diagBeamSymbol lam mu p ε ω ι₂ k j *
        (anisoToZeroMean
          (smulAngleAniso hρ hs hω (inclusionAngle le_rfl (by linarith) a) w)).coeff (k, j) := by
  let da₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) a)
  let w₀ := anisoToZeroMean w
  let dw₀ := anisoOmegaDeriv w
  let Dw := diagBeamGraphApply lam mu p ε ω ι₁ w₀ hw
  have hs1 := summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a) Dw k j
  have hs2 := summable_angleZeroMean_conv_pair hρ hs (omegaDerivAngle (s := s) ω da₁) w₀ k j
  have hs3 := (summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁) dw₀ k j).mul_left (2 : ℂ)
  have hs4 := (summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁) w₀ k j).mul_left (ε : ℂ)
  have hs5 := (summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁) w₀ k j).mul_left
    ((ε ^ (2 * p) * ι₂ : ℝ) : ℂ)
  have hs6 := (summable_angleZeroMean_conv_pair hρ hs
    (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a) dw₀ k j).mul_left
    ((ε ^ (2 * p) * (ι₂ - ι₁) : ℝ) : ℂ)
  have hz_coeff : (smulAngleDiagBeamRhs hρ hs lam mu p ε ω a ι₁ ι₂ w hw).coeff (k, j) =
      (∑' l : Fin ν → ℤ,
          (inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a).coeff (k - l) *
            Dw.coeff (l, j)) +
        (∑' l : Fin ν → ℤ, (omegaDerivAngle (s := s) ω da₁).coeff (k - l) * w₀.coeff (l, j)) +
        (∑' l : Fin ν → ℤ, (2 : ℂ) *
          ((inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁).coeff (k - l) *
            dw₀.coeff (l, j))) +
        (∑' l : Fin ν → ℤ, (ε : ℂ) *
          ((inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁).coeff (k - l) *
            w₀.coeff (l, j))) +
        (∑' l : Fin ν → ℤ, ((ε ^ (2 * p) * ι₂ : ℝ) : ℂ) *
          ((inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) da₁).coeff (k - l) *
            w₀.coeff (l, j))) +
        (∑' l : Fin ν → ℤ, ((ε ^ (2 * p) * (ι₂ - ι₁) : ℝ) : ℂ) *
          ((inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) a).coeff (k - l) *
            dw₀.coeff (l, j))) := by
    simp only [smulAngleDiagBeamRhs, BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_smul,
      coeff_smulAngleZeroMean, tsum_mul_left]
    push_cast
    rfl
  rw [hz_coeff, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3,
    ← ((hs1.add hs2).add hs3).tsum_add hs4,
    ← (((hs1.add hs2).add hs3).add hs4).tsum_add hs5,
    ← ((((hs1.add hs2).add hs3).add hs4).add hs5).tsum_add hs6,
    coeff_anisoToZeroMean, coeff_smulAngleAniso, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hfp : (freqPairing k ω.ofLp : ℂ) =
      (freqPairing (k - l) ω.ofLp : ℂ) + (freqPairing l ω.ofLp : ℂ) := by
    rw [← Complex.ofReal_add]
    congr 1
    simp only [freqPairing_def, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      sub_add_cancel]
  simp only [Dw, da₁, dw₀, w₀, coeff_diagBeamGraphApply, diagBeamSymbol_def,
    coeff_omegaDerivAngle, coeff_inclusionAngle, coeff_anisoToZeroMean, coeff_anisoOmegaDeriv]
  push_cast
  rw [hfp]
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; norm_num
  linear_combination
    ((freqPairing (k - l) ω.ofLp : ℂ) ^ 2 +
      2 * (freqPairing (k - l) ω.ofLp : ℂ) * (freqPairing l ω.ofLp : ℂ)) *
      a.coeff (k - l) * w.coeff (l, j) * hI

private lemma inDiagBeamDomain_smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 2)) (ι₁ ι₂ : ℝ)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω ι₁ ρ s (anisoToZeroMean w)) :
    InDiagBeamDomain lam mu p ε ω ι₂ ρ s
      (anisoToZeroMean (smulAngleAniso hρ hs hω (inclusionAngle le_rfl (by linarith) a) w)) := by
  rw [inDiagBeamDomain_iff]
  convert (smulAngleDiagBeamRhs hρ hs lam mu p ε ω a ι₁ ι₂ w hw).mem_weighted_l2 using 1
  ext ⟨k, j⟩
  exact congr_arg (· * (spaceWeight ρ s (k, j) : ℂ))
    (diagBeamGraphApply_smulAngleAniso_aux hρ hs lam mu p ε hω a ι₁ ι₂ w hw k j).symm

private lemma diagBeamGraphApply_smulAngleAniso {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (lam mu p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (a : BeamAngleSpace ν ρ (s + 2)) (ι₁ ι₂ : ℝ)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω ι₁ ρ s (anisoToZeroMean w)) :
    diagBeamGraphApply lam mu p ε ω ι₂
        (anisoToZeroMean (smulAngleAniso hρ hs hω (inclusionAngle le_rfl (by linarith) a) w))
        (inDiagBeamDomain_smulAngleAniso hρ hs lam mu p ε hω a ι₁ ι₂ w hw) =
      smulAngleDiagBeamRhs hρ hs lam mu p ε ω a ι₁ ι₂ w hw := by
  ext ⟨k, j⟩
  rw [coeff_diagBeamGraphApply]
  exact (diagBeamGraphApply_smulAngleAniso_aux hρ hs lam mu p ε hω a ι₁ ι₂ w hw k j).symm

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
      mul_zero, ↓reduceIte, zero_mul, mul_one]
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

private lemma smulAngleZeroMean_sub_left'' {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a₁ a₂ : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs (a₁ - a₂) w =
      smulAngleZeroMean hρ hs a₁ w - smulAngleZeroMean hρ hs a₂ w := by
  rw [sub_eq_add_neg, smulAngleZeroMean_add_left, ← neg_one_smul ℝ a₂,
    smulAngleZeroMean_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma smulAngleZeroMean_neg_right {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (-w) = -smulAngleZeroMean hρ hs a w := by
  rw [← neg_one_smul ℝ w, smulAngleZeroMean_smul_right, neg_one_smul]

/-- The gauge multiplication operator $\mathcal{A}_{\mathrm{aniso}}$ maps
`InDiagBeamDomain ... (meanEnergy ...)` into `InDiagBeamDomain ... 0`. -/
theorem inDiagBeamDomain_gaugeMultAnisoOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    InDiagBeamDomain lam mu p ε ω 0 ρ s
      (anisoToZeroMean (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)) := by
  rw [gaugeMultAnisoOp_apply]
  exact inDiagBeamDomain_smulAngleAniso hρ hs lam mu p ε hω
    (gaugeFactor hρ hs hτ lam α p ε ω hdio u)
    (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) 0 w hw

/-- The inverse gauge multiplication operator $\mathcal{A}_{\mathrm{aniso}}^{-1}$ maps
`InDiagBeamDomain ... 0` into `InDiagBeamDomain ... (meanEnergy ...)`. -/
theorem inDiagBeamDomain_gaugeMultAnisoInvOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (htilde : BeamAnisoSpace ν d ω ρ s)
    (hhtilde : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean htilde)) :
    InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean (gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u htilde)) := by
  rw [gaugeMultAnisoInvOp_apply]
  exact inDiagBeamDomain_smulAngleAniso hρ hs lam mu p ε hω
    (gaugeFactorInv hρ hs hτ lam α p ε ω hdio u) 0
    (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) htilde hhtilde

/-- Forward graph-domain conjugation identity (`Proposition 3.1` on `BeamAnisoSpace ∩
InDiagBeamDomain`):
$\mathcal{A}^{-1}(\mathcal{L}(\varepsilon,\omega,u)\mathcal{A}_{\mathrm{aniso}} w) =
\mathcal{D} w + \tilde{\mathcal{R}}_{\mathrm{aniso}} w$. -/
theorem reducibleLinearizedGraphApply_forward {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u)
          (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)
          (inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw)) =
      diagBeamGraphApply lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoToZeroMean w) hw +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w := by
  let u₄ : BeamZeroMeanSpace ν d ρ (s + 4) := inclusionZeroMean le_rfl (by linarith) u
  let ι := meanEnergy hρ hs lam α ω u₄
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
  let dβ₁ : BeamAngleSpace ν ρ (s + 1) :=
    omegaDerivAngle (s := s + 1) ω (inclusionAngle le_rfl (by linarith) β₂)
  let dβ₀ : BeamAngleSpace ν ρ s := inclusionAngle le_rfl (by linarith) dβ₁
  let d2β₀ : BeamAngleSpace ν ρ s := omegaDerivAngle (s := s) ω dβ₁
  have hβ₁_exp : β₁ = angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1) w₁ := by
    dsimp only [β₁, β₂]
    rw [gaugeFactor_def]
    exact inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ
      (by linarith : (ν : ℝ) / 2 < s + 1) le_rfl (by linarith) w₂
  have hβ₀_exp : angleExp hρ hs (inclusionAngle le_rfl (by linarith) w₁) = β₀ := by
    rw [← inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1) hρ hs le_rfl
      (by linarith) w₁, ← hβ₁_exp]
    ext k; simp [β₁, β₀]
  have hdβ₁_exp : dβ₁ = mulAngle hρ (by linarith) β₁ dw₁ := by
    have hβ₂_eq : inclusionAngle (ρ' := ρ) (s' := s + 1 + 1) le_rfl (by linarith) β₂ =
        angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1 + 1)
          (inclusionAngle le_rfl (by linarith) w₂) := by
      dsimp only [β₂]
      rw [gaugeFactor_def]
      exact inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ
        (by linarith : (ν : ℝ) / 2 < s + 1 + 1) le_rfl (by linarith) w₂
    have hβ₁_fold : angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1)
        (inclusionAngle le_rfl (by linarith)
          (inclusionAngle (ρ' := ρ) (s' := s + 1 + 1) le_rfl (by linarith) w₂)) = β₁ := by
      rw [hβ₁_exp]; congr 1
    have hdw₁_eq : omegaDerivAngle (s := s + 1) ω
        (inclusionAngle le_rfl (by linarith) w₂) = dw₁ := rfl
    dsimp only [dβ₁]
    rw [hβ₂_eq, omegaDerivAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 1) ω,
      hβ₁_fold, hdw₁_eq]
  have hdβ₀_eq : dβ₀ = mulAngle hρ hs β₀ dw₀ := by
    have hdw_eq : omegaDerivAngle ω w₁ = dw₀ := by
      ext k; simp [dw₀, reducedRemainderDw0_def, w₁, w₂]
    have hdβ_s : omegaDerivAngle ω β₁ = dβ₀ := by
      ext k; simp [dβ₀, dβ₁, β₁]
    rw [← hdβ_s, hβ₁_exp, omegaDerivAngle_angleExp hρ hs ω w₁, hβ₀_exp, hdw_eq]
  have hd2β₀_eq : d2β₀ = mulAngle hρ hs β₀ (mulAngle hρ hs dw₀ dw₀ + d2w₀) := by
    have hβ₁_fold : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) β₁ = β₀ := by
      ext k; simp [β₁, β₀]
    have hdw₀_fold : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith) dw₁ = dw₀ := by
      dsimp only [dw₀]
      rw [reducedRemainderDw0_def]
    have hdom_β : omegaDerivAngle ω β₁ = mulAngle hρ hs β₀ dw₀ := by
      rw [← hdβ₀_eq]; ext k; simp [dβ₀, dβ₁, β₁]
    dsimp only [d2β₀]
    rw [hdβ₁_exp, omegaDerivAngle_mulAngle hρ hs ω β₁ dw₁, hβ₁_fold, hdw₀_fold, hdom_β,
      mulAngle_assoc, ← mulAngle_add_right]
    dsimp only [d2w₀]
    rw [reducedRemainderD2w0_def]
  have hβ1 : mulAngle hρ hs βinv₀ β₀ = oneAngle := by
    dsimp only [βinv₀, β₀, β₂]
    rw [gaugeFactorInv_def, gaugeFactor_def,
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ hs le_rfl (by linarith),
      inclusionAngle_angleExp hρ (by linarith : (ν : ℝ) / 2 < s + 2) hρ hs le_rfl (by linarith),
      map_neg]
    exact mulAngle_neg_angleExp hρ hs _
  have hdiag :
      diagBeamGraphApply lam mu p ε ω 0
          (anisoToZeroMean (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w))
          (inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw) =
        smulAngleZeroMean hρ hs β₀
          (diagBeamGraphApply lam mu p ε ω ι (anisoToZeroMean w) hw) +
        smulAngleZeroMean hρ hs d2β₀ (anisoToZeroMean w) +
        (2 : ℝ) • smulAngleZeroMean hρ hs dβ₀ (anisoOmegaDeriv w) +
        ε • smulAngleZeroMean hρ hs dβ₀ (anisoToZeroMean w) +
        (ε ^ (2 * p) * 0) • smulAngleZeroMean hρ hs dβ₀ (anisoToZeroMean w) +
        (ε ^ (2 * p) * (0 - ι)) • smulAngleZeroMean hρ hs β₀ (anisoOmegaDeriv w) := by
    simpa only [gaugeMultAnisoOp_apply, smulAngleDiagBeamRhs] using
      diagBeamGraphApply_smulAngleAniso hρ hs lam mu p ε hω β₂ ι 0 w hw
  have hom_aniso : anisoOmegaDeriv (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w) =
      smulAngleZeroMean hρ hs dβ₀ (anisoToZeroMean w) +
        smulAngleZeroMean hρ hs β₀ (anisoOmegaDeriv w) := by
    rw [gaugeMultAnisoOp_apply, anisoOmegaDeriv_smulAngleAniso]
    have ha_eq : omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) β₂) = dβ₀ := by
      ext k; simp [dβ₀, dβ₁]
    have ha_eq2 : inclusionAngle (ρ' := ρ) (s' := s) le_rfl (by linarith)
        (inclusionAngle (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) β₂) = β₀ := by
      ext k; simp [β₀]
    rw [ha_eq, ha_eq2]
  have hb_term : mulAngle hρ hs (mulAngle hρ hs βinv₀ b₀) β₀ = b₀ := by
    rw [mulAngle_comm hρ hs βinv₀ b₀, mulAngle_assoc, hβ1, mulAngle_one_right]
  have hcancel_first :
      (2 : ℝ) • smulAngleZeroMean hρ hs dw₀ (anisoOmegaDeriv w) +
        (ε ^ (2 * p) * α) • smulAngleZeroMean hρ hs b₀ (anisoOmegaDeriv w) -
        (ε ^ (2 * p) * ι) • anisoOmegaDeriv w = 0 := by
    have hdw_eq : dw₀ = ((1 / 2 : ℝ) * ε ^ (2 * p)) • (ι • oneAngle - α • b₀) := by
      have hu4_eq : (inclusionZeroMean (s' := s + 2) le_rfl (by linarith) u₄) =
          inclusionZeroMean le_rfl (by linarith) u := by ext q; simp [u₄]
      have hme_eq : ι = meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u) := rfl
      have hb₀_eq : b₀ = energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) := by
        dsimp only [b₀]; rw [hu4_eq]
      rw [hme_eq, hb₀_eq]
      exact reducedRemainderDw0_eq hρ hs hτ lam α p ε ω hdio u
    rw [hdw_eq, smulAngleZeroMean_smul_left, smulAngleZeroMean_sub_left'' hρ hs,
      smulAngleZeroMean_smul_left, smulAngleZeroMean_smul_left, smulAngleZeroMean_one]
    module
  rw [linearizedBeamGraphApply_def, beamNonlinDerivAniso_apply, hdiag, hom_aniso,
    gaugeMultInvOp_apply]
  change smulAngleZeroMean hρ hs βinv₀ _ = _
  simp only [mul_zero, zero_smul, add_zero, zero_sub, mul_neg, neg_smul,
    smulAngleZeroMean_add_right, smulAngleZeroMean_neg_right,
    smulAngleZeroMean_smul_right, hd2β₀_eq, hdβ₀_eq, smulAngleZeroMean_mulAngle, ← mulAngle_assoc,
    hβ1, mulAngle_one_left, smulAngleZeroMean_one]
  have hginv : smulAngleZeroMean hρ hs βinv₀
      (beamRemainderOpAniso hρ hs lam ω u₄
        (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)) =
      gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (beamRemainderOpAniso hρ hs lam ω u₄
          (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)) :=
    (gaugeMultInvOp_apply hρ hs hτ lam α p ε ω hdio u _).symm
  have hb_fold : energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u₄) = b₀ := rfl
  have hb_fold2 : energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) = b₀ := by
    ext k
    simp [b₀, u₄, energyAngle_def, energyInnerAngle_def, coeff_spatialInnerAngle,
      coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
  have hsub : (ε ^ (2 * p) * ι) • anisoOmegaDeriv w =
      (2 : ℝ) • smulAngleZeroMean hρ hs dw₀ (anisoOmegaDeriv w) +
        (ε ^ (2 * p) * α) • smulAngleZeroMean hρ hs b₀ (anisoOmegaDeriv w) :=
    (sub_eq_zero.mp hcancel_first).symm
  rw [hginv, reducedRemainderOpAniso_apply, reducedRemainderAngleOfV_def,
    reducedRemainderAngle_def, hb_fold, hb_fold2, hb_term]
  simp only [smulAngleZeroMean_add_left, smulAngleZeroMean_smul_left]
  rw [hsub]
  module

/-- Graph-domain forward identity with $\mathcal{A}$ moved to the right-hand side:
$\mathcal{L}(\varepsilon,\omega,u)\mathcal{A}_{\mathrm{aniso}} w =
\mathcal{A}(\mathcal{D} w + \tilde{\mathcal{R}}_{\mathrm{aniso}} w)$. -/
theorem linearizedBeamGraphApply_gaugeMultAnisoOp {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    linearizedBeamGraphApply hρ hs lam mu α p ε ω
        (inclusionZeroMean le_rfl (by linarith) u)
        (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)
        (inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw) =
      gaugeMultOp hρ hs hτ lam α p ε ω hdio u
        (diagBeamGraphApply lam mu p ε ω
            (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
            (anisoToZeroMean w) hw +
          reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) := by
  have hconj := reducibleLinearizedGraphApply_forward hρ hs hτ lam mu α p ε hω hdio u w hw
  have happly := congr_arg (gaugeMultOp hρ hs hτ lam α p ε ω hdio u) hconj
  rwa [gaugeMultOp_gaugeMultInvOp] at happly

/-- Backward graph-domain conjugation identity (without assuming $\tilde{h} = \mathcal{A} h$):
for every $\tilde{h} \in \mathrm{BeamAnisoSpace} \cap \mathrm{InDiagBeamDomain}_0$, setting
$w = \mathcal{A}_{\mathrm{aniso}}^{-1} \tilde{h}$,
$\mathcal{A}^{-1}(\mathcal{L}(\varepsilon,\omega,u)\tilde{h}) =
\mathcal{D} w + \tilde{\mathcal{R}}_{\mathrm{aniso}} w$. -/
theorem reducibleLinearizedGraphApply_backward {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (htilde : BeamAnisoSpace ν d ω ρ s)
    (hhtilde : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean htilde)) :
    gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u
        (linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde hhtilde) =
      diagBeamGraphApply lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoToZeroMean (gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u htilde))
          (inDiagBeamDomain_gaugeMultAnisoInvOp hρ hs hτ lam mu α p ε hω hdio u htilde hhtilde) +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
          (gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u htilde) := by
  let w := gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u htilde
  have hw := inDiagBeamDomain_gaugeMultAnisoInvOp hρ hs hτ lam mu α p ε hω hdio u htilde hhtilde
  have hfwd := reducibleLinearizedGraphApply_forward hρ hs hτ lam mu α p ε hω hdio u w hw
  have hback : gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w = htilde :=
    gaugeMultAnisoOp_gaugeMultAnisoInvOp hρ hs hτ lam α p ε hω hdio u htilde
  have hlin_eq : ∀ (x : BeamAnisoSpace ν d ω ρ s)
      (hx : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean x)),
      x = htilde →
      linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde hhtilde =
        linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) x hx := by
    rintro x hx rfl; rfl
  rw [hlin_eq _ (inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw) hback,
    hfwd]

end GraphConjugation

/-! ### Invertibility of $\mathcal{L}(\varepsilon,\omega,u)$ (`Proposition 3.6`) -/

section FullLinearizedInvertibility

/-- Explicit Sobolev norm constant $K_1(\nu, s, \lambda, \mu) =
18 C_{\mathrm{alg},\varphi}(\nu, s)^2 K_0(\lambda, \mu)$ in Proposition 3.6
(`\label{le:L}`, line 685). -/
noncomputable def linearizedInvConst (ν : ℕ) (s lam mu : ℝ) : ℝ :=
  18 * angleAlgConst ν s ^ 2 * beamDiagInvConst lam mu

lemma linearizedInvConst_def (ν : ℕ) (s lam mu : ℝ) :
    linearizedInvConst ν s lam mu = 18 * angleAlgConst ν s ^ 2 * beamDiagInvConst lam mu := by
  rfl

/-- Strict positivity of `linearizedInvConst` for $s > \nu / 2$, $\lambda > 0$, $\mu \ge 0$. -/
theorem linearizedInvConst_pos {ν : ℕ} {s lam mu : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) : 0 < linearizedInvConst ν s lam mu :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (angleAlgConst_pos hs)))
    (beamDiagInvConst_pos hlam hmu)

/-- Explicit anisotropic norm constant $54 C_{\mathrm{alg},\varphi}(\nu, s)^2
K_{\mathrm{aniso}}(\lambda, \mu)$ for `invLinearizedOpAniso`. -/
noncomputable def linearizedAnisoInvConst (ν : ℕ) (s lam mu : ℝ) : ℝ :=
  54 * angleAlgConst ν s ^ 2 * beamAnisoInvConst lam mu

lemma linearizedAnisoInvConst_def (ν : ℕ) (s lam mu : ℝ) :
    linearizedAnisoInvConst ν s lam mu =
      54 * angleAlgConst ν s ^ 2 * beamAnisoInvConst lam mu := by
  rfl

theorem linearizedAnisoInvConst_pos {ν : ℕ} {s lam mu : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) : 0 < linearizedAnisoInvConst ν s lam mu :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (angleAlgConst_pos hs)))
    (beamAnisoInvConst_pos hlam hmu)

/-- Anisotropic lift of the inverse linearized operator
$\mathcal{L}^{-1}_{\mathrm{aniso}}(\varepsilon,\omega,u) = \mathcal{A}_{\mathrm{aniso}} \circ
\tilde{\mathcal{L}}^{-1}_{\mathrm{aniso}}(\varepsilon,\omega,u) \circ \mathcal{A}^{-1} :
\widetilde{H}^{\rho, s}_0 \to_L \mathrm{BeamAnisoSpace}\,\nu\,d\,\omega\,\rho\,s$. -/
noncomputable def invLinearizedOpAniso {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u).comp
    ((invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι).comp
      (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u))

lemma invLinearizedOpAniso_def {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι =
      (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u).comp
        ((invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u
            hι).comp
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

lemma invLinearizedOpAniso_apply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h =
      gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u
        (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)) := by
  rfl

/-- Inverse of the full linearized plate operator
$\mathcal{L}^{-1}(\varepsilon,\omega,u) = \mathcal{A} \circ
\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) \circ \mathcal{A}^{-1} :
\widetilde{H}^{\rho, s}_0 \to_L \widetilde{H}^{\rho, s}_0$
(`Proposition 3.6`, line 694). -/
noncomputable def invLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  (gaugeMultOp hρ hs hτ lam α p ε ω hdio u).comp
    ((invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι).comp
      (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u))

lemma invLinearizedOp_def {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι =
      (gaugeMultOp hρ hs hτ lam α p ε ω hdio u).comp
        ((invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι).comp
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u)) := by
  rfl

lemma invLinearizedOp_apply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h =
      gaugeMultOp hρ hs hτ lam α p ε ω hdio u
        (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)) := by
  rfl

@[simp]
theorem anisoToZeroMean_invLinearizedOpAniso {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    anisoToZeroMean
        (invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h) =
      invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h := by
  rw [invLinearizedOpAniso_apply, anisoToZeroMean_gaugeMultAnisoOp,
    anisoToZeroMean_invReducedLinearizedOpAniso, invLinearizedOp_apply]

/-- Every output of `invLinearizedOp` belongs to `InDiagBeamDomain lam mu p ε ω 0 ρ s`. -/
theorem inDiagBeamDomain_invLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    InDiagBeamDomain lam mu p ε ω 0 ρ s
      (invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) := by
  rw [← anisoToZeroMean_invLinearizedOpAniso, invLinearizedOpAniso_apply]
  exact inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u _
    (by
      rw [anisoToZeroMean_invReducedLinearizedOpAniso]
      exact inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
        hδ4 hε u hι _)

private lemma gaugeSmall_add_two_of_reducedPerturb_small {ν d : ℕ} {s τ lam mu α p δ γ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 1 < γ)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2) :
    δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hmax := gaugeSmall_of_reducedPerturb_small hs hτ hδ hδ1 hγ hsmall
  have hK := gaugeExponentConst_nonneg d hs hτ lam α
  have hδγ : 0 ≤ δ ^ (2 * p) * γ :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_lt_one.trans hγ).le
  calc δ ^ (2 * p) * γ * angleAlgConst ν (s + 2) * gaugeExponentConst ν d s τ lam α
      ≤ δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
          gaugeExponentConst ν d s τ lam α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hδγ) hK
    _ ≤ 1 := hmax

/-- Explicit $O(\delta^{-1})$ norm bound
$\|\mathcal{L}^{-1}(\varepsilon,\omega,u) h\|_{\rho,s} \le
K_1(\nu, s, \lambda, \mu) \delta^{-1} \|h\|_{\rho,s}$
(`Proposition 3.6`, line 685). -/
theorem norm_invLinearizedOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    ‖invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h‖ ≤
      linearizedInvConst ν s lam mu * δ⁻¹ * ‖h‖ := by
  have hsmall_g := gaugeSmall_add_two_of_reducedPerturb_small hs hτ hδ hδ1 hdio.1 hsmall
  have h1 := norm_gaugeMultInvOp_le hρ hs hτ lam α p (by linarith) hδ hε hω hdio u hu hsmall_g h
  have h2 := norm_invReducedLinearizedOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4
    hε u hu hsmall hι (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)
  have h3 := norm_gaugeMultOp_le hρ hs hτ lam α p (by linarith) hδ hε hω hdio u hu hsmall_g
    (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h))
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hK0 : 0 ≤ beamDiagInvConst lam mu := (beamDiagInvConst_pos hlam hmu).le
  rw [invLinearizedOp_apply, linearizedInvConst_def]
  calc ‖gaugeMultOp hρ hs hτ lam α p ε ω hdio u
          (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
            (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h))‖
      ≤ 3 * angleAlgConst ν s *
          ‖invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
            (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)‖ := h3
    _ ≤ 3 * angleAlgConst ν s *
          (2 * beamDiagInvConst lam mu * δ⁻¹ *
            ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hA)
    _ ≤ 3 * angleAlgConst ν s *
          (2 * beamDiagInvConst lam mu * δ⁻¹ * (3 * angleAlgConst ν s * ‖h‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg zero_le_two hK0) (inv_nonneg.mpr hδ.le)))
          (mul_nonneg (by norm_num) hA)
    _ = 18 * angleAlgConst ν s ^ 2 * beamDiagInvConst lam mu * δ⁻¹ * ‖h‖ := by ring

/-- Operator norm bound $\|\mathcal{L}^{-1}(\varepsilon,\omega,u)\| \le
K_1(\nu, s, \lambda, \mu) \delta^{-1}$ on $\widetilde{H}^{\rho, s}_0$. -/
theorem opNorm_invLinearizedOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    ‖invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤
      linearizedInvConst ν s lam mu * δ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (linearizedInvConst_pos hs hlam hmu).le (inv_nonneg.mpr hδ.le))
    fun h ↦ norm_invLinearizedOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε u hu
      hsmall hι h

/-- Anisotropic $O(\delta^{-1})$ norm bound for `invLinearizedOpAniso`. -/
theorem norm_invLinearizedOpAniso_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    ‖invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h‖ ≤
      linearizedAnisoInvConst ν s lam mu * δ⁻¹ * ‖h‖ := by
  have hsmall_g := gaugeSmall_add_two_of_reducedPerturb_small hs hτ hδ hδ1 hdio.1 hsmall
  have h1 := norm_gaugeMultInvOp_le hρ hs hτ lam α p (by linarith) hδ hε hω hdio u hu hsmall_g h
  have h2 := norm_invReducedLinearizedOpAniso_le_of_opNorm hρ hs hτ lam mu α p ε hω hdio hlam
    hmu hp hδ hδ4 hε u hι
    (opNorm_reducedPerturbOp_le_half hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε u
      hu hsmall hι)
    (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)
  have h3 := norm_gaugeMultAnisoOp_le hρ hs hτ lam α p (by linarith) hδ hε hω hdio u hu hsmall_g
    (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h))
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hKa : 0 ≤ beamAnisoInvConst lam mu := (beamAnisoInvConst_pos hlam hmu).le
  rw [invLinearizedOpAniso_apply, linearizedAnisoInvConst_def]
  calc ‖gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u
          (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
            (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h))‖
      ≤ 9 * angleAlgConst ν s *
          ‖invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
            (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h)‖ := h3
    _ ≤ 9 * angleAlgConst ν s *
          (2 * beamAnisoInvConst lam mu * δ⁻¹ *
            ‖gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u h‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hA)
    _ ≤ 9 * angleAlgConst ν s *
          (2 * beamAnisoInvConst lam mu * δ⁻¹ * (3 * angleAlgConst ν s * ‖h‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1
            (mul_nonneg (mul_nonneg zero_le_two hKa) (inv_nonneg.mpr hδ.le)))
          (mul_nonneg (by norm_num) hA)
    _ = 54 * angleAlgConst ν s ^ 2 * beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ := by ring

/-- Exact right-inverse identity
$\mathcal{L}(\varepsilon,\omega,u)(\mathcal{L}^{-1}(\varepsilon,\omega,u) g) = g$ on
$\widetilde{H}^{\rho, s}_0$ via `linearizedBeamGraphApply`
(`Proposition 3.6`). -/
theorem linearizedBeamGraphApply_invLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    linearizedBeamGraphApply hρ hs lam mu α p ε ω
        (inclusionZeroMean le_rfl (by linarith) u)
        (invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g)
        (by
          rw [anisoToZeroMean_invLinearizedOpAniso]
          exact inDiagBeamDomain_invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
            hδ4 hε u hι g) =
      g := by
  let w := invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
    (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g)
  have hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w) := by
    rw [anisoToZeroMean_invReducedLinearizedOpAniso]
    exact inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ4 hε u hι _
  have hlin := linearizedBeamGraphApply_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw
  have hred := reducedLinearized_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp
    hδ hδ1 hδ4 hε u hu hsmall hι (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g)
  have hdiag_eq : diagBeamGraphApply lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        (anisoToZeroMean w) hw =
      diagBeamGraphApply lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g))
        (inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
          hδ4 hε u hι _) := by
    ext ⟨k, j⟩
    simp [w]
  rw [hdiag_eq] at hlin
  calc linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u)
          (invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) _
      = linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u)
          (gaugeMultAnisoOp hρ hs hτ lam α p ε hω hdio u w)
          (inDiagBeamDomain_gaugeMultAnisoOp hρ hs hτ lam mu α p ε hω hdio u w hw) := by
        congr 1
    _ = gaugeMultOp hρ hs hτ lam α p ε ω hdio u
          (diagBeamGraphApply lam mu p ε ω
              (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
              (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
                (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g)) _ +
            reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) := hlin
    _ = gaugeMultOp hρ hs hτ lam α p ε ω hdio u
          (gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g) := by
        rw [hred]
    _ = g := gaugeMultOp_gaugeMultInvOp hρ hs hτ lam α p ε ω hdio u g

/-- Sobolev right-inverse compatibility: if an element $\tilde{h} \in
\widetilde{H}^{\rho, s + 4}_0$ represents $\mathcal{L}^{-1}(\varepsilon,\omega,u) g$, then
$\mathcal{L}(\varepsilon,\omega,u) \tilde{h} = g$. -/
theorem linearizedBeamOp_eq_of_invLinearizedOp_eq {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) (htilde : BeamZeroMeanSpace ν d ρ (s + 4))
    (heq : inclusionZeroMean (ρ' := ρ) (s' := s) le_rfl (by linarith) htilde =
      invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) :
    linearizedBeamOp hρ hs lam mu α p ε ω
        (inclusionZeroMean le_rfl (by linarith) u) htilde = g := by
  have haniso : zeroMeanToAniso hω
      (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) htilde) =
      invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g := by
    apply injective_anisoToZeroMean
    rw [anisoToZeroMean_invLinearizedOpAniso, ← heq]
    ext q; simp
  rw [← linearizedBeamGraphApply_zeroMeanToAniso hρ hs lam mu α p ε hω
    (inclusionZeroMean le_rfl (by linarith) u) htilde]
  have hright := linearizedBeamGraphApply_invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu
    hp hδ hδ1 hδ4 hε u hu hsmall hι g
  convert hright using 1
  congr 1

/-- Exact graph-domain anisotropic left-inverse identity
$\mathcal{L}^{-1}_{\mathrm{aniso}}(\varepsilon,\omega,u)(\mathcal{L}(\varepsilon,\omega,u)
\tilde{h}) = \tilde{h}$ (`Proposition 3.6`). -/
theorem invLinearizedOpAniso_linearizedBeamGraphApply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (htilde : BeamAnisoSpace ν d ω ρ s)
    (hhtilde : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean htilde)) :
    invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
        (linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde hhtilde) =
      htilde := by
  rw [invLinearizedOpAniso_apply,
    reducibleLinearizedGraphApply_backward hρ hs hτ lam mu α p ε hω hdio u htilde hhtilde,
    invReducedLinearizedOpAniso_diagBeamGraphApply hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ1 hδ4 hε u hu hsmall hι _ _,
    gaugeMultAnisoOp_gaugeMultAnisoInvOp]

/-- Exact graph-domain left-inverse identity
$\mathcal{L}^{-1}(\varepsilon,\omega,u)(\mathcal{L}(\varepsilon,\omega,u)\tilde{h}) =
\tilde{h}$ (`Proposition 3.6`). -/
theorem invLinearizedOp_linearizedBeamGraphApply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (htilde : BeamAnisoSpace ν d ω ρ s)
    (hhtilde : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean htilde)) :
    invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
        (linearizedBeamGraphApply hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde hhtilde) =
      anisoToZeroMean htilde := by
  rw [← anisoToZeroMean_invLinearizedOpAniso,
    invLinearizedOpAniso_linearizedBeamGraphApply hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ1 hδ4 hε u hu hsmall hι htilde hhtilde]

/-- Unconditional Sobolev left-inverse identity
$\mathcal{L}^{-1}(\varepsilon,\omega,u)(\mathcal{L}(\varepsilon,\omega,u)\tilde{h}) =
\tilde{h}$ for every $\tilde{h} \in \widetilde{H}^{\rho, s + 4}_0$
(`Proposition 3.6`, line 694). -/
theorem invLinearizedOp_linearizedBeamOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (htilde : BeamZeroMeanSpace ν d ρ (s + 4)) :
    invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
        (linearizedBeamOp hρ hs lam mu α p ε ω
          (inclusionZeroMean le_rfl (by linarith) u) htilde) =
      inclusionZeroMean le_rfl (by linarith) htilde := by
  rw [← linearizedBeamGraphApply_zeroMeanToAniso hρ hs lam mu α p ε hω
      (inclusionZeroMean le_rfl (by linarith) u) htilde,
    invLinearizedOp_linearizedBeamGraphApply hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1
      hδ4 hε u hu hsmall hι]
  ext q; simp

/-- **`Proposition 3.6`** (`\label{le:L}`, `main.tex` lines 678–687) on
$\widetilde{H}^{\rho, s}_0$: under the hypotheses of `Lemma 3.5`, there exists
a threshold $\kappa_1 \in (0, 1)$ such that whenever $\delta > 0$,
$\delta^{2p-1}\gamma \le \kappa_1$, $\varepsilon \in \Lambda_\delta = [\delta/2, \delta]$, and
$\|u\|_{\rho,s+\tau+6} \le 1$, the full linearized plate operator
$\mathcal{L}(\varepsilon, \omega, u)$ admits the bounded two-sided inverse `invLinearizedOp` on
$\widetilde{H}^{\rho, s}_0$ with explicit constant $K_1(\nu, s, \lambda, \mu) > 0$
(`linearizedInvConst`), uniform bound
$\|\mathcal{L}^{-1}(\varepsilon, \omega, u) h\|_{\rho, s} \le
K_1(\nu, s, \lambda, \mu) \delta^{-1} \|h\|_{\rho, s}$, and exact right and left inverse
identities on `BeamAnisoSpace ∩ InDiagBeamDomain` and $\widetilde{H}^{\rho, s+4}_0$. -/
theorem prop_3_6_linearized_invertibility {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ < 1 ∧ 0 < linearizedInvConst ν s lam mu ∧
      ∀ (δ ε : ℝ) (hδ : 0 < δ), δ ^ (2 * p - 1) * γ ≤ κ₁ →
        ∀ (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)), ‖u‖ ≤ 1 →
          ∃ (hδ4 : δ ≤ 4)
            (hι : δ ^ (2 * p - 1) *
              |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2),
            (∀ h : BeamZeroMeanSpace ν d ρ s,
              ‖invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4
                  hε u hι h‖ ≤
                linearizedInvConst ν s lam mu * δ⁻¹ * ‖h‖) ∧
            (∀ g : BeamZeroMeanSpace ν d ρ s,
              linearizedBeamGraphApply hρ hs lam mu α p ε ω
                  (inclusionZeroMean le_rfl (by linarith) u)
                  (invLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4
                    hε u hι g)
                  (by
                    rw [anisoToZeroMean_invLinearizedOpAniso]
                    exact inDiagBeamDomain_invLinearizedOp hρ hs hτ lam mu α p ε hω hdio
                      hlam hmu hp hδ hδ4 hε u hι g) =
                g) ∧
            (∀ (htilde : BeamAnisoSpace ν d ω ρ s)
              (hhtilde : InDiagBeamDomain lam mu p ε ω 0 ρ s (anisoToZeroMean htilde)),
              invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
                  (linearizedBeamGraphApply hρ hs lam mu α p ε ω
                    (inclusionZeroMean le_rfl (by linarith) u) htilde hhtilde) =
                anisoToZeroMean htilde) ∧
            (∀ htilde : BeamZeroMeanSpace ν d ρ (s + 4),
              invLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
                  (linearizedBeamOp hρ hs lam mu α p ε ω
                    (inclusionZeroMean le_rfl (by linarith) u) htilde) =
                inclusionZeroMean le_rfl (by linarith) htilde) := by
  let C : ℝ := reducedPerturbConst ν d s τ lam mu α
  have hC : 0 < C := reducedPerturbConst_pos d hs hτ hlam hmu α
  let κ₁ : ℝ := min (1 / 2 : ℝ) ((2 * C)⁻¹)
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (inv_pos.mpr (mul_pos zero_lt_two hC))
  have hκ₁_lt : κ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨κ₁, hκ₁_pos, hκ₁_lt, linearizedInvConst_pos hs hlam hmu, fun δ ε hδ hδγ hε u hu ↦ ?_⟩
  have h1 : δ ^ (2 * p - 1) * γ ≤ 1 / 2 := hδγ.trans (min_le_left _ _)
  have h2 : δ ^ (2 * p - 1) * γ ≤ (2 * C)⁻¹ := hδγ.trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow : 1 < δ ^ (2 * p - 1) := Real.one_lt_rpow hgt (by linarith)
    nlinarith [hdio.1]
  have hδ4 : δ ≤ 4 := hδ1.trans (by norm_num)
  have hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2 := by
    calc δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α
        = δ ^ (2 * p - 1) * γ * C := rfl
      _ ≤ (2 * C)⁻¹ * C := mul_le_mul_of_nonneg_right h2 hC.le
      _ = (1 / 2 : ℝ) * ((2 * C)⁻¹ * (2 * C)) := by ring
      _ = (1 / 2 : ℝ) * 1 := by rw [inv_mul_cancel₀ (mul_pos zero_lt_two hC).ne']
      _ = 1 / 2 := mul_one _
  have hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2 :=
    meanEnergy_small_of_reducedPerturb_small hρ hs hτ hlam hmu hδ hω hdio u hu hsmall
  refine ⟨hδ4, hι, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ norm_invLinearizedOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ1 hδ4 hε u hu hsmall hι h
  · exact fun g ↦ linearizedBeamGraphApply_invLinearizedOp hρ hs hτ lam mu α p ε hω hdio
      hlam hmu hp hδ hδ1 hδ4 hε u hu hsmall hι g
  · exact fun htilde hhtilde ↦ invLinearizedOp_linearizedBeamGraphApply hρ hs hτ lam mu α p ε
      hω hdio hlam hmu hp hδ hδ1 hδ4 hε u hu hsmall hι htilde hhtilde
  · exact fun htilde ↦ invLinearizedOp_linearizedBeamOp hρ hs hτ lam mu α p ε hω hdio hlam
      hmu hp hδ hδ1 hδ4 hε u hu hsmall hι htilde

end FullLinearizedInvertibility

end Papers.arxiv_2401_02628
