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

public import Papers.arxiv_2401_02628.LinearizedConjugation
public import Papers.arxiv_2401_02628.TruncatedInvertibility

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Invertibility of the Reduced Linearized Plate Operator

This module formalizes the Neumann-series invertibility of the gauge-reduced linearized plate
operator $\tilde{\mathcal{L}}(\varepsilon,\omega,u) = \mathcal{D} + \tilde{\mathcal{R}}$
(`Lemma 3.5` `\label{le:L2}` of `arXiv:2401.02628v3`, `main.tex`,
lines 645–674):

Composing the sharp anisotropic conjugation remainder `reducedRemainderOpAniso` with the uniform
anisotropic smoothing lift `diagBeamInvAniso` yields the bounded perturbation
$T = \tilde{\mathcal{R}}_{\mathrm{aniso}} \circ \mathcal{D}^{-1}$ (`reducedPerturbOp`) on
`BeamZeroMeanSpace ν d ρ s`, with operator norm
$\|T\| \le \delta^{2p-1} \gamma C_{\mathrm{pert}} \|u\|_{\rho,s+\tau+6}^2 \le 1/2$ under the
sharp `v3` smallness condition $\delta^{2p-1}\gamma C_{\mathrm{pert}} \le 1/2$. The inverse
$\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) = \mathcal{D}^{-1} \circ (\mathrm{Id} + T)^{-1}$
(`invReducedLinearizedOp`, and anisotropic lift `invReducedLinearizedOpAniso`) satisfies
$\|\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) h\|_{\rho,s} \le
2 K_0(\lambda,\mu)\delta^{-1}\|h\|_{\rho,s}$ and exact two-sided inverse identities.

## Main declarations

- `reducedPerturbConst`, `reducedPerturbConst_def`, `reducedPerturbConst_pos`,
  `gaugeSmall_of_reducedPerturb_small`, `meanEnergy_small_of_reducedPerturb_small`
- `reducedPerturbOp`, `reducedPerturbOp_def`, `reducedPerturbOp_apply`,
  `norm_reducedPerturbOp_le`, `opNorm_reducedPerturbOp_le`, `opNorm_reducedPerturbOp_le_half`
- `invReducedLinearizedOpAniso`, `invReducedLinearizedOpAniso_def`,
  `invReducedLinearizedOpAniso_apply`, `invReducedLinearizedOp`, `invReducedLinearizedOp_def`,
  `anisoToZeroMean_invReducedLinearizedOpAniso`, `invReducedLinearizedOp_eq_diagBeamInv`,
  `inDiagBeamDomain_invReducedLinearizedOp`
- `norm_invReducedLinearizedOpAniso_le_of_opNorm`, `norm_invReducedLinearizedOp_le_of_opNorm`,
  `norm_invReducedLinearizedOp_le`, `opNorm_invReducedLinearizedOp_le`
- `reducedLinearized_invReducedLinearizedOp_of_opNorm`, `reducedLinearized_invReducedLinearizedOp`,
  `invReducedLinearizedOpAniso_diagBeamGraphApply_of_opNorm`,
  `invReducedLinearizedOpAniso_diagBeamGraphApply`, `invReducedLinearizedOp_diagBeamGraphApply`,
  `invReducedLinearizedOp_reducedLinearizedOp`, `lemma_3_5_reduced_invertibility`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, lines 645–674):
- `Lemma 3.5` (`\label{le:L2}`, lines 645–674): `reducedPerturbConst`, `reducedPerturbOp`,
  `invReducedLinearizedOp`, `norm_invReducedLinearizedOp_le`,
  `reducedLinearized_invReducedLinearizedOp`, `invReducedLinearizedOp_reducedLinearizedOp`,
  `lemma_3_5_reduced_invertibility`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Neumann perturbation $T = \tilde{\mathcal{R}}_{\mathrm{aniso}} \circ \mathcal{D}^{-1}$
and `Lemma 3.5` -/

section ReducedInvertibility

/-- Explicit smallness constant $C_{\mathrm{pert}}(\nu, d, s, \tau, \lambda, \mu, \alpha) =
\tilde{K}(\nu, d, s, \tau, \lambda, \alpha) K_{\mathrm{aniso}}(\lambda, \mu)$ governing the
right-preconditioned Neumann perturbation $\tilde{\mathcal{R}}_{\mathrm{aniso}} \circ
\mathcal{D}^{-1}$. -/
noncomputable def reducedPerturbConst (ν d : ℕ) (s τ lam mu α : ℝ) : ℝ :=
  reducedRemainderConst ν d s τ lam α * beamAnisoInvConst lam mu

lemma reducedPerturbConst_def (ν d : ℕ) (s τ lam mu α : ℝ) :
    reducedPerturbConst ν d s τ lam mu α =
      reducedRemainderConst ν d s τ lam α * beamAnisoInvConst lam mu := by
  rfl

/-- Strict positivity of `reducedPerturbConst` for $s > \nu / 2$, $\tau \ge 0$, $\lambda > 0$,
and $\mu \ge 0$. -/
theorem reducedPerturbConst_pos {ν : ℕ} (d : ℕ) {s τ lam mu : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (α : ℝ) :
    0 < reducedPerturbConst ν d s τ lam mu α :=
  mul_pos (reducedRemainderConst_pos d hs hτ lam α) (beamAnisoInvConst_pos hlam hmu)

private lemma eight_le_beamAnisoInvConst {lam mu : ℝ} :
    8 ≤ beamAnisoInvConst lam mu := by
  rw [beamAnisoInvConst_def]
  have h1 : (1 : ℝ) ≤ max (2 / lam) 1 := le_max_right _ _
  have h2 : (1 : ℝ) ≤ max (1 / (lam + mu)) 1 := le_max_right _ _
  have hprod : (1 : ℝ) ≤ max (2 / lam) 1 * max (1 / (lam + mu)) 1 :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (max (2 / lam) 1 * max (1 / (lam + mu)) 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (max (2 / lam) 1 * max (1 / (lam + mu)) 1) := Real.sqrt_le_sqrt hprod
  linarith

private lemma angleAlgConst_add_two_le {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) :
    angleAlgConst ν (s + 2) ≤ 4 * angleAlgConst ν s := by
  have hs2 : (ν : ℝ) / 2 < s + 2 := by linarith
  have hle : (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * (s + 2)))) ≤
      ∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)) :=
    Summable.tsum_le_tsum
      (fun l ↦ Real.rpow_le_rpow_of_exponent_le (one_le_angleBracket l) (by linarith))
      (summable_angleBracket_rpow_neg hs2) (summable_angleBracket_rpow_neg hs)
  rw [angleAlgConst_def, angleAlgConst_def, show s + 2 + 1 = (s + 1) + 2 by ring,
    Real.rpow_add two_pos]
  have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h2sq]
  calc 2 ^ (s + 1) * 4 * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * (s + 2))))
      ≤ 2 ^ (s + 1) * 4 * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)
    _ = 4 * (2 ^ (s + 1) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)))) := by ring

private lemma gaugeMax_le_reducedPerturbConst {ν : ℕ} (d : ℕ) {s τ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α : ℝ) :
    max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) * gaugeExponentConst ν d s τ lam α ≤
      reducedPerturbConst ν d s τ lam mu α := by
  have hA : 0 ≤ angleAlgConst ν s := (angleAlgConst_pos hs).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have hE : 0 ≤ energyInnerConst ν d s lam := (energyInnerConst_pos d hs lam).le
  have hmax : max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) ≤ 4 * angleAlgConst ν s :=
    max_le (by linarith) (angleAlgConst_add_two_le hs)
  have hrem_ge : 3 * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α ≤
      reducedRemainderConst ν d s τ lam α := by
    rw [reducedRemainderConst_def]
    have h1 : 0 ≤ 54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam := by
      positivity
    have h2 : 0 ≤ angleAlgConst ν s * (|α| * energyInnerConst ν d s lam) := by positivity
    linarith
  have h8 := eight_le_beamAnisoInvConst (lam := lam) (mu := mu)
  calc max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) * gaugeExponentConst ν d s τ lam α
      ≤ 4 * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α :=
        mul_le_mul_of_nonneg_right hmax hK
    _ ≤ (3 * angleAlgConst ν s * gaugeExponentConst ν d s τ lam α) * 8 := by
        have hnn : 0 ≤ angleAlgConst ν s * gaugeExponentConst ν d s τ lam α := mul_nonneg hA hK
        linarith
    _ ≤ reducedRemainderConst ν d s τ lam α * beamAnisoInvConst lam mu :=
        mul_le_mul hrem_ge h8 (by norm_num)
          (reducedRemainderConst_pos d hs hτ lam α).le
    _ = reducedPerturbConst ν d s τ lam mu α := (reducedPerturbConst_def ν d s τ lam mu α).symm

/-- The unified smallness hypothesis $\delta^{2p-1}\gamma C_{\mathrm{pert}} \le 1/2$ implies the
gauge exponential smallness hypothesis needed for `gaugeMultOp`, `gaugeMultInvOp`, and
`norm_reducedRemainderOpAniso_le`. -/
theorem gaugeSmall_of_reducedPerturb_small {ν d : ℕ} {s τ lam mu α p δ γ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 1 < γ)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2) :
    δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
        gaugeExponentConst ν d s τ lam α ≤ 1 := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hδp : δ ^ (2 * p) ≤ δ ^ (2 * p - 1) := by
    calc δ ^ (2 * p) = δ ^ ((2 * p - 1) + 1) := congrArg (δ ^ ·) (by ring)
      _ = δ ^ (2 * p - 1) * δ := by rw [Real.rpow_add hδ, Real.rpow_one]
      _ ≤ δ ^ (2 * p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hδ1 (Real.rpow_nonneg hδ.le _)
      _ = δ ^ (2 * p - 1) := mul_one _
  have hconst := gaugeMax_le_reducedPerturbConst d hs hτ lam mu α
  have hnn : 0 ≤ max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α :=
    mul_nonneg (le_max_of_le_left (angleAlgConst_pos hs).le)
      (gaugeExponentConst_nonneg d hs hτ lam α)
  calc δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
          gaugeExponentConst ν d s τ lam α
      = (δ ^ (2 * p) * γ) *
          (max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
            gaugeExponentConst ν d s τ lam α) := by ring
    _ ≤ (δ ^ (2 * p - 1) * γ) * reducedPerturbConst ν d s τ lam mu α :=
        mul_le_mul (mul_le_mul_of_nonneg_right hδp hγ_pos.le) hconst hnn
          (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le)
    _ ≤ 1 / 2 := by linarith
    _ ≤ 1 := by norm_num

/-- The unified smallness hypothesis $\delta^{2p-1}\gamma C_{\mathrm{pert}} \le 1/2$ together
with $\|u\|_{\rho, s+\tau+6} \le 1$ implies $\delta^{2p-1}|\iota(u)| \le 1/2$. -/
theorem meanEnergy_small_of_reducedPerturb_small {ν d : ℕ} {ρ s γ τ lam mu α p δ : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hδ : 0 < δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2) :
    δ ^ (2 * p - 1) *
        |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2 := by
  have hA1 : 1 ≤ angleAlgConst ν s := one_le_angleAlgConst hs
  have hE : 0 ≤ energyInnerConst ν d s lam := (energyInnerConst_pos d hs lam).le
  have hK : 0 ≤ gaugeExponentConst ν d s τ lam α := gaugeExponentConst_nonneg d hs hτ lam α
  have h8 := eight_le_beamAnisoInvConst (lam := lam) (mu := mu)
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  have hu4 : ‖inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u‖ ≤ 1 :=
    (norm_inclusionZeroMean_le le_rfl (by linarith) u).trans hu
  have hu4_sq : ‖inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (inclusionZeroMean (ρ' := ρ) (s' := s + 4) le_rfl (by linarith) u)]
  have hme := (abs_meanEnergy_le hρ hs lam α hω
      (inclusionZeroMean le_rfl (by linarith) u)).trans
    (mul_le_of_le_one_right (mul_nonneg (abs_nonneg α) hE) hu4_sq)
  have hrem_ge : |α| * energyInnerConst ν d s lam ≤ reducedRemainderConst ν d s τ lam α := by
    rw [reducedRemainderConst_def]
    have h1 : |α| * energyInnerConst ν d s lam ≤
        54 * (|α| + 1) * angleAlgConst ν s ^ 3 * energyInnerConst ν d s lam := by
      have hA3 : 1 ≤ angleAlgConst ν s ^ 3 := one_le_pow₀ hA1
      have hprod : |α| ≤ 54 * (|α| + 1) * angleAlgConst ν s ^ 3 := by
        have hpos : 1 ≤ 54 * angleAlgConst ν s ^ 3 := by linarith
        nlinarith [abs_nonneg α]
      exact mul_le_mul_of_nonneg_right hprod hE
    have h2 : 0 ≤ angleAlgConst ν s *
        (3 * gaugeExponentConst ν d s τ lam α + |α| * energyInnerConst ν d s lam) :=
      mul_nonneg (angleAlgConst_pos hs).le
        (add_nonneg (mul_nonneg (by norm_num) hK) (mul_nonneg (abs_nonneg α) hE))
    linarith
  have hpert_ge : |α| * energyInnerConst ν d s lam ≤
      γ * reducedPerturbConst ν d s τ lam mu α := by
    have h1 : reducedRemainderConst ν d s τ lam α ≤ reducedPerturbConst ν d s τ lam mu α := by
      rw [reducedPerturbConst_def]
      exact le_mul_of_one_le_right (reducedRemainderConst_pos d hs hτ lam α).le (by linarith)
    have h2 : reducedPerturbConst ν d s τ lam mu α ≤
        γ * reducedPerturbConst ν d s τ lam mu α :=
      le_mul_of_one_le_left (reducedPerturbConst_pos d hs hτ hlam hmu α).le hdio.1.le
    exact hrem_ge.trans (h1.trans h2)
  calc δ ^ (2 * p - 1) *
          |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)|
      ≤ δ ^ (2 * p - 1) * (|α| * energyInnerConst ν d s lam) :=
        mul_le_mul_of_nonneg_left hme (Real.rpow_nonneg hδ.le _)
    _ ≤ δ ^ (2 * p - 1) * (γ * reducedPerturbConst ν d s τ lam mu α) :=
        mul_le_mul_of_nonneg_left hpert_ge (Real.rpow_nonneg hδ.le _)
    _ ≤ 1 / 2 := by linarith

/-- Right-preconditioned Neumann perturbation operator
$T = \tilde{\mathcal{R}}_{\mathrm{aniso}} \circ \mathcal{D}^{-1} : \widetilde{H}^{\rho, s}_0
\to_L \widetilde{H}^{\rho, s}_0$ (`Lemma 3.5`, line 658). -/
noncomputable def reducedPerturbOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  (reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u).comp
    (diagBeamInvAniso lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
      hlam hmu hp hδ hδ4 hε hι)

lemma reducedPerturbOp_def {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι =
      (reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u).comp
        (diagBeamInvAniso lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          hlam hmu hp hδ hδ4 hε hι) := by
  rfl

lemma reducedPerturbOp_apply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h =
      reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
        (diagBeamInvAniso lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          hlam hmu hp hδ hδ4 hε hι h) := by
  rfl

/-- Sharp $O(\delta^{2p-1}\gamma \|u\|^2)$ norm bound for `reducedPerturbOp`
(`Lemma 3.5`, lines 658–661). -/
theorem norm_reducedPerturbOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall_gauge : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ s) :
    ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι h‖ ≤
      δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α * ‖u‖ ^ 2 * ‖h‖ := by
  let ι := meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)
  have hrem := norm_reducedRemainderOpAniso_le hρ hs hτ lam α p (by linarith) hδ hδ1 hε hω hdio
    u hu hsmall_gauge (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι h)
  have hdinv := norm_diagBeamInvAniso_le lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι h
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  have hKrem : 0 ≤ reducedRemainderConst ν d s τ lam α :=
    (reducedRemainderConst_pos d hs hτ lam α).le
  have hδ_pow : δ ^ (2 * p) * δ⁻¹ = δ ^ (2 * p - 1) := by
    calc δ ^ (2 * p) * δ⁻¹
        = δ ^ ((2 * p - 1) + 1) * δ⁻¹ := by rw [sub_add_cancel]
      _ = (δ ^ (2 * p - 1) * δ) * δ⁻¹ := by rw [Real.rpow_add hδ, Real.rpow_one]
      _ = δ ^ (2 * p - 1) * (δ * δ⁻¹) := mul_assoc _ _ _
      _ = δ ^ (2 * p - 1) := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
  rw [reducedPerturbOp_apply]
  calc ‖reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
          (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι h)‖
      ≤ δ ^ (2 * p) * γ * reducedRemainderConst ν d s τ lam α * ‖u‖ ^ 2 *
          ‖diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι h‖ := hrem
    _ ≤ δ ^ (2 * p) * γ * reducedRemainderConst ν d s τ lam α * ‖u‖ ^ 2 *
          (beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖) :=
        mul_le_mul_of_nonneg_left hdinv
          (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) hγ_pos.le) hKrem)
            (sq_nonneg _))
    _ = (δ ^ (2 * p) * δ⁻¹) * γ *
          (reducedRemainderConst ν d s τ lam α * beamAnisoInvConst lam mu) * ‖u‖ ^ 2 * ‖h‖ := by
        ring
    _ = δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α * ‖u‖ ^ 2 * ‖h‖ := by
        rw [hδ_pow, reducedPerturbConst_def]

/-- Operator norm bound $\|T\| \le \delta^{2p-1}\gamma C_{\mathrm{pert}}\|u\|^2$ for
`reducedPerturbOp`. -/
theorem opNorm_reducedPerturbOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall_gauge : δ ^ (2 * p) * γ * max (angleAlgConst ν s) (angleAlgConst ν (s + 2)) *
      gaugeExponentConst ν d s τ lam α ≤ 1)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤
      δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α * ‖u‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_lt_one.trans hdio.1).le)
        (reducedPerturbConst_pos d hs hτ hlam hmu α).le)
      (sq_nonneg _))
    fun h ↦ norm_reducedPerturbOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε
      u hu hsmall_gauge hι h

/-- Neumann smallness bound $\|T\| \le 1/2$ under $\delta^{2p-1}\gamma C_{\mathrm{pert}} \le 1/2$
and $\|u\|_{\rho,s+\tau+6} \le 1$ (`Lemma 3.5`, line 661). -/
theorem opNorm_reducedPerturbOp_le_half {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤ 1 / 2 := by
  have hsmall_gauge := gaugeSmall_of_reducedPerturb_small hs hτ hδ hδ1 hdio.1 hsmall
  have hnorm := opNorm_reducedPerturbOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε
    u hu hsmall_gauge hι
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hc : 0 ≤ δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) (zero_lt_one.trans hdio.1).le)
      (reducedPerturbConst_pos d hs hτ hlam hmu α).le
  exact hnorm.trans ((mul_le_of_le_one_right hc hu2).trans hsmall)

/-- Anisotropic lift of the reduced inverse
$\tilde{\mathcal{L}}^{-1}_{\mathrm{aniso}}(\varepsilon, \omega, u) =
\mathcal{D}^{-1}_{\mathrm{aniso}} \circ (\mathrm{Id} + T)^{-1} : \widetilde{H}^{\rho, s}_0
\to_L \mathrm{BeamAnisoSpace}\,\nu\,d\,\omega\,\rho\,s$. -/
noncomputable def invReducedLinearizedOpAniso {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  (diagBeamInvAniso lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
      hlam hmu hp hδ hδ4 hε hι).comp
    (neumannOneAddInv
      (reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι))

lemma invReducedLinearizedOpAniso_def {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι =
      (diagBeamInvAniso lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          hlam hmu hp hδ hδ4 hε hι).comp
        (neumannOneAddInv
          (reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι)) := by
  rfl

lemma invReducedLinearizedOpAniso_apply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g =
      diagBeamInvAniso lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        hlam hmu hp hδ hδ4 hε hι
        (neumannOneAddInv
          (reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι) g) := by
  rfl

/-- Inverse of the reduced linearized operator $\tilde{\mathcal{L}}(\varepsilon,\omega,u) =
\mathcal{D} + \tilde{\mathcal{R}}$ on $\widetilde{H}^{\rho, s}_0$
(`Lemma 3.5`, line 646). -/
noncomputable def invReducedLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  anisoToZeroMean.comp
    (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι)

lemma invReducedLinearizedOp_def {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι =
      anisoToZeroMean.comp
        (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε
          u hι) := by
  rfl

@[simp]
lemma anisoToZeroMean_invReducedLinearizedOpAniso {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    anisoToZeroMean
        (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) =
      invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g := by
  rfl

lemma invReducedLinearizedOp_eq_diagBeamInv {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g =
      diagBeamInv lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        hlam hmu hp hδ hδ4 hε hι
        (neumannOneAddInv
          (reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι) g) := by
  rw [invReducedLinearizedOp_def, ContinuousLinearMap.comp_apply,
    invReducedLinearizedOpAniso_apply, anisoToZeroMean_diagBeamInvAniso]

/-- Every output of `invReducedLinearizedOp` belongs to `InDiagBeamDomain`. -/
theorem inDiagBeamDomain_invReducedLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) := by
  rw [invReducedLinearizedOp_eq_diagBeamInv]
  exact inDiagBeamDomain_diagBeamInv _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem norm_invReducedLinearizedOpAniso_le_of_opNorm {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (hT : ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    ‖invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g‖ ≤
      2 * beamAnisoInvConst lam mu * δ⁻¹ * ‖g‖ := by
  let T := reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
  have hneu : ‖neumannOneAddInv T g‖ ≤ 2 * ‖g‖ :=
    (neumannOneAddInv T).le_of_opNorm_le (norm_neumannOneAddInv_le T hT) g
  have hdinv := norm_diagBeamInvAniso_le lam mu p ε ω
    (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
    hlam hmu hp hδ hδ4 hε hι (neumannOneAddInv T g)
  rw [invReducedLinearizedOpAniso_apply]
  calc _ ≤ beamAnisoInvConst lam mu * δ⁻¹ * ‖neumannOneAddInv T g‖ := hdinv
    _ ≤ beamAnisoInvConst lam mu * δ⁻¹ * (2 * ‖g‖) :=
        mul_le_mul_of_nonneg_left hneu
          (mul_nonneg (beamAnisoInvConst_pos hlam hmu).le (inv_nonneg.mpr hδ.le))
    _ = 2 * beamAnisoInvConst lam mu * δ⁻¹ * ‖g‖ := by ring

theorem norm_invReducedLinearizedOp_le_of_opNorm {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (hT : ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    ‖invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g‖ ≤
      2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ := by
  let T := reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
  have hneu : ‖neumannOneAddInv T g‖ ≤ 2 * ‖g‖ :=
    (neumannOneAddInv T).le_of_opNorm_le (norm_neumannOneAddInv_le T hT) g
  have hdinv := norm_diagBeamInv_le lam mu p ε ω
    (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
    hlam hmu hp hδ hδ4 hε hι (neumannOneAddInv T g)
  rw [invReducedLinearizedOp_eq_diagBeamInv]
  calc _ ≤ beamDiagInvConst lam mu * δ⁻¹ * ‖neumannOneAddInv T g‖ := hdinv
    _ ≤ beamDiagInvConst lam mu * δ⁻¹ * (2 * ‖g‖) :=
        mul_le_mul_of_nonneg_left hneu
          (mul_nonneg (beamDiagInvConst_pos hlam hmu).le (inv_nonneg.mpr hδ.le))
    _ = 2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ := by ring

/-- Uniform $O(\delta^{-1})$ norm bound
$\|\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) g\|_{\rho,s} \le
2 K_0(\lambda,\mu)\delta^{-1}\|g\|_{\rho,s}$ (`Lemma 3.5`, line 648). -/
theorem norm_invReducedLinearizedOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    ‖invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g‖ ≤
      2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖ :=
  norm_invReducedLinearizedOp_le_of_opNorm hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε
    u hι (opNorm_reducedPerturbOp_le_half hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4
      hε u hu hsmall hι) g

/-- Operator norm bound $\|\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u)\| \le
2 K_0(\lambda,\mu)\delta^{-1}$ on $\widetilde{H}^{\rho, s}_0$. -/
theorem opNorm_invReducedLinearizedOp_le {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2) :
    ‖invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤
      2 * beamDiagInvConst lam mu * δ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg zero_le_two (beamDiagInvConst_pos hlam hmu).le) (inv_nonneg.mpr hδ.le))
    fun g ↦ norm_invReducedLinearizedOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4
      hε u hu hsmall hι g

theorem reducedLinearized_invReducedLinearizedOp_of_opNorm {ν d : ℕ} {ρ s γ τ δ : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (hT : ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    diagBeamGraphApply lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g)
        (inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
          hδ4 hε u hι g) +
      reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
        (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) =
      g := by
  let ι := meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)
  let T := reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
  let y := neumannOneAddInv T g
  have hd : diagBeamGraphApply lam mu p ε ω ι
      (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g)
      (inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
        hδ4 hε u hι g) = y := by
    have heq : invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g =
        diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι y :=
      invReducedLinearizedOp_eq_diagBeamInv hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε
        u hι g
    calc diagBeamGraphApply lam mu p ε ω ι _ _
        = diagBeamGraphApply lam mu p ε ω ι
            (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι y)
            (inDiagBeamDomain_diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι y) := by
          congr 1
      _ = y := diagBeamGraphApply_diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι y
  have hr : reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
      (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) =
      T y := rfl
  rw [hd, hr]
  exact congr_arg (fun L ↦ L g) (self_mul_neumannOneAddInv T hT)

/-- Exact right-inverse identity $(\mathcal{D} + \tilde{\mathcal{R}}_{\mathrm{aniso}})
(\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u) g) = g$ on $\widetilde{H}^{\rho, s}_0$
(`Lemma 3.5`). -/
theorem reducedLinearized_invReducedLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (g : BeamZeroMeanSpace ν d ρ s) :
    diagBeamGraphApply lam mu p ε ω
        (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
        (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g)
        (inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
          hδ4 hε u hι g) +
      reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
        (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι g) =
      g :=
  reducedLinearized_invReducedLinearizedOp_of_opNorm hρ hs hτ lam mu α p ε hω hdio hlam hmu hp
    hδ hδ4 hε u hι
    (opNorm_reducedPerturbOp_le_half hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε
      u hu hsmall hι) g

theorem invReducedLinearizedOpAniso_diagBeamGraphApply_of_opNorm {ν d : ℕ} {ρ s γ τ δ : ℝ}
    (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ4 : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6))
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (hT : ‖reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι‖ ≤ 1 / 2)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (diagBeamGraphApply lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoToZeroMean w) hw +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) = w := by
  let ι := meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)
  let T := reducedPerturbOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
  let y := diagBeamGraphApply lam mu p ε ω ι (anisoToZeroMean w) hw
  have hw_eq : diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι y = w := by
    apply injective_anisoToZeroMean
    rw [anisoToZeroMean_diagBeamInvAniso]
    exact diagBeamInv_diagBeamGraphApply lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι
      (anisoToZeroMean w) hw
  have hsum : y + reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w =
      (ContinuousLinearMap.id ℝ (BeamZeroMeanSpace ν d ρ s) + T) y := by
    change y + reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w = y + T y
    rw [reducedPerturbOp_apply, hw_eq]
  rw [invReducedLinearizedOpAniso_apply]
  change diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ4 hε hι
      (neumannOneAddInv T (y + reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w)) = w
  rw [hsum, show neumannOneAddInv T ((ContinuousLinearMap.id ℝ (BeamZeroMeanSpace ν d ρ s) + T) y) =
    y from congr_arg (fun L ↦ L y) (neumannOneAddInv_mul_self T hT), hw_eq]

/-- Exact graph-domain anisotropic left-inverse identity for `invReducedLinearizedOpAniso`
(`Lemma 3.5`). -/
theorem invReducedLinearizedOpAniso_diagBeamGraphApply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (diagBeamGraphApply lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoToZeroMean w) hw +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) = w :=
  invReducedLinearizedOpAniso_diagBeamGraphApply_of_opNorm hρ hs hτ lam mu α p ε hω hdio hlam
    hmu hp hδ hδ4 hε u hι
    (opNorm_reducedPerturbOp_le_half hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ1 hδ4 hε
      u hu hsmall hι) w hw

/-- Exact graph-domain left-inverse identity for `invReducedLinearizedOp`
(`Lemma 3.5`). -/
theorem invReducedLinearizedOp_diagBeamGraphApply {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (w : BeamAnisoSpace ν d ω ρ s)
    (hw : InDiagBeamDomain lam mu p ε ω
      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
      (anisoToZeroMean w)) :
    invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (diagBeamGraphApply lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoToZeroMean w) hw +
        reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) = anisoToZeroMean w := by
  rw [← anisoToZeroMean_invReducedLinearizedOpAniso,
    invReducedLinearizedOpAniso_diagBeamGraphApply hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ1 hδ4 hε u hu hsmall hι w hw]

/-- Exact Sobolev left-inverse identity
$\tilde{\mathcal{L}}^{-1}(\varepsilon,\omega,u)(\mathcal{D} h + \tilde{\mathcal{R}} h) = h$
for $h \in \widetilde{H}^{\rho, s + 4}_0$ (`Lemma 3.5`). -/
theorem invReducedLinearizedOp_reducedLinearizedOp {ν d : ℕ} {ρ s γ τ δ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p ε : ℝ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ4 : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)) (hu : ‖u‖ ≤ 1)
    (hsmall : δ ^ (2 * p - 1) * γ * reducedPerturbConst ν d s τ lam mu α ≤ 1 / 2)
    (hι : δ ^ (2 * p - 1) *
      |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2)
    (h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
      (diagBeamOp lam mu p ε ω
          (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) h +
        reducedRemainderOp hρ hs hτ lam α p ε ω hdio u
          (inclusionZeroMean le_rfl (by linarith) h)) =
      inclusionZeroMean le_rfl (by linarith) h := by
  let ι := meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)
  let h₂ : BeamZeroMeanSpace ν d ρ (s + 2) := inclusionZeroMean le_rfl (by linarith) h
  let w : BeamAnisoSpace ν d ω ρ s := zeroMeanToAniso hω h₂
  have hw₀ : anisoToZeroMean w = inclusionZeroMean le_rfl (by linarith) h := by
    ext q; simp [w, h₂]
  have hw : InDiagBeamDomain lam mu p ε ω ι ρ s (anisoToZeroMean w) := by
    rw [hw₀]
    exact inDiagBeamDomain_inclusionZeroMean lam mu p ε ω ι h
  have hdiag : diagBeamOp lam mu p ε ω ι h = diagBeamGraphApply lam mu p ε ω ι
      (anisoToZeroMean w) hw := by
    ext q; simp [hw₀]
  have hrem : reducedRemainderOp hρ hs hτ lam α p ε ω hdio u
      (inclusionZeroMean le_rfl (by linarith) h) =
      reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w := by
    have hincl : inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h =
        inclusionZeroMean le_rfl (by linarith) h₂ := by
      ext q; simp [h₂]
    rw [hincl, reducedRemainderOp_eq_aniso hρ hs hτ lam α p ε hω hdio u h₂]
  rw [hdiag, hrem, invReducedLinearizedOp_diagBeamGraphApply hρ hs hτ lam mu α p ε hω hdio hlam
    hmu hp hδ hδ1 hδ4 hε u hu hsmall hι w hw, hw₀]

/-- **`Lemma 3.5`** (`\label{le:L2}`, `main.tex` lines 645–651) on the fiberwise zero-spatial-mean
space $\widetilde{H}^{\rho, s}_0$: for $\rho \ge 0$, $s > \nu / 2$, $\tau \ge 0$ (automatic from
$\tau > \nu - 1$ when $\nu \ge 1$), $\lambda > 0$, $\mu \ge 0$, $\alpha \in \mathbb{R}$,
$p > 1/2$, and a Diophantine frequency $\omega$ satisfying `HasUnitFreqBound ω` and
`IsDiophantineFreq ω γ τ`, there exists a threshold $\kappa_1 \in (0, 1)$ such that whenever
$\delta > 0$, $\delta^{2p-1}\gamma \le \kappa_1$,
$\varepsilon \in \Lambda_\delta = [\delta/2, \delta]$, and $\|u\|_{\rho,s+\tau+6} \le 1$, the
reduced linearized operator $\tilde{\mathcal{L}}(\varepsilon, \omega, u)$ admits the bounded
two-sided inverse `invReducedLinearizedOp` on $\widetilde{H}^{\rho, s}_0$ with uniform bound
$\|\tilde{\mathcal{L}}^{-1}(\varepsilon, \omega, u) g\|_{\rho, s} \le
2 K_0(\lambda, \mu) \delta^{-1} \|g\|_{\rho, s}$ and exact left/right inverse identities. -/
theorem lemma_3_5_reduced_invertibility {ν d : ℕ} {ρ s γ τ : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hτ : 0 ≤ τ) (lam mu α p : ℝ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hdio : IsDiophantineFreq ω γ τ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ < 1 ∧
      ∀ (δ ε : ℝ) (hδ : 0 < δ), δ ^ (2 * p - 1) * γ ≤ κ₁ →
        ∀ (hε : ε ∈ dampingInterval δ) (u : BeamZeroMeanSpace ν d ρ (s + τ + 6)), ‖u‖ ≤ 1 →
          ∃ (hδ4 : δ ≤ 4)
            (hι : δ ^ (2 * p - 1) *
              |meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)| ≤ 1 / 2),
            (∀ g : BeamZeroMeanSpace ν d ρ s,
              ‖invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4
                  hε u hι g‖ ≤
                2 * beamDiagInvConst lam mu * δ⁻¹ * ‖g‖) ∧
            (∀ g : BeamZeroMeanSpace ν d ρ s,
              diagBeamGraphApply lam mu p ε ω
                  (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
                  (invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4
                    hε u hι g)
                  (inDiagBeamDomain_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio
                    hlam hmu hp hδ hδ4 hε u hι g) +
                reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u
                  (invReducedLinearizedOpAniso hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
                    hδ4 hε u hι g) =
                g) ∧
            (∀ (w : BeamAnisoSpace ν d ω ρ s)
              (hw : InDiagBeamDomain lam mu p ε ω
                (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) ρ s
                (anisoToZeroMean w)),
              invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
                  (diagBeamGraphApply lam mu p ε ω
                      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u))
                      (anisoToZeroMean w) hw +
                    reducedRemainderOpAniso hρ hs hτ lam α p ε hω hdio u w) =
                anisoToZeroMean w) ∧
            (∀ h : BeamZeroMeanSpace ν d ρ (s + 4),
              invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ hδ4 hε u hι
                  (diagBeamOp lam mu p ε ω
                      (meanEnergy hρ hs lam α ω (inclusionZeroMean le_rfl (by linarith) u)) h +
                    reducedRemainderOp hρ hs hτ lam α p ε ω hdio u
                      (inclusionZeroMean le_rfl (by linarith) h)) =
                inclusionZeroMean le_rfl (by linarith) h) := by
  let C : ℝ := reducedPerturbConst ν d s τ lam mu α
  have hC : 0 < C := reducedPerturbConst_pos d hs hτ hlam hmu α
  let κ₁ : ℝ := min (1 / 2 : ℝ) ((2 * C)⁻¹)
  have hκ₁_pos : 0 < κ₁ := lt_min (by norm_num) (inv_pos.mpr (mul_pos zero_lt_two hC))
  have hκ₁_lt : κ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨κ₁, hκ₁_pos, hκ₁_lt, fun δ ε hδ hδγ hε u hu ↦ ?_⟩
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
  · exact fun g ↦ norm_invReducedLinearizedOp_le hρ hs hτ lam mu α p ε hω hdio hlam hmu hp hδ
      hδ1 hδ4 hε u hu hsmall hι g
  · exact fun g ↦ reducedLinearized_invReducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam
      hmu hp hδ hδ1 hδ4 hε u hu hsmall hι g
  · exact fun w hw ↦ invReducedLinearizedOp_diagBeamGraphApply hρ hs hτ lam mu α p ε hω hdio
      hlam hmu hp hδ hδ1 hδ4 hε u hu hsmall hι w hw
  · exact fun h ↦ invReducedLinearizedOp_reducedLinearizedOp hρ hs hτ lam mu α p ε hω hdio hlam
      hmu hp hδ hδ1 hδ4 hε u hu hsmall hι h

end ReducedInvertibility

end Papers.arxiv_2401_02628
