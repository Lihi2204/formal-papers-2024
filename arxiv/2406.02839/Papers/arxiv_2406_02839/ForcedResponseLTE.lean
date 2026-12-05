

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02839.ModalForced
public import Papers.arxiv_2406_02839.TruncationError

/-!
# Local Truncation Errors of IMEX-BDF$k$-SAV Schemes for Modal Forced Responses

Asymptotic local truncation error (LTE) bounds of order $O(\Delta t^{k+1})$ for all $k \ge 1$,
exact leading-order $O(\Delta t^{k+2})$ expansions in both division-free initial-state form and
velocity-to-displacement ratio ($\kappa = v_0 / (\omega_0 u_0)$) form for $1 \le k \le 5$, and
asymptotic refutation of the $k = 5$ displacement forcing sign typo for Kwon and Prakash (2024),
*Scalar auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
for nonlinear structural dynamics* (`ch-4thObjective-2SAV.tex`,
Section 2.5 lines 467--470, and
`ap-4thObjective-Appendix_LTE_forced.tex`, Appendix A lines 1--98).

## Main declarations

* **Forced modal SDOF IMEX-BDF$k$-SAV local truncation errors at $t = 0$**:
  `Papers.arxiv_2406_02839.modalForcedDispLTE`, `Papers.arxiv_2406_02839.modalForcedVelLTE`.
* **General $O(\Delta t^{k+1})$ order bounds for all $k \ge 1$**:
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE`.
* **Division-free leading-order $O(\Delta t^{k+2})$ asymptotics for $1 \le k \le 5$**:
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_one_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_one_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_two_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_two_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_three_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_three_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_four_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_four_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_five_sub_lead`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_five_sub_lead`.
* **Velocity-ratio ($\kappa = v_0 / (\omega_0 u_0)$) leading-order $O(\Delta t^{k+2})$ asymptotics
  for $1 \le k \le 5$**:
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_one_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_one_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_two_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_two_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_three_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_three_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_four_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_four_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedDispLTE_five_velRatio`,
  `Papers.arxiv_2406_02839.isBigO_modalForcedVelLTE_five_velRatio`.
* **Asymptotic disproofs of the $k = 5$ displacement forcing sign typo**:
  `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper`,
  `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper_velRatio`,
  `Papers.arxiv_2406_02839.not_isBigO_modalForcedDispLTE_five_paper_example`.

## Source correspondence

* `ch-4thObjective-2SAV.tex` (lines 467--470) and
  `ap-4thObjective-Appendix_LTE_forced.tex`
  (`\label{ap:4thLTEforced}`, lines 1--98):
  - Forced modal SDOF displacement and velocity LTEs (lines 1--2):
    `modalForcedDispLTE`, `modalForcedDispLTE_def`, `modalForcedVelLTE`, `modalForcedVelLTE_def`,
    `isBigO_modalForcedDispLTE`, `isBigO_modalForcedVelLTE`.
  - Item i), $k = 1$ (lines 4--20):
    `isBigO_modalForcedDispLTE_one_sub_lead`, `isBigO_modalForcedVelLTE_one_sub_lead`,
    `isBigO_modalForcedDispLTE_one_velRatio`, `isBigO_modalForcedVelLTE_one_velRatio`.
  - Item ii), $k = 2$ (lines 22--39):
    `isBigO_modalForcedDispLTE_two_sub_lead`, `isBigO_modalForcedVelLTE_two_sub_lead`,
    `isBigO_modalForcedDispLTE_two_velRatio`, `isBigO_modalForcedVelLTE_two_velRatio`.
  - Item iii), $k = 3$ (lines 41--58):
    `isBigO_modalForcedDispLTE_three_sub_lead`, `isBigO_modalForcedVelLTE_three_sub_lead`,
    `isBigO_modalForcedDispLTE_three_velRatio`, `isBigO_modalForcedVelLTE_three_velRatio`.
  - Item iv), $k = 4$ (lines 60--78):
    `isBigO_modalForcedDispLTE_four_sub_lead`, `isBigO_modalForcedVelLTE_four_sub_lead`,
    `isBigO_modalForcedDispLTE_four_velRatio`, `isBigO_modalForcedVelLTE_four_velRatio`.
  - Item v), $k = 5$ (lines 80--98):
    `isBigO_modalForcedDispLTE_five_sub_lead`, `isBigO_modalForcedVelLTE_five_sub_lead`,
    `isBigO_modalForcedDispLTE_five_velRatio`, `isBigO_modalForcedVelLTE_five_velRatio`,
    `not_isBigO_modalForcedDispLTE_five_paper`,
    `not_isBigO_modalForcedDispLTE_five_paper_velRatio`,
    `not_isBigO_modalForcedDispLTE_five_paper_example`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

/-! ### 1. Forced Modal SDOF Local Truncation Error Definitions and General Order Bounds -/

/-- IMEX-BDF`k`-SAV displacement local truncation error `τ_u` at `t = 0` for the sinusoidally
forced underdamped modal SDOF oscillator with initial displacement `u0`, initial velocity `v0`, and
SAV constant `ψ`. -/
noncomputable def modalForcedDispLTE (ζ ω0 p0 ωf u0 v0 ψ : ℝ) (k : ℕ) (Δt : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  imexBdfSavDispLTE modalMass (modalDamping ζ ω0) (modalStiffness ω0)
    (modalSinForce p0 ωf) (modalForcedDispVec ζ ω0 p0 ωf u0 v0)
    (modalForcedVelVec ζ ω0 p0 ωf u0 v0) ψ k 0 Δt

/-- Definitional unfolding of `modalForcedDispLTE`. -/
lemma modalForcedDispLTE_def (ζ ω0 p0 ωf u0 v0 ψ : ℝ) (k : ℕ) (Δt : ℝ) :
    modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ k Δt =
      imexBdfSavDispLTE modalMass (modalDamping ζ ω0) (modalStiffness ω0)
        (modalSinForce p0 ωf) (modalForcedDispVec ζ ω0 p0 ωf u0 v0)
        (modalForcedVelVec ζ ω0 p0 ωf u0 v0) ψ k 0 Δt := rfl

/-- IMEX-BDF`k`-SAV velocity local truncation error `τ_v` at `t = 0` for the sinusoidally forced
underdamped modal SDOF oscillator with initial displacement `u0`, initial velocity `v0`, and SAV
constant `ψ`. -/
noncomputable def modalForcedVelLTE (ζ ω0 p0 ωf u0 v0 ψ : ℝ) (k : ℕ) (Δt : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  imexBdfSavVelLTE modalMass (modalDamping ζ ω0) (modalStiffness ω0)
    (modalSinForce p0 ωf) (modalForcedDispVec ζ ω0 p0 ωf u0 v0)
    (modalForcedVelVec ζ ω0 p0 ωf u0 v0) ψ k 0 Δt

/-- Definitional unfolding of `modalForcedVelLTE`. -/
lemma modalForcedVelLTE_def (ζ ω0 p0 ωf u0 v0 ψ : ℝ) (k : ℕ) (Δt : ℝ) :
    modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ k Δt =
      imexBdfSavVelLTE modalMass (modalDamping ζ ω0) (modalStiffness ω0)
        (modalSinForce p0 ωf) (modalForcedDispVec ζ ω0 p0 ωf u0 v0)
        (modalForcedVelVec ζ ω0 p0 ωf u0 v0) ψ k 0 Δt := rfl

/-- Displacement local truncation error order bound `modalForcedDispLTE = O(Δt^{k+1})` as
`Δt → 0+` for every `k ≥ 1` on the sinusoidally forced underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedDispLTE {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) {k : ℕ} (hk : 1 ≤ k) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ k Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hζ : |ζ| < 1 := abs_lt.mpr ⟨by linarith, hζ1⟩
  exact isBigO_imexBdfSavDispLTE modalMass_posDef (modalDamping_posSemidef hζ0 hω0.le)
    (modalStiffness_posSemidef ω0) hψ hk (isStructuralSolution_modalForced hω0 hζ hres u0 v0)
    ((contDiff_modalForcedDispVec ζ ω0 p0 ωf u0 v0).of_le le_top) 0

/-- Velocity local truncation error order bound `modalForcedVelLTE = O(Δt^{k+1})` as `Δt → 0+`
for every `k ≥ 1` on the sinusoidally forced underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) {k : ℕ} (hk : 1 ≤ k) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ k Δt)
      (fun Δt ↦ Δt ^ (k + 1)) := by
  have hζ : |ζ| < 1 := abs_lt.mpr ⟨by linarith, hζ1⟩
  exact isBigO_imexBdfSavVelLTE modalMass_posDef (modalDamping_posSemidef hζ0 hω0.le)
    (modalStiffness_posSemidef ω0) hψ hk (isStructuralSolution_modalForced hω0 hζ hres u0 v0)
    ((contDiff_modalForcedDispVec ζ ω0 p0 ωf u0 v0).of_le le_top) 0

/-! ### 2. Division-Free Leading-Order Asymptotics ($1 \le k \le 5$) -/

private lemma smul_single_fin_one_comm (a b : ℝ) :
    a • EuclideanSpace.single (0 : Fin 1) b = EuclideanSpace.single (0 : Fin 1) (b * a) := by
  ext i
  fin_cases i
  simp [mul_comm]

private lemma isBigO_modalForcedDispLTE_sub_lead_of_eq {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k) {u0 v0 lead : ℝ}
    (hlead :
      (1 / (((k + 1 : ℕ) : ℝ) * (harmonic k : ℝ))) •
          iteratedDeriv (k + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
        EuclideanSpace.single 0 lead) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ k Δt -
          EuclideanSpace.single 0 (lead * Δt ^ (k + 1)))
      (fun Δt ↦ Δt ^ (k + 2)) := by
  have hζ : |ζ| < 1 := abs_lt.mpr ⟨by linarith, hζ1⟩
  have hgen := isBigO_imexBdfSavDispLTE_sub_lead modalMass_posDef
    (modalDamping_posSemidef hζ0 hω0.le) (modalStiffness_posSemidef ω0) hψ hk
    (isStructuralSolution_modalForced hω0 hζ hres u0 v0)
    ((contDiff_modalForcedDispVec ζ ω0 p0 ωf u0 v0).of_le le_top) 0
  refine hgen.congr_left fun Δt ↦ ?_
  rw [modalForcedDispLTE_def]
  congr 1
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
  rw [div_eq_mul_one_div, mul_smul, ← hcast, hlead, smul_single_fin_one_comm]

private lemma isBigO_modalForcedVelLTE_sub_lead_of_eq {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ)
    {k : ℕ} (hk : 1 ≤ k) {u0 v0 lead : ℝ}
    (hlead :
      (1 / (((k + 1 : ℕ) : ℝ) * (harmonic k : ℝ))) •
          iteratedDeriv (k + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
        EuclideanSpace.single 0 lead) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ k Δt -
          EuclideanSpace.single 0 (lead * Δt ^ (k + 1)))
      (fun Δt ↦ Δt ^ (k + 2)) := by
  have hζ : |ζ| < 1 := abs_lt.mpr ⟨by linarith, hζ1⟩
  have hgen := isBigO_imexBdfSavVelLTE_sub_lead modalMass_posDef
    (modalDamping_posSemidef hζ0 hω0.le) (modalStiffness_posSemidef ω0) hψ hk
    (isStructuralSolution_modalForced hω0 hζ hres u0 v0)
    ((contDiff_modalForcedDispVec ζ ω0 p0 ωf u0 v0).of_le le_top) 0
  refine hgen.congr_left fun Δt ↦ ?_
  rw [modalForcedVelLTE_def]
  congr 1
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
  rw [div_eq_mul_one_div, mul_smul, ← hcast, hlead, smul_single_fin_one_comm]

/-- Division-free `k = 1` displacement LTE expansion up to `O(Δt^3)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedDispLTE_one_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 1 Δt -
          EuclideanSpace.single 0 (modalDispLeadOne ζ ω0 u0 v0 * Δt ^ 2))
      (fun Δt ↦ Δt ^ 3) :=
  isBigO_modalForcedDispLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_dispLead_one hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 1` velocity LTE expansion up to `O(Δt^3)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE_one_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 1 Δt -
          EuclideanSpace.single 0 (modalVelLeadOne ζ ω0 p0 ωf u0 v0 * Δt ^ 2))
      (fun Δt ↦ Δt ^ 3) :=
  isBigO_modalForcedVelLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_velLead_one hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 2` displacement LTE expansion up to `O(Δt^4)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedDispLTE_two_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 2 Δt -
          EuclideanSpace.single 0 (modalDispLeadTwo ζ ω0 p0 ωf u0 v0 * Δt ^ 3))
      (fun Δt ↦ Δt ^ 4) :=
  isBigO_modalForcedDispLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_dispLead_two hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 2` velocity LTE expansion up to `O(Δt^4)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE_two_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 2 Δt -
          EuclideanSpace.single 0 (modalVelLeadTwo ζ ω0 p0 ωf u0 v0 * Δt ^ 3))
      (fun Δt ↦ Δt ^ 4) :=
  isBigO_modalForcedVelLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_velLead_two hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 3` displacement LTE expansion up to `O(Δt^5)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedDispLTE_three_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 3 Δt -
          EuclideanSpace.single 0 (modalDispLeadThree ζ ω0 p0 ωf u0 v0 * Δt ^ 4))
      (fun Δt ↦ Δt ^ 5) :=
  isBigO_modalForcedDispLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_dispLead_three hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 3` velocity LTE expansion up to `O(Δt^5)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE_three_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 3 Δt -
          EuclideanSpace.single 0 (modalVelLeadThree ζ ω0 p0 ωf u0 v0 * Δt ^ 4))
      (fun Δt ↦ Δt ^ 5) :=
  isBigO_modalForcedVelLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_velLead_three hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 4` displacement LTE expansion up to `O(Δt^6)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedDispLTE_four_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 4 Δt -
          EuclideanSpace.single 0 (modalDispLeadFour ζ ω0 p0 ωf u0 v0 * Δt ^ 5))
      (fun Δt ↦ Δt ^ 6) :=
  isBigO_modalForcedDispLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_dispLead_four hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 4` velocity LTE expansion up to `O(Δt^6)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE_four_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 4 Δt -
          EuclideanSpace.single 0 (modalVelLeadFour ζ ω0 p0 ωf u0 v0 * Δt ^ 5))
      (fun Δt ↦ Δt ^ 6) :=
  isBigO_modalForcedVelLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_velLead_four hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Sign-repaired division-free `k = 5` displacement LTE expansion up to `O(Δt^7)` as `Δt → 0+`
for the forced underdamped modal SDOF oscillator, with positive forcing bracket
`+2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)`. -/
theorem isBigO_modalForcedDispLTE_five_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0 (modalDispLeadFive ζ ω0 p0 ωf u0 v0 * Δt ^ 6))
      (fun Δt ↦ Δt ^ 7) :=
  isBigO_modalForcedDispLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_dispLead_five hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-- Division-free `k = 5` velocity LTE expansion up to `O(Δt^7)` as `Δt → 0+` for the forced
underdamped modal SDOF oscillator. -/
theorem isBigO_modalForcedVelLTE_five_sub_lead {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0 (modalVelLeadFive ζ ω0 p0 ωf u0 v0 * Δt ^ 6))
      (fun Δt ↦ Δt ^ 7) :=
  isBigO_modalForcedVelLTE_sub_lead_of_eq hω0 hζ0 hζ1 hres hψ (by decide)
    (modalForcedDispVec_velLead_five hω0 (abs_lt.mpr ⟨by linarith, hζ1⟩) hres u0 v0)

/-! ### 3. Velocity-Ratio ($\kappa = v_0 / (\omega_0 u_0)$) Leading-Order Asymptotics -/

private lemma isBigO_sub_single_congr {f : ℝ → EuclideanSpace ℝ (Fin 1)} {g₁ g₂ : ℝ → ℝ} {m : ℕ}
    (h : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ f Δt - EuclideanSpace.single 0 (g₁ Δt)) (fun Δt ↦ Δt ^ m))
    (heq : ∀ Δt, g₁ Δt = g₂ Δt) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦ f Δt - EuclideanSpace.single 0 (g₂ Δt)) (fun Δt ↦ Δt ^ m) :=
  h.congr_left fun Δt ↦ by rw [heq Δt]

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 1` displacement LTE expansion up to
`O(Δt^3)` as `Δt → 0+` when `u0 ≠ 0`. -/
theorem isBigO_modalForcedDispLTE_one_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 1 Δt -
          EuclideanSpace.single 0
            (-(ω0 ^ 2 * Δt ^ 2 / 2) * (u0 * (1 + 2 * ζ * modalVelRatio ω0 u0 v0))))
      (fun Δt ↦ Δt ^ 3) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedDispLTE_one_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalDispLeadOne_eq_velRatio ζ hω0.ne' hu0 v0]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 1` velocity LTE expansion up to `O(Δt^3)`
as `Δt → 0+` when `u0 ≠ 0` and `v0 ≠ 0`. -/
theorem isBigO_modalForcedVelLTE_one_velRatio {ζ ω0 p0 ωf u0 v0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) {ψ : ℝ}
    (hψ : 0 < ψ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 1 Δt -
          EuclideanSpace.single 0
            (-(ω0 ^ 2 * Δt ^ 2 / 2) *
                (v0 * (1 - 4 * ζ ^ 2 - 2 * ζ / modalVelRatio ω0 u0 v0)) +
              p0 * ωf * Δt ^ 2 / 2))
      (fun Δt ↦ Δt ^ 3) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedVelLTE_one_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalVelLeadOne_eq_velRatio ζ hω0.ne' hu0 hv0 p0 ωf]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 2` displacement LTE expansion up to
`O(Δt^4)` as `Δt → 0+` when `u0 ≠ 0`. -/
theorem isBigO_modalForcedDispLTE_two_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 2 Δt -
          EuclideanSpace.single 0
            (-(2 * ω0 ^ 3 * Δt ^ 3 / 9) *
                (u0 * (-2 * ζ + (1 - 4 * ζ ^ 2) * modalVelRatio ω0 u0 v0)) +
              2 * p0 * ωf * Δt ^ 3 / 9))
      (fun Δt ↦ Δt ^ 4) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedDispLTE_two_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalDispLeadTwo_eq_velRatio ζ hω0.ne' hu0 p0 ωf v0]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 2` velocity LTE expansion up to `O(Δt^4)`
as `Δt → 0+` when `u0 ≠ 0` and `v0 ≠ 0`. -/
theorem isBigO_modalForcedVelLTE_two_velRatio {ζ ω0 p0 ωf u0 v0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) {ψ : ℝ}
    (hψ : 0 < ψ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 2 Δt -
          EuclideanSpace.single 0
            (-(2 * ω0 ^ 3 * Δt ^ 3 / 9) *
                (v0 * (-4 * ζ * (1 - 2 * ζ ^ 2) - (1 - 4 * ζ ^ 2) / modalVelRatio ω0 u0 v0)) +
              (2 * p0 * ωf * Δt ^ 3 / 9) * (-2 * ω0 * ζ)))
      (fun Δt ↦ Δt ^ 4) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedVelLTE_two_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalVelLeadTwo_eq_velRatio ζ hω0.ne' hu0 hv0 p0 ωf]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 3` displacement LTE expansion up to
`O(Δt^5)` as `Δt → 0+` when `u0 ≠ 0`. -/
theorem isBigO_modalForcedDispLTE_three_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 3 Δt -
          EuclideanSpace.single 0
            ((3 * ω0 ^ 4 * Δt ^ 4 / 22) *
                (u0 * (1 - 4 * ζ ^ 2 + 4 * ζ * (1 - 2 * ζ ^ 2) * modalVelRatio ω0 u0 v0)) -
              (3 * p0 * ωf * Δt ^ 4 / 22) * (2 * ω0 * ζ)))
      (fun Δt ↦ Δt ^ 5) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedDispLTE_three_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalDispLeadThree_eq_velRatio ζ hω0.ne' hu0 p0 ωf v0]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 3` velocity LTE expansion up to `O(Δt^5)`
as `Δt → 0+` when `u0 ≠ 0` and `v0 ≠ 0`. -/
theorem isBigO_modalForcedVelLTE_three_velRatio {ζ ω0 p0 ωf u0 v0 : ℝ} (hω0 : 0 < ω0)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    {ψ : ℝ} (hψ : 0 < ψ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 3 Δt -
          EuclideanSpace.single 0
            ((3 * ω0 ^ 4 * Δt ^ 4 / 22) *
                (v0 *
                  (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 -
                    4 * ζ * (1 - 2 * ζ ^ 2) / modalVelRatio ω0 u0 v0)) -
              (3 * p0 * ωf * Δt ^ 4 / 22) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2)))
      (fun Δt ↦ Δt ^ 5) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedVelLTE_three_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalVelLeadThree_eq_velRatio ζ hω0.ne' hu0 hv0 p0 ωf]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 4` displacement LTE expansion up to
`O(Δt^6)` as `Δt → 0+` when `u0 ≠ 0`. -/
theorem isBigO_modalForcedDispLTE_four_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 4 Δt -
          EuclideanSpace.single 0
            ((12 * ω0 ^ 5 * Δt ^ 5 / 125) *
                (u0 *
                  (-4 * ζ * (1 - 2 * ζ ^ 2) +
                    (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) -
              (12 * p0 * ωf * Δt ^ 5 / 125) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2)))
      (fun Δt ↦ Δt ^ 6) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedDispLTE_four_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalDispLeadFour_eq_velRatio ζ hω0.ne' hu0 p0 ωf v0]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 4` velocity LTE expansion up to `O(Δt^6)`
as `Δt → 0+` when `u0 ≠ 0` and `v0 ≠ 0`. -/
theorem isBigO_modalForcedVelLTE_four_velRatio {ζ ω0 p0 ωf u0 v0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) {ψ : ℝ}
    (hψ : 0 < ψ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 4 Δt -
          EuclideanSpace.single 0
            ((12 * ω0 ^ 5 * Δt ^ 5 / 125) *
                (v0 *
                  (-2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) -
                    (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) / modalVelRatio ω0 u0 v0)) -
              (12 * p0 * ωf * Δt ^ 5 / 125) *
                (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))))
      (fun Δt ↦ Δt ^ 6) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedVelLTE_four_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalVelLeadFour_eq_velRatio ζ hω0.ne' hu0 hv0 p0 ωf]; ring

/-- Sign-repaired velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 5` displacement LTE expansion
up to `O(Δt^7)` as `Δt → 0+` when `u0 ≠ 0`, with positive forcing bracket
`+2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)`. -/
theorem isBigO_modalForcedDispLTE_five_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0
            (-(10 * ω0 ^ 6 * Δt ^ 6 / 137) *
                (u0 *
                  (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 +
                    2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) +
              (10 * p0 * ωf * Δt ^ 6 / 137) *
                (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))))
      (fun Δt ↦ Δt ^ 7) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedDispLTE_five_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalDispLeadFive_eq_velRatio ζ hω0.ne' hu0 p0 ωf v0]; ring

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) `k = 5` velocity LTE expansion up to `O(Δt^7)`
as `Δt → 0+` when `u0 ≠ 0` and `v0 ≠ 0`. -/
theorem isBigO_modalForcedVelLTE_five_velRatio {ζ ω0 p0 ωf u0 v0 : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ < 1) (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) {ψ : ℝ}
    (hψ : 0 < ψ) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedVelLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0
            (-(10 * ω0 ^ 6 * Δt ^ 6 / 137) *
                (v0 *
                  (1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6 -
                    2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) / modalVelRatio ω0 u0 v0)) +
              (10 * p0 * ωf * Δt ^ 6 / 137) *
                (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) +
                  ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4)))
      (fun Δt ↦ Δt ^ 7) := by
  refine isBigO_sub_single_congr
    (isBigO_modalForcedVelLTE_five_sub_lead hω0 hζ0 hζ1 hres hψ u0 v0) fun Δt ↦ ?_
  rw [modalVelLeadFive_eq_velRatio ζ hω0.ne' hu0 hv0 p0 ωf]; ring

/-! ### 4. Asymptotic Disproofs of the $k = 5$ Displacement Forcing Sign Typo -/

private lemma not_isBigO_single_mul_pow_succ {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (c * Δt ^ n))
      (fun Δt ↦ Δt ^ (n + 1)) := by
  intro hO
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨B, hB_ev⟩ := hO
  rw [eventually_nhdsWithin_iff] at hB_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hB_ev
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let r : ℝ := min (δ / 2) (|c| / (2 * B'))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos hc_abs (mul_pos two_pos hB'_pos))
  have hr_lt_δ : dist r 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hineq := hδ hr_lt_δ hr_pos
  have hcoord : |c * r ^ n| ≤ ‖EuclideanSpace.single (0 : Fin 1) (c * r ^ n)‖ := by
    simp [Real.norm_eq_abs]
  have hbound : |c| * r ^ n ≤ B * r ^ (n + 1) := by
    have h1 := hcoord.trans hineq
    rwa [abs_mul, abs_of_pos (pow_pos hr_pos n), Real.norm_eq_abs,
      abs_of_pos (pow_pos hr_pos (n + 1))] at h1
  have hr_le : r ≤ |c| / (2 * B') := min_le_right _ _
  have hB_le : B ≤ B' := le_max_left B 1
  have hupper : B * r ^ (n + 1) ≤ (|c| / 2) * r ^ n := by
    calc
      B * r ^ (n + 1) ≤ B' * r ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hB_le (pow_nonneg hr_pos.le (n + 1))
      _ = (B' * r) * r ^ n := by rw [pow_succ]; ring
      _ ≤ (B' * (|c| / (2 * B'))) * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hB'_pos.le)
          (pow_nonneg hr_pos.le n)
      _ = (|c| / 2) * r ^ n := by field_simp [hB'_pos.ne']
  have hcancel := le_of_mul_le_mul_right (hbound.trans hupper) (pow_pos hr_pos n)
  linarith

/-- General asymptotic disproof for candidate `k = 5` displacement LTE coefficient
`modalDispLeadFivePaper`: for all strictly damped underdamped forced parameters (`0 < ω0`,
`0 < ζ < 1`, `p0 ≠ 0`, `ωf ≠ 0`, `2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2 ≠ 0`, `0 < ψ`), the
remainder after subtracting `modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 * Δt ^ 6` is not `O(Δt^7)` as
`Δt → 0+`. -/
theorem not_isBigO_modalForcedDispLTE_five_paper {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) (hp0 : p0 ≠ 0) (hωf : ωf ≠ 0)
    (hsum : 2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ) (u0 v0 : ℝ) :
    ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0 (modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 * Δt ^ 6))
      (fun Δt ↦ Δt ^ 7) := by
  intro hpaper
  have htrue := isBigO_modalForcedDispLTE_five_sub_lead (p0 := p0) (ωf := ωf) hω0 hζ0.le hζ1
    (Or.inl hζ0.ne') hψ u0 v0
  have hdiff : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        EuclideanSpace.single (0 : Fin 1)
          ((modalDispLeadFive ζ ω0 p0 ωf u0 v0 - modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0) *
            Δt ^ 6))
      (fun Δt ↦ Δt ^ 7) := by
    refine (hpaper.sub htrue).congr_left fun Δt ↦ ?_
    ext i
    rw [Subsingleton.elim i 0]
    simp only [PiLp.sub_apply, PiLp.single_eq_same]
    ring
  have hne : modalDispLeadFive ζ ω0 p0 ωf u0 v0 - modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 ≠ 0 :=
    sub_ne_zero.mpr
      (modalDispLeadFivePaper_ne_modalDispLeadFive hp0 hωf hω0 hζ0.ne' hsum u0 v0).symm
  exact not_isBigO_single_mul_pow_succ hne 6 hdiff

/-- Velocity-ratio (`κ = modalVelRatio ω0 u0 v0`) asymptotic disproof of the `k = 5` candidate
displacement LTE expression with negated forcing bracket
`-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)` when `u0 ≠ 0`. -/
theorem not_isBigO_modalForcedDispLTE_five_paper_velRatio {ζ ω0 p0 ωf u0 : ℝ} (hω0 : 0 < ω0)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hp0 : p0 ≠ 0) (hωf : ωf ≠ 0)
    (hsum : 2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2 ≠ 0) (hu0 : u0 ≠ 0) {ψ : ℝ} (hψ : 0 < ψ)
    (v0 : ℝ) :
    ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE ζ ω0 p0 ωf u0 v0 ψ 5 Δt -
          EuclideanSpace.single 0
            (-(10 * ω0 ^ 6 * Δt ^ 6 / 137) *
                (u0 *
                  (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 +
                    2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) +
              (10 * p0 * ωf * Δt ^ 6 / 137) *
                (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))))
      (fun Δt ↦ Δt ^ 7) := by
  intro hpaper
  refine not_isBigO_modalForcedDispLTE_five_paper hω0 hζ0 hζ1 hp0 hωf hsum hψ u0 v0 ?_
  refine isBigO_sub_single_congr hpaper fun Δt ↦ ?_
  rw [modalDispLeadFivePaper_eq_velRatio ζ hω0.ne' hu0 p0 ωf v0]; ring

/-- Concrete parameterless disproof at `(ζ, ω0, p0, ωf, u0, v0, ψ) = (1 / 2, 1, 1, 1, 1, 1, 1)`
(where `0 < ω0`, `0 < ζ < 1`, `0 < ψ`, `u0 ≠ 0`, `v0 ≠ 0`, and `modalVelRatio 1 1 1 = 1 ≠ 0` all
hold simultaneously) refuting the `k = 5` candidate velocity-ratio displacement LTE expression with
negated forcing bracket. -/
theorem not_isBigO_modalForcedDispLTE_five_paper_example :
    ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun Δt ↦
        modalForcedDispLTE (1 / 2) 1 1 1 1 1 1 5 Δt -
          EuclideanSpace.single 0
            (-(10 * (1 : ℝ) ^ 6 * Δt ^ 6 / 137) *
                ((1 : ℝ) *
                  (1 - 12 * (1 / 2 : ℝ) ^ 2 + 16 * (1 / 2 : ℝ) ^ 4 +
                    2 * (1 / 2 : ℝ) *
                      (3 - 16 * (1 / 2 : ℝ) ^ 2 + 16 * (1 / 2 : ℝ) ^ 4) *
                      modalVelRatio 1 1 1)) +
              (10 * (1 : ℝ) * (1 : ℝ) * Δt ^ 6 / 137) *
                (-2 * (1 : ℝ) * (1 / 2 : ℝ) *
                  (2 * (1 : ℝ) ^ 2 * (1 - 2 * (1 / 2 : ℝ) ^ 2) + (1 : ℝ) ^ 2))))
      (fun Δt ↦ Δt ^ 7) :=
  not_isBigO_modalForcedDispLTE_five_paper_velRatio zero_lt_one (by norm_num) (by norm_num)
    one_ne_zero one_ne_zero (by norm_num) one_ne_zero zero_lt_one 1

end Papers.arxiv_2406_02839
