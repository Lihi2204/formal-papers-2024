module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandan Maiti, Bhargava Rama Chilukuri, "An
   areal continuum model for mixed traffic", arXiv:2408.02353, https://arxiv.org/abs/2408.02353v1,
   DOI: https://doi.org/10.1016/j.physa.2026.131465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.ShockEntropy
public import PaperLib.Analysis.PDE.CharacteristicTransport
public import Papers.arxiv_2408_02353.ContinuumVariables
public import Papers.arxiv_2408_02353.FundamentalDiagrams

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Shock-Wave Speed, Entropy Admissibility, and Method of Characteristics for Areal Mixed Traffic

This module formalizes Section 4.1 (shock-wave speed, characteristic wave speed, and radius-vector
areal speed) and Section 4.2 (quasilinear conservation PDE and method-of-characteristics analytical
solutions) of Nandan Maiti and Bhargava Rama Chilukuri, *An areal continuum model for mixed
traffic* (`arXiv:2408.02353v1`).

## Main declarations

* Section 4.1 — Control-volume and distributional shock-wave theory:
  `shock_box_balance_iff_secant_slope`, `areal_secant_eq_rankineHugoniotSpeed`,
  `shock_box_balance_iff_rankineHugoniotSpeed`, `areal_travelingShock_isWeakSolution_iff`,
  `satisfiesOleinikChordCondition_of_concaveOn`,
  `areal_travelingShock_kruzkovEntropy_of_concaveOn`.
* Section 4.1 — Smulders shock admissibility and explicit shock-speed formulas:
  `smuldersPhysicalFlow`, `continuous_smuldersPhysicalFlow`,
  `areal_travelingShock_kruzkovEntropy_smulders`,
  `not_satisfiesOleinikChordCondition_smulders_expansive`,
  `not_satisfiesKruzkovEntropyOn_smulders_expansive`,
  `rankineHugoniotSpeed_smuldersFlow_congested`,
  `rankineHugoniotSpeed_smuldersFlow_freeFlow`, `isStrictLaxShock_smuldersFlow_freeFlow`,
  `rankineHugoniotSpeed_neg_of_lt_of_flow_lt`, `rankineHugoniotSpeed_smuldersFlow_neg_of_jam`.
* Section 4.1 — Smulders characteristic wave speed and radius-vector slope:
  `smuldersWaveSpeed`, `hasDerivAt_smuldersFlow_freeFlow`,
  `hasDerivWithinAt_smuldersFlow_Icc`, `derivWithin_smuldersFlow_Icc`,
  `hasDerivAt_smuldersFlow_congested`, `differentiableAt_smuldersFlow_kCrit_iff`,
  `arealSpeed_smuldersFlow`.
* Section 4.2 — Quasilinear transport PDE, straight characteristics, rarefaction fan, and Chennai
  benchmark: `isClassicalArealContinuumSolution_iff_quasilinear`,
  `areal_const_along_straight_characteristic`, `smuldersRarefactionCone`,
  `smuldersRarefactionFan`, `smuldersRarefactionFan_mem_Ioo`,
  `smuldersWaveSpeed_smuldersRarefactionFan`, `smuldersRarefactionFan_classical_pde`,
  `isClassicalArealContinuumSolution_smuldersRarefactionFan`,
  `areal_const_along_straight_characteristic_chennai_smulders`, `chennai_moc_shocks`.

## Source correspondence

* Staged source: `arXiv:2408.02353v1` (`cas-refs.tex`, lines 505–589).
* Section 4.1, `\eqref{eq:shock}` (lines 506–520): `shock_box_balance_iff_secant_slope`,
  `areal_secant_eq_rankineHugoniotSpeed`, `shock_box_balance_iff_rankineHugoniotSpeed`,
  `areal_travelingShock_isWeakSolution_iff`, `satisfiesOleinikChordCondition_of_concaveOn`,
  `areal_travelingShock_kruzkovEntropy_of_concaveOn`, `smuldersPhysicalFlow`,
  `areal_travelingShock_kruzkovEntropy_smulders`,
  `not_satisfiesKruzkovEntropyOn_smulders_expansive`,
  `rankineHugoniotSpeed_smuldersFlow_congested`,
  `rankineHugoniotSpeed_smuldersFlow_freeFlow`, `isStrictLaxShock_smuldersFlow_freeFlow`,
  `rankineHugoniotSpeed_smuldersFlow_neg_of_jam`.
* Section 4.1, `\eqref{eq:wave-eqn}` and radius-vector prose (lines 523–539):
  `smuldersWaveSpeed`, `hasDerivAt_smuldersFlow_freeFlow`,
  `hasDerivWithinAt_smuldersFlow_Icc`, `derivWithin_smuldersFlow_Icc`,
  `hasDerivAt_smuldersFlow_congested`, `differentiableAt_smuldersFlow_kCrit_iff`,
  `arealSpeed_smuldersFlow`.
* Section 4.2, `\eqref{eq:analy2}`, `\eqref{eq:wave}`, and method-of-characteristics transitions
  (lines 540–589): `isClassicalArealContinuumSolution_iff_quasilinear`,
  `areal_const_along_straight_characteristic`, `smuldersRarefactionCone`,
  `smuldersRarefactionFan`, `smuldersRarefactionFan_mem_Ioo`,
  `smuldersWaveSpeed_smuldersRarefactionFan`, `smuldersRarefactionFan_classical_pde`,
  `isClassicalArealContinuumSolution_smuldersRarefactionFan`,
  `areal_const_along_straight_characteristic_chennai_smulders`, `chennai_moc_shocks`.

## Formalization Notes

* Formalization note on `\eqref{eq:wave-eqn}` at critical density $k_a = k_{a,\mathrm{cr}}$:
  `\eqref{eq:wave-eqn}` writes $\partial q_a / \partial k_a = v_f - 2 k_a (v_f - v_{\mathrm{cr}}) /
  k_{a,\mathrm{cr}}$ for $k_a \le k_{a,\mathrm{cr}}$ and $-\omega_a$ otherwise. On
  $[0, k_{a,\mathrm{cr}}]$, this expression is the interval derivative
  (`hasDerivWithinAt_smuldersFlow_Icc`), taking left-hand value $2 v_{\mathrm{cr}} - v_f$ at
  $k_{a,\mathrm{cr}}$, whereas the right-hand congested derivative is $-\omega_a$; two-sided
  differentiability at $k_{a,\mathrm{cr}}$ holds iff $2 v_{\mathrm{cr}} - v_f = -\omega_a$
  (`differentiableAt_smuldersFlow_kCrit_iff`).
-/

public section

noncomputable section

namespace ArealContinuumTraffic

open Set Filter Topology

/-! ### Section 4.1: Control-Volume Shock Balance and Distributional Weak Shocks -/

/-- Control-volume vehicle-area conservation across a moving interface: for nonzero duration
`dt ≠ 0`, nonzero road width `w ≠ 0`, and distinct upstream/downstream areal densities
`kAx ≠ kAy`, total area entering equals total area leaving if and only if the interface
propagation velocity `-(dx / dt)` equals the secant slope `(qAx - qAy) / (kAx - kAy)`. -/
theorem shock_box_balance_iff_secant_slope {kAx qAx kAy qAy dx dt w : ℝ}
    (hdt : dt ≠ 0) (hw : w ≠ 0) (hk : kAx ≠ kAy) :
    kAx * dx * w + qAx * dt * w = kAy * dx * w + qAy * dt * w ↔
      -(dx / dt) = (qAx - qAy) / (kAx - kAy) := by
  have hk_sub : kAx - kAy ≠ 0 := sub_ne_zero.mpr hk
  rw [← neg_div, div_eq_div_iff hdt hk_sub]
  constructor
  · intro h
    have hbox : (kAx * dx + qAx * dt) * w = (kAy * dx + qAy * dt) * w := by linarith
    have hlin := mul_right_cancel₀ hw hbox
    linarith
  · intro h
    have hbox : kAx * dx + qAx * dt = kAy * dx + qAy * dt := by linarith
    calc
      kAx * dx * w + qAx * dt * w = (kAx * dx + qAx * dt) * w := by ring
      _ = (kAy * dx + qAy * dt) * w := by rw [hbox]
      _ = kAy * dx * w + qAy * dt * w := by ring

/-- Under a constitutive areal flux law `qA : ℝ → ℝ`, the upstream–downstream secant slope
`(qA kAx - qA kAy) / (kAx - kAy)` coincides with `TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy`. -/
theorem areal_secant_eq_rankineHugoniotSpeed (qA : ℝ → ℝ) (kAx kAy : ℝ) :
    (qA kAx - qA kAy) / (kAx - kAy) = TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_comm, TauCeti.PDE.rankineHugoniotSpeed_apply]

/-- Constitutive control-volume shock balance: for `dt ≠ 0`, `w ≠ 0`, and `kAx ≠ kAy`,
vehicle-area balance across the box holds if and only if `-(dx / dt)` equals
`TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy`. -/
theorem shock_box_balance_iff_rankineHugoniotSpeed (qA : ℝ → ℝ) {kAx kAy dx dt w : ℝ}
    (hdt : dt ≠ 0) (hw : w ≠ 0) (hk : kAx ≠ kAy) :
    kAx * dx * w + qA kAx * dt * w = kAy * dx * w + qA kAy * dt * w ↔
      -(dx / dt) = TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy := by
  rw [shock_box_balance_iff_secant_slope hdt hw hk, areal_secant_eq_rankineHugoniotSpeed]

/-- Distributional shock-wave characterization: for any continuous constitutive areal flux
`qA : ℝ → ℝ`, distinct states `kAx ≠ kAy`, and candidate shock speed `s : ℝ`, the traveling jump
wave separating `kAx` and `kAy` at speed `s` is a distributional weak conservation solution on
`(0, ∞) × ℝ` if and only if `s = TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy`. -/
theorem areal_travelingShock_isWeakSolution_iff {qA : ℝ → ℝ} (hqA : Continuous qA)
    {kAx kAy : ℝ} (hk : kAx ≠ kAy) (s : ℝ) :
    MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (fun v ↦ MeasureTheory.euclid1Equiv (qA (MeasureTheory.euclid1Equiv.symm v)))
        (MeasureTheory.travelingStep s
          (MeasureTheory.euclid1Equiv kAx) (MeasureTheory.euclid1Equiv kAy)) ↔
      s = TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy := by
  have hF : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦
      MeasureTheory.euclid1Equiv (qA (MeasureTheory.euclid1Equiv.symm v)) :=
    MeasureTheory.euclid1Equiv.continuous.comp
      (hqA.comp MeasureTheory.euclid1Equiv.symm.continuous)
  rw [MeasureTheory.isWeakConservationSolutionOn_travelingStep_iff hF s
      (MeasureTheory.euclid1Equiv kAx) (MeasureTheory.euclid1Equiv kAy),
    MeasureTheory.satisfiesRankineHugoniot_iff]
  simp only [LinearIsometryEquiv.symm_apply_apply, ← map_sub, ← map_smul, smul_eq_mul,
    MeasureTheory.euclid1Equiv.injective.eq_iff]
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, eq_div_iff (sub_ne_zero.mpr hk.symm), eq_comm]

/-! ### Section 4.1: Kružkov Entropy Admissibility for Concave and Smulders Fluxes -/

/-- Oleinik's chord admissibility condition holds for any compressive jump `0 ≤ kAx < kAy ≤ kJam`
of a constitutive areal flux `qA` that is concave on `[0, kJam]`. -/
theorem satisfiesOleinikChordCondition_of_concaveOn {qA : ℝ → ℝ} {kJam kAx kAy : ℝ}
    (hq_conc : ConcaveOn ℝ (Set.Icc 0 kJam) qA)
    (hkx0 : 0 ≤ kAx) (hkxy : kAx < kAy) (hkyJ : kAy ≤ kJam) :
    MeasureTheory.SatisfiesOleinikChordCondition qA
      (TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy) kAx kAy := by
  rw [MeasureTheory.satisfiesOleinikChordCondition_iff, TauCeti.PDE.rankineHugoniotSpeed_apply]
  intro k hk
  rw [MeasureTheory.strictlyBetween_iff] at hk
  rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
  · have hx_mem : kAx ∈ Set.Icc 0 kJam := ⟨hkx0, hkxy.le.trans hkyJ⟩
    have hy_mem : kAy ∈ Set.Icc 0 kJam := ⟨hkx0.trans hkxy.le, hkyJ⟩
    have hsl := hq_conc.slope_anti_adjacent hx_mem hy_mem hk1 hk2
    have hd1 : 0 < k - kAx := sub_pos.mpr hk1
    have hd2 : 0 < kAy - k := sub_pos.mpr hk2
    have hd12 : 0 < kAy - kAx := sub_pos.mpr hkxy
    have hcross : (qA kAy - qA k) * (k - kAx) ≤ (qA k - qA kAx) * (kAy - k) :=
      (div_le_div_iff₀ hd2 hd1).mp hsl
    refine ⟨(div_le_div_iff₀ hd2 hd12).mpr ?_, ?_⟩
    · calc
        (qA kAy - qA k) * (kAy - kAx) =
            (qA kAy - qA k) * (kAy - k) + (qA kAy - qA k) * (k - kAx) := by ring
        _ ≤ (qA kAy - qA k) * (kAy - k) + (qA k - qA kAx) * (kAy - k) := by linarith
        _ = (qA kAy - qA kAx) * (kAy - k) := by ring
    · rw [show (qA kAx - qA k) / (kAx - k) = (qA k - qA kAx) / (k - kAx) by
        rw [show qA kAx - qA k = -(qA k - qA kAx) by ring,
          show kAx - k = -(k - kAx) by ring, neg_div_neg_eq]]
      refine (div_le_div_iff₀ hd12 hd1).mpr ?_
      calc
        (qA kAy - qA kAx) * (k - kAx) =
            (qA kAy - qA k) * (k - kAx) + (qA k - qA kAx) * (k - kAx) := by ring
        _ ≤ (qA k - qA kAx) * (kAy - k) + (qA k - qA kAx) * (k - kAx) := by linarith
        _ = (qA k - qA kAx) * (kAy - kAx) := by ring
  · linarith

/-- Kružkov entropy admissibility for concave fundamental diagrams: when `qA : ℝ → ℝ` is continuous
on `ℝ` and concave on `[0, kJam]`, every compressive jump `0 ≤ kAx < kAy ≤ kJam` moving at
`TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy` satisfies Kružkov's distributional scalar entropy
inequalities on `(0, ∞) × ℝ¹`. -/
theorem areal_travelingShock_kruzkovEntropy_of_concaveOn {qA : ℝ → ℝ} {kJam kAx kAy : ℝ}
    (hqA : Continuous qA) (hq_conc : ConcaveOn ℝ (Set.Icc 0 kJam) qA)
    (hkx0 : 0 ≤ kAx) (hkxy : kAx < kAy) (hkyJ : kAy ≤ kJam) :
    MeasureTheory.SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun s ↦ MeasureTheory.euclid1Equiv (qA s))
      (fun p ↦ MeasureTheory.travelingStep
        (TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy) kAx kAy
        (p.1, MeasureTheory.euclid1Equiv.symm p.2)) := by
  have hF : Continuous fun s ↦ MeasureTheory.euclid1Equiv (qA s) :=
    MeasureTheory.euclid1Equiv.continuous.comp hqA
  rw [MeasureTheory.satisfiesKruzkovEntropyOn_travelingStep_iff hF]
  have hproj : (fun s ↦ (MeasureTheory.euclid1Equiv (qA s)) 0) = qA :=
    funext fun s ↦ by
      rw [← MeasureTheory.euclid1Equiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hproj]
  refine ⟨?_, satisfiesOleinikChordCondition_of_concaveOn hq_conc hkx0 hkxy hkyJ⟩
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.rankineHugoniotSpeed_apply,
    smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hkxy.ne')]

/-- Globally continuous clamped physical extension of `smuldersFlow` to `ℝ`, agreeing identically
with `smuldersFlow` on the physical density interval `[0, kJam]` and vanishing outside `[0, kJam]`.
Note that raw `smuldersFlow` evaluates to `ωA * (kJam - kA)` for `kA < 0`, which jumps by
`ωA * kJam` at `kA = 0`; clamping to `[0, kJam]` yields a globally continuous scalar PDE flux on
`ℝ`. -/
def smuldersPhysicalFlow (vF vCr kCr kJam ωA kA : ℝ) : ℝ :=
  smuldersFlow vF vCr kCr kJam ωA (max 0 (min kJam kA))

theorem smuldersPhysicalFlow_def (vF vCr kCr kJam ωA kA : ℝ) :
    smuldersPhysicalFlow vF vCr kCr kJam ωA kA =
      smuldersFlow vF vCr kCr kJam ωA (max 0 (min kJam kA)) := by rfl

/-- On `[0, kJam]`, `smuldersPhysicalFlow` agrees identically with `smuldersFlow`. -/
theorem smuldersPhysicalFlow_of_mem_Icc {vF vCr kCr kJam ωA kA : ℝ}
    (hk : kA ∈ Set.Icc 0 kJam) :
    smuldersPhysicalFlow vF vCr kCr kJam ωA kA = smuldersFlow vF vCr kCr kJam ωA kA := by
  rw [smuldersPhysicalFlow_def, min_eq_right hk.2, max_eq_right hk.1]

@[simp, grind =] theorem smuldersPhysicalFlow_of_nonpos {vF vCr kCr kJam ωA kA : ℝ}
    (hkJam : 0 ≤ kJam) (hk : kA ≤ 0) :
    smuldersPhysicalFlow vF vCr kCr kJam ωA kA = 0 := by
  rw [smuldersPhysicalFlow_def, min_eq_right (hk.trans hkJam), max_eq_left hk, smuldersFlow_zero]

/-- Above jam density (`kJam ≤ kA`), `smuldersPhysicalFlow` vanishes (`0 ≤ kCr < kJam`). -/
theorem smuldersPhysicalFlow_of_kJam_le {vF vCr kCr kJam ωA kA : ℝ}
    (hkCr : 0 ≤ kCr) (hkJam : kCr < kJam) (hk : kJam ≤ kA) :
    smuldersPhysicalFlow vF vCr kCr kJam ωA kA = 0 := by
  rw [smuldersPhysicalFlow_def, min_eq_left hk, max_eq_right (hkCr.trans hkJam.le),
    smuldersFlow_kJam hkCr hkJam]

/-- Global continuity of `smuldersPhysicalFlow` on `ℝ` when `0 < kCr < kJam` and
`ωA = smuldersWaveSpeedParam vCr kCr kJam`. -/
theorem continuous_smuldersPhysicalFlow {vF vCr kCr kJam ωA : ℝ}
    (hkCr : 0 < kCr) (hkJam : kCr < kJam) (hωA : ωA = smuldersWaveSpeedParam vCr kCr kJam) :
    Continuous (smuldersPhysicalFlow vF vCr kCr kJam ωA) := by
  have hcontOn : ContinuousOn (smuldersFlow vF vCr kCr kJam ωA) (Set.Ici 0) :=
    (continuousOn_smuldersFlow_Ici_iff vF vCr ωA hkCr hkJam).mpr hωA
  have hclamp : Continuous fun kA : ℝ ↦ max 0 (min kJam kA) := by fun_prop
  exact hcontOn.comp_continuous hclamp fun _ ↦ le_max_left 0 _

/-- For physical states `kAx, kAy ∈ [0, kJam]`, `smuldersPhysicalFlow` and `smuldersFlow` have the
same Rankine–Hugoniot shock speed. -/
theorem rankineHugoniotSpeed_smuldersPhysicalFlow_eq {vF vCr kCr kJam ωA kAx kAy : ℝ}
    (hkx : kAx ∈ Set.Icc 0 kJam) (hky : kAy ∈ Set.Icc 0 kJam) :
    TauCeti.PDE.rankineHugoniotSpeed (smuldersPhysicalFlow vF vCr kCr kJam ωA) kAx kAy =
      TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kAy := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, TauCeti.PDE.rankineHugoniotSpeed_apply,
    smuldersPhysicalFlow_of_mem_Icc hkx, smuldersPhysicalFlow_of_mem_Icc hky]

/-- Kružkov entropy and weak-solution admissibility for compressive Smulders traffic shocks: under
`vCr ≤ vF`, `0 < kCr < kJam`, `ωA = smuldersWaveSpeedParam vCr kCr kJam`, and the concavity slope
condition `-ωA ≤ 2 * vCr - vF`, every compressive jump `0 ≤ kAx < kAy ≤ kJam` at speed
`s = TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kAy` is both a weak
conservation solution and a Kružkov entropy solution on `(0, ∞) × ℝ`. -/
theorem areal_travelingShock_kruzkovEntropy_smulders {vF vCr kCr kJam ωA kAx kAy : ℝ}
    (hvF : vCr ≤ vF) (hkCr : 0 < kCr) (hkJam : kCr < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCr kCr kJam) (hconc : -ωA ≤ 2 * vCr - vF)
    (hkx0 : 0 ≤ kAx) (hkxy : kAx < kAy) (hkyJ : kAy ≤ kJam) :
    let s := TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kAy
    MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (fun v ↦ MeasureTheory.euclid1Equiv
          (smuldersPhysicalFlow vF vCr kCr kJam ωA (MeasureTheory.euclid1Equiv.symm v)))
        (MeasureTheory.travelingStep s
          (MeasureTheory.euclid1Equiv kAx) (MeasureTheory.euclid1Equiv kAy)) ∧
      MeasureTheory.SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (fun r ↦ MeasureTheory.euclid1Equiv (smuldersPhysicalFlow vF vCr kCr kJam ωA r))
        (fun p ↦ MeasureTheory.travelingStep s kAx kAy
          (p.1, MeasureTheory.euclid1Equiv.symm p.2)) := by
  have hcont := continuous_smuldersPhysicalFlow (vF := vF) hkCr hkJam hωA
  have hkx_mem : kAx ∈ Set.Icc 0 kJam := ⟨hkx0, hkxy.le.trans hkyJ⟩
  have hky_mem : kAy ∈ Set.Icc 0 kJam := ⟨hkx0.trans hkxy.le, hkyJ⟩
  have hs_eq := (rankineHugoniotSpeed_smuldersPhysicalFlow_eq (vF := vF) (vCr := vCr)
    (kCr := kCr) (ωA := ωA) hkx_mem hky_mem).symm
  have hconc_flow : ConcaveOn ℝ (Set.Icc 0 kJam) (smuldersFlow vF vCr kCr kJam ωA) :=
    (concaveOn_smuldersFlow_Icc_iff hvF hkCr hkJam hωA).mpr hconc
  have hconc_phys : ConcaveOn ℝ (Set.Icc 0 kJam) (smuldersPhysicalFlow vF vCr kCr kJam ωA) :=
    hconc_flow.congr fun _ hx ↦ (smuldersPhysicalFlow_of_mem_Icc hx).symm
  refine ⟨(areal_travelingShock_isWeakSolution_iff hcont hkxy.ne _).mpr hs_eq, ?_⟩
  rw [hs_eq]
  exact areal_travelingShock_kruzkovEntropy_of_concaveOn hcont hconc_phys hkx0 hkxy hkyJ

/-- Expansive free-flow jumps `0 ≤ kAy < kAx ≤ kCr` violate Oleinik's chord condition for
`smuldersFlow` at every candidate speed `s : ℝ` whenever `0 < kCr` and `vCr < vF`. -/
theorem not_satisfiesOleinikChordCondition_smulders_expansive
    {vF vCr kCr kJam ωA kAx kAy : ℝ} (hkCr : 0 < kCr) (hvF : vCr < vF)
    (hkAy : 0 ≤ kAy) (hk : kAy < kAx) (hkAx : kAx ≤ kCr) (s : ℝ) :
    ¬ MeasureTheory.SatisfiesOleinikChordCondition
      (smuldersFlow vF vCr kCr kJam ωA) s kAx kAy := by
  intro hol
  rw [MeasureTheory.satisfiesOleinikChordCondition_iff] at hol
  set k := (kAx + kAy) / 2
  have hk_gt : kAy < k := by dsimp [k]; linarith
  have hk_lt : k < kAx := by dsimp [k]; linarith
  have hbtw : MeasureTheory.StrictlyBetween kAx kAy k :=
    MeasureTheory.strictlyBetween_iff.mpr (Or.inr ⟨hk_gt, hk_lt⟩)
  obtain ⟨hle1, hle2⟩ := hol k hbtw
  have h1 : (smuldersFlow vF vCr kCr kJam ωA kAy - smuldersFlow vF vCr kCr kJam ωA k) /
      (kAy - k) = vF - (vF - vCr) / kCr * (kAy + k) := by
    rw [smuldersFlow_of_nonneg_of_le hkAy (hk.le.trans hkAx),
      smuldersFlow_of_nonneg_of_le (hkAy.trans hk_gt.le) (hk_lt.le.trans hkAx)]
    field_simp [(sub_neg.mpr hk_gt).ne]; ring
  have h2 : (smuldersFlow vF vCr kCr kJam ωA kAx - smuldersFlow vF vCr kCr kJam ωA k) /
      (kAx - k) = vF - (vF - vCr) / kCr * (kAx + k) := by
    rw [smuldersFlow_of_nonneg_of_le (hkAy.trans hk.le) hkAx,
      smuldersFlow_of_nonneg_of_le (hkAy.trans hk_gt.le) (hk_lt.le.trans hkAx)]
    field_simp [(sub_pos.mpr hk_lt).ne']; ring
  rw [h1] at hle1; rw [h2] at hle2
  have hpos : 0 < (vF - vCr) / kCr * (kAx - kAy) :=
    mul_pos (div_pos (sub_pos.mpr hvF) hkCr) (sub_pos.mpr hk)
  linarith

/-- Expansive free-flow jumps `0 ≤ kAy < kAx ≤ kCr` fail both Oleinik's chord condition and
Kružkov's distributional scalar entropy admissibility at every speed `s : ℝ` (instead resolving into
a centered rarefaction fan). -/
theorem not_satisfiesKruzkovEntropyOn_smulders_expansive
    {vF vCr kCr kJam ωA kAx kAy : ℝ} (hkCr : 0 < kCr) (hkJam : kCr < kJam) (hvF : vCr < vF)
    (hωA : ωA = smuldersWaveSpeedParam vCr kCr kJam)
    (hkAy : 0 ≤ kAy) (hk : kAy < kAx) (hkAx : kAx ≤ kCr) (s : ℝ) :
    ¬ MeasureTheory.SatisfiesOleinikChordCondition
        (smuldersFlow vF vCr kCr kJam ωA) s kAx kAy ∧
      ¬ MeasureTheory.SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (fun r ↦ MeasureTheory.euclid1Equiv (smuldersPhysicalFlow vF vCr kCr kJam ωA r))
        (fun p ↦ MeasureTheory.travelingStep s kAx kAy
          (p.1, MeasureTheory.euclid1Equiv.symm p.2)) := by
  refine ⟨not_satisfiesOleinikChordCondition_smulders_expansive hkCr hvF hkAy hk hkAx s, ?_⟩
  intro hent
  have hF : Continuous fun r ↦
      MeasureTheory.euclid1Equiv (smuldersPhysicalFlow vF vCr kCr kJam ωA r) :=
    MeasureTheory.euclid1Equiv.continuous.comp
      (continuous_smuldersPhysicalFlow hkCr hkJam hωA)
  obtain ⟨_, hol_phys⟩ :=
    (MeasureTheory.satisfiesKruzkovEntropyOn_travelingStep_iff hF s kAx kAy).mp hent
  refine not_satisfiesOleinikChordCondition_smulders_expansive
    (kJam := kJam) (ωA := ωA) hkCr hvF hkAy hk hkAx s ?_
  rw [MeasureTheory.satisfiesOleinikChordCondition_iff] at hol_phys ⊢
  intro k hk_btw
  have hk_bounds := MeasureTheory.strictlyBetween_iff.mp hk_btw
  have hk_mem : k ∈ Set.Icc 0 kJam := by
    rcases hk_bounds with ⟨h1, _⟩ | ⟨h1, h2⟩
    · linarith
    · exact ⟨hkAy.trans h1.le, (h2.le.trans hkAx).trans hkJam.le⟩
  have hkx_mem : kAx ∈ Set.Icc 0 kJam := ⟨hkAy.trans hk.le, hkAx.trans hkJam.le⟩
  have hky_mem : kAy ∈ Set.Icc 0 kJam := ⟨hkAy, (hk.le.trans hkAx).trans hkJam.le⟩
  have hstep := hol_phys k hk_btw
  simp only [← MeasureTheory.euclid1Equiv_symm_apply, LinearIsometryEquiv.symm_apply_apply] at hstep
  rwa [smuldersPhysicalFlow_of_mem_Icc hky_mem, smuldersPhysicalFlow_of_mem_Icc hkx_mem,
    smuldersPhysicalFlow_of_mem_Icc hk_mem] at hstep

/-! ### Section 4.1: Explicit Smulders Shock-Speed Formulas -/

/-- Any shock between two distinct congested Smulders states (`0 ≤ kCr < kAx`, `kCr < kAy`,
`kAx ≠ kAy`) propagates at the constant congested wave velocity `-ωA`. -/
theorem rankineHugoniotSpeed_smuldersFlow_congested {vF vCr kCr kJam ωA kAx kAy : ℝ}
    (hkCr : 0 ≤ kCr) (hkx : kCr < kAx) (hky : kCr < kAy) (hne : kAx ≠ kAy) :
    TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kAy = -ωA := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, smuldersFlow_of_lt hkCr hky,
    smuldersFlow_of_lt hkCr hkx]
  field_simp [sub_ne_zero.mpr hne.symm]; ring

/-- Exact Rankine–Hugoniot shock speed between any two distinct free-flow Smulders states
`kAx, kAy ∈ [0, kCr]`: `vF - (vF - vCr) / kCr * (kAx + kAy)`. -/
theorem rankineHugoniotSpeed_smuldersFlow_freeFlow {vF vCr kCr kJam ωA kAx kAy : ℝ}
    (hkx : kAx ∈ Set.Icc 0 kCr) (hky : kAy ∈ Set.Icc 0 kCr) (hne : kAx ≠ kAy) :
    TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kAy =
      vF - (vF - vCr) / kCr * (kAx + kAy) := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply, smuldersFlow_of_nonneg_of_le hky.1 hky.2,
    smuldersFlow_of_nonneg_of_le hkx.1 hkx.2]
  have hfac : (vF * kAy - (vF - vCr) / kCr * kAy ^ 2) -
      (vF * kAx - (vF - vCr) / kCr * kAx ^ 2) =
      (kAy - kAx) * (vF - (vF - vCr) / kCr * (kAx + kAy)) := by ring
  rw [hfac, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne.symm)]

/-- Backward-moving deceleration shock criterion: whenever a less dense upstream state `kAx` meets
a denser downstream state `kAy` (`kAx < kAy`) with strictly lower areal flow `qA kAy < qA kAx`, the
shock propagates backward (`rankineHugoniotSpeed qA kAx kAy < 0`). -/
theorem rankineHugoniotSpeed_neg_of_lt_of_flow_lt {qA : ℝ → ℝ} {kAx kAy : ℝ}
    (hkxy : kAx < kAy) (hq : qA kAy < qA kAx) :
    TauCeti.PDE.rankineHugoniotSpeed qA kAx kAy < 0 := by
  rw [TauCeti.PDE.rankineHugoniotSpeed_apply]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hq) (sub_pos.mpr hkxy)

/-- Backward-moving queue-tail shock into jam density: for any active upstream state
`kAx ∈ (0, kJam)` meeting jammed downstream traffic `kJam` under `0 < vCr ≤ vF`, `0 < kCr < kJam`,
and `ωA = smuldersWaveSpeedParam vCr kCr kJam`, the shock speed is strictly negative. -/
theorem rankineHugoniotSpeed_smuldersFlow_neg_of_jam {vF vCr kCr kJam ωA kAx : ℝ}
    (hvCr : 0 < vCr) (hvF : vCr ≤ vF) (hkCr : 0 < kCr) (hkJam : kCr < kJam)
    (hωA : ωA = smuldersWaveSpeedParam vCr kCr kJam) (hkAx : kAx ∈ Set.Ioo 0 kJam) :
    TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) kAx kJam < 0 := by
  refine rankineHugoniotSpeed_neg_of_lt_of_flow_lt hkAx.2 ?_
  rw [smuldersFlow_kJam hkCr.le hkJam]
  rcases le_or_gt kAx kCr with hle | hgt
  · rw [smuldersFlow_def, smuldersSpeed_of_nonneg_of_le hkAx.1.le hle]
    have hspd : 0 < vF - (vF - vCr) * kAx / kCr := by
      have hconv : vF - (vF - vCr) * kAx / kCr =
          (1 - kAx / kCr) * vF + (kAx / kCr) * vCr := by field_simp [hkCr.ne']; ring
      have h1 : 0 ≤ 1 - kAx / kCr := sub_nonneg.mpr ((div_le_one hkCr).mpr hle)
      have h2 : 0 < kAx / kCr := div_pos hkAx.1 hkCr
      rw [hconv]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (hvCr.le.trans hvF)) (mul_pos h2 hvCr)
    exact mul_pos hkAx.1 hspd
  · rw [smuldersFlow_of_lt hkCr.le hgt, hωA, smuldersWaveSpeedParam_def]
    exact mul_pos (div_pos (mul_pos hvCr hkCr) (sub_pos.mpr hkJam)) (sub_pos.mpr hkAx.2)

/-! ### Section 4.1: Smulders Characteristic Wave Speed `\eqref{eq:wave-eqn}` and Areal Speed -/

/-- Smulders characteristic wave speed $c(k_a) = \partial q_a / \partial k_a$:
$v_f - 2 k_a (v_f - v_{\mathrm{cr}}) / k_{a,\mathrm{cr}}$ in the free-flow regime
$k_a \le k_{a,\mathrm{cr}}$, and constant negative wave velocity $-\omega_a$ in the congested
regime $k_a > k_{a,\mathrm{cr}}$. -/
def smuldersWaveSpeed (vF vCr kCr ωA kA : ℝ) : ℝ :=
  if kA ≤ kCr then vF - 2 * kA * (vF - vCr) / kCr else -ωA

theorem smuldersWaveSpeed_def (vF vCr kCr ωA kA : ℝ) :
    smuldersWaveSpeed vF vCr kCr ωA kA =
      if kA ≤ kCr then vF - 2 * kA * (vF - vCr) / kCr else -ωA := by rfl

@[simp, grind =] theorem smuldersWaveSpeed_of_le {vF vCr kCr ωA kA : ℝ} (hk : kA ≤ kCr) :
    smuldersWaveSpeed vF vCr kCr ωA kA = vF - 2 * kA * (vF - vCr) / kCr := by
  rw [smuldersWaveSpeed_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

@[simp, grind =] theorem smuldersWaveSpeed_of_lt {vF vCr kCr ωA kA : ℝ} (hk : kCr < kA) :
    smuldersWaveSpeed vF vCr kCr ωA kA = -ωA := by
  rw [smuldersWaveSpeed_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)]

/-- Free-flow characteristic wave speed at zero areal density equals `vF` when `0 ≤ kCr`. -/
@[grind =] theorem smuldersWaveSpeed_zero {vF vCr kCr ωA : ℝ} (hkCr : 0 ≤ kCr) :
    smuldersWaveSpeed vF vCr kCr ωA 0 = vF := by
  rw [smuldersWaveSpeed_of_le hkCr]; ring

/-- Free-flow characteristic wave speed at critical density `kCr ≠ 0` equals `2 * vCr - vF`. -/
theorem smuldersWaveSpeed_kCrit {vF vCr kCr ωA : ℝ} (hkCr : kCr ≠ 0) :
    smuldersWaveSpeed vF vCr kCr ωA kCr = 2 * vCr - vF := by
  rw [smuldersWaveSpeed_of_le le_rfl]; field_simp [hkCr]; ring

private lemma hasDerivAt_freeFlow_parabola (vF vCr kCr kA : ℝ) :
    HasDerivAt (fun x ↦ vF * x - (vF - vCr) / kCr * x ^ 2)
      (vF - 2 * kA * (vF - vCr) / kCr) kA := by
  have hd := ((hasDerivAt_id kA).const_mul vF).sub
    ((hasDerivAt_pow 2 kA).const_mul ((vF - vCr) / kCr))
  exact hd.congr_deriv (by ring)

/-- Exact two-sided derivative of `smuldersFlow` at every interior free-flow density
`kA ∈ (0, kCr)`. -/
theorem hasDerivAt_smuldersFlow_freeFlow {vF vCr kCr kJam ωA kA : ℝ}
    (hkA : kA ∈ Set.Ioo 0 kCr) :
    HasDerivAt (smuldersFlow vF vCr kCr kJam ωA) (smuldersWaveSpeed vF vCr kCr ωA kA) kA := by
  rw [smuldersWaveSpeed_of_le hkA.2.le]
  refine (hasDerivAt_freeFlow_parabola vF vCr kCr kA).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hkA.1 hkA.2] with x hx
  exact smuldersFlow_of_nonneg_of_le hx.1.le hx.2.le

/-- Interval derivative of `smuldersFlow` within `[0, kCr]` at every `kA ∈ [0, kCr]`, including the
endpoints `0` and `kCr`. -/
theorem hasDerivWithinAt_smuldersFlow_Icc {vF vCr kCr kJam ωA kA : ℝ}
    (hkA : kA ∈ Set.Icc 0 kCr) :
    HasDerivWithinAt (smuldersFlow vF vCr kCr kJam ωA)
      (smuldersWaveSpeed vF vCr kCr ωA kA) (Set.Icc 0 kCr) kA := by
  rw [smuldersWaveSpeed_of_le hkA.2]
  exact ((hasDerivAt_freeFlow_parabola vF vCr kCr kA).hasDerivWithinAt).congr
    (fun x hx ↦ smuldersFlow_of_nonneg_of_le hx.1 hx.2)
    (smuldersFlow_of_nonneg_of_le hkA.1 hkA.2)

/-- Value of `derivWithin` for `smuldersFlow` on `[0, kCr]` when `0 < kCr`. -/
theorem derivWithin_smuldersFlow_Icc {vF vCr kCr kJam ωA kA : ℝ}
    (hkCr : 0 < kCr) (hkA : kA ∈ Set.Icc 0 kCr) :
    derivWithin (smuldersFlow vF vCr kCr kJam ωA) (Set.Icc 0 kCr) kA =
      smuldersWaveSpeed vF vCr kCr ωA kA :=
  (hasDerivWithinAt_smuldersFlow_Icc hkA).derivWithin (uniqueDiffOn_Icc hkCr kA hkA)

/-- Exact two-sided derivative of `smuldersFlow` in the congested regime `0 ≤ kCr < kA`, equal to
`smuldersWaveSpeed vF vCr kCr ωA kA = -ωA`. -/
theorem hasDerivAt_smuldersFlow_congested {vF vCr kCr kJam ωA kA : ℝ}
    (hkCr : 0 ≤ kCr) (hkA : kCr < kA) :
    HasDerivAt (smuldersFlow vF vCr kCr kJam ωA) (smuldersWaveSpeed vF vCr kCr ωA kA) kA := by
  rw [smuldersWaveSpeed_of_lt hkA]
  have hd : HasDerivAt (fun x ↦ ωA * (kJam - x)) (-ωA) kA :=
    (((hasDerivAt_const kA kJam).sub (hasDerivAt_id kA)).const_mul ωA).congr_deriv (by ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hkA] with x hx
  exact smuldersFlow_of_lt hkCr hx

/-- Strict Lax entropy shock characterization in the Smulders free-flow regime: for `vCr < vF` and
interior free-flow states `kAx, kAy ∈ (0, kCr)`, `(kAx, kAy)` is a strict Lax shock for
`smuldersFlow` if and only if `kAx < kAy` (an upstream lower-density state meeting a denser
free-flow state). -/
theorem isStrictLaxShock_smuldersFlow_freeFlow {vF vCr kCr kJam ωA kAx kAy : ℝ}
    (hvF : vCr < vF) (hkx : kAx ∈ Set.Ioo 0 kCr) (hky : kAy ∈ Set.Ioo 0 kCr) :
    TauCeti.PDE.IsStrictLaxShock (smuldersFlow vF vCr kCr kJam ωA) kAx kAy ↔ kAx < kAy := by
  have hkCr : 0 < kCr := hkx.1.trans hkx.2
  have hdx := hasDerivAt_smuldersFlow_freeFlow (kJam := kJam) (ωA := ωA) (vF := vF) (vCr := vCr) hkx
  have hdy := hasDerivAt_smuldersFlow_freeFlow (kJam := kJam) (ωA := ωA) (vF := vF) (vCr := vCr) hky
  have hα : 0 < (vF - vCr) / kCr := div_pos (sub_pos.mpr hvF) hkCr
  rw [TauCeti.PDE.isStrictLaxShock_iff, hdx.deriv, hdy.deriv, smuldersWaveSpeed_of_le hkx.2.le,
    smuldersWaveSpeed_of_le hky.2.le]
  constructor
  · rintro ⟨hne, _, _, hlt1, _⟩
    rw [rankineHugoniotSpeed_smuldersFlow_freeFlow ⟨hkx.1.le, hkx.2.le⟩ ⟨hky.1.le, hky.2.le⟩ hne]
      at hlt1
    have hdiff : (vF - (vF - vCr) / kCr * (kAx + kAy)) - (vF - 2 * kAy * (vF - vCr) / kCr) =
        (vF - vCr) / kCr * (kAy - kAx) := by ring
    have hpos : 0 < (vF - vCr) / kCr * (kAy - kAx) := by linarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hα).mp hpos)
  · intro hlt
    refine ⟨hlt.ne, hdx.differentiableAt, hdy.differentiableAt, ?_, ?_⟩ <;>
      rw [rankineHugoniotSpeed_smuldersFlow_freeFlow ⟨hkx.1.le, hkx.2.le⟩
        ⟨hky.1.le, hky.2.le⟩ hlt.ne]
    · have hmul : 0 < (vF - vCr) / kCr * (kAy - kAx) := mul_pos hα (sub_pos.mpr hlt)
      have hid : (vF - (vF - vCr) / kCr * (kAx + kAy)) - (vF - 2 * kAy * (vF - vCr) / kCr) =
          (vF - vCr) / kCr * (kAy - kAx) := by ring
      linarith
    · have hmul : 0 < (vF - vCr) / kCr * (kAy - kAx) := mul_pos hα (sub_pos.mpr hlt)
      have hid : (vF - 2 * kAx * (vF - vCr) / kCr) - (vF - (vF - vCr) / kCr * (kAx + kAy)) =
          (vF - vCr) / kCr * (kAy - kAx) := by ring
      linarith

/-- Two-sided differentiability criterion at the regime transition `kCr`: for `0 < kCr < kJam` and
`ωA = smuldersWaveSpeedParam vCr kCr kJam`, `smuldersFlow` is differentiable at `kCr` if and only
if the free-flow left tangent slope `2 * vCr - vF` matches the congested slope `-ωA`. -/
theorem differentiableAt_smuldersFlow_kCrit_iff {vF vCr kCr kJam ωA : ℝ}
    (hkCr : 0 < kCr) (hkJam : kCr < kJam) (hωA : ωA = smuldersWaveSpeedParam vCr kCr kJam) :
    DifferentiableAt ℝ (smuldersFlow vF vCr kCr kJam ωA) kCr ↔ 2 * vCr - vF = -ωA := by
  let f := smuldersFlow vF vCr kCr kJam ωA
  have hleft : HasDerivWithinAt f (2 * vCr - vF) (Set.Iic kCr) kCr := by
    have hp : HasDerivAt (fun x ↦ vF * x - (vF - vCr) / kCr * x ^ 2) (2 * vCr - vF) kCr :=
      (hasDerivAt_freeFlow_parabola vF vCr kCr kCr).congr_deriv
        (by field_simp [hkCr.ne']; ring)
    refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hkCr), self_mem_nhdsWithin] with x hx0 hxc
      exact smuldersFlow_of_nonneg_of_le hx0.le hxc
    · dsimp [f]; exact smuldersFlow_of_nonneg_of_le hkCr.le le_rfl
  have hf_kCr_cong : f kCr = ωA * (kJam - kCr) := by
    dsimp [f]
    rw [smuldersFlow_kCrit hkCr, hωA, smuldersWaveSpeedParam_def,
      div_mul_cancel₀ _ (sub_pos.mpr hkJam).ne']
  have hright : HasDerivWithinAt f (-ωA) (Set.Ici kCr) kCr := by
    have hg : HasDerivAt (fun x ↦ ωA * (kJam - x)) (-ωA) kCr :=
      (((hasDerivAt_const kCr kJam).sub (hasDerivAt_id kCr)).const_mul ωA).congr_deriv (by ring)
    refine hg.hasDerivWithinAt.congr (fun x hx ↦ ?_) hf_kCr_cong
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact hf_kCr_cong
    · exact smuldersFlow_of_lt hkCr.le hlt
  constructor
  · intro hd
    have hl_eq : 2 * vCr - vF = deriv f kCr :=
      (hleft.derivWithin (uniqueDiffWithinAt_Iic kCr)).symm.trans
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic kCr))
    have hr_eq : -ωA = deriv f kCr :=
      (hright.derivWithin (uniqueDiffWithinAt_Ici kCr)).symm.trans
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici kCr))
    exact hl_eq.trans hr_eq.symm
  · intro heq
    rw [heq] at hleft
    have hunion : HasDerivWithinAt f (-ωA) (Set.Iic kCr ∪ Set.Ici kCr) kCr :=
      hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.differentiableAt

/-- Radius-vector slope identity: at any nonzero areal density `kA ≠ 0`, `arealSpeed` on the
Smulders curve equals both `smuldersSpeed` and the secant slope
`TauCeti.PDE.rankineHugoniotSpeed` from the origin `0` to `kA`. -/
theorem arealSpeed_smuldersFlow (vF vCr kCr kJam ωA : ℝ) {kA : ℝ} (hkA : kA ≠ 0) :
    arealSpeed (smuldersFlow vF vCr kCr kJam ωA kA) kA =
        smuldersSpeed vF vCr kCr kJam ωA kA ∧
      arealSpeed (smuldersFlow vF vCr kCr kJam ωA kA) kA =
        TauCeti.PDE.rankineHugoniotSpeed (smuldersFlow vF vCr kCr kJam ωA) 0 kA := by
  refine ⟨?_, ?_⟩
  · rw [arealSpeed_def, smuldersFlow_def, mul_div_cancel_left₀ _ hkA]
  · rw [arealSpeed_def, TauCeti.PDE.rankineHugoniotSpeed_apply, smuldersFlow_zero, sub_zero,
      sub_zero]

/-! ### Section 4.2: Quasilinear PDE, Method of Characteristics, and Centered Rarefaction Fan -/

/-- Equivalence between source-free constitutive classical solutions of the areal continuum PDE
and solutions of the quasilinear LWR-type wave equation
$\partial_t k_a + c(k_a) \partial_x k_a = 0$ under pointwise flux differentiability along `kA`. -/
theorem isClassicalArealContinuumSolution_iff_quasilinear {qA : ℝ → ℝ} {I Ω : Set ℝ}
    {kA : ℝ × ℝ → ℝ} (hqA : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ qA (kA (t, x)))
    (hkAx : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ kA (t, y)) x) :
    IsClassicalArealContinuumSolution I Ω kA (fun p ↦ qA (kA p)) (fun _ ↦ 0) ↔
      TauCeti.PDE.IsQuasilinearTransportSolution qA I Ω kA := by
  rw [isClassicalArealContinuumSolution_iff, TauCeti.PDE.isQuasilinearTransportSolution_iff]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  have hcomp : HasDerivAt (fun y ↦ qA (kA (t, y)))
      (deriv qA (kA (t, x)) * deriv (fun y ↦ kA (t, y)) x) x :=
    (hqA t ht x hx).hasDerivAt.comp x (hkAx t ht x hx).hasDerivAt
  refine and_congr_right fun _ ↦ ⟨fun ⟨_, heq⟩ ↦ ⟨hkAx t ht x hx, hqA t ht x hx, ?_⟩,
    fun ⟨_, _, heq⟩ ↦ ⟨hcomp.differentiableAt, ?_⟩⟩
  · rw [hcomp.deriv] at heq; linarith
  · rw [hcomp.deriv]; linarith

/-- Method-of-characteristics straight-line propagation for smooth areal continuum solutions: if
`kA` is Fréchet differentiable on `I × Ω` (`I` convex, `0 ∈ I`), `qA` is differentiable at every
state `kA (s, x)`, and `kA` solves the source-free constitutive areal conservation law, then any
characteristic curve `γ` starting at `γ 0 = x0` coincides with the straight line
`t ↦ TauCeti.PDE.charMap (fun z ↦ deriv qA (kA (0, z))) t x0` and `kA` remains constant
(`= kA (0, x0)`) along it. -/
theorem areal_const_along_straight_characteristic {qA γ : ℝ → ℝ} {I Ω : Set ℝ}
    {kA : ℝ × ℝ → ℝ} {x0 t : ℝ}
    (hqA : ∀ s ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ qA (kA (s, x))) (hI : Convex ℝ I)
    (hkA : ∀ s ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ kA (s, x))
    (hsol : IsClassicalArealContinuumSolution I Ω kA (fun p ↦ qA (kA p)) (fun _ ↦ 0))
    (hγ : ∀ s ∈ I, γ s ∈ Ω ∧ HasDerivAt γ (deriv qA (kA (s, γ s))) s)
    (h0 : (0 : ℝ) ∈ I) (hγ0 : γ 0 = x0) (ht : t ∈ I) :
    γ t = TauCeti.PDE.charMap (fun z ↦ deriv qA (kA (0, z))) t x0 ∧
      kA (t, TauCeti.PDE.charMap (fun z ↦ deriv qA (kA (0, z))) t x0) = kA (0, x0) := by
  have hkAx : ∀ s ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ kA (s, y)) x := fun s hs x hx ↦
    ((hkA s hs x hx).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).differentiableAt
  have hqsol := (isClassicalArealContinuumSolution_iff_quasilinear hqA hkAx).mp hsol
  obtain ⟨hk_const, hγ_line⟩ :=
    hqsol.const_along_straight_characteristic hI hkA hγ h0 hγ0 ht
  have hchar : γ t = TauCeti.PDE.charMap (fun z ↦ deriv qA (kA (0, z))) t x0 := by
    rw [hγ_line, TauCeti.PDE.charMap_apply, sub_zero]
  exact ⟨hchar, hchar ▸ hk_const⟩

/-- Space-time rarefaction cone $\{(t, x) : t > 0 \text{ and } (2 v_{\mathrm{cr}} - v_f) t < x <
v_f t\}$ spanned by Smulders free-flow characteristic rays between density `kCr` (wave speed
`2 * vCr - vF`) and density `0` (wave speed `vF`). -/
def smuldersRarefactionCone (vF vCr : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (2 * vCr - vF) * p.1 < p.2 ∧ p.2 < vF * p.1}

theorem smuldersRarefactionCone_def (vF vCr : ℝ) :
    smuldersRarefactionCone vF vCr =
      {p | 0 < p.1 ∧ (2 * vCr - vF) * p.1 < p.2 ∧ p.2 < vF * p.1} := by rfl

@[simp, grind =] theorem mem_smuldersRarefactionCone_iff {vF vCr : ℝ} {p : ℝ × ℝ} :
    p ∈ smuldersRarefactionCone vF vCr ↔
      0 < p.1 ∧ (2 * vCr - vF) * p.1 < p.2 ∧ p.2 < vF * p.1 := Iff.rfl

/-- `smuldersRarefactionCone vF vCr` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_smuldersRarefactionCone (vF vCr : ℝ) :
    IsOpen (smuldersRarefactionCone vF vCr) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))

/-- Centered Smulders free-flow acceleration / rarefaction fan
$k_a(t, x) = \frac{k_{a,\mathrm{cr}}}{2 (v_f - v_{\mathrm{cr}})} (v_f - x / t)$, inverting the
characteristic ray condition $c(k_a) = x / t$. -/
def smuldersRarefactionFan (vF vCr kCr : ℝ) (p : ℝ × ℝ) : ℝ :=
  kCr / (2 * (vF - vCr)) * (vF - p.2 / p.1)

theorem smuldersRarefactionFan_def (vF vCr kCr : ℝ) (p : ℝ × ℝ) :
    smuldersRarefactionFan vF vCr kCr p = kCr / (2 * (vF - vCr)) * (vF - p.2 / p.1) := by rfl

@[simp, grind =] theorem smuldersRarefactionFan_apply (vF vCr kCr : ℝ) (p : ℝ × ℝ) :
    smuldersRarefactionFan vF vCr kCr p = kCr / (2 * (vF - vCr)) * (vF - p.2 / p.1) := by rfl

/-- Inside `smuldersRarefactionCone vF vCr` (`0 < kCr`, `vCr < vF`), `smuldersRarefactionFan`
takes values strictly in the interior free-flow interval `(0, kCr)`. -/
theorem smuldersRarefactionFan_mem_Ioo {vF vCr kCr t x : ℝ} (hkCr : 0 < kCr) (hvF : vCr < vF)
    (hp : (t, x) ∈ smuldersRarefactionCone vF vCr) :
    smuldersRarefactionFan vF vCr kCr (t, x) ∈ Set.Ioo 0 kCr := by
  obtain ⟨ht, hlo, hhi⟩ := mem_smuldersRarefactionCone_iff.mp hp
  have hden : 0 < 2 * (vF - vCr) := by linarith
  have hc : 0 < kCr / (2 * (vF - vCr)) := div_pos hkCr hden
  have hxt_hi : x / t < vF := (div_lt_iff₀ ht).mpr hhi
  have hxt_lo : 2 * vCr - vF < x / t := (lt_div_iff₀ ht).mpr hlo
  rw [smuldersRarefactionFan_apply]
  refine ⟨mul_pos hc (sub_pos.mpr hxt_hi), ?_⟩
  have hmul := mul_lt_mul_of_pos_left (by linarith : vF - x / t < 2 * (vF - vCr)) hc
  rwa [div_mul_cancel₀ _ hden.ne'] at hmul

/-- Characteristic ray inversion inside `smuldersRarefactionCone`: at every `(t, x)` in the cone,
`smuldersWaveSpeed` evaluated on `smuldersRarefactionFan` equals the ray slope `x / t`. -/
theorem smuldersWaveSpeed_smuldersRarefactionFan {vF vCr kCr ωA t x : ℝ}
    (hkCr : 0 < kCr) (hvF : vCr < vF) (hp : (t, x) ∈ smuldersRarefactionCone vF vCr) :
    smuldersWaveSpeed vF vCr kCr ωA (smuldersRarefactionFan vF vCr kCr (t, x)) = x / t := by
  have hmem := smuldersRarefactionFan_mem_Ioo (kCr := kCr) hkCr hvF hp
  rw [smuldersWaveSpeed_of_le hmem.2.le, smuldersRarefactionFan_apply]
  have hsub : vF - vCr ≠ 0 := (sub_pos.mpr hvF).ne'
  field_simp [hkCr.ne', hsub]; ring

/-- Complete pointwise verification of the centered Smulders rarefaction fan on
`smuldersRarefactionCone vF vCr`: interior free-flow range `(0, kCr)`, exact characteristic speed
`x / t`, slice differentiability, and exact classical PDE balance
`∂ₓ (smuldersFlow (k_a(t, x))) + ∂ₜ k_a(t, x) = 0`. -/
theorem smuldersRarefactionFan_classical_pde {vF vCr kCr kJam ωA t x : ℝ}
    (hkCr : 0 < kCr) (hvF : vCr < vF) (hp : (t, x) ∈ smuldersRarefactionCone vF vCr) :
    smuldersRarefactionFan vF vCr kCr (t, x) ∈ Set.Ioo 0 kCr ∧
      smuldersWaveSpeed vF vCr kCr ωA (smuldersRarefactionFan vF vCr kCr (t, x)) = x / t ∧
      DifferentiableAt ℝ (fun s ↦ smuldersRarefactionFan vF vCr kCr (s, x)) t ∧
      DifferentiableAt ℝ
        (fun y ↦ smuldersFlow vF vCr kCr kJam ωA (smuldersRarefactionFan vF vCr kCr (t, y))) x ∧
      deriv (fun y ↦ smuldersFlow vF vCr kCr kJam ωA
          (smuldersRarefactionFan vF vCr kCr (t, y))) x +
        deriv (fun s ↦ smuldersRarefactionFan vF vCr kCr (s, x)) t = 0 := by
  have hmem := smuldersRarefactionFan_mem_Ioo (kCr := kCr) hkCr hvF hp
  have hray := smuldersWaveSpeed_smuldersRarefactionFan (kCr := kCr) (ωA := ωA) hkCr hvF hp
  have ht : 0 < t := (mem_smuldersRarefactionCone_iff.mp hp).1
  set c := kCr / (2 * (vF - vCr))
  have hdt : HasDerivAt (fun s ↦ smuldersRarefactionFan vF vCr kCr (s, x))
      (c * (x / t ^ 2)) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ x / s) (x * -(t ^ 2)⁻¹) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul x
    have hsub := ((hasDerivAt_const t vF).sub hinv).const_mul c
    exact (hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (smuldersRarefactionFan_apply vF vCr kCr (s, x)).symm)).congr_deriv (by ring)
  have hdx_fan : HasDerivAt (fun y ↦ smuldersRarefactionFan vF vCr kCr (t, y)) (-c / t) x := by
    have hlin : HasDerivAt (fun y ↦ c * (vF - y / t)) (-c / t) x :=
      (((hasDerivAt_const x vF).sub
        ((hasDerivAt_id x).div_const t)).const_mul c).congr_deriv (by ring)
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (smuldersRarefactionFan_apply vF vCr kCr (t, y)).symm)
  have hdx_flow : HasDerivAt
      (fun y ↦ smuldersFlow vF vCr kCr kJam ωA (smuldersRarefactionFan vF vCr kCr (t, y)))
      ((x / t) * (-c / t)) x := by
    have hq := hasDerivAt_smuldersFlow_freeFlow (vF := vF) (vCr := vCr) (kJam := kJam)
      (ωA := ωA) hmem
    rw [hray] at hq
    exact hq.comp x hdx_fan
  refine ⟨hmem, hray, hdt.differentiableAt, hdx_flow.differentiableAt, ?_⟩
  rw [hdx_flow.deriv, hdt.deriv]
  field_simp [ht.ne']; ring

/-- On any space-time product region `I × Ω` contained inside `smuldersRarefactionCone vF vCr`,
`smuldersRarefactionFan` is both a classical source-free solution of the areal continuum PDE and a
quasilinear transport solution for `smuldersFlow`. -/
theorem isClassicalArealContinuumSolution_smuldersRarefactionFan
    {vF vCr kCr kJam ωA : ℝ} {I Ω : Set ℝ} (hkCr : 0 < kCr) (hvF : vCr < vF)
    (hcone : ∀ t ∈ I, ∀ x ∈ Ω, (t, x) ∈ smuldersRarefactionCone vF vCr) :
    IsClassicalArealContinuumSolution I Ω (smuldersRarefactionFan vF vCr kCr)
        (fun p ↦ smuldersFlow vF vCr kCr kJam ωA (smuldersRarefactionFan vF vCr kCr p))
        (fun _ ↦ 0) ∧
      TauCeti.PDE.IsQuasilinearTransportSolution (smuldersFlow vF vCr kCr kJam ωA) I Ω
        (smuldersRarefactionFan vF vCr kCr) := by
  have hclass : IsClassicalArealContinuumSolution I Ω (smuldersRarefactionFan vF vCr kCr)
      (fun p ↦ smuldersFlow vF vCr kCr kJam ωA (smuldersRarefactionFan vF vCr kCr p))
      (fun _ ↦ 0) := by
    rw [isClassicalArealContinuumSolution_iff]
    intro t ht x hx
    obtain ⟨_, _, h1, h2, h3⟩ :=
      smuldersRarefactionFan_classical_pde (kJam := kJam) (ωA := ωA) hkCr hvF (hcone t ht x hx)
    exact ⟨h1, h2, h3⟩
  have hqA : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (smuldersFlow vF vCr kCr kJam ωA)
      (smuldersRarefactionFan vF vCr kCr (t, x)) := fun t ht x hx ↦
    (hasDerivAt_smuldersFlow_freeFlow (smuldersRarefactionFan_mem_Ioo hkCr hvF
      (hcone t ht x hx))).differentiableAt
  have hkAx : ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun y ↦ smuldersRarefactionFan vF vCr kCr (t, y)) x := fun t ht x hx ↦ by
    have hlin : HasDerivAt
        (fun y ↦ kCr / (2 * (vF - vCr)) * (vF - y / t)) (-((kCr / (2 * (vF - vCr))) / t)) x :=
      (((hasDerivAt_const x vF).sub
        ((hasDerivAt_id x).div_const t)).const_mul _).congr_deriv (by ring)
    exact (hlin.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (smuldersRarefactionFan_apply vF vCr kCr (t, y)).symm)).differentiableAt
  exact ⟨hclass, (isClassicalArealContinuumSolution_iff_quasilinear hqA hkAx).mp hclass⟩

/-- Concrete instantiation of `areal_const_along_straight_characteristic` on the calibrated Chennai
`smuldersFlow` curve for the smooth, non-constant free-flow expansion wave
`kFan (t, x) = smuldersRarefactionFan 45 21 255 (t + 1, x)` on `[0, 1] × (0, 45)`: every
characteristic starting at `x0 ∈ (0, 22)` follows the straight line `s ↦ x0 + s * x0` and keeps
`kFan` constant at `85 / 16 * (45 - x0)`. -/
theorem areal_const_along_straight_characteristic_chennai_smulders {x0 t : ℝ}
    (hx0 : x0 ∈ Set.Ioo 0 22) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let qTab := smuldersFlow (table3VMax .chennai) (table3VCrit .chennai)
      (table3KCrit .chennai) empiricalJamDensity (table3ExactWaveSpeed .chennai)
    let kFan : ℝ × ℝ → ℝ := fun p ↦ smuldersRarefactionFan 45 21 255 (p.1 + 1, p.2)
    let γ : ℝ → ℝ := fun s ↦ x0 + s * x0
    IsClassicalArealContinuumSolution (Set.Icc 0 1) (Set.Ioo 0 45) kFan
        (fun p ↦ qTab (kFan p)) (fun _ ↦ 0) ∧
      γ t = TauCeti.PDE.charMap (fun z ↦ deriv qTab (kFan (0, z))) t x0 ∧
      kFan (t, TauCeti.PDE.charMap (fun z ↦ deriv qTab (kFan (0, z))) t x0) = kFan (0, x0) ∧
      kFan (0, x0) = 85 / 16 * (45 - x0) := by
  intro qTab kFan γ
  have hqTab_eq : qTab = smuldersFlow 45 21 255 empiricalJamDensity
      (table3ExactWaveSpeed .chennai) := by dsimp [qTab]; simp
  have hcone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 45,
      (s + 1, x) ∈ smuldersRarefactionCone 45 21 := fun s hs x hx ↦ by
    rw [mem_smuldersRarefactionCone_iff]; exact ⟨by linarith [hs.1], by linarith [hs.1, hx.1],
      by linarith [hs.1, hx.2]⟩
  have hsol : IsClassicalArealContinuumSolution (Set.Icc 0 1) (Set.Ioo 0 45) kFan
      (fun p ↦ qTab (kFan p)) (fun _ ↦ 0) := by
    rw [hqTab_eq, isClassicalArealContinuumSolution_iff]; intro s hs x hx
    obtain ⟨_, _, hdt1, hdx1, hpde⟩ := smuldersRarefactionFan_classical_pde
      (kJam := empiricalJamDensity) (ωA := table3ExactWaveSpeed .chennai)
      (by norm_num : (0 : ℝ) < 255) (by norm_num : (21 : ℝ) < 45) (hcone s hs x hx)
    have hsh : HasDerivAt (fun r : ℝ ↦ r + 1) 1 s := (hasDerivAt_id s).add_const 1
    have hcomp := HasDerivAt.comp s hdt1.hasDerivAt hsh
    have hdt : HasDerivAt (fun r ↦ kFan (r, x))
        (deriv (fun u ↦ smuldersRarefactionFan 45 21 255 (u, x)) (s + 1) * 1) s :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨hdt.differentiableAt, hdx1, ?_⟩
    change deriv (fun y ↦ smuldersFlow 45 21 255 empiricalJamDensity
        (table3ExactWaveSpeed .chennai) (smuldersRarefactionFan 45 21 255 (s + 1, y))) x +
      deriv (fun r ↦ kFan (r, x)) s = 0
    rw [hdt.deriv, mul_one, hpde]
  have hqA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 45,
      DifferentiableAt ℝ qTab (kFan (s, x)) := fun s hs x hx ↦ by
    rw [hqTab_eq]
    exact (hasDerivAt_smuldersFlow_freeFlow
      (smuldersRarefactionFan_mem_Ioo (by norm_num) (by norm_num)
        (hcone s hs x hx))).differentiableAt
  have hkA : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 45,
      DifferentiableAt ℝ kFan (s, x) := fun s hs x _ ↦ by
    have heq : kFan = fun p : ℝ × ℝ ↦
        (255 / (2 * (45 - 21)) : ℝ) * ((45 : ℝ) - p.2 * (p.1 + (1 : ℝ))⁻¹) := by
      ext p; simp [kFan, div_eq_mul_inv]
    rw [heq]
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 + (1 : ℝ)) (s, x) :=
      differentiableAt_fst.fun_add (differentiableAt_const (1 : ℝ))
    have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1 + (1 : ℝ))⁻¹) (s, x) :=
      h1.fun_inv (by dsimp only; linarith [hs.1])
    have hmul : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 * (p.1 + (1 : ℝ))⁻¹) (s, x) :=
      differentiableAt_snd.fun_mul hinv
    exact ((differentiableAt_const (45 : ℝ)).fun_sub hmul).const_mul (255 / (2 * (45 - 21)) : ℝ)
  have hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ s ∈ Set.Ioo (0 : ℝ) 45 ∧ HasDerivAt γ (deriv qTab (kFan (s, γ s))) s := by
    intro s hs
    have hsx : s * x0 ≤ 1 * x0 := mul_le_mul_of_nonneg_right hs.2 hx0.1.le
    have hmem_Ω : γ s ∈ Set.Ioo (0 : ℝ) 45 :=
      ⟨by dsimp [γ]; nlinarith [hx0.1, hs.1], by dsimp [γ]; linarith [hx0.2, hsx]⟩
    have hderiv_q : deriv qTab (kFan (s, γ s)) = x0 := by
      rw [hqTab_eq]
      have hd := hasDerivAt_smuldersFlow_freeFlow (vF := 45) (vCr := 21) (kCr := 255)
        (kJam := empiricalJamDensity) (ωA := table3ExactWaveSpeed .chennai)
        (smuldersRarefactionFan_mem_Ioo (by norm_num) (by norm_num) (hcone s hs (γ s) hmem_Ω))
      rw [hd.deriv, smuldersWaveSpeed_smuldersRarefactionFan (by norm_num) (by norm_num)
        (hcone s hs (γ s) hmem_Ω)]
      dsimp [γ]; field_simp [(by linarith [hs.1] : s + 1 ≠ 0)]; ring
    refine ⟨hmem_Ω, ?_⟩
    rw [hderiv_q]
    have hlin : HasDerivAt (fun r : ℝ ↦ x0 + r * x0) (0 + 1 * x0) s :=
      (hasDerivAt_const s x0).add ((hasDerivAt_id s).mul_const x0)
    exact (hlin.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hγ0 : γ 0 = x0 := by dsimp [γ]; ring
  have hchar := areal_const_along_straight_characteristic hqA (convex_Icc 0 1) hkA hsol hγ
    ⟨le_rfl, zero_le_one⟩ hγ0 ht
  exact ⟨hsol, hchar.1, hchar.2, by dsimp [kFan]; rw [smuldersRarefactionFan_apply]; ring⟩

/-! ### Section 4.2: Calibrated Chennai Stream Method-of-Characteristics Benchmark -/

/-- Calibrated Chennai single-stream method-of-characteristics benchmark (`StudyLocation.chennai`
stream curve `table3* .chennai` with `empiricalJamDensity = 1000` and
`table3ExactWaveSpeed .chennai = 1071 / 149`):
1. Stream shocks `(50, 150)` and `(50, 600)` satisfy Oleinik's chord entropy admissibility;
2. The free-flow interaction `(50, 150)` forms a forward-moving strict Lax shock with exact speed
   `445 / 17 > 0`;
3. Queueing deceleration transitions `(150, 600)`, `(50, 800)`, and `(50, empiricalJamDensity)`
   propagate backward (`< 0`), while congested shocks `(600, 800)` and the congested wave speed at
   `600` equal `-table3ExactWaveSpeed .chennai = -1071 / 149 < 0`. -/
theorem chennai_moc_shocks :
    let ωCh := table3ExactWaveSpeed .chennai
    let qTab := smuldersFlow (table3VMax .chennai) (table3VCrit .chennai)
      (table3KCrit .chennai) empiricalJamDensity ωCh
    MeasureTheory.SatisfiesOleinikChordCondition qTab
        (TauCeti.PDE.rankineHugoniotSpeed qTab 50 150) 50 150 ∧
      MeasureTheory.SatisfiesOleinikChordCondition qTab
        (TauCeti.PDE.rankineHugoniotSpeed qTab 50 600) 50 600 ∧
      TauCeti.PDE.rankineHugoniotSpeed qTab 50 150 = 445 / 17 ∧
      0 < TauCeti.PDE.rankineHugoniotSpeed qTab 50 150 ∧
      TauCeti.PDE.IsStrictLaxShock qTab 50 150 ∧
      TauCeti.PDE.rankineHugoniotSpeed qTab 150 600 < 0 ∧
      TauCeti.PDE.rankineHugoniotSpeed qTab 50 800 < 0 ∧
      TauCeti.PDE.rankineHugoniotSpeed qTab 50 empiricalJamDensity < 0 ∧
      TauCeti.PDE.rankineHugoniotSpeed qTab 600 800 = -ωCh ∧
      smuldersWaveSpeed (table3VMax .chennai) (table3VCrit .chennai)
        (table3KCrit .chennai) ωCh 600 = -ωCh ∧
      -ωCh = -1071 / 149 ∧
      -ωCh < 0 := by
  intro ωCh qTab
  have hJam : empiricalJamDensity = 1000 := empiricalJamDensity_def
  have hconc_tab := concaveOn_table3ExactStreamFlow .chennai
  have hol_150 : MeasureTheory.SatisfiesOleinikChordCondition qTab
      (TauCeti.PDE.rankineHugoniotSpeed qTab 50 150) 50 150 :=
    satisfiesOleinikChordCondition_of_concaveOn hconc_tab (by norm_num) (by norm_num)
      (by rw [hJam]; norm_num)
  have hol_600 : MeasureTheory.SatisfiesOleinikChordCondition qTab
      (TauCeti.PDE.rankineHugoniotSpeed qTab 50 600) 50 600 :=
    satisfiesOleinikChordCondition_of_concaveOn hconc_tab (by norm_num) (by norm_num)
      (by rw [hJam]; norm_num)
  have hω : ωCh = 1071 / 149 := by
    dsimp [ωCh]; rw [table3ExactWaveSpeed_def, smuldersWaveSpeedParam_def, hJam]; norm_num
  have hq_eq : qTab = smuldersFlow 45 21 255 empiricalJamDensity ωCh := by dsimp [qTab]; simp
  have hs_free : TauCeti.PDE.rankineHugoniotSpeed qTab 50 150 = 445 / 17 := by
    rw [hq_eq, rankineHugoniotSpeed_smuldersFlow_freeFlow ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hlax : TauCeti.PDE.IsStrictLaxShock qTab 50 150 := by
    rw [hq_eq]
    exact (isStrictLaxShock_smuldersFlow_freeFlow (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mpr (by norm_num)
  have hq50 : qTab 50 = 34250 / 17 := by
    rw [hq_eq, smuldersFlow_of_nonneg_of_le (by norm_num) (by norm_num)]; norm_num
  have hq150 : qTab 150 = 78750 / 17 := by
    rw [hq_eq, smuldersFlow_of_nonneg_of_le (by norm_num) (by norm_num)]; norm_num
  have hq600 : qTab 600 = 428400 / 149 := by
    rw [hq_eq, smuldersFlow_of_lt (by norm_num) (by norm_num), hω, hJam]; norm_num
  have hq800 : qTab 800 = 214200 / 149 := by
    rw [hq_eq, smuldersFlow_of_lt (by norm_num) (by norm_num), hω, hJam]; norm_num
  have hs150_600 : TauCeti.PDE.rankineHugoniotSpeed qTab 150 600 < 0 :=
    rankineHugoniotSpeed_neg_of_lt_of_flow_lt (by norm_num) (by rw [hq600, hq150]; norm_num)
  have hs50_800 : TauCeti.PDE.rankineHugoniotSpeed qTab 50 800 < 0 :=
    rankineHugoniotSpeed_neg_of_lt_of_flow_lt (by norm_num) (by rw [hq800, hq50]; norm_num)
  have hs50_jam : TauCeti.PDE.rankineHugoniotSpeed qTab 50 empiricalJamDensity < 0 := by
    rw [hq_eq]
    exact rankineHugoniotSpeed_smuldersFlow_neg_of_jam (by norm_num) (by norm_num) (by norm_num)
      (by rw [hJam]; norm_num) (by dsimp [ωCh]; rw [table3ExactWaveSpeed_def]; simp)
      ⟨by norm_num, by rw [hJam]; norm_num⟩
  have hs600_800 : TauCeti.PDE.rankineHugoniotSpeed qTab 600 800 = -ωCh := by
    rw [hq_eq]
    exact rankineHugoniotSpeed_smuldersFlow_congested (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hwave600 : smuldersWaveSpeed (table3VMax .chennai) (table3VCrit .chennai)
      (table3KCrit .chennai) ωCh 600 = -ωCh := by
    simp only [table3VMax_chennai, table3VCrit_chennai, table3KCrit_chennai]
    exact smuldersWaveSpeed_of_lt (by norm_num)
  exact ⟨hol_150, hol_600, hs_free, by rw [hs_free]; norm_num, hlax, hs150_600, hs50_800,
    hs50_jam, hs600_800, hwave600, by rw [hω]; norm_num, by rw [hω]; norm_num⟩

end ArealContinuumTraffic

end
