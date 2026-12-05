module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.MinNonConservativeWork

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Compiled Source Discrepancy Counterexamples and Sharp Repairs (`arXiv:2407.03435v2`)

Explicit, `sorry`-free counterexamples on genuine carriers (`ODE.vanDerPolDamping`,
`ODE.vanDerPolPotential`, `witnessPotential`, `witnessOrbit`) and sharp repairs for the four
compiled mathematical errata in `RPGyP24-Chaos-v2.tex`, proved
under standard Lean axioms.

## Main declarations

- `erratum1_optimalELTraj_disproof`, `erratum1_witnessOrbit_minWnc_disproof`,
  `erratum1_witnessOrbit_every_traj_gt`, `erratum1_witnessOrbit_admissible_exists`,
  `erratum1_speedLimit_disproof`, `erratum1_optimalELTraj_sharp_repair`, `erratum1_sharp_repair`:
  disproofs and sharp repairs for the spurious `/ 4` denominator in `W_nc^{min}` and speed limits.
- `erratum2_endpoint_vel_disproof`, `erratum2_sharp_repair`: disproof of `C₁ / √(1 - x₁²)` for
  `|x₁| > 1` and sharp repair `repairedEndpointVel` (`C₁ / √(x₁² - 1)`).
- `erratum3_vanDerPol_disproof`, `erratum3_witness_disproof`, `erratum3_sharp_repair`: disproofs
  of `-μ C₁ √(h(x₁)) + x₁` on both van der Pol and `witnessPotential`, repaired via
  `optimalELForce` (`+ μ C₁ √(h(x₁)) + V'(x₁)`).
- `erratum4_initPhi_disproof`, `erratum4_sharp_repair`: disproof of `φ₀ = arctan(x₂₀ / x₁₀)`
  paired with `x₂ ~ -r₀ sin(t + φ₀)`, repaired via `repairedInitPhi`.

## Source correspondence

- `RPGyP24-Chaos-v2.tex` lines 229, 345, 405, 422, 431, 435, 477, 481, 485, and 552.

## Formalization Notes

- Companion machine-verified module for all four items catalogued in
  `README.md#formalization-notes`.
-/

public section

open Filter Set

namespace Papers.arxiv_2407_03435

section PrivateHelpers

private lemma contDiff_vanDerPolDamping : ContDiff ℝ 1 ODE.vanDerPolDamping := by
  rw [show ODE.vanDerPolDamping = fun x : ℝ ↦ x ^ 2 - 1 from funext ODE.vanDerPolDamping_apply]
  exact (contDiff_id.pow 2).sub contDiff_const

private lemma contDiff_vanDerPolPotential : ContDiff ℝ 1 ODE.vanDerPolPotential := by
  rw [show ODE.vanDerPolPotential = fun x : ℝ ↦ x ^ 2 / 2 from
    funext ODE.vanDerPolPotential_apply]
  exact (contDiff_id.pow 2).div_const 2

private lemma even_vanDerPolDamping : Function.Even ODE.vanDerPolDamping := fun x ↦ by
  simp only [ODE.vanDerPolDamping_apply, neg_sq]

private lemma vanDerPolDamping_pos_of_gt {s : ℝ} (hs : 1 < s) : 0 < ODE.vanDerPolDamping s := by
  rw [ODE.vanDerPolDamping_apply]
  nlinarith

private lemma vanDerPolG_lt_of_lt {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    vanDerPolG x < vanDerPolG y := by
  have hy : 1 ≤ y := hx.trans hxy.le
  rw [vanDerPolG_eq_lienardG (by rwa [abs_of_nonneg (zero_le_one.trans hx)]),
    vanDerPolG_eq_lienardG (by rwa [abs_of_nonneg (zero_le_one.trans hy)])]
  exact strictMonoOn_lienardG_Ici zero_lt_one contDiff_vanDerPolDamping.continuous
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hx hy hxy

private lemma vanDerPolG_two_sub_three_sq_pos : 0 < (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
  have hlt : vanDerPolG 2 < vanDerPolG 3 :=
    vanDerPolG_lt_of_lt (by norm_num) (by norm_num)
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)

private lemma lienardG_vanDerPol_two_sub_three_sq :
    (lienardG ODE.vanDerPolDamping 1 2 - lienardG ODE.vanDerPolDamping 1 3) ^ 2 =
      (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
  rw [← vanDerPolG_eq_lienardG (by norm_num : (1 : ℝ) ≤ |2|),
    ← vanDerPolG_eq_lienardG (by norm_num : (1 : ℝ) ≤ |3|)]

private lemma elConstC1_vanDerPol_two_three_pos :
    0 < elConstC1 ODE.vanDerPolDamping 1 2 3 1 := by
  rw [elConstC1_apply, div_one,
    ← vanDerPolG_eq_lienardG (by norm_num : (1 : ℝ) ≤ |2|),
    ← vanDerPolG_eq_lienardG (by norm_num : (1 : ℝ) ≤ |3|)]
  exact sub_pos.mpr (vanDerPolG_lt_of_lt (by norm_num) (by norm_num))

private lemma optimalPos_two_three_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 < optimalPos ODE.vanDerPolDamping 1 2 3 1 t ∧
      optimalPos ODE.vanDerPolDamping 1 2 3 1 t < 3 := by
  have hbr : (1 < (2 : ℝ) ∧ 1 < (3 : ℝ)) ∨ ((2 : ℝ) < -1 ∧ (3 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hbr_le : (1 ≤ (2 : ℝ) ∧ 1 ≤ (3 : ℝ)) ∨ ((2 : ℝ) ≤ -1 ∧ (3 : ℝ) ≤ -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hsm := (strictMono_or_strictAnti_optimalPos zero_lt_one contDiff_vanDerPolDamping.continuous
    even_vanDerPolDamping (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr zero_lt_one).1
    (by norm_num)
  have h0 := optimalPos_zero zero_lt_one contDiff_vanDerPolDamping.continuous
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr_le zero_lt_one
  have h1 := optimalPos_tf zero_lt_one contDiff_vanDerPolDamping.continuous
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr_le zero_lt_one
  exact ⟨by linarith [h0, hsm ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1],
    by linarith [h1, hsm ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2]⟩

private lemma force_ne_of_isDrivenLienardTraj {μ : ℝ} {h V F₁ F₂ : ℝ → ℝ} {tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htf : 0 < tf) (htraj₁ : IsDrivenLienardTraj μ h V F₁ tf x)
    (htraj₂ : IsDrivenLienardTraj μ h V F₂ tf x)
    (hne : ∀ t ∈ Ioo 0 tf, F₁ t ≠ F₂ t) : False := by
  obtain ⟨B₁, hd₁⟩ := (isDrivenLienardTraj_iff.mp htraj₁).2.2.2.2
  obtain ⟨B₂, hd₂⟩ := (isDrivenLienardTraj_iff.mp htraj₂).2.2.2.2
  have hinf : (Ioo 0 tf \ ((B₁ ∪ B₂ : Finset ℝ) : Set ℝ)).Nonempty :=
    ((Ioo_infinite htf).sdiff (B₁ ∪ B₂).finite_toSet).nonempty
  obtain ⟨t, ht_ioo, ht_not⟩ := hinf
  have ht₁ : t ∈ Ioo 0 tf \ (B₁ : Set ℝ) :=
    ⟨ht_ioo, fun hmem ↦ ht_not (Finset.mem_coe.mpr (Finset.mem_union_left B₂ hmem))⟩
  have ht₂ : t ∈ Ioo 0 tf \ (B₂ : Set ℝ) :=
    ⟨ht_ioo, fun hmem ↦ ht_not (Finset.mem_coe.mpr (Finset.mem_union_right B₁ hmem))⟩
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    ((hd₁ t ht₁).unique (hd₂ t ht₂))
  rw [ODE.drivenLienardField_one_coord, ODE.drivenLienardField_one_coord] at heq
  exact hne t ht_ioo (by linarith)

private lemma exists_time_force_eq_of_isDrivenLienardTraj {μ : ℝ} {h V F F_opt : ℝ → ℝ}
    {tf : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htf : 0 < tf) (htraj : IsDrivenLienardTraj μ h V F tf x)
    (htraj_opt : IsDrivenLienardTraj μ h V F_opt tf x) :
    ∃ t ∈ Ioo 0 tf, F t = F_opt t := by
  obtain ⟨B₁, hd₁⟩ := (isDrivenLienardTraj_iff.mp htraj).2.2.2.2
  obtain ⟨B₂, hd₂⟩ := (isDrivenLienardTraj_iff.mp htraj_opt).2.2.2.2
  obtain ⟨t, ht_ioo, ht_not⟩ := ((Ioo_infinite htf).sdiff (B₁ ∪ B₂).finite_toSet).nonempty
  have ht₁ : t ∈ Ioo 0 tf \ (B₁ : Set ℝ) :=
    ⟨ht_ioo, fun hmem ↦ ht_not (Finset.mem_coe.mpr (Finset.mem_union_left B₂ hmem))⟩
  have ht₂ : t ∈ Ioo 0 tf \ (B₂ : Set ℝ) :=
    ⟨ht_ioo, fun hmem ↦ ht_not (Finset.mem_coe.mpr (Finset.mem_union_right B₁ hmem))⟩
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    ((hd₁ t ht₁).unique (hd₂ t ht₂))
  rw [ODE.drivenLienardField_one_coord, ODE.drivenLienardField_one_coord] at heq
  exact ⟨t, ht_ioo, by linarith⟩

end PrivateHelpers

/-! ### 1. Erratum 1: Spurious Factor `4` in Denominator of `W_nc^{min}` and Speed Limits -/

section Erratum1

/-- Printed Euler–Lagrange work formula carrying the spurious factor `4` in the denominator. -/
noncomputable def paperWncELFormula (μ : ℝ) (g : ℝ → ℝ) (x₁₀ x₁f tf : ℝ) : ℝ :=
  μ * (g x₁f - g x₁₀) ^ 2 / (4 * tf)

theorem paperWncELFormula_def (μ : ℝ) (g : ℝ → ℝ) (x₁₀ x₁f tf : ℝ) :
    paperWncELFormula μ g x₁₀ x₁f tf = μ * (g x₁f - g x₁₀) ^ 2 / (4 * tf) := by
  unfold paperWncELFormula; rfl

@[simp, grind =]
theorem paperWncELFormula_apply (μ : ℝ) (g : ℝ → ℝ) (x₁₀ x₁f tf : ℝ) :
    paperWncELFormula μ g x₁₀ x₁f tf = μ * (g x₁f - g x₁₀) ^ 2 / (4 * tf) := by
  unfold paperWncELFormula; rfl

/-- Printed minimum non-conservative work formula carrying the spurious factor `4`. -/
noncomputable def paperMinWnc (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) : ℝ :=
  μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * tf) * heaviside (|x₁₀| - xmax)

theorem paperMinWnc_def (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    paperMinWnc μ h b xmax tf x₁₀ =
      μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * tf) * heaviside (|x₁₀| - xmax) := by
  unfold paperMinWnc; rfl

@[simp, grind =]
theorem paperMinWnc_apply (μ : ℝ) (h : ℝ → ℝ) (b xmax tf x₁₀ : ℝ) :
    paperMinWnc μ h b xmax tf x₁₀ =
      μ * (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * tf) * heaviside (|x₁₀| - xmax) := by
  unfold paperMinWnc; rfl

/-- Printed scaled-time minimum non-conservative work formula carrying the spurious factor `4`. -/
noncomputable def paperMinWncScaled (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) : ℝ :=
  (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - xmax)

theorem paperMinWncScaled_def (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) :
    paperMinWncScaled h b xmax sf x₁₀ =
      (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - xmax) := by
  unfold paperMinWncScaled; rfl

@[simp, grind =]
theorem paperMinWncScaled_apply (h : ℝ → ℝ) (b xmax sf x₁₀ : ℝ) :
    paperMinWncScaled h b xmax sf x₁₀ =
      (lienardG h b xmax - lienardG h b |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - xmax) := by
  unfold paperMinWncScaled; rfl

/-- Printed small-damping minimum work formula carrying the spurious factor `4`. -/
noncomputable def paperSmallDampingMinWnc (sf x₁₀ : ℝ) : ℝ :=
  (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - 2)

theorem paperSmallDampingMinWnc_def (sf x₁₀ : ℝ) :
    paperSmallDampingMinWnc sf x₁₀ =
      (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - 2) := by
  unfold paperSmallDampingMinWnc; rfl

@[simp, grind =]
theorem paperSmallDampingMinWnc_apply (sf x₁₀ : ℝ) :
    paperSmallDampingMinWnc sf x₁₀ =
      (vanDerPolG 2 - vanDerPolG |x₁₀|) ^ 2 / (4 * sf) * heaviside (|x₁₀| - 2) := by
  unfold paperSmallDampingMinWnc; rfl

/-- Printed speed-limit lower bound carrying the spurious factor `4` in the denominator. -/
noncomputable def paperSpeedLimitBound (g : ℝ → ℝ) (xmax x₁₀ : ℝ) : ℝ :=
  (g xmax - g |x₁₀|) ^ 2 / 4 * heaviside (|x₁₀| - xmax)

theorem paperSpeedLimitBound_def (g : ℝ → ℝ) (xmax x₁₀ : ℝ) :
    paperSpeedLimitBound g xmax x₁₀ = (g xmax - g |x₁₀|) ^ 2 / 4 * heaviside (|x₁₀| - xmax) := by
  unfold paperSpeedLimitBound; rfl

@[simp, grind =]
theorem paperSpeedLimitBound_apply (g : ℝ → ℝ) (xmax x₁₀ : ℝ) :
    paperSpeedLimitBound g xmax x₁₀ = (g xmax - g |x₁₀|) ^ 2 / 4 * heaviside (|x₁₀| - xmax) := by
  unfold paperSpeedLimitBound; rfl

/-- Printed minimum scaled synchronization time carrying the spurious factor `4`. -/
noncomputable def paperSpeedLimitTime (g : ℝ → ℝ) (xmax x₁₀ Wnc : ℝ) : ℝ :=
  (g xmax - g |x₁₀|) ^ 2 / (4 * Wnc) * heaviside (|x₁₀| - xmax)

theorem paperSpeedLimitTime_def (g : ℝ → ℝ) (xmax x₁₀ Wnc : ℝ) :
    paperSpeedLimitTime g xmax x₁₀ Wnc =
      (g xmax - g |x₁₀|) ^ 2 / (4 * Wnc) * heaviside (|x₁₀| - xmax) := by
  unfold paperSpeedLimitTime; rfl

@[simp, grind =]
theorem paperSpeedLimitTime_apply (g : ℝ → ℝ) (xmax x₁₀ Wnc : ℝ) :
    paperSpeedLimitTime g xmax x₁₀ Wnc =
      (g xmax - g |x₁₀|) ^ 2 / (4 * Wnc) * heaviside (|x₁₀| - xmax) := by
  unfold paperSpeedLimitTime; rfl

/-- Counterexample to the printed Euler–Lagrange non-conservative work formula on the van der Pol
oscillator at `(x₁₀, x₁f, t_f, μ) = (3, 2, 1, 1)`: `optimalELTraj` is an admissible dissipative
trajectory whose true work `μ C₁² t_f = (g(2) - g(3))²` is four times the printed `/ 4` value. -/
theorem erratum1_optimalELTraj_disproof :
    ∃ F : ℝ → ℝ,
      IsDrivenLienardTraj 1 ODE.vanDerPolDamping ODE.vanDerPolPotential F 1
        (optimalELTraj ODE.vanDerPolDamping 1 3 2 1) ∧
      optimalELTraj ODE.vanDerPolDamping 1 3 2 1 0 0 = 3 ∧
      optimalELTraj ODE.vanDerPolDamping 1 3 2 1 1 0 = 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ |optimalELTraj ODE.vanDerPolDamping 1 3 2 1 t 0|) ∧
      paperWncELFormula 1 vanDerPolG 3 2 1 <
        nonConservativeWork 1 ODE.vanDerPolDamping 1
          (optimalELTraj ODE.vanDerPolDamping 1 3 2 1) ∧
      nonConservativeWork 1 ODE.vanDerPolDamping 1
          (optimalELTraj ODE.vanDerPolDamping 1 3 2 1) =
        (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
  have hbr : (1 < (3 : ℝ) ∧ 1 < (2 : ℝ)) ∨ ((3 : ℝ) < -1 ∧ (2 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hbr_le : (1 ≤ (3 : ℝ) ∧ 1 ≤ (2 : ℝ)) ∨ ((3 : ℝ) ≤ -1 ∧ (2 : ℝ) ≤ -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have htraj := isDrivenLienardTraj_optimalELTraj (μ := 1) (V := ODE.vanDerPolPotential)
    zero_lt_one contDiff_vanDerPolDamping even_vanDerPolDamping
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) contDiff_vanDerPolPotential hbr zero_lt_one
  have hwork := nonConservativeWork_optimalELTraj_eq (μ := 1) zero_lt_one
    contDiff_vanDerPolDamping.continuous even_vanDerPolDamping
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr zero_lt_one
  rw [one_mul, div_one, lienardG_vanDerPol_two_sub_three_sq] at hwork
  have hpos : 0 < (vanDerPolG 2 - vanDerPolG 3) ^ 2 := vanDerPolG_two_sub_three_sq_pos
  refine ⟨_, htraj, ?_, ?_, ?_, ?_, hwork⟩
  · rw [optimalELTraj_zero zero_lt_one contDiff_vanDerPolDamping.continuous
      (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr_le zero_lt_one, ODE.vec2_zero]
  · rw [optimalELTraj_tf zero_lt_one contDiff_vanDerPolDamping.continuous
      (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr_le zero_lt_one, ODE.vec2_zero]
  · intro t ht
    rw [optimalELTraj_apply, ODE.vec2_zero]
    exact (optimalPos_abs_gt_of_strict zero_lt_one contDiff_vanDerPolDamping.continuous
      (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) hbr zero_lt_one ht).le
  · rw [paperWncELFormula_apply, hwork]
    linarith

/-- Disproof on `witnessOrbit` (`limitCycleMaxAmp witnessOrbit = 2`) at `x₁₀ = 3, t_f = 1, μ = 1`:
the printed `/ 4` formulas `paperMinWnc`, `paperMinWncScaled`, and `paperSmallDampingMinWnc` are
strictly one quarter of the exact minimal work `minWnc`, `minWncScaled`, and
`smallDampingMinWnc`. -/
theorem erratum1_witnessOrbit_minWnc_disproof :
    paperMinWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 <
        minWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 ∧
      minWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 =
        4 * paperMinWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 ∧
      paperMinWncScaled ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 <
        minWncScaled ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 ∧
      paperSmallDampingMinWnc 1 3 < smallDampingMinWnc 1 3 := by
  have hmax : limitCycleMaxAmp witnessOrbit = 2 := limitCycleMaxAmp_witness
  have hgt : limitCycleMaxAmp witnessOrbit < |(3 : ℝ)| := by
    rw [hmax, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hpos : 0 < (vanDerPolG 2 - vanDerPolG 3) ^ 2 := vanDerPolG_two_sub_three_sq_pos
  have hp1 : paperMinWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 =
      (vanDerPolG 2 - vanDerPolG 3) ^ 2 / 4 := by
    rw [paperMinWnc_apply, hmax, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one, one_mul, mul_one,
      lienardG_vanDerPol_two_sub_three_sq]
  have hm1 : minWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 =
      (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
    rw [minWnc_of_abs_gt hgt, hmax, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      one_mul, div_one, lienardG_vanDerPol_two_sub_three_sq]
  have hp2 : paperMinWncScaled ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 =
      (vanDerPolG 2 - vanDerPolG 3) ^ 2 / 4 := by
    rw [paperMinWncScaled_apply, hmax, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one, mul_one, lienardG_vanDerPol_two_sub_three_sq]
  have hm2 : minWncScaled ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 =
      (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
    rw [minWncScaled_of_abs_gt hgt, hmax, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      div_one, lienardG_vanDerPol_two_sub_three_sq]
  have hp3 : paperSmallDampingMinWnc 1 3 = (vanDerPolG 2 - vanDerPolG 3) ^ 2 / 4 := by
    rw [paperSmallDampingMinWnc_apply, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one, mul_one]
  have hm3 : smallDampingMinWnc 1 3 = (vanDerPolG 2 - vanDerPolG 3) ^ 2 := by
    rw [smallDampingMinWnc_of_abs_gt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), div_one]
  rw [hp1, hm1, hp2, hm2, hp3, hm3]
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

/-- Universal disproof on `witnessOrbit`: EVERY admissible dissipative trajectory starting at
`x 0 0 = 3` and reaching `witnessOrbit t_lc` at `t_f = 1` has non-conservative work strictly
above the printed `/ 4` formulas `paperMinWnc` and `paperSmallDampingMinWnc`. -/
theorem erratum1_witnessOrbit_every_traj_gt
    {F : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t_lc : ℝ}
    (htraj : IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential F 1 x)
    (hx0 : x 0 0 = 3) (hxf : x 1 = witnessOrbit t_lc)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ |x t 0|) :
    paperMinWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 <
        nonConservativeWork 1 ODE.vanDerPolDamping 1 x ∧
      paperSmallDampingMinWnc 1 3 < nonConservativeWork 1 ODE.vanDerPolDamping 1 x := by
  have hmin := minWnc_le_nonConservativeWork isLienard_witness hasUniquePositiveRoot_vanDerPol
    isSymmLienardLimitCycle_witness zero_lt_one htraj hxf hdom
  rw [hx0] at hmin
  obtain ⟨h1, -, -, h3⟩ := erratum1_witnessOrbit_minWnc_disproof
  have hsm_eq : smallDampingMinWnc 1 3 =
      minWnc 1 ODE.vanDerPolDamping 1 (limitCycleMaxAmp witnessOrbit) 1 3 := by
    have hgt : limitCycleMaxAmp witnessOrbit < |(3 : ℝ)| := by
      rw [limitCycleMaxAmp_witness, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num
    rw [smallDampingMinWnc_of_abs_gt (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num),
      minWnc_of_abs_gt hgt, limitCycleMaxAmp_witness, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      one_mul, div_one, div_one, lienardG_vanDerPol_two_sub_three_sq]
  exact ⟨h1.trans_le hmin, (h3.trans_eq hsm_eq).trans_le hmin⟩

/-- Non-vacuity witness for `erratum1_witnessOrbit_every_traj_gt`: there exist admissible
dissipative driven Liénard trajectories from `x₁₀ = 3` reaching `witnessOrbit` at `t_f = 1`. -/
theorem erratum1_witnessOrbit_admissible_exists :
    ∃ F x t_lc,
      IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential F 1 x ∧
      x 0 0 = 3 ∧ x 1 = witnessOrbit t_lc ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ |x t 0|) := by
  obtain ⟨t_lc, -, hev, -⟩ := minWnc_achievable_on_limitCycle (x₂₀ := 0) isLienard_witness
    hasUniquePositiveRoot_vanDerPol isSymmLienardLimitCycle_witness zero_lt_one
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num)
  obtain ⟨ε, htraj, hx0, hxf, hdom⟩ := hev.exists
  exact ⟨_, _, t_lc, htraj, by rw [hx0, ODE.vec2_zero], hxf, fun t ht ↦ (hdom t ht).le⟩

/-- Disproof of the printed speed-limit expressions (`s_f W_nc` vs `(g(2) - g(|x₁₀|))² / 4` and
`s_f^{min}`): the `/ 4` bound is strictly smaller than `s_f W_nc` on both `optimalELTraj` and
every admissible dissipative trajectory reaching `witnessOrbit`, and the printed minimum scaled
time `s_f^{min} = 1 / 4` for `W₀ = (g(2) - g(3))²` cannot be met by any admissible trajectory. -/
theorem erratum1_speedLimit_disproof :
    paperSpeedLimitBound vanDerPolG 2 3 <
        (1 / 1 : ℝ) * nonConservativeWork 1 ODE.vanDerPolDamping 1
          (optimalELTraj ODE.vanDerPolDamping 1 3 2 1) ∧
      (∀ {F : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t_lc : ℝ},
        IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential F 1 x →
        x 0 0 = 3 → x 1 = witnessOrbit t_lc → (∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ |x t 0|) →
        paperSpeedLimitBound (lienardG ODE.vanDerPolDamping 1) (limitCycleMaxAmp witnessOrbit) 3 <
            (1 / 1 : ℝ) * nonConservativeWork 1 ODE.vanDerPolDamping 1 x ∧
          paperSpeedLimitBound vanDerPolG 2 3 <
            (1 / 1 : ℝ) * nonConservativeWork 1 ODE.vanDerPolDamping 1 x) ∧
      paperSpeedLimitTime vanDerPolG (limitCycleMaxAmp witnessOrbit) 3
          ((vanDerPolG 2 - vanDerPolG 3) ^ 2) = 1 / 4 ∧
      (∀ {F : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t_lc : ℝ},
        IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential F (1 / 4) x →
        x 0 0 = 3 → x (1 / 4) = witnessOrbit t_lc →
        (∀ t ∈ Icc (0 : ℝ) (1 / 4), 1 ≤ |x t 0|) →
        (vanDerPolG 2 - vanDerPolG 3) ^ 2 <
          nonConservativeWork 1 ODE.vanDerPolDamping (1 / 4) x) := by
  have hpos : 0 < (vanDerPolG 2 - vanDerPolG 3) ^ 2 := vanDerPolG_two_sub_three_sq_pos
  have hpb : paperSpeedLimitBound vanDerPolG 2 3 = (vanDerPolG 2 - vanDerPolG 3) ^ 2 / 4 := by
    rw [paperSpeedLimitBound_apply, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one]
  have hpbl : paperSpeedLimitBound (lienardG ODE.vanDerPolDamping 1)
      (limitCycleMaxAmp witnessOrbit) 3 = (vanDerPolG 2 - vanDerPolG 3) ^ 2 / 4 := by
    rw [paperSpeedLimitBound_apply, limitCycleMaxAmp_witness,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), heaviside_of_pos (by norm_num), mul_one,
      lienardG_vanDerPol_two_sub_three_sq]
  obtain ⟨_, -, -, -, -, -, hwork⟩ := erratum1_optimalELTraj_disproof
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpb, hwork]; linarith
  · intro F x t_lc htraj hx0 hxf hdom
    have hsl := speedLimit_Wnc isLienard_witness hasUniquePositiveRoot_vanDerPol
      isSymmLienardLimitCycle_witness zero_lt_one htraj hxf hdom
    rw [hx0, limitCycleMaxAmp_witness, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one, lienardG_vanDerPol_two_sub_three_sq] at hsl
    exact ⟨by linarith [hpbl], by linarith [hpb]⟩
  · rw [paperSpeedLimitTime_apply, limitCycleMaxAmp_witness,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), heaviside_of_pos (by norm_num), mul_one,
      div_eq_mul_inv, mul_inv, mul_comm (4 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul, one_div]
  · intro F x t_lc htraj hx0 hxf hdom
    have hsl := speedLimit_Wnc isLienard_witness hasUniquePositiveRoot_vanDerPol
      isSymmLienardLimitCycle_witness (by norm_num : (0 : ℝ) < 1 / 4) htraj hxf hdom
    rw [hx0, limitCycleMaxAmp_witness, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      heaviside_of_pos (by norm_num), mul_one, lienardG_vanDerPol_two_sub_three_sq] at hsl
    linarith

/-- Sharp repair for the Euler–Lagrange non-conservative work formula without the spurious factor
`4` in the denominator. -/
theorem erratum1_optimalELTraj_sharp_repair {μ : ℝ} {h : ℝ → ℝ} {b x₁₀ x₁f tf : ℝ}
    (hb : 0 < b) (hh : Continuous h) (heven : Function.Even h) (hh_pos : ∀ s, b < s → 0 < h s)
    (hbranch : (b < x₁₀ ∧ b < x₁f) ∨ (x₁₀ < -b ∧ x₁f < -b)) (htf : 0 < tf) :
    nonConservativeWork μ h tf (optimalELTraj h b x₁₀ x₁f tf) =
      μ * (lienardG h b x₁f - lienardG h b x₁₀) ^ 2 / tf :=
  nonConservativeWork_optimalELTraj_eq hb hh heven hh_pos hbranch htf

/-- Sharp repair for Erratum 1: global optimality `minWnc ≤ W_nc` and speed-limit inequality
`s_f W_nc ≥ (g(x_LC^{max}) - g(|x₁₀|))² H(|x₁₀| - x_LC^{max})` without the spurious factor `4`. -/
theorem erratum1_sharp_repair {μ : ℝ} {h V F : ℝ → ℝ} {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T tf t_lc : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ODE.IsLienard μ h V) (hb : HasUniquePositiveRoot h b)
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (htf : 0 < tf)
    (htraj : IsDrivenLienardTraj μ h V F tf x) (hxf : x tf = γ t_lc)
    (hdom : ∀ t ∈ Icc 0 tf, b ≤ |x t 0|) :
    minWnc μ h b (limitCycleMaxAmp γ) tf (x 0 0) ≤ nonConservativeWork μ h tf x ∧
      (lienardG h b (limitCycleMaxAmp γ) - lienardG h b |x 0 0|) ^ 2 *
          heaviside (|x 0 0| - limitCycleMaxAmp γ) ≤
        (tf / μ) * nonConservativeWork μ h tf x :=
  ⟨minWnc_le_nonConservativeWork hL hb hγ htf htraj hxf hdom,
    speedLimit_Wnc hL hb hγ htf htraj hxf hdom⟩

end Erratum1

/-! ### 2. Erratum 2: `√(1 - x₁²)` Inside Square Root for Endpoint Velocities -/

section Erratum2

/-- Printed initial/final velocity formula `C₁ / √(1 - x₁²)` with inverted radicand. -/
noncomputable def paperEndpointVel (C₁ x₁ : ℝ) : ℝ :=
  C₁ / Real.sqrt (1 - x₁ ^ 2)

theorem paperEndpointVel_def (C₁ x₁ : ℝ) :
    paperEndpointVel C₁ x₁ = C₁ / Real.sqrt (1 - x₁ ^ 2) := by
  unfold paperEndpointVel; rfl

@[simp, grind =]
theorem paperEndpointVel_apply (C₁ x₁ : ℝ) :
    paperEndpointVel C₁ x₁ = C₁ / Real.sqrt (1 - x₁ ^ 2) := by
  unfold paperEndpointVel; rfl

/-- Repaired initial/final velocity formula `C₁ / √(x₁² - 1)` for `|x₁| > 1`. -/
noncomputable def repairedEndpointVel (C₁ x₁ : ℝ) : ℝ :=
  C₁ / Real.sqrt (x₁ ^ 2 - 1)

theorem repairedEndpointVel_def (C₁ x₁ : ℝ) :
    repairedEndpointVel C₁ x₁ = C₁ / Real.sqrt (x₁ ^ 2 - 1) := by
  unfold repairedEndpointVel; rfl

@[simp, grind =]
theorem repairedEndpointVel_apply (C₁ x₁ : ℝ) :
    repairedEndpointVel C₁ x₁ = C₁ / Real.sqrt (x₁ ^ 2 - 1) := by
  unfold repairedEndpointVel; rfl

/-- Counterexample to the printed endpoint velocity formula `C₁ / √(1 - x₁²)` at
`(x₁₀, x₁f, t_f) = (2, 3, 1)`: under real `Real.sqrt`, `1 - 2² < 0` and `1 - 3² < 0` give `0`,
whereas both true endpoint derivatives are strictly positive. -/
theorem erratum2_endpoint_vel_disproof :
    let C₁ := elConstC1 ODE.vanDerPolDamping 1 2 3 1
    0 < deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 0 ∧
      0 < deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 1 ∧
      C₁ / Real.sqrt (1 - (2 : ℝ) ^ 2) = 0 ∧
      C₁ / Real.sqrt (1 - (3 : ℝ) ^ 2) = 0 ∧
      deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 0 ≠ C₁ / Real.sqrt (1 - (2 : ℝ) ^ 2) ∧
      deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 1 ≠ C₁ / Real.sqrt (1 - (3 : ℝ) ^ 2) := by
  have hbr : (1 < (2 : ℝ) ∧ 1 < (3 : ℝ)) ∨ ((2 : ℝ) < -1 ∧ (3 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  obtain ⟨hd0, hd1⟩ := optimalPos_endpoint_vel_vanDerPol hbr zero_lt_one
  have hC1 : 0 < elConstC1 ODE.vanDerPolDamping 1 2 3 1 := elConstC1_vanDerPol_two_three_pos
  have hd0_pos : 0 < deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 0 := by
    rw [hd0]; exact div_pos hC1 (Real.sqrt_pos.mpr (by norm_num))
  have hd1_pos : 0 < deriv (optimalPos ODE.vanDerPolDamping 1 2 3 1) 1 := by
    rw [hd1]; exact div_pos hC1 (Real.sqrt_pos.mpr (by norm_num))
  have hz2 : elConstC1 ODE.vanDerPolDamping 1 2 3 1 / Real.sqrt (1 - (2 : ℝ) ^ 2) = 0 := by
    rw [Real.sqrt_eq_zero_of_nonpos (by norm_num), div_zero]
  have hz3 : elConstC1 ODE.vanDerPolDamping 1 2 3 1 / Real.sqrt (1 - (3 : ℝ) ^ 2) = 0 := by
    rw [Real.sqrt_eq_zero_of_nonpos (by norm_num), div_zero]
  exact ⟨hd0_pos, hd1_pos, hz2, hz3, by linarith, by linarith⟩

/-- Sharp repair for Erratum 2: for every same-branch pair `(x₁₀, x₁f)` in `{|x₁| > 1}` and
`t_f > 0`, the endpoint velocities equal `C₁ / √(x₁₀² - 1)` and `C₁ / √(x₁f² - 1)`. -/
theorem erratum2_sharp_repair {x₁₀ x₁f tf : ℝ}
    (hbranch : (1 < x₁₀ ∧ 1 < x₁f) ∨ (x₁₀ < -1 ∧ x₁f < -1)) (htf : 0 < tf) :
    deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf) 0 =
        repairedEndpointVel (elConstC1 ODE.vanDerPolDamping 1 x₁₀ x₁f tf) x₁₀ ∧
      deriv (optimalPos ODE.vanDerPolDamping 1 x₁₀ x₁f tf) tf =
        repairedEndpointVel (elConstC1 ODE.vanDerPolDamping 1 x₁₀ x₁f tf) x₁f := by
  simpa only [repairedEndpointVel_apply] using optimalPos_endpoint_vel_vanDerPol hbranch htf

end Erratum2

/-! ### 3. Erratum 3: Wrong Damping Sign `-μ C₁ √(h(x₁))` and `+ x₁` in Liénard `F_EL` -/

section Erratum3

/-- Printed general-Liénard Euler–Lagrange driving force carrying the wrong damping sign
`-μ C₁ √(h(x₁))` and specialized linear restoring term `+ x₁` in place of `+ V'(x₁)`. -/
noncomputable def paperLienardELForce (μ : ℝ) (h : ℝ → ℝ) (C₁ x₁ : ℝ) : ℝ :=
  -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) - μ * C₁ * Real.sqrt (h x₁) + x₁

theorem paperLienardELForce_def (μ : ℝ) (h : ℝ → ℝ) (C₁ x₁ : ℝ) :
    paperLienardELForce μ h C₁ x₁ =
      -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) - μ * C₁ * Real.sqrt (h x₁) + x₁ := by
  unfold paperLienardELForce; rfl

@[simp, grind =]
theorem paperLienardELForce_apply (μ : ℝ) (h : ℝ → ℝ) (C₁ x₁ : ℝ) :
    paperLienardELForce μ h C₁ x₁ =
      -C₁ ^ 2 * deriv h x₁ / (2 * h x₁ ^ 2) - μ * C₁ * Real.sqrt (h x₁) + x₁ := by
  unfold paperLienardELForce; rfl

/-- Counterexample on the van der Pol oscillator (`ODE.vanDerPolDamping`, `ODE.vanDerPolPotential`,
`x₁₀ = 2, x₁f = 3, μ = 1, t_f = 1`): `paperLienardELForce` disagrees pointwise with
`optimalELForce`, fails `IsDrivenLienardTraj` on `optimalELTraj`, and no driven Liénard
trajectory along `optimalELTraj` can match `paperLienardELForce` everywhere on `(0, 1)`. -/
theorem erratum3_vanDerPol_disproof :
    let C₁ := elConstC1 ODE.vanDerPolDamping 1 2 3 1
    let x₁ := optimalPos ODE.vanDerPolDamping 1 2 3 1
    let x := optimalELTraj ODE.vanDerPolDamping 1 2 3 1
    paperLienardELForce 1 ODE.vanDerPolDamping C₁ 2 <
        optimalELForce 1 ODE.vanDerPolDamping ODE.vanDerPolPotential C₁ 2 ∧
      ¬ IsDrivenLienardTraj 1 ODE.vanDerPolDamping ODE.vanDerPolPotential
          (fun t ↦ paperLienardELForce 1 ODE.vanDerPolDamping C₁ (x₁ t)) 1 x ∧
      (∀ F : ℝ → ℝ,
        IsDrivenLienardTraj 1 ODE.vanDerPolDamping ODE.vanDerPolPotential F 1 x →
        ∃ t ∈ Ioo (0 : ℝ) 1,
          F t ≠ paperLienardELForce 1 ODE.vanDerPolDamping C₁ (x₁ t)) := by
  have hbr : (1 < (2 : ℝ) ∧ 1 < (3 : ℝ)) ∨ ((2 : ℝ) < -1 ∧ (3 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hC1 : 0 < elConstC1 ODE.vanDerPolDamping 1 2 3 1 := elConstC1_vanDerPol_two_three_pos
  have htraj_opt := isDrivenLienardTraj_optimalELTraj (μ := 1) (V := ODE.vanDerPolPotential)
    zero_lt_one contDiff_vanDerPolDamping even_vanDerPolDamping
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) contDiff_vanDerPolPotential hbr zero_lt_one
  have hlt_all : ∀ s : ℝ, 1 < s →
      paperLienardELForce 1 ODE.vanDerPolDamping (elConstC1 ODE.vanDerPolDamping 1 2 3 1) s <
        optimalELForce 1 ODE.vanDerPolDamping ODE.vanDerPolPotential
          (elConstC1 ODE.vanDerPolDamping 1 2 3 1) s := fun s hs ↦ by
    rw [paperLienardELForce_apply, optimalELForce_apply, ODE.deriv_vanDerPolPotential]
    have hsq : 0 < Real.sqrt (ODE.vanDerPolDamping s) :=
      Real.sqrt_pos.mpr (vanDerPolDamping_pos_of_gt hs)
    linarith [mul_pos hC1 hsq]
  refine ⟨hlt_all 2 (by norm_num), fun hpaper ↦ ?_, fun F hF ↦ ?_⟩
  · exact force_ne_of_isDrivenLienardTraj zero_lt_one hpaper htraj_opt fun t ht ↦
      (hlt_all _ (one_lt_two.trans (optimalPos_two_three_mem_Ioo ht).1)).ne
  · obtain ⟨t, ht_ioo, ht_eq⟩ :=
      exists_time_force_eq_of_isDrivenLienardTraj zero_lt_one hF htraj_opt
    exact ⟨t, ht_ioo, ht_eq ▸
      (hlt_all _ (one_lt_two.trans (optimalPos_two_three_mem_Ioo ht_ioo).1)).ne'⟩

/-- Counterexample on `isLienard_witness` (`witnessPotential`, `ODE.vanDerPolDamping`, `μ = 1`):
`deriv witnessPotential x₁ ≠ x₁` (for example `183 / 16 ≠ 3` at `x₁ = 3`), causing
`paperLienardELForce` to fail even at `C₁ = 0` (`x₁₀ = x₁f = 3`) and along the moving trajectory
`(x₁₀, x₁f, t_f) = (2, 3, 1)`. -/
theorem erratum3_witness_disproof :
    let C₁ := elConstC1 ODE.vanDerPolDamping 1 2 3 1
    let x₁ := optimalPos ODE.vanDerPolDamping 1 2 3 1
    let x := optimalELTraj ODE.vanDerPolDamping 1 2 3 1
    deriv witnessPotential 3 ≠ 3 ∧
      ¬ IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential
          (fun t ↦ paperLienardELForce 1 ODE.vanDerPolDamping 0
            (optimalPos ODE.vanDerPolDamping 1 3 3 1 t))
          1 (optimalELTraj ODE.vanDerPolDamping 1 3 3 1) ∧
      ¬ IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential
          (fun t ↦ paperLienardELForce 1 ODE.vanDerPolDamping C₁ (x₁ t)) 1 x ∧
      (∀ F : ℝ → ℝ, IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential F 1 x →
        ∃ t ∈ Ioo (0 : ℝ) 1,
          F t ≠ paperLienardELForce 1 ODE.vanDerPolDamping C₁ (x₁ t)) := by
  have hbr : (1 < (2 : ℝ) ∧ 1 < (3 : ℝ)) ∨ ((2 : ℝ) < -1 ∧ (3 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  have hC1 : 0 < elConstC1 ODE.vanDerPolDamping 1 2 3 1 := elConstC1_vanDerPol_two_three_pos
  have hdv3 : deriv witnessPotential 3 ≠ 3 := by
    rw [deriv_witnessPotential]; norm_num
  have htraj_const := isDrivenLienardTraj_optimalELTraj_const (μ := 1) (V := witnessPotential)
    (b := 1) (x₁₀ := 3) zero_lt_one contDiff_vanDerPolDamping.continuous
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) (Or.inl (by norm_num)) zero_lt_one
  have htraj_opt := isDrivenLienardTraj_optimalELTraj (μ := 1) (V := witnessPotential)
    zero_lt_one contDiff_vanDerPolDamping even_vanDerPolDamping
    (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs) (isLienard_witness.contDiff_V.of_le (by norm_num))
    hbr zero_lt_one
  have hlt_all : ∀ s : ℝ, 2 < s →
      paperLienardELForce 1 ODE.vanDerPolDamping (elConstC1 ODE.vanDerPolDamping 1 2 3 1) s <
        optimalELForce 1 ODE.vanDerPolDamping witnessPotential
          (elConstC1 ODE.vanDerPolDamping 1 2 3 1) s := fun s hs ↦ by
    rw [paperLienardELForce_apply, optimalELForce_apply, deriv_witnessPotential]
    have hsq : 0 < Real.sqrt (ODE.vanDerPolDamping s) :=
      Real.sqrt_pos.mpr (vanDerPolDamping_pos_of_gt (one_lt_two.trans hs))
    have hpot : s < s * (1 - s ^ 2 / 4 + s ^ 4 / 16) := by
      have hs2 : 0 < s ^ 2 - 4 := by nlinarith
      have hfac : 0 < s * (s ^ 2 * (s ^ 2 - 4) / 16) :=
        mul_pos (by linarith) (div_pos (mul_pos (sq_pos_of_pos (by linarith)) hs2) (by norm_num))
      linarith
    linarith [mul_pos hC1 hsq]
  refine ⟨hdv3, fun hpaper0 ↦ ?_, fun hpaper ↦ ?_, fun F hF ↦ ?_⟩
  · refine force_ne_of_isDrivenLienardTraj zero_lt_one hpaper0 htraj_const fun t _ ↦ ?_
    rw [paperLienardELForce_apply, optimalPos_const_of_eq zero_lt_one
      contDiff_vanDerPolDamping.continuous (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs)
      (Or.inl (by norm_num))]
    simp only [ne_eq, sq, zero_mul, neg_zero, zero_div, mul_zero, sub_zero, zero_add]
    exact hdv3.symm
  · exact force_ne_of_isDrivenLienardTraj zero_lt_one hpaper htraj_opt fun t ht ↦
      (hlt_all _ (optimalPos_two_three_mem_Ioo ht).1).ne
  · obtain ⟨t, ht_ioo, ht_eq⟩ :=
      exists_time_force_eq_of_isDrivenLienardTraj zero_lt_one hF htraj_opt
    exact ⟨t, ht_ioo, ht_eq ▸ (hlt_all _ (optimalPos_two_three_mem_Ioo ht_ioo).1).ne'⟩

/-- Sharp repair for Erratum 3: `optimalELForce` (`+ μ C₁ √(h(x₁)) + V'(x₁)`) drives
`optimalELTraj` as an `IsDrivenLienardTraj` for both the van der Pol oscillator and
`isLienard_witness`. -/
theorem erratum3_sharp_repair :
    IsDrivenLienardTraj 1 ODE.vanDerPolDamping ODE.vanDerPolPotential
        (fun t ↦ optimalELForce 1 ODE.vanDerPolDamping ODE.vanDerPolPotential
          (elConstC1 ODE.vanDerPolDamping 1 2 3 1)
          (optimalPos ODE.vanDerPolDamping 1 2 3 1 t))
        1 (optimalELTraj ODE.vanDerPolDamping 1 2 3 1) ∧
      IsDrivenLienardTraj 1 ODE.vanDerPolDamping witnessPotential
        (fun t ↦ optimalELForce 1 ODE.vanDerPolDamping witnessPotential
          (elConstC1 ODE.vanDerPolDamping 1 2 3 1)
          (optimalPos ODE.vanDerPolDamping 1 2 3 1 t))
        1 (optimalELTraj ODE.vanDerPolDamping 1 2 3 1) := by
  have hbr : (1 < (2 : ℝ) ∧ 1 < (3 : ℝ)) ∨ ((2 : ℝ) < -1 ∧ (3 : ℝ) < -1) :=
    Or.inl ⟨by norm_num, by norm_num⟩
  exact ⟨isDrivenLienardTraj_optimalELTraj zero_lt_one contDiff_vanDerPolDamping
      even_vanDerPolDamping (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs)
      contDiff_vanDerPolPotential hbr zero_lt_one,
    isDrivenLienardTraj_optimalELTraj zero_lt_one contDiff_vanDerPolDamping
      even_vanDerPolDamping (fun _ hs ↦ vanDerPolDamping_pos_of_gt hs)
      (isLienard_witness.contDiff_V.of_le (by norm_num)) hbr zero_lt_one⟩

end Erratum3

/-! ### 4. Erratum 4: Sign Flip in `φ₀ = arctan(x₂₀ / x₁₀)` -/

section Erratum4

/-- Printed small-damping initial phase `φ₀ = arctan(x₂₀ / x₁₀)` with missing minus sign. -/
noncomputable def paperInitPhi (x₁₀ x₂₀ : ℝ) : ℝ :=
  Real.arctan (x₂₀ / x₁₀)

theorem paperInitPhi_def (x₁₀ x₂₀ : ℝ) :
    paperInitPhi x₁₀ x₂₀ = Real.arctan (x₂₀ / x₁₀) := by
  unfold paperInitPhi; rfl

@[simp, grind =]
theorem paperInitPhi_apply (x₁₀ x₂₀ : ℝ) :
    paperInitPhi x₁₀ x₂₀ = Real.arctan (x₂₀ / x₁₀) := by
  unfold paperInitPhi; rfl

/-- Counterexample to the printed phase `φ₀ = arctan(x₂₀ / x₁₀)` paired with
`x₂(t) ~ -r₀ sin(t + φ₀)`: at `(x₁₀, x₂₀) = (1, 1)`, `-r₀ sin(paperInitPhi 1 1) = -1 ≠ 1`,
and for any `x₁₀ > 0`, `x₂₀ ≠ 0`, `-r₀ sin(paperInitPhi x₁₀ x₂₀) = -x₂₀ ≠ x₂₀`. -/
theorem erratum4_initPhi_disproof :
    (-Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (paperInitPhi 1 1) = -1 ∧
      -Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (paperInitPhi 1 1) ≠ 1) ∧
    (∀ μ : ℝ,
      -slowFlowAmp (Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2)) μ 0 *
          Real.sin (0 + paperInitPhi 1 1) = -1 ∧
        -slowFlowAmp (Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2)) μ 0 *
          Real.sin (0 + paperInitPhi 1 1) ≠ 1) ∧
    (∀ {x₁₀ x₂₀ : ℝ}, 0 < x₁₀ → x₂₀ ≠ 0 →
      -Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.sin (paperInitPhi x₁₀ x₂₀) = -x₂₀ ∧
        -Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.sin (paperInitPhi x₁₀ x₂₀) ≠ x₂₀) := by
  have hgen : ∀ {x₁₀ x₂₀ : ℝ}, 0 < x₁₀ →
      -Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.sin (paperInitPhi x₁₀ x₂₀) = -x₂₀ := by
    intro x₁₀ x₂₀ hx₁₀
    rw [paperInitPhi_apply, Real.sin_arctan]
    have hrad : 1 + (x₂₀ / x₁₀) ^ 2 = (x₁₀ ^ 2 + x₂₀ ^ 2) / x₁₀ ^ 2 := by
      field_simp [hx₁₀.ne']
    have hsq : Real.sqrt (1 + (x₂₀ / x₁₀) ^ 2) = Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) / x₁₀ := by
      rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hx₁₀.le]
    have hr_pos : 0 < Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hsq]
    field_simp [hr_pos.ne', hx₁₀.ne']
  have h11 : -Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) * Real.sin (paperInitPhi 1 1) = -1 :=
    hgen zero_lt_one
  refine ⟨⟨h11, by linarith⟩, fun μ ↦ ?_, fun {x₁₀ x₂₀} hx₁₀ hx₂₀ ↦ ?_⟩
  · have hr : 0 < Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    rw [slowFlowAmp_zero hr μ, zero_add]
    exact ⟨h11, by linarith⟩
  · have heq := hgen (x₂₀ := x₂₀) hx₁₀
    exact ⟨heq, fun h ↦ hx₂₀ (by linarith)⟩

/-- Sharp repair for Erratum 4: `repairedInitPhi x₁₀ x₂₀ = -Real.arctan (x₂₀ / x₁₀)` recovers
both initial coordinates `(r₀ cos φ₀, -r₀ sin φ₀) = (x₁₀, x₂₀)` for all `x₁₀ > 0` and
`x₂₀ : ℝ`, including `(x₁₀, x₂₀) = (1, 1)`. -/
theorem erratum4_sharp_repair {x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) (x₂₀ μ : ℝ) :
    Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.cos (repairedInitPhi x₁₀ x₂₀) = x₁₀ ∧
      -Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.sin (repairedInitPhi x₁₀ x₂₀) = x₂₀ ∧
      slowFlowAmp (Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2)) μ 0 *
          Real.cos (0 + repairedInitPhi x₁₀ x₂₀) = x₁₀ ∧
      -slowFlowAmp (Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2)) μ 0 *
          Real.sin (0 + repairedInitPhi x₁₀ x₂₀) = x₂₀ := by
  have hr : 0 < Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [slowFlowAmp_zero hr μ, zero_add]
  exact ⟨cos_repairedInitPhi hx₁₀ x₂₀, neg_sin_repairedInitPhi hx₁₀ x₂₀,
    cos_repairedInitPhi hx₁₀ x₂₀, neg_sin_repairedInitPhi hx₁₀ x₂₀⟩

end Erratum4

end Papers.arxiv_2407_03435
