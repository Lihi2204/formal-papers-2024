module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.PeriodFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Quadrature, Mode Quantization, and Uniqueness/Existence Criteria

Bidirectional ODE–quadrature correspondence between smooth positive periodic solutions of the
isotropic horospherical $q$-weighted $p$-Minkowski equation (and its $q = 1$ unweighted case) and
the half-period integrals $\Theta_{p, q}(\gamma, E)$ and $\Theta_p(\gamma, E)$ for
`arXiv:2405.04301v1` under standard Lean axioms.

## Main declarations

* `periodThetaPQ_pos`, `periodThetaP_pos`, `periodThetaPQBrace_pos`, `periodThetaPBrace_pos`:
  strict positivity of the weighted and unweighted period integrals.
* `halfAnglePeriodicTrajPQ`, `halfAnglePeriodicTrajP`, `weightedPeriodicSolPQ`, `periodicSolP`:
  explicit $2\Theta$-periodic half-angle trajectories and $4\Theta$-periodic support profiles.
* `eq_of_halfAngleWeighted_ode_of_eq_at`, `exists_energy_and_mode_of_nonconst_weightedSol`,
  `exists_energy_and_mode_of_nonconst_sol`: global Cauchy uniqueness and mode quantization.
* `lemma_6_2_i`, `exists_periodic_nonconst_weightedSol_with_minimalPeriod`, `lemma_6_2_ii`,
  `lemma_6_2`, `lemma_2_2_i`, `exists_periodic_nonconst_sol_with_minimalPeriod`, `lemma_2_2_ii`,
  `lemma_2_2`: weighted and unweighted ($q = 1$) uniqueness and periodic-solution criteria.

## Source correspondence & errata

* `main.tex` (`arXiv:2405.04301v1`) — Section 2 Eq. (2.4) and
  `\label{Lem 2.2}` (`lemma_2_2_i`, `lemma_2_2_ii`, `lemma_2_2`, lines 388–411); Section 6.2
  Eqs. (6.4)–(6.5) and `\label{Lem 6.2}` (`lemma_6_2_i`, `lemma_6_2_ii`, `lemma_6_2`,
  lines 823–838). Source discrepancies: None in this module.
-/

@[expose] public section

open Hyperboloid MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2405_04301

/-! ### Part 1: Phase-Plane Radicand, Period Positivity, and Quadrature Inversion -/

private noncomputable def radicandBasePQ (p q γ E u : ℝ) : ℝ :=
  q * E + 2 ^ q * q * γ / p * u ^ (2 * p)
private noncomputable def radicandPsiPQ (p q γ E u : ℝ) : ℝ :=
  (radicandBasePQ p q γ E u) ^ (1 / q) - u ^ 2 - u ^ (-2 : ℝ)
private noncomputable def halfAngleAccelPQ (p q γ E u : ℝ) : ℝ :=
  2 ^ q * γ * u ^ (2 * p - 1) * ((radicandBasePQ p q γ E u) ^ (1 / q)) ^ (1 - q) -
    u + u ^ (-3 : ℝ)
private lemma radicandBasePQ_eq_energyWellPQ {p q γ E u : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    radicandBasePQ p q γ E u = q * (E - energyWellPQ p q γ u) + (u ^ 2 + u ^ (-2 : ℝ)) ^ q := by
  dsimp [radicandBasePQ]; rw [energyWellPQ_def]; field_simp [hp, hq]; ring
private lemma radicandBasePQ_pos_of_energyWellPQ_le {p q γ E u : ℝ}
    (hp : p < 0) (hq : 0 < q) (hu : 0 < u) (hle : energyWellPQ p q γ u ≤ E) :
    (u ^ 2 + u ^ (-2 : ℝ)) ^ q ≤ radicandBasePQ p q γ E u ∧ 0 < radicandBasePQ p q γ E u := by
  rw [radicandBasePQ_eq_energyWellPQ hp.ne hq.ne']
  have hw_pos : 0 < (u ^ 2 + u ^ (-2 : ℝ)) ^ q :=
    Real.rpow_pos_of_pos (by have := Real.rpow_pos_of_pos hu (-2 : ℝ); positivity) q
  have hnn : 0 ≤ q * (E - energyWellPQ p q γ u) := mul_nonneg hq.le (sub_nonneg.mpr hle)
  exact ⟨by linarith, by linarith⟩
private lemma radicandPsiPQ_props {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    let um := uMinusPQ p q γ E; let up := uPlusPQ p q γ E
    0 < um ∧ um < up ∧ radicandPsiPQ p q γ E um = 0 ∧ radicandPsiPQ p q γ E up = 0 ∧
      (∀ u ∈ Icc um up, 0 < radicandBasePQ p q γ E u ∧ 0 ≤ radicandPsiPQ p q γ E u) ∧
      ∀ u ∈ Ioo um up, 0 < radicandPsiPQ p q γ E u := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE
  obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE
  set um := uMinusPQ p q γ E; set up := uPlusPQ p q γ E
  have hrel : um < up := hum_lt.trans hup_gt; have hup_pos : 0 < up := hum_pos.trans hrel
  have hzero_of_eq : ∀ {v : ℝ}, 0 < v → energyWellPQ p q γ v = E →
      radicandPsiPQ p q γ E v = 0 := fun {v} hv hvE ↦ by
    have hw_pos : 0 < v ^ 2 + v ^ (-2 : ℝ) := by
      have := Real.rpow_pos_of_pos hv (-2 : ℝ); positivity
    dsimp [radicandPsiPQ]
    rw [radicandBasePQ_eq_energyWellPQ hp.ne hq_pos.ne', hvE, sub_self, mul_zero, zero_add,
      ← Real.rpow_mul hw_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]; ring
  have hpos_oo : ∀ u ∈ Ioo um up, 0 < radicandPsiPQ p q γ E u := fun u hu ↦ by
    have hu_pos : 0 < u := hum_pos.trans hu.1
    have hlt_E : energyWellPQ p q γ u < E :=
      ((energyWellPQ_lt_and_eq_iff hp hq hγ hE hu_pos).1).mpr hu
    have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by
      have := Real.rpow_pos_of_pos hu_pos (-2 : ℝ); positivity
    have hB_gt : (u ^ 2 + u ^ (-2 : ℝ)) ^ q < radicandBasePQ p q γ E u := by
      rw [radicandBasePQ_eq_energyWellPQ hp.ne hq_pos.ne']
      linarith [mul_pos hq_pos (sub_pos.mpr hlt_E)]
    have hrpow_lt :=
      Real.rpow_lt_rpow (Real.rpow_pos_of_pos hw_pos q).le hB_gt (one_div_pos.mpr hq_pos)
    rw [← Real.rpow_mul hw_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow_lt
    dsimp [radicandPsiPQ]; linarith
  refine ⟨hum_pos, hrel, hzero_of_eq hum_pos hum_eq, hzero_of_eq hup_pos hup_eq,
    fun u hu ↦ ?_, hpos_oo⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · exact ⟨(radicandBasePQ_pos_of_energyWellPQ_le hp hq_pos hum_pos hum_eq.le).2,
      (hzero_of_eq hum_pos hum_eq).symm.le⟩
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact ⟨(radicandBasePQ_pos_of_energyWellPQ_le hp hq_pos hup_pos hup_eq.le).2,
        (hzero_of_eq hup_pos hup_eq).symm.le⟩
    · have hu_pos : 0 < u := hum_pos.trans hgt
      have hlt_E : energyWellPQ p q γ u < E :=
        ((energyWellPQ_lt_and_eq_iff hp hq hγ hE hu_pos).1).mpr ⟨hgt, hlt⟩
      exact ⟨(radicandBasePQ_pos_of_energyWellPQ_le hp hq_pos hu_pos hlt_E.le).2,
        (hpos_oo u ⟨hgt, hlt⟩).le⟩
private lemma hasDerivAt_radicandPsiPQ {p q γ E u : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : 0 < u) (hB : 0 < radicandBasePQ p q γ E u) :
    HasDerivAt (radicandPsiPQ p q γ E) (2 * halfAngleAccelPQ p q γ E u) u := by
  have hd_u2p : HasDerivAt (fun x : ℝ ↦ x ^ (2 * p)) (2 * p * u ^ (2 * p - 1)) u := by
    simpa using (hasDerivAt_id u).rpow_const (p := 2 * p) (Or.inl hu.ne')
  have hd_B : HasDerivAt (radicandBasePQ p q γ E) (2 * q * (2 ^ q * γ * u ^ (2 * p - 1))) u := by
    change HasDerivAt (fun x : ℝ ↦ q * E + 2 ^ q * q * γ / p * x ^ (2 * p)) _ u
    refine ((hd_u2p.const_mul (2 ^ q * q * γ / p)).const_add (q * E)).congr_deriv ?_
    field_simp [hp]
  have hd_Bq : HasDerivAt (fun x : ℝ ↦ (radicandBasePQ p q γ E x) ^ (1 / q))
      (2 * (2 ^ q * γ * u ^ (2 * p - 1) *
        ((radicandBasePQ p q γ E u) ^ (1 / q)) ^ (1 - q))) u := by
    refine (hd_B.rpow_const (p := 1 / q) (Or.inl hB.ne')).congr_deriv ?_
    rw [← Real.rpow_mul hB.le, show 1 / q * (1 - q) = 1 / q - 1 by field_simp [hq] ]
    field_simp [hq]
  have hd_um2 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℝ)) (-2 * u ^ (-3 : ℝ)) u := by
    refine ((hasDerivAt_id u).rpow_const (p := (-2 : ℝ)) (Or.inl hu.ne')).congr_deriv ?_
    simp only [id_eq, one_mul, show (-2 : ℝ) - 1 = -3 by norm_num]
  change HasDerivAt (fun x : ℝ ↦ (radicandBasePQ p q γ E x) ^ (1 / q) - x ^ 2 - x ^ (-2 : ℝ)) _ u
  refine ((hd_Bq.sub (hasDerivAt_pow 2 u)).sub hd_um2).congr_deriv ?_
  dsimp [halfAngleAccelPQ]; ring
private noncomputable def quadTimePQ (p q γ E u : ℝ) : ℝ :=
  ∫ v in uMinusPQ p q γ E..u, (Real.sqrt (radicandPsiPQ p q γ E v))⁻¹
private noncomputable def quadInvPQ (p q γ E t : ℝ) : ℝ :=
  Function.invFunOn (quadTimePQ p q γ E) (Icc (uMinusPQ p q γ E) (uPlusPQ p q γ E)) t
private lemma quadTimePQ_props {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    let um := uMinusPQ p q γ E; let up := uPlusPQ p q γ E; let Θ := periodThetaPQ p q γ E
    quadTimePQ p q γ E um = 0 ∧ quadTimePQ p q γ E up = Θ ∧
      ContinuousOn (quadTimePQ p q γ E) (Icc um up) ∧
      StrictMonoOn (quadTimePQ p q γ E) (Icc um up) ∧ 0 < Θ ∧
      ∀ u ∈ Ioo um up, HasDerivAt (quadTimePQ p q γ E)
        ((Real.sqrt (radicandPsiPQ p q γ E u))⁻¹) u := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hum_pos, hrel, _, _, hB_cc, hpos_oo⟩ := radicandPsiPQ_props hp_neg hq hγ hE
  set um := uMinusPQ p q γ E; set up := uPlusPQ p q γ E; set Θ := periodThetaPQ p q γ E
  have hint : IntervalIntegrable (fun v ↦ (Real.sqrt (radicandPsiPQ p q γ E v))⁻¹)
      volume um up := intervalIntegrable_periodThetaPQ hp hq ⟨hγ, hE⟩
  have hpsi_cont : ContinuousOn (radicandPsiPQ p q γ E) (Icc um up) := fun u hu ↦
    (hasDerivAt_radicandPsiPQ hp_neg.ne hq_pos.ne' (hum_pos.trans_le hu.1)
      (hB_cc u hu).1).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun v ↦ (Real.sqrt (radicandPsiPQ p q γ E v))⁻¹) (Ioo um up) :=
    (hpsi_cont.mono Ioo_subset_Icc_self).sqrt.inv₀
      fun v hv ↦ (Real.sqrt_pos.mpr (hpos_oo v hv)).ne'
  have hT_cont : ContinuousOn (quadTimePQ p q γ E) (Icc um up) :=
    uIcc_of_le hrel.le ▸ intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hT_deriv : ∀ u ∈ Ioo um up,
      HasDerivAt (quadTimePQ p q γ E) ((Real.sqrt (radicandPsiPQ p q γ E u))⁻¹) u :=
    fun u hu ↦ intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by rw [uIcc_of_le hrel.le, uIcc_of_le hu.1.le]; exact
        Icc_subset_Icc_right hu.2.le))
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      ((hg_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))
  have hT_mono : StrictMonoOn (quadTimePQ p q γ E) (Icc um up) :=
    strictMonoOn_of_deriv_pos (convex_Icc um up) hT_cont fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hT_deriv u hu).deriv]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (hpos_oo u hu))
  have hTum : quadTimePQ p q γ E um = 0 := intervalIntegral.integral_same
  have hTup : quadTimePQ p q γ E up = Θ := (periodThetaPQ_def p q γ E).symm
  refine ⟨hTum, hTup, hT_cont, hT_mono, ?_, hT_deriv⟩
  rw [← hTup, ← hTum]; exact hT_mono (left_mem_Icc.mpr hrel.le) (right_mem_Icc.mpr hrel.le) hrel
/-- Strict positivity of $\Theta_{p, q}(\gamma, E)$ on `periodDomainBarD1 p q`. -/
theorem periodThetaPQ_pos {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (h : (γ, E) ∈ periodDomainBarD1 p q) :
    0 < periodThetaPQ p q γ E := (quadTimePQ_props hp hq h.1 h.2).2.2.2.2.1
/-- Strict positivity of $\Theta_p(\gamma, E)$ on `periodDomainD1 p`. -/
theorem periodThetaP_pos {p γ E : ℝ} (hp : p ≤ -1) (h : (γ, E) ∈ periodDomainD1 p) :
    0 < periodThetaP p γ E := by
  rw [← periodThetaPQ_one]; exact periodThetaPQ_pos hp le_rfl (by rwa [periodDomainBarD1_one])
/-- Strict positivity of $\Theta_{p, q}\{\alpha, r\}$ on `periodDomainD2`. -/
theorem periodThetaPQBrace_pos {p q α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (h : (α, r) ∈ periodDomainD2) :
    0 < periodThetaPQBrace p q α r := by
  have hp_neg : p < 0 := by linarith
  rw [← periodThetaPQ_eq_periodThetaPQBrace_of_mem_D2 hp_neg hq h]
  exact periodThetaPQ_pos hp hq (gamma_energy_mem_periodDomainBarD1_and_turning hp_neg hq h).1
/-- Strict positivity of $\Theta_p\{\alpha, r\}$ on `periodDomainD2`. -/
theorem periodThetaPBrace_pos {p α r : ℝ} (hp : p ≤ -1) (h : (α, r) ∈ periodDomainD2) :
    0 < periodThetaPBrace p α r :=
  periodThetaPQBrace_one p α r ▸ periodThetaPQBrace_pos hp le_rfl h
private lemma quadInvPQ_props {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    let um := uMinusPQ p q γ E; let up := uPlusPQ p q γ E; let Θ := periodThetaPQ p q γ E
    quadInvPQ p q γ E 0 = um ∧ quadInvPQ p q γ E Θ = up ∧
      (∀ t ∈ Icc 0 Θ, quadInvPQ p q γ E t ∈ Icc um up ∧
        quadTimePQ p q γ E (quadInvPQ p q γ E t) = t) ∧
      ContinuousOn (quadInvPQ p q γ E) (Icc 0 Θ) ∧
      StrictMonoOn (quadInvPQ p q γ E) (Icc 0 Θ) ∧
      ∀ t ∈ Ioo 0 Θ, quadInvPQ p q γ E t ∈ Ioo um up ∧
        HasDerivAt (quadInvPQ p q γ E)
          (Real.sqrt (radicandPsiPQ p q γ E (quadInvPQ p q γ E t))) t := by
  have hp_neg : p < 0 := by linarith
  obtain ⟨_, hrel, _, _, _, hpos_oo⟩ := radicandPsiPQ_props hp_neg hq hγ hE
  obtain ⟨hTum, hTup, hT_cont, hT_mono, hΘ_pos, hT_deriv⟩ := quadTimePQ_props hp hq hγ hE
  set um := uMinusPQ p q γ E; set up := uPlusPQ p q γ E; set Θ := periodThetaPQ p q γ E
  have himg : quadTimePQ p q γ E '' Icc um up = Icc 0 Θ := Set.ext fun y ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hTum ▸ hT_mono.monotoneOn (left_mem_Icc.mpr hrel.le) hu hu.1,
          hTup ▸ hT_mono.monotoneOn hu (right_mem_Icc.mpr hrel.le) hu.2⟩,
     fun hy ↦ intermediate_value_Icc hrel.le hT_cont ⟨hTum.symm ▸ hy.1, hTup.symm ▸ hy.2⟩⟩
  set e : Icc um up ≃o Icc (0 : ℝ) Θ :=
    (hT_mono.orderIso (quadTimePQ p q γ E) (Icc um up)).trans (Set.orderIsoOfEq _ _ himg)
  have hu_eq_e : ∀ t (ht : t ∈ Icc 0 Θ), quadInvPQ p q γ E t = (e.symm ⟨t, ht⟩).1 ∧
      quadTimePQ p q γ E (quadInvPQ p q γ E t) = t := fun t ht ↦ by
    set u₀ := e.symm ⟨t, ht⟩
    have hu₀_eq : quadTimePQ p q γ E u₀.1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
    have hex : ∃ u ∈ Icc um up, quadTimePQ p q γ E u = t := ⟨u₀.1, u₀.2, hu₀_eq⟩
    exact ⟨hT_mono.injOn (Function.invFunOn_mem hex) u₀.2
      ((Function.invFunOn_eq hex).trans hu₀_eq.symm), Function.invFunOn_eq hex⟩
  have hu0 : quadInvPQ p q γ E 0 = um := hT_mono.injOn
    ((hu_eq_e 0 ⟨le_rfl, hΘ_pos.le⟩).1 ▸ (e.symm ⟨0, le_rfl, hΘ_pos.le⟩).2)
    (left_mem_Icc.mpr hrel.le) ((hu_eq_e 0 ⟨le_rfl, hΘ_pos.le⟩).2.trans hTum.symm)
  have huΘ : quadInvPQ p q γ E Θ = up := hT_mono.injOn
    ((hu_eq_e Θ ⟨hΘ_pos.le, le_rfl⟩).1 ▸ (e.symm ⟨Θ, hΘ_pos.le, le_rfl⟩).2)
    (right_mem_Icc.mpr hrel.le) ((hu_eq_e Θ ⟨hΘ_pos.le, le_rfl⟩).2.trans hTup.symm)
  have hu_cont : ContinuousOn (quadInvPQ p q γ E) (Icc 0 Θ) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp e.toHomeomorph.symm.continuous).congr
        fun y ↦ (hu_eq_e y.1 y.2).1.symm)
  have hu_mono : StrictMonoOn (quadInvPQ p q γ E) (Icc 0 Θ) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    rw [(hu_eq_e t₁ ht₁).1, (hu_eq_e t₂ ht₂).1]
    exact Subtype.coe_lt_coe.mpr (e.symm.strictMono (Subtype.mk_lt_mk.mpr hlt))
  refine ⟨hu0, huΘ, fun t ht ↦ ⟨(hu_eq_e t ht).1 ▸ (e.symm ⟨t, ht⟩).2, (hu_eq_e t ht).2⟩,
    hu_cont, hu_mono, fun t ht ↦ ?_⟩
  have ht_cc : t ∈ Icc 0 Θ := Ioo_subset_Icc_self ht
  have hu_oo : quadInvPQ p q γ E t ∈ Ioo um up :=
    ⟨hu0 ▸ hu_mono ⟨le_rfl, hΘ_pos.le⟩ ht_cc ht.1, huΘ ▸ hu_mono ht_cc ⟨hΘ_pos.le, le_rfl⟩ ht.2⟩
  have hd_inv := HasDerivAt.of_local_left_inverse
    ((hu_cont t ht_cc).continuousAt (Icc_mem_nhds ht.1 ht.2))
    (hT_deriv (quadInvPQ p q γ E t) hu_oo) (inv_ne_zero (Real.sqrt_pos.mpr (hpos_oo _ hu_oo)).ne')
    (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy using (hu_eq_e y hy).2)
  exact ⟨hu_oo, inv_inv (Real.sqrt _) ▸ hd_inv⟩

/-! ### Part 2: Periodic Half-Angle Trajectory, $C^2 \to C^\infty$ Regularity, and ODE -/

private noncomputable def triWave (z : ℝ) : ℝ := |z - 2 * (⌊(z + 1) / 2⌋ : ℝ)|
private lemma triWave_periodic : Function.Periodic triWave 2 := fun z ↦ by
  dsimp [triWave]; rw [show (z + 2 + 1) / 2 = (z + 1) / 2 + 1 by ring, Int.floor_add_one]
  push_cast; congr 1; ring
private lemma triWave_eq_abs {z : ℝ} (hz : z ∈ Icc (-1) 1) : triWave z = |z| := by
  dsimp [triWave]; rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · norm_num
  · simp [(Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hz.1], by push_cast; linarith⟩ :
      ⌊(z + 1) / 2⌋ = 0)]
private lemma triWave_eq_one_sub_abs {z : ℝ} (hz : z ∈ Icc 0 2) : triWave z = 1 - |z - 1| := by
  rcases le_or_gt z 1 with hle | hgt
  · rw [triWave_eq_abs ⟨by linarith [hz.1], hle⟩, abs_of_nonneg hz.1,
      abs_of_nonpos (by linarith)]; ring
  · rw [show triWave z = triWave (z - 2) by simpa using triWave_periodic (z - 2),
      triWave_eq_abs ⟨by linarith, by linarith [hz.2]⟩,
      abs_of_nonpos (by linarith [hz.2]), abs_of_pos (by linarith)]; ring
private lemma triWave_mem_Icc (z : ℝ) : triWave z ∈ Icc 0 1 :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [Int.floor_le ((z + 1) / 2)],
    by linarith [Int.lt_floor_add_one ((z + 1) / 2)]⟩⟩
private lemma triWave_neg (z : ℝ) : triWave (-z) = triWave z := by
  set k : ℤ := ⌊(z + 1) / 2⌋; set w : ℝ := z - k * 2
  have hw : w ∈ Icc (-1) 1 := ⟨by dsimp [w]; linarith [Int.floor_le ((z + 1) / 2)],
    by dsimp [w]; linarith [Int.lt_floor_add_one ((z + 1) / 2)]⟩
  have h1 : triWave z = triWave w := by simpa [w] using triWave_periodic.int_mul k w
  have h2 : triWave (-z) = triWave (-w) := by
    rw [show -z = -w + (-k : ℤ) * 2 by dsimp [w]; push_cast; ring]
    exact triWave_periodic.int_mul (-k) (-w)
  rw [h1, h2, triWave_eq_abs hw, triWave_eq_abs ⟨by linarith [hw.2], by linarith [hw.1]⟩, abs_neg]
private lemma triWave_eq_zero_iff (z : ℝ) : triWave z = 0 ↔ ∃ k : ℤ, z = (k : ℝ) * 2 := by
  refine ⟨fun h ↦ ⟨⌊(z + 1) / 2⌋, by linarith [abs_eq_zero.mp h]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk; have hper := triWave_periodic.int_mul k 0
  rw [zero_add] at hper; rw [hper, triWave_eq_abs ⟨by norm_num, by norm_num⟩, abs_zero]
private lemma continuous_triWave : Continuous triWave := by
  rw [continuous_iff_continuousAt]; intro z; set k : ℤ := ⌊z / 2⌋; set s : ℝ := z - k * 2
  have hs : s ∈ Ico 0 2 := ⟨by dsimp [s]; linarith [Int.floor_le (z / 2)],
    by dsimp [s]; linarith [Int.lt_floor_add_one (z / 2)]⟩
  have hcs : ContinuousAt triWave s := by
    rcases eq_or_lt_of_le hs.1 with hs0 | hpos
    · refine ContinuousAt.congr (f := fun t ↦ |t|) continuous_abs.continuousAt ?_
      filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < s) (by linarith : s < 1)] with t ht
      exact (triWave_eq_abs (Ioo_subset_Icc_self ht)).symm
    · refine ContinuousAt.congr (f := fun t ↦ 1 - |t - 1|)
        (continuous_const.sub (continuous_id.sub continuous_const).abs).continuousAt ?_
      filter_upwards [Ioo_mem_nhds hpos hs.2] with t ht
      exact (triWave_eq_one_sub_abs (Ioo_subset_Icc_self ht)).symm
  exact (hcs.comp_of_eq (continuous_id.sub continuous_const).continuousAt rfl).congr
    (Filter.Eventually.of_forall fun t ↦ by
      simpa using (triWave_periodic.int_mul k (t - k * 2)).symm)

/-- Explicit $2\Theta_{p, q}(\gamma, E)$-periodic even half-angle trajectory constructed by
quadrature inversion between $u_-$ and $u_+$. -/
noncomputable def halfAnglePeriodicTrajPQ (p q γ E τ : ℝ) : ℝ :=
  let Θ := periodThetaPQ p q γ E
  Function.invFunOn (fun u ↦ ∫ v in uMinusPQ p q γ E..u,
      (Real.sqrt ((q * E + 2 ^ q * q * γ / p * v ^ (2 * p)) ^ (1 / q) - v ^ 2 - v ^ (-2 : ℝ)))⁻¹)
    (Icc (uMinusPQ p q γ E) (uPlusPQ p q γ E)) (Θ * |τ / Θ - 2 * (⌊(τ / Θ + 1) / 2⌋ : ℝ)|)
/-- Unfolding equation for `halfAnglePeriodicTrajPQ`. -/
theorem halfAnglePeriodicTrajPQ_def (p q γ E τ : ℝ) :
    halfAnglePeriodicTrajPQ p q γ E τ = let Θ := periodThetaPQ p q γ E
      Function.invFunOn (fun u ↦ ∫ v in uMinusPQ p q γ E..u,
          (Real.sqrt ((q * E + 2 ^ q * q * γ / p * v ^ (2 * p)) ^ (1 / q) -
            v ^ 2 - v ^ (-2 : ℝ)))⁻¹)
        (Icc (uMinusPQ p q γ E) (uPlusPQ p q γ E))
        (Θ * |τ / Θ - 2 * (⌊(τ / Θ + 1) / 2⌋ : ℝ)|) := rfl
private lemma halfAnglePeriodicTrajPQ_eq_quadInvPQ (p q γ E τ : ℝ) :
    halfAnglePeriodicTrajPQ p q γ E τ =
      quadInvPQ p q γ E (periodThetaPQ p q γ E * triWave (τ / periodThetaPQ p q γ E)) := rfl
/-- Explicit $2\Theta_p(\gamma, E)$-periodic even half-angle trajectory for $q = 1$. -/
noncomputable def halfAnglePeriodicTrajP (p γ E τ : ℝ) : ℝ := halfAnglePeriodicTrajPQ p 1 γ E τ
/-- Unfolding equation for `halfAnglePeriodicTrajP`. -/
theorem halfAnglePeriodicTrajP_def (p γ E τ : ℝ) :
    halfAnglePeriodicTrajP p γ E τ = halfAnglePeriodicTrajPQ p 1 γ E τ := rfl
/-- At $q = 1$, `halfAnglePeriodicTrajPQ` specializes to `halfAnglePeriodicTrajP`. -/
@[simp, grind =] theorem halfAnglePeriodicTrajPQ_one (p γ E τ : ℝ) :
    halfAnglePeriodicTrajPQ p 1 γ E τ = halfAnglePeriodicTrajP p γ E τ := rfl
/-- Even reflection symmetry of `halfAnglePeriodicTrajPQ`. -/
@[simp, grind =] theorem halfAnglePeriodicTrajPQ_even (p q γ E τ : ℝ) :
    halfAnglePeriodicTrajPQ p q γ E (-τ) = halfAnglePeriodicTrajPQ p q γ E τ := by
  simp only [halfAnglePeriodicTrajPQ_eq_quadInvPQ, neg_div, triWave_neg]
/-- Periodicity of `halfAnglePeriodicTrajPQ p q γ E` with period $2\Theta_{p, q}(\gamma, E)$. -/
theorem halfAnglePeriodicTrajPQ_periodic (p q γ E : ℝ) :
    Function.Periodic (halfAnglePeriodicTrajPQ p q γ E) (2 * periodThetaPQ p q γ E) := fun τ ↦ by
  by_cases hΘ : periodThetaPQ p q γ E = 0
  · simp [halfAnglePeriodicTrajPQ_eq_quadInvPQ, hΘ]
  · rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ, halfAnglePeriodicTrajPQ_eq_quadInvPQ,
      show (τ + 2 * periodThetaPQ p q γ E) / periodThetaPQ p q γ E =
        τ / periodThetaPQ p q γ E + 2 by field_simp [hΘ], triWave_periodic]
/-- At $\tau = 0$, `halfAnglePeriodicTrajPQ p q γ E` attains the lower turning point $u_-$. -/
theorem halfAnglePeriodicTrajPQ_zero {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    halfAnglePeriodicTrajPQ p q γ E 0 = uMinusPQ p q γ E := by
  rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ, zero_div, triWave_eq_abs ⟨by norm_num, by norm_num⟩,
    abs_zero, mul_zero, (quadInvPQ_props hp hq hγ hE).1]
/-- At $\tau = \Theta_{p, q}(\gamma, E)$, `halfAnglePeriodicTrajPQ p q γ E` attains $u_+$. -/
theorem halfAnglePeriodicTrajPQ_periodThetaPQ {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    halfAnglePeriodicTrajPQ p q γ E (periodThetaPQ p q γ E) = uPlusPQ p q γ E := by
  rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ, div_self (periodThetaPQ_pos hp hq ⟨hγ, hE⟩).ne',
    triWave_eq_abs ⟨by norm_num, by norm_num⟩, abs_one, mul_one,
    (quadInvPQ_props hp hq hγ hE).2.1]
/-- Range bounds $u_- \le u_E(\tau) \le u_+$ along `halfAnglePeriodicTrajPQ p q γ E`. -/
theorem halfAnglePeriodicTrajPQ_mem_Icc {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (τ : ℝ) :
    halfAnglePeriodicTrajPQ p q γ E τ ∈ Icc (uMinusPQ p q γ E) (uPlusPQ p q γ E) := by
  have hΘ_pos := periodThetaPQ_pos hp hq ⟨hγ, hE⟩
  obtain ⟨h0, h1⟩ := triWave_mem_Icc (τ / periodThetaPQ p q γ E)
  exact ((quadInvPQ_props hp hq hγ hE).2.2.1 _
    ⟨mul_nonneg hΘ_pos.le h0, mul_le_of_le_one_right hΘ_pos.le h1⟩).1
/-- Strict positivity $u_E(\tau) > 0$ of `halfAnglePeriodicTrajPQ p q γ E` on $\mathbb{R}$. -/
theorem halfAnglePeriodicTrajPQ_pos {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (τ : ℝ) :
    0 < halfAnglePeriodicTrajPQ p q γ E τ :=
  (uMinusPQ_spec (by linarith) hq hγ hE).1.1.trans_le
    (halfAnglePeriodicTrajPQ_mem_Icc hp hq hγ hE τ).1
private lemma halfAnglePeriodicTrajPQ_eq_quadInvPQ_on_Icc {p q γ E τ : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E)
    (hτ : τ ∈ Icc 0 (periodThetaPQ p q γ E)) :
    halfAnglePeriodicTrajPQ p q γ E τ = quadInvPQ p q γ E τ := by
  have hΘ_pos := periodThetaPQ_pos hp hq ⟨hγ, hE⟩
  rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ,
    triWave_eq_abs ⟨by linarith [div_nonneg hτ.1 hΘ_pos.le], (div_le_one hΘ_pos).mpr hτ.2⟩,
    abs_of_nonneg (div_nonneg hτ.1 hΘ_pos.le), mul_div_cancel₀ _ hΘ_pos.ne']
/-- Strict monotonicity of `halfAnglePeriodicTrajPQ p q γ E` on
$[0, \Theta_{p, q}(\gamma, E)]$. -/
theorem strictMonoOn_halfAnglePeriodicTrajPQ {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    StrictMonoOn (halfAnglePeriodicTrajPQ p q γ E) (Icc 0 (periodThetaPQ p q γ E)) :=
  fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
    rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ_on_Icc hp hq hγ hE hτ₁,
      halfAnglePeriodicTrajPQ_eq_quadInvPQ_on_Icc hp hq hγ hE hτ₂]
    exact (quadInvPQ_props hp hq hγ hE).2.2.2.2.1 hτ₁ hτ₂ hlt
/-- Global minimum locus: $u_E(\tau) = u_-$ iff $\tau = k \cdot (2\Theta_{p, q}(\gamma, E))$ for
some $k \in \mathbb{Z}$. -/
theorem halfAnglePeriodicTrajPQ_eq_uMinusPQ_iff {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (τ : ℝ) :
    halfAnglePeriodicTrajPQ p q γ E τ = uMinusPQ p q γ E ↔
      ∃ k : ℤ, τ = (k : ℝ) * (2 * periodThetaPQ p q γ E) := by
  set Θ := periodThetaPQ p q γ E; have hΘ_pos : 0 < Θ := periodThetaPQ_pos hp hq ⟨hγ, hE⟩
  obtain ⟨hu0, _, _, _, hu_mono, _⟩ := quadInvPQ_props hp hq hγ hE
  obtain ⟨hw0, hw1⟩ := triWave_mem_Icc (τ / Θ)
  have ht_mem : Θ * triWave (τ / Θ) ∈ Icc 0 Θ :=
    ⟨mul_nonneg hΘ_pos.le hw0, mul_le_of_le_one_right hΘ_pos.le hw1⟩
  rw [halfAnglePeriodicTrajPQ_eq_quadInvPQ, ← hu0,
    (⟨fun h ↦ hu_mono.injOn ht_mem ⟨le_rfl, hΘ_pos.le⟩ h, congrArg _⟩ :
      quadInvPQ p q γ E (Θ * triWave (τ / Θ)) = quadInvPQ p q γ E 0 ↔ Θ * triWave (τ / Θ) = 0),
    mul_eq_zero, or_iff_right hΘ_pos.ne', triWave_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [(div_eq_iff hΘ_pos.ne').mp hk]; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (div_eq_iff hΘ_pos.ne').mpr (by rw [hk]; ring)⟩⟩

private lemma hasDerivAt_everywhere_of_off_grid {f g : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 < Θ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ τ, (∀ k : ℤ, τ ≠ k * Θ) → HasDerivAt f (g τ) τ) (a : ℝ) : HasDerivAt f (g a) a := by
  by_cases hgrid : ∃ k : ℤ, a = k * Θ
  · rcases hgrid with ⟨k, rfl⟩
    have hoff : ∀ x ∈ Ioo (k * Θ - Θ) (k * Θ + Θ), x ≠ k * Θ → ∀ m : ℤ, x ≠ m * Θ := by
      rintro x ⟨hlo, hhi⟩ hne m rfl
      have h1 : k - 1 < m :=
        by exact_mod_cast lt_of_mul_lt_mul_right (by linarith : ((k : ℝ) - 1) * Θ < m * Θ) hΘ.le
      have h2 : m < k + 1 :=
        by exact_mod_cast lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * Θ < (k + 1) * Θ) hΘ.le
      exact hne (congrArg (fun z : ℤ ↦ (z : ℝ) * Θ) (by omega))
    have hL := hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo ((k : ℝ) * Θ - Θ) (k * Θ))
      (fun x hx ↦ (hd x (hoff x ⟨hx.1, by linarith [hx.2]⟩
        hx.2.ne)).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT (by linarith))
      ((hg.continuousAt.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) * Θ - Θ < k * Θ)] with x hx
        exact (hd x (hoff x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne)).deriv.symm))
    have hR := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo ((k : ℝ) * Θ) (k * Θ + Θ))
      (fun x hx ↦ (hd x (hoff x ⟨by linarith [hx.1], hx.2⟩
        hx.1.ne')).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT (by linarith))
      ((hg.continuousAt.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) * Θ < k * Θ + Θ)] with x hx
        exact (hd x (hoff x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne')).deriv.symm))
    exact hasDerivWithinAt_univ.mp ((Iic_union_Ici (a := (k : ℝ) * Θ)) ▸ hL.union hR)
  · exact hd a fun k hk ↦ hgrid ⟨k, hk⟩
private lemma mem_Ioo_floor_mul {Θ τ : ℝ} (hΘ : 0 < Θ) (hne : τ ≠ (⌊τ / Θ⌋ : ℝ) * Θ) :
    τ ∈ Ioo ((⌊τ / Θ⌋ : ℝ) * Θ) (((⌊τ / Θ⌋ : ℝ) + 1) * Θ) :=
  ⟨lt_of_le_of_ne ((le_div_iff₀ hΘ).mp (Int.floor_le (τ / Θ))) hne.symm,
    (div_lt_iff₀ hΘ).mp (Int.lt_floor_add_one (τ / Θ))⟩
private lemma halfAnglePeriodicTrajPQ_c2_props {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    let U := halfAnglePeriodicTrajPQ p q γ E
    ContDiff ℝ 2 U ∧ Differentiable ℝ U ∧ deriv U 0 = 0 ∧
      (∀ τ, (deriv U τ) ^ 2 = radicandPsiPQ p q γ E (U τ)) ∧
      ∀ τ, HasDerivAt (deriv U) (halfAngleAccelPQ p q γ E (U τ)) τ := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hum_pos, _, hpsi_um, hpsi_up, hB_cc, hpos_oo⟩ := radicandPsiPQ_props hp_neg hq hγ hE
  obtain ⟨hu0, huΘ, hu_mem, hu_cont, _, hu_oo⟩ := quadInvPQ_props hp hq hγ hE
  set um := uMinusPQ p q γ E; set up := uPlusPQ p q γ E; set Θ := periodThetaPQ p q γ E
  have hΘ_pos : 0 < Θ := periodThetaPQ_pos hp hq ⟨hγ, hE⟩
  set U := halfAnglePeriodicTrajPQ p q γ E
  have hU_mem : ∀ τ, U τ ∈ Icc um up := halfAnglePeriodicTrajPQ_mem_Icc hp hq hγ hE
  have hU_per : Function.Periodic U (2 * Θ) := halfAnglePeriodicTrajPQ_periodic p q γ E
  have hU_even : ∀ τ, U (-τ) = U τ := halfAnglePeriodicTrajPQ_even p q γ E
  have hU_cont : Continuous U := hu_cont.comp_continuous
    (continuous_const.mul (continuous_triWave.comp (continuous_id.div_const Θ))) fun τ ↦
      ⟨mul_nonneg hΘ_pos.le (triWave_mem_Icc _).1,
        mul_le_of_le_one_right hΘ_pos.le (triWave_mem_Icc _).2⟩
  have hU_on_pos : ∀ t ∈ Ioo 0 Θ, U t = quadInvPQ p q γ E t := fun t ht ↦
    halfAnglePeriodicTrajPQ_eq_quadInvPQ_on_Icc hp hq hγ hE (Ioo_subset_Icc_self ht)
  set σ_fn : ℝ → ℝ := fun τ ↦ if ⌊τ / Θ⌋ % 2 = 0 then 1 else -1
  set dU_cand : ℝ → ℝ := fun τ ↦ σ_fn τ * Real.sqrt (radicandPsiPQ p q γ E (U τ))
  have h_cell : ∀ (k : ℤ), ∀ s ∈ Ioo ((k : ℝ) * Θ) (((k : ℝ) + 1) * Θ),
      U s ∈ Ioo um up ∧ σ_fn s = (if k % 2 = 0 then 1 else -1) ∧ HasDerivAt U
        ((if k % 2 = 0 then 1 else -1) * Real.sqrt (radicandPsiPQ p q γ E (U s))) s := by
    intro k s hs
    have hfl : ⌊s / Θ⌋ = k := Int.floor_eq_iff.mpr
      ⟨((lt_div_iff₀ hΘ_pos).mpr hs.1).le, (div_lt_iff₀ hΘ_pos).mpr hs.2⟩
    have hσ_eq : σ_fn s = if k % 2 = 0 then 1 else -1 := by dsimp [σ_fn]; rw [hfl]
    by_cases hk : k % 2 = 0
    · set m : ℤ := k / 2
      have hkm : (k : ℝ) * Θ = m * (2 * Θ) := by rw [show k = 2 * m by omega]; push_cast; ring
      have hev : U =ᶠ[𝓝 s] fun t ↦ quadInvPQ p q γ E (t - k * Θ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
        rw [show U t = U (t - k * Θ) by
            rw [hkm]; simpa [sub_eq_add_neg] using (hU_per.int_mul (-m) t).symm,
          hU_on_pos (t - k * Θ) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have ht_oo : s - k * Θ ∈ Ioo 0 Θ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd := (hu_oo (s - k * Θ) ht_oo).2.comp s ((hasDerivAt_id s).sub_const ((k : ℝ) * Θ))
      rw [mul_one, ← hev.eq_of_nhds] at hd
      exact ⟨hev.eq_of_nhds.symm ▸ (hu_oo _ ht_oo).1, hσ_eq,
        by simp only [hk, ↓reduceIte, one_mul]; exact hd.congr_of_eventuallyEq hev⟩
    · set m : ℤ := (k + 1) / 2
      have hkm : ((k : ℝ) + 1) * Θ = m * (2 * Θ) := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, show k + 1 = 2 * m by omega]
        push_cast; ring
      have hev : U =ᶠ[𝓝 s] fun t ↦ quadInvPQ p q γ E (((k : ℝ) + 1) * Θ - t) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
        rw [show U t = U (((k : ℝ) + 1) * Θ - t) by
            rw [← hU_even t, hkm]; simpa [sub_eq_add_neg, add_comm] using
              (hU_per.int_mul m (-t)).symm,
          hU_on_pos (((k : ℝ) + 1) * Θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      have ht_oo : ((k : ℝ) + 1) * Θ - s ∈ Ioo 0 Θ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hd := (hu_oo (((k : ℝ) + 1) * Θ - s) ht_oo).2.comp s
        ((hasDerivAt_id s).const_sub (((k : ℝ) + 1) * Θ))
      rw [mul_neg_one, ← hev.eq_of_nhds] at hd
      exact ⟨hev.eq_of_nhds.symm ▸ (hu_oo _ ht_oo).1, hσ_eq,
        by simp only [hk, ↓reduceIte, neg_one_mul]; exact hd.congr_of_eventuallyEq hev⟩
  have hpsi_on : ContinuousOn (radicandPsiPQ p q γ E) (Icc um up) := fun u hu ↦
    (hasDerivAt_radicandPsiPQ hp_neg.ne hq_pos.ne' (hum_pos.trans_le hu.1)
      (hB_cc u hu).1).continuousAt.continuousWithinAt
  have hrad_U_cont : Continuous (fun τ ↦ Real.sqrt (radicandPsiPQ p q γ E (U τ))) :=
    (hpsi_on.comp_continuous hU_cont hU_mem).sqrt
  have hU0 : U 0 = um := halfAnglePeriodicTrajPQ_zero hp hq hγ hE
  have hUΘ : U Θ = up := halfAnglePeriodicTrajPQ_periodThetaPQ hp hq hγ hE
  have hU_grid_rad : ∀ k : ℤ, radicandPsiPQ p q γ E (U (k * Θ)) = 0 := fun k ↦ by
    set m : ℤ := k / 2; by_cases hk : k % 2 = 0
    · rw [show (k : ℝ) * Θ = 0 + m * (2 * Θ) by rw [show k = 2 * m by omega]; push_cast; ring,
        hU_per.int_mul m 0, hU0, hpsi_um]
    · rw [show (k : ℝ) * Θ = Θ + m * (2 * Θ) by rw [show k = 2 * m + 1 by omega]; push_cast; ring,
        hU_per.int_mul m Θ, hUΘ, hpsi_up]
  have hdU_cand_cont : Continuous dU_cand := by
    rw [continuous_iff_continuousAt]; intro τ; by_cases hgrid : ∃ k : ℤ, τ = k * Θ
    · rcases hgrid with ⟨k, rfl⟩
      rw [ContinuousAt, show dU_cand (k * Θ) = 0 by
          dsimp [dU_cand]; rw [hU_grid_rad k, Real.sqrt_zero, mul_zero],
        tendsto_zero_iff_norm_tendsto_zero]
      have hc := hrad_U_cont.continuousAt (x := k * Θ)
      rw [ContinuousAt, hU_grid_rad k, Real.sqrt_zero] at hc
      exact hc.congr fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, show |σ_fn t| = 1 by dsimp [σ_fn]; split_ifs <;> norm_num,
          one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    · have hτ_oo := mem_Ioo_floor_mul hΘ_pos fun h ↦ hgrid ⟨⌊τ / Θ⌋, h⟩
      refine (hrad_U_cont.const_mul (if ⌊τ / Θ⌋ % 2 = 0 then 1 else -1)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hτ_oo.1 hτ_oo.2] with s hs
      dsimp [dU_cand]; rw [(h_cell ⌊τ / Θ⌋ s hs).2.1]
  have hdU_all : ∀ τ, HasDerivAt U (dU_cand τ) τ :=
    hasDerivAt_everywhere_of_off_grid hΘ_pos hU_cont hdU_cand_cont fun τ hoff ↦ by
      obtain ⟨_, hσ_s, hd_s⟩ := h_cell ⌊τ / Θ⌋ τ (mem_Ioo_floor_mul hΘ_pos (hoff ⌊τ / Θ⌋))
      dsimp [dU_cand]; rwa [hσ_s]
  have hdU_eq : deriv U = dU_cand := funext fun τ ↦ (hdU_all τ).deriv
  have hU_ne : ∀ τ, U τ ≠ 0 := fun τ ↦ (hum_pos.trans_le (hU_mem τ).1).ne'
  have hB_U_cont : Continuous (fun τ ↦ radicandBasePQ p q γ E (U τ)) :=
    continuous_const.add (continuous_const.mul (hU_cont.rpow_const fun τ ↦ Or.inl (hU_ne τ)))
  have hB_U_ne : ∀ τ, (radicandBasePQ p q γ E (U τ)) ^ (1 / q) ≠ 0 := fun τ ↦
    (Real.rpow_pos_of_pos (hB_cc (U τ) (hU_mem τ)).1 _).ne'
  have haccel_cont : Continuous (fun τ ↦ halfAngleAccelPQ p q γ E (U τ)) :=
    (((continuous_const.mul (hU_cont.rpow_const fun τ ↦ Or.inl (hU_ne τ))).mul
      ((hB_U_cont.rpow_const fun τ ↦ Or.inl (hB_cc (U τ) (hU_mem τ)).1.ne').rpow_const
        fun τ ↦ Or.inl (hB_U_ne τ))).sub hU_cont).add
      (hU_cont.rpow_const fun τ ↦ Or.inl (hU_ne τ))
  have hd2_all : ∀ τ, HasDerivAt (deriv U) (halfAngleAccelPQ p q γ E (U τ)) τ :=
    hasDerivAt_everywhere_of_off_grid hΘ_pos (hdU_eq ▸ hdU_cand_cont) haccel_cont fun τ hoff ↦ by
      have hτ_oo := mem_Ioo_floor_mul hΘ_pos (hoff ⌊τ / Θ⌋)
      set σ : ℝ := if ⌊τ / Θ⌋ % 2 = 0 then 1 else -1
      have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
      obtain ⟨hU_oo, _, hdU_τ⟩ := h_cell ⌊τ / Θ⌋ τ hτ_oo
      have hrad_pos : 0 < radicandPsiPQ p q γ E (U τ) := hpos_oo (U τ) hU_oo
      have hd_psi := hasDerivAt_radicandPsiPQ hp_neg.ne hq_pos.ne'
        (hum_pos.trans hU_oo.1) (hB_cc (U τ) (Ioo_subset_Icc_self hU_oo)).1
      have hd_comp := ((hd_psi.comp τ hdU_τ).sqrt hrad_pos.ne').const_mul σ
      have hev : deriv U =ᶠ[𝓝 τ] fun s ↦ σ * Real.sqrt (radicandPsiPQ p q γ E (U s)) := by
        filter_upwards [Ioo_mem_nhds hτ_oo.1 hτ_oo.2] with s hs
        rw [hdU_eq]; dsimp [dU_cand]; rw [(h_cell ⌊τ / Θ⌋ s hs).2.1]
      refine (hd_comp.congr_of_eventuallyEq hev).congr_deriv ?_
      change σ * ((2 * halfAngleAccelPQ p q γ E (U τ)) *
          (σ * Real.sqrt (radicandPsiPQ p q γ E (U τ))) /
          (2 * Real.sqrt (radicandPsiPQ p q γ E (U τ)))) = halfAngleAccelPQ p q γ E (U τ)
      field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
      linear_combination halfAngleAccelPQ p q γ E (U τ) * hσ2
  have hU_cd2 : ContDiff ℝ 2 U := (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun τ ↦ (hdU_all τ).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
      ⟨fun τ ↦ (hd2_all τ).differentiableAt, (funext fun τ ↦ (hd2_all τ).deriv) ▸ haccel_cont⟩⟩
  have hdU0 : deriv U 0 = 0 := by
    have h0 := hU_grid_rad 0; rw [Int.cast_zero, zero_mul] at h0
    rw [congrFun hdU_eq 0]; dsimp [dU_cand]; rw [h0, Real.sqrt_zero, mul_zero]
  refine ⟨hU_cd2, fun τ ↦ (hdU_all τ).differentiableAt, hdU0, fun τ ↦ ?_, hd2_all⟩
  rw [congrFun hdU_eq τ]; dsimp [dU_cand]
  rw [mul_pow, show σ_fn τ ^ 2 = 1 by dsimp [σ_fn]; split_ifs <;> norm_num, one_mul,
    Real.sq_sqrt (hB_cc (U τ) (hU_mem τ)).2]
/-- Global $C^2$ regularity of `halfAnglePeriodicTrajPQ p q γ E` on $\mathbb{R}$. -/
theorem contDiff_two_halfAnglePeriodicTrajPQ {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    ContDiff ℝ 2 (halfAnglePeriodicTrajPQ p q γ E) :=
  (halfAnglePeriodicTrajPQ_c2_props hp hq hγ hE).1
/-- Zero initial velocity $u_E'(0) = 0$ of `halfAnglePeriodicTrajPQ p q γ E`. -/
theorem deriv_halfAnglePeriodicTrajPQ_zero {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    deriv (halfAnglePeriodicTrajPQ p q γ E) 0 = 0 :=
  (halfAnglePeriodicTrajPQ_c2_props hp hq hγ hE).2.2.1
/-- First-integral velocity identity $(u_E')^2 = (q E + \frac{2^q q \gamma}{p} u_E^{2p})^{1/q} -
u_E^2 - u_E^{-2}$ along `halfAnglePeriodicTrajPQ p q γ E`. -/
theorem deriv_halfAnglePeriodicTrajPQ_sq {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (τ : ℝ) :
    (deriv (halfAnglePeriodicTrajPQ p q γ E) τ) ^ 2 =
      (q * E + 2 ^ q * q * γ / p * (halfAnglePeriodicTrajPQ p q γ E τ) ^ (2 * p)) ^ (1 / q) -
        (halfAnglePeriodicTrajPQ p q γ E τ) ^ 2 -
        (halfAnglePeriodicTrajPQ p q γ E τ) ^ (-2 : ℝ) :=
  (halfAnglePeriodicTrajPQ_c2_props hp hq hγ hE).2.2.2.1 τ
/-- Pointwise satisfaction of the $q$-weighted half-angle ODE by `halfAnglePeriodicTrajPQ p q γ E`
on all of $\mathbb{R}$. -/
theorem halfAnglePeriodicTrajPQ_ode {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (τ : ℝ) :
    let u := halfAnglePeriodicTrajPQ p q γ E
    (u τ) ^ (1 - 2 * p) * ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
      (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ := by
  obtain ⟨_, _, _, hsq, hd2⟩ := halfAnglePeriodicTrajPQ_c2_props hp hq hγ hE
  obtain ⟨_, _, _, _, hB_cc, _⟩ := radicandPsiPQ_props (by linarith) hq hγ hE
  set u := halfAnglePeriodicTrajPQ p q γ E
  have hu_pos := halfAnglePeriodicTrajPQ_pos hp hq hγ hE τ
  have hB_pos := (hB_cc (u τ) (halfAnglePeriodicTrajPQ_mem_Icc hp hq hγ hE τ)).1
  have hS_eq : (deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ) =
      (radicandBasePQ p q γ E (u τ)) ^ (1 / q) := by
    have := hsq τ; dsimp [radicandPsiPQ] at this; linarith
  have hS_pos : 0 < (radicandBasePQ p q γ E (u τ)) ^ (1 / q) := Real.rpow_pos_of_pos hB_pos _
  have hd2_eq : deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ) =
      2 ^ q * γ * (u τ) ^ (2 * p - 1) * ((radicandBasePQ p q γ E (u τ)) ^ (1 / q)) ^ (1 - q) := by
    rw [(hd2 τ).deriv]; dsimp [halfAngleAccelPQ]; ring
  dsimp only; rw [hS_eq, hd2_eq]
  calc (u τ) ^ (1 - 2 * p) * ((radicandBasePQ p q γ E (u τ)) ^ (1 / q)) ^ (q - 1) *
        (2 ^ q * γ * (u τ) ^ (2 * p - 1) * ((radicandBasePQ p q γ E (u τ)) ^ (1 / q)) ^ (1 - q))
      = 2 ^ q * γ * ((u τ) ^ (1 - 2 * p) * (u τ) ^ (2 * p - 1)) *
          (((radicandBasePQ p q γ E (u τ)) ^ (1 / q)) ^ (q - 1) *
            ((radicandBasePQ p q γ E (u τ)) ^ (1 / q)) ^ (1 - q)) := by ring
    _ = 2 ^ q * γ := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hS_pos,
          show 1 - 2 * p + (2 * p - 1) = 0 by ring, show q - 1 + (1 - q) = 0 by ring,
          Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]

/-! ### Part 3: Support-Function Periodic Family and Minimal-Period Construction -/

/-- Support-function profile $\varphi_E(\theta) = (u_E(\theta / 2))^2$ associated with
`halfAnglePeriodicTrajPQ p q γ E`. -/
noncomputable def weightedPeriodicSolPQ (p q γ E θ : ℝ) : ℝ :=
  (halfAnglePeriodicTrajPQ p q γ E (θ / 2)) ^ 2
/-- Unfolding equation for `weightedPeriodicSolPQ`. -/
theorem weightedPeriodicSolPQ_def (p q γ E θ : ℝ) :
    weightedPeriodicSolPQ p q γ E θ = (halfAnglePeriodicTrajPQ p q γ E (θ / 2)) ^ 2 := rfl
/-- Unweighted ($q = 1$) support-function profile $\varphi_E(\theta) = (u_E(\theta / 2))^2$. -/
noncomputable def periodicSolP (p γ E θ : ℝ) : ℝ := weightedPeriodicSolPQ p 1 γ E θ
/-- Unfolding equation for `periodicSolP`. -/
theorem periodicSolP_def (p γ E θ : ℝ) :
    periodicSolP p γ E θ = weightedPeriodicSolPQ p 1 γ E θ := rfl
/-- At $q = 1$, `weightedPeriodicSolPQ` specializes to `periodicSolP`. -/
@[simp, grind =] theorem weightedPeriodicSolPQ_one (p γ E θ : ℝ) :
    weightedPeriodicSolPQ p 1 γ E θ = periodicSolP p γ E θ := rfl
/-- Smoothness, positivity, $4\Theta$-periodicity, and ODE satisfaction of
`weightedPeriodicSolPQ p q γ E` on $\mathbb{R}$. -/
theorem weightedPeriodicSolPQ_smooth_and_ode {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    let φ := weightedPeriodicSolPQ p q γ E
    ContDiff ℝ ∞ φ ∧ Function.Periodic φ (4 * periodThetaPQ p q γ E) ∧ (∀ θ, 0 < φ θ) ∧
      ∀ θ, (φ θ) ^ (-p) * (planarHoroRadCosh φ θ) ^ (q - 1) * planarHoroCurvOp φ θ = γ := by
  set u := halfAnglePeriodicTrajPQ p q γ E; set φ := weightedPeriodicSolPQ p q γ E
  have hu_c2 := contDiff_two_halfAnglePeriodicTrajPQ hp hq hγ hE
  have hu_pos := halfAnglePeriodicTrajPQ_pos hp hq hγ hE
  have hφ_c2 : ContDiff ℝ 2 φ := (hu_c2.comp (contDiff_id.div_const 2)).pow 2
  have hφ_pos : ∀ θ, 0 < φ θ := fun θ ↦ sq_pos_of_pos (hu_pos (θ / 2))
  have hφ_ode := (weightedHoroMinkowski_ode_iff_halfAngle_ode hu_c2 hu_pos (fun _ ↦ rfl)).mpr
    (halfAnglePeriodicTrajPQ_ode hp hq hγ hE)
  refine ⟨contDiff_top_of_c2_weightedHoroMinkowski_ode hφ_c2 hφ_pos hφ_ode, fun θ ↦ ?_,
    hφ_pos, hφ_ode⟩
  dsimp [φ, weightedPeriodicSolPQ]
  rw [show (θ + 4 * periodThetaPQ p q γ E) / 2 = θ / 2 + 2 * periodThetaPQ p q γ E by ring,
    halfAnglePeriodicTrajPQ_periodic p q γ E (θ / 2)]
/-- Global $C^\infty$ smoothness of `halfAnglePeriodicTrajPQ p q γ E` on $\mathbb{R}$. -/
theorem contDiff_top_halfAnglePeriodicTrajPQ {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) :
    ContDiff ℝ ∞ (halfAnglePeriodicTrajPQ p q γ E) := by
  obtain ⟨hφ_top, _, hφ_pos, _⟩ := weightedPeriodicSolPQ_smooth_and_ode hp hq hγ hE
  have heq : halfAnglePeriodicTrajPQ p q γ E =
      fun τ ↦ Real.sqrt (weightedPeriodicSolPQ p q γ E (2 * τ)) := funext fun τ ↦ by
    rw [weightedPeriodicSolPQ_def, show 2 * τ / 2 = τ by ring,
      Real.sqrt_sq (halfAnglePeriodicTrajPQ_pos hp hq hγ hE τ).le]
  rw [heq]; exact (hφ_top.comp (contDiff_const.mul contDiff_id)).sqrt fun τ ↦ (hφ_pos (2 * τ)).ne'
/-- Exact characterization of the global minimum locus of `weightedPeriodicSolPQ p q γ E`. -/
theorem weightedPeriodicSolPQ_eq_uMinusPQ_sq_iff {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (θ : ℝ) :
    weightedPeriodicSolPQ p q γ E θ = (uMinusPQ p q γ E) ^ 2 ↔
      ∃ k : ℤ, θ = (k : ℝ) * (4 * periodThetaPQ p q γ E) := by
  have hum_pos : 0 < uMinusPQ p q γ E := (uMinusPQ_spec (by linarith) hq hγ hE).1.1
  rw [weightedPeriodicSolPQ_def, sq_eq_sq₀ (halfAnglePeriodicTrajPQ_pos hp hq hγ hE (θ / 2)).le
    hum_pos.le, halfAnglePeriodicTrajPQ_eq_uMinusPQ_iff hp hq hγ hE (θ / 2)]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
/-- When $\Theta_{p, q}(\gamma, E) = \pi / (2m)$ for $m \ge 1$, `weightedPeriodicSolPQ p q γ E` is
a non-constant smooth $2\pi$-periodic positive weighted solution with minimal positive period
$2\pi / m$. -/
theorem exists_periodic_nonconst_weightedSol_with_minimalPeriod {p q γ E : ℝ} {m : ℕ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E) (hm : 1 ≤ m)
    (hΘ : periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ))) :
    ∃ φ : ℝ → ℝ, IsWeightedHoroMinkowskiSol p q γ φ ∧ (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
      φ 0 < φ (Real.pi / (m : ℝ)) ∧ Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t) ∧
      ∀ θ, φ θ = (uMinusPQ p q γ E) ^ 2 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hφ_top, hφ_per4, hφ_pos, hφ_ode⟩ := weightedPeriodicSolPQ_smooth_and_ode hp hq hγ hE
  set φ := weightedPeriodicSolPQ p q γ E
  have h4Θ : 4 * periodThetaPQ p q γ E = 2 * Real.pi / (m : ℝ) := by
    rw [hΘ]; field_simp [hm_pos.ne']; ring
  have hper_m : Function.Periodic φ (2 * Real.pi / (m : ℝ)) := h4Θ ▸ hφ_per4
  have hper_2pi : Function.Periodic φ (2 * Real.pi) := by
    have hnat := hper_m.nat_mul m; rwa [mul_div_cancel₀ _ hm_pos.ne'] at hnat
  have hφ0 : φ 0 = (uMinusPQ p q γ E) ^ 2 := by
    dsimp [φ, weightedPeriodicSolPQ]; rw [zero_div, halfAnglePeriodicTrajPQ_zero hp hq hγ hE]
  have hφ_half : φ (Real.pi / (m : ℝ)) = (uPlusPQ p q γ E) ^ 2 := by
    dsimp [φ, weightedPeriodicSolPQ]
    rw [show (Real.pi / (m : ℝ)) / 2 = periodThetaPQ p q γ E by rw [hΘ]; field_simp [hm_pos.ne'],
      halfAnglePeriodicTrajPQ_periodThetaPQ hp hq hγ hE]
  obtain ⟨⟨hum_pos, hum_lt⟩, _⟩ := uMinusPQ_spec (by linarith) hq hγ hE
  have hlt_val : φ 0 < φ (Real.pi / (m : ℝ)) := hφ0 ▸ hφ_half ▸
    pow_lt_pow_left₀ (hum_lt.trans (uPlusPQ_spec (by linarith) hq hγ hE).1) hum_pos.le two_ne_zero
  have hlocus : ∀ θ, φ θ = (uMinusPQ p q γ E) ^ 2 ↔
      ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi / (m : ℝ)) := fun θ ↦ by
    rw [weightedPeriodicSolPQ_eq_uMinusPQ_sq_iff hp hq hγ hE θ, h4Θ]
  refine ⟨φ, ⟨hφ_top, hper_2pi, hφ_pos, hφ_ode⟩,
    fun ⟨c, hc⟩ ↦ hlt_val.ne ((hc 0).trans (hc _).symm), hlt_val, hper_m, fun t ht hper_t ↦ ?_,
    hlocus⟩
  obtain ⟨k, hk⟩ := (hlocus t).mp (by have h0t := hper_t 0; rwa [zero_add, hφ0] at h0t)
  have hTm_pos : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) hm_pos
  have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ ht.1) hTm_pos.le)
  linarith [ht.2, le_mul_of_one_le_left hTm_pos.le (by exact_mod_cast hk_pos : (1 : ℝ) ≤ (k : ℝ))]
/-- Any period identity $\Theta_{p, q}(\gamma, E) = \pi / (2m)$ with $m \in \mathbb{Z}$,
$p \le -1$, $q \ge 1$, $\gamma > 0$, and $E > \bar{E}_\gamma^*$ forces $1 \le m$. -/
theorem one_le_of_periodThetaPQ_eq_pi_div_two_mul {p q γ E : ℝ} {m : ℤ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E)
    (hΘ : periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ))) : 1 ≤ m := by
  have hΘ_pos : 0 < Real.pi / (2 * (m : ℝ)) := hΘ ▸ periodThetaPQ_pos hp hq ⟨hγ, hE⟩
  have hden_pos : 0 < 2 * (m : ℝ) := by
    by_contra! hle; linarith [div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hle]
  exact Int.lt_iff_add_one_le.mp (Int.cast_pos.mp (show (0 : ℝ) < (m : ℝ) by linarith))
/-- Existence of a non-constant $(2\pi / m)$-periodic smooth positive weighted solution with
minimal positive period $2\pi / m$ when $E > \bar{E}_\gamma^*$ and
$\Theta_{p, q}(\gamma, E) = \pi / (2m)$ ($m \in \mathbb{Z}$). -/
theorem lemma_6_2_ii {p q γ E : ℝ} {m : ℤ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) (hE : minEnergyPQ p q γ < E)
    (hΘ : periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ))) :
    ∃ φ : ℝ → ℝ, IsWeightedHoroMinkowskiSol p q γ φ ∧
      Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧ (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
      ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t := by
  have hm_ge1 : 1 ≤ m := one_le_of_periodThetaPQ_eq_pi_div_two_mul hp hq hγ hE hΘ
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [← hcast] at hΘ ⊢
  obtain ⟨φ, hsol, hnc, _, hper, hmin, _⟩ :=
    exists_periodic_nonconst_weightedSol_with_minimalPeriod hp hq hγ hE (by omega) hΘ
  exact ⟨φ, hsol, hper, hnc, hmin⟩
/-- Two functions where the first has minimal positive period $2\pi / m_1$ and the second is
$(2\pi / m_2)$-periodic with $1 \le m_1 < m_2$ cannot be equal. -/
theorem ne_of_minimalPeriod_of_lt {φ₁ φ₂ : ℝ → ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂)
    (hmin₁ : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m₁ : ℝ)), ¬ Function.Periodic φ₁ t)
    (hper₂ : Function.Periodic φ₂ (2 * Real.pi / (m₂ : ℝ))) : φ₁ ≠ φ₂ := fun heq ↦ by
  subst heq
  exact hmin₁ (2 * Real.pi / (m₂ : ℝ)) ⟨div_pos (by positivity) (Nat.cast_pos.mpr (by omega)),
    div_lt_div_of_pos_left (by positivity) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_lt.mpr hlt)⟩ hper₂

/-! ### Part 4: Cauchy Uniqueness, Forward Period Quantization, and Weighted Uniqueness -/

private lemma halfAngleWeighted_explicit_second_deriv {p q γ : ℝ} {w : ℝ → ℝ}
    (hw_pos : ∀ τ, 0 < w τ)
    (hode : ∀ τ, (w τ) ^ (1 - 2 * p) *
      ((deriv w τ) ^ 2 + (w τ) ^ 2 + (w τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv w) τ + w τ - (w τ) ^ (-3 : ℝ)) = 2 ^ q * γ) (τ : ℝ) :
    deriv (deriv w) τ = 2 ^ q * γ * (w τ) ^ (2 * p - 1) *
      ((deriv w τ) ^ 2 + (w τ) ^ 2 + (w τ) ^ (-2 : ℝ)) ^ (1 - q) - w τ + (w τ) ^ (-3 : ℝ) := by
  have hpos : 0 < w τ := hw_pos τ
  set S : ℝ := (deriv w τ) ^ 2 + (w τ) ^ 2 + (w τ) ^ (-2 : ℝ)
  have hS_pos : 0 < S := by dsimp [S]; have := Real.rpow_pos_of_pos hpos (-2 : ℝ); positivity
  have hfac_ne : ((w τ) ^ (1 - 2 * p) * S ^ (q - 1)) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hS_pos _)).ne'
  have hlin : deriv (deriv w) τ + w τ - (w τ) ^ (-3 : ℝ) =
      2 ^ q * γ * (w τ) ^ (2 * p - 1) * S ^ (1 - q) := mul_left_cancel₀ hfac_ne <|
    calc (w τ) ^ (1 - 2 * p) * S ^ (q - 1) * (deriv (deriv w) τ + w τ - (w τ) ^ (-3 : ℝ))
        = 2 ^ q * γ := hode τ
      _ = 2 ^ q * γ * ((w τ) ^ (1 - 2 * p) * (w τ) ^ (2 * p - 1)) *
            (S ^ (q - 1) * S ^ (1 - q)) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hS_pos,
            show 1 - 2 * p + (2 * p - 1) = 0 by ring, show q - 1 + (1 - q) = 0 by ring,
            Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      _ = (w τ) ^ (1 - 2 * p) * S ^ (q - 1) *
            (2 ^ q * γ * (w τ) ^ (2 * p - 1) * S ^ (1 - q)) := by ring
  linarith
/-- Global Cauchy uniqueness on $\mathbb{R}$ for positive $C^2$ solutions of the autonomous
$q$-weighted half-angle ODE agreeing in value and first derivative at a point $\tau_0$. -/
theorem eq_of_halfAngleWeighted_ode_of_eq_at {p q γ : ℝ} {u v : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_pos : ∀ τ, 0 < u τ)
    (hu_ode : ∀ τ, (u τ) ^ (1 - 2 * p) *
      ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv u) τ + u τ - (u τ) ^ (-3 : ℝ)) = 2 ^ q * γ)
    (hv_c2 : ContDiff ℝ 2 v) (hv_pos : ∀ τ, 0 < v τ)
    (hv_ode : ∀ τ, (v τ) ^ (1 - 2 * p) *
      ((deriv v τ) ^ 2 + (v τ) ^ 2 + (v τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv v) τ + v τ - (v τ) ^ (-3 : ℝ)) = 2 ^ q * γ)
    {τ₀ : ℝ} (hval : u τ₀ = v τ₀) (hderiv : deriv u τ₀ = deriv v τ₀) : u = v := by
  ext τ; set a : ℝ := min τ τ₀ - 1; set b : ℝ := max τ τ₀ + 1
  have hab : a < b := by dsimp [a, b]; linarith [min_le_right τ τ₀, le_max_right τ τ₀]
  have hτ₀_oo : τ₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [min_le_right τ τ₀],
    by dsimp [b]; linarith [le_max_right τ τ₀]⟩
  have hτ_cc : τ ∈ Icc a b := ⟨by dsimp [a]; linarith [min_le_left τ τ₀],
    by dsimp [b]; linarith [le_max_left τ τ₀]⟩
  have hdu := hu_c2.differentiable (by norm_num); have hddu := hu_c2.differentiable_deriv_two
  have hdv := hv_c2.differentiable (by norm_num); have hddv := hv_c2.differentiable_deriv_two
  have hcu := hdu.continuous; have hcv := hdv.continuous
  have hcdu := hddu.continuous; have hcdv := hddv.continuous
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) (hcu.min hcv).continuousOn
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    ((hcu.max hcv).max (hcdu.norm.max hcdv.norm)).continuousOn
  set m := min (u t₀) (v t₀); set R := max (max (u t₁) (v t₁)) (max ‖deriv u t₁‖ ‖deriv v t₁‖)
  have hm_pos : 0 < m := lt_min (hu_pos t₀) (hv_pos t₀)
  set S : Set (ℝ × ℝ) := Icc m R ×ˢ Icc (-R) R
  set F : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (z.2, 2 ^ q * γ * z.1 ^ (2 * p - 1) * (z.2 ^ 2 + z.1 ^ 2 + z.1 ^ (-2 : ℝ)) ^ (1 - q) -
      z.1 + z.1 ^ (-3 : ℝ))
  have hF_cd : ContDiffOn ℝ 1 F S := fun z hz ↦ by
    have hz1 : 0 < z.1 := lt_of_lt_of_le hm_pos hz.1.1
    have hz_sq : 0 < z.2 ^ 2 + z.1 ^ 2 + z.1 ^ (-2 : ℝ) := by
      have := Real.rpow_pos_of_pos hz1 (-2 : ℝ); positivity
    exact (contDiffAt_snd.prodMk (((((contDiffAt_const.mul
      (contDiffAt_fst.rpow_const_of_ne hz1.ne')).mul
        ((((contDiffAt_snd.pow 2).add (contDiffAt_fst.pow 2)).add
          (contDiffAt_fst.rpow_const_of_ne hz1.ne')).rpow_const_of_ne hz_sq.ne')).sub
      contDiffAt_fst).add (contDiffAt_fst.rpow_const_of_ne hz1.ne')))).contDiffWithinAt
  obtain ⟨_, hlip⟩ := hF_cd.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc m R).prod (convex_Icc (-R) R)) (isCompact_Icc.prod isCompact_Icc)
  have hd_u : ∀ t, HasDerivAt (fun s ↦ (u s, deriv u s)) (F (u t, deriv u t)) t := fun t ↦
    (hdu t).hasDerivAt.prodMk
      ((halfAngleWeighted_explicit_second_deriv hu_pos hu_ode t) ▸ (hddu t).hasDerivAt)
  have hd_v : ∀ t, HasDerivAt (fun s ↦ (v s, deriv v s)) (F (v t, deriv v t)) t := fun t ↦
    (hdv t).hasDerivAt.prodMk
      ((halfAngleWeighted_explicit_second_deriv hv_pos hv_ode t) ▸ (hddv t).hasDerivAt)
  have hmem : ∀ {x dx}, m ≤ x → x ≤ R → ‖dx‖ ≤ R → (x, dx) ∈ S := fun {_ dx} h1 h2 h3 ↦
    ⟨⟨h1, h2⟩, abs_le.mp (Real.norm_eq_abs dx ▸ h3)⟩
  exact congrArg Prod.fst (ODE_solution_unique_of_mem_Icc (v := fun _ ↦ F) (s := fun _ ↦ S)
    (fun _ _ ↦ hlip) hτ₀_oo (hcu.prodMk hcdu).continuousOn (fun t _ ↦ hd_u t)
    (fun t ht ↦ let h := Ioo_subset_Icc_self ht; hmem ((ht₀ h).trans (min_le_left _ _))
      ((le_max_left _ _).trans ((le_max_left _ _).trans (ht₁ h)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (ht₁ h))))
    (hcv.prodMk hcdv).continuousOn (fun t _ ↦ hd_v t)
    (fun t ht ↦ let h := Ioo_subset_Icc_self ht; hmem ((ht₀ h).trans (min_le_right _ _))
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ht₁ h)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (ht₁ h))))
    (Prod.ext hval hderiv) hτ_cc)
/-- **Forward period quantization**: for $p \le -1$, $q \ge 1$, and $\gamma > 0$, every
non-constant smooth $2\pi$-periodic positive solution $\varphi$ of the $q$-weighted horospherical
$p$-Minkowski ODE has conserved half-angle energy $E > \bar{E}_\gamma^*$ and satisfies
$\Theta_{p, q}(\gamma, E) = \pi / (2m)$ for some integer $m \ge 1$. -/
theorem exists_energy_and_mode_of_nonconst_weightedSol {p q γ : ℝ} {φ : ℝ → ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ)
    (hφ : IsWeightedHoroMinkowskiSol p q γ φ) (hnc : ¬ ∃ c : ℝ, ∀ θ, φ θ = c) :
    ∃ E > minEnergyPQ p q γ, ∃ m : ℕ, 1 ≤ m ∧
      periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ)) ∧
      ∀ τ, 1 / q * ((deriv (fun t ↦ Real.sqrt (φ (2 * t))) τ) ^ 2 +
          (Real.sqrt (φ (2 * τ))) ^ 2 + (Real.sqrt (φ (2 * τ))) ^ (-2 : ℝ)) ^ q -
        2 ^ q * γ / p * (Real.sqrt (φ (2 * τ))) ^ (2 * p) = E := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hφ_pos, hu_cd, hu_per, hu_pos, hu_ode⟩ :=
    isWeightedHoroMinkowskiSol_iff_isHalfAngleWeightedSol.mp hφ
  set u : ℝ → ℝ := fun t ↦ Real.sqrt (φ (2 * t))
  have hu_c2 : ContDiff ℝ 2 u := hu_cd.of_le (by simp)
  have hu_cont : Continuous u := (hu_c2.differentiable (by norm_num)).continuous
  set E := ((deriv u 0) ^ 2 + (u 0) ^ 2 + (u 0) ^ (-2 : ℝ)) ^ q / q -
    2 ^ q * γ / p * (u 0) ^ (2 * p)
  have hcons : ∀ τ, ((deriv u τ) ^ 2 + (u τ) ^ 2 + (u τ) ^ (-2 : ℝ)) ^ q / q -
      2 ^ q * γ / p * (u τ) ^ (2 * p) = E := fun τ ↦
    halfAngleFirstIntegralPQ_const hp_neg.ne hq_pos.ne' hu_c2 hu_pos hu_ode τ 0
  obtain ⟨τ_min, _, hmin_on⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.pi_pos.le) hu_cont.continuousOn
  obtain ⟨τ_max, _, hmax_on⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.pi_pos.le) hu_cont.continuousOn
  have hall : ∀ τ, u τ_min ≤ u τ ∧ u τ ≤ u τ_max := fun τ ↦ by
    rcases (by rw [← zero_add Real.pi, hu_per.image_Icc Real.pi_pos 0]; exact mem_range_self τ :
      u τ ∈ u '' Icc 0 Real.pi) with ⟨y, hy, hy_eq⟩
    exact ⟨hy_eq ▸ hmin_on hy, hy_eq ▸ hmax_on hy⟩
  have hmin_lt_max : u τ_min < u τ_max := lt_of_le_of_ne ((hall 0).1.trans (hall 0).2) fun heq ↦
    hnc ⟨(u τ_min) ^ 2, fun θ ↦ by
      have huθ := le_antisymm ((hall (θ / 2)).2.trans_eq heq.symm) (hall (θ / 2)).1
      have hsq : φ θ = (u (θ / 2)) ^ 2 := by
        dsimp [u]; rw [show 2 * (θ / 2) = θ by ring, Real.sq_sqrt (hφ_pos θ).le]
      rw [hsq, huθ]⟩
  have hd_min := IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun τ ↦ (hall τ).1)
  have hd_max := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun τ ↦ (hall τ).2)
  have hE_min : energyWellPQ p q γ (u τ_min) = E := by
    have h := hcons τ_min; rwa [hd_min, zero_pow two_ne_zero, zero_add] at h
  have hE_max : energyWellPQ p q γ (u τ_max) = E := by
    have h := hcons τ_max; rwa [hd_max, zero_pow two_ne_zero, zero_add] at h
  have hE_gt : minEnergyPQ p q γ < E := by
    refine lt_of_le_of_ne (hE_min ▸ minEnergyPQ_le_energyWellPQ hp_neg hq hγ (hu_pos τ_min))
      fun hEq ↦ ?_
    set u₀ := uCritPQ p q γ; have hu₀_pos := zero_lt_one.trans (uCritPQ_spec hp_neg hq hγ).1
    have heq_u₀ : ∀ v > 0, energyWellPQ p q γ v = minEnergyPQ p q γ → v = u₀ := fun v hv _ ↦ by
      rcases lt_trichotomy v u₀ with hlt | rfl | hgt
      · linarith [strictAntiOn_energyWellPQ_Ioc hp_neg hq hγ ⟨hv, hlt.le⟩ ⟨hu₀_pos, le_rfl⟩ hlt,
          minEnergyPQ_def p q γ]
      · rfl
      · linarith [strictMonoOn_energyWellPQ_Ici hp_neg hq hγ le_rfl hgt.le hgt,
          minEnergyPQ_def p q γ]
    exact hmin_lt_max.ne ((heq_u₀ (u τ_min) (hu_pos τ_min) (hE_min.trans hEq.symm)).trans
      (heq_u₀ (u τ_max) (hu_pos τ_max) (hE_max.trans hEq.symm)).symm)
  have hum_lt_up :=
    (uMinusPQ_spec hp_neg hq hγ hE_gt).1.2.trans (uPlusPQ_spec hp_neg hq hγ hE_gt).1
  have hmin_c := ((energyWellPQ_lt_and_eq_iff hp_neg hq hγ hE_gt (hu_pos τ_min)).2).mp hE_min
  have hmax_c := ((energyWellPQ_lt_and_eq_iff hp_neg hq hγ hE_gt (hu_pos τ_max)).2).mp hE_max
  have hu_τmin : u τ_min = uMinusPQ p q γ E := by
    rcases hmin_c with h1 | h1 <;> rcases hmax_c with h2 | h2
    exacts [h1, h1, by linarith, by linarith]
  set U := halfAnglePeriodicTrajPQ p q γ E; set v : ℝ → ℝ := fun τ ↦ U (τ - τ_min)
  have hU_c2 := contDiff_two_halfAnglePeriodicTrajPQ hp hq hγ hE_gt
  have hv_c2 : ContDiff ℝ 2 v := hU_c2.comp (contDiff_id.sub contDiff_const)
  have hv_pos : ∀ τ, 0 < v τ := fun τ ↦ halfAnglePeriodicTrajPQ_pos hp hq hγ hE_gt (τ - τ_min)
  have hd_v : deriv v = fun τ ↦ deriv U (τ - τ_min) := funext fun τ ↦ by
    have hc := (hU_c2.differentiable (by norm_num) (τ - τ_min)).hasDerivAt.comp τ
      ((hasDerivAt_id τ).sub_const τ_min)
    rw [mul_one] at hc
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  have hdd_v : ∀ τ, deriv (deriv v) τ = deriv (deriv U) (τ - τ_min) := fun τ ↦ by
    rw [hd_v]
    have hc := (hU_c2.differentiable_deriv_two (τ - τ_min)).hasDerivAt.comp τ
      ((hasDerivAt_id τ).sub_const τ_min)
    rw [mul_one] at hc
    exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv
  have hv_ode : ∀ τ, (v τ) ^ (1 - 2 * p) *
      ((deriv v τ) ^ 2 + (v τ) ^ 2 + (v τ) ^ (-2 : ℝ)) ^ (q - 1) *
        (deriv (deriv v) τ + v τ - (v τ) ^ (-3 : ℝ)) = 2 ^ q * γ := fun τ ↦ by
    rw [congrFun hd_v τ, hdd_v τ]; exact halfAnglePeriodicTrajPQ_ode hp hq hγ hE_gt (τ - τ_min)
  have hv_val : u τ_min = v τ_min := by
    change u τ_min = halfAnglePeriodicTrajPQ p q γ E (τ_min - τ_min)
    rw [sub_self, hu_τmin, halfAnglePeriodicTrajPQ_zero hp hq hγ hE_gt]
  have hv_deriv : deriv u τ_min = deriv v τ_min := by
    rw [congrFun hd_v τ_min, sub_self, hd_min, deriv_halfAnglePeriodicTrajPQ_zero hp hq hγ hE_gt]
  have hu_eq_v := eq_of_halfAngleWeighted_ode_of_eq_at hu_c2 hu_pos hu_ode hv_c2 hv_pos hv_ode
    hv_val hv_deriv
  have hU_pi : U Real.pi = uMinusPQ p q γ E := by
    have hstep := congrFun hu_eq_v (τ_min + Real.pi); dsimp [v] at hstep
    rw [add_sub_cancel_left, hu_per τ_min, hu_τmin] at hstep; exact hstep.symm
  obtain ⟨m_int, hm_int⟩ :=
    (halfAnglePeriodicTrajPQ_eq_uMinusPQ_iff hp hq hγ hE_gt Real.pi).mp hU_pi
  have hΘ_pos : 0 < periodThetaPQ p q γ E := periodThetaPQ_pos hp hq ⟨hγ, hE_gt⟩
  have hm_pos : 0 < m_int :=
    Int.cast_pos.mp (pos_of_mul_pos_left (hm_int ▸ Real.pi_pos) (by positivity))
  set m : ℕ := m_int.toNat
  have hm_cast : (m : ℝ) = (m_int : ℝ) := by
    dsimp [m]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hm_pos.le]
  have hΘ_eq : periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ)) := by
    rw [hm_cast, eq_div_iff (mul_ne_zero two_ne_zero (Int.cast_pos.mpr hm_pos).ne')]; linarith
  exact ⟨E, hE_gt, m, by omega, hΘ_eq, fun τ ↦ by rw [one_div_mul_eq_div]; exact hcons τ⟩
/-- Uniqueness criterion for the $q$-weighted horospherical $p$-Minkowski ODE ($p \le -1$,
$q \ge 1$, $\gamma > 0$): if $\pi / 4 < \Theta_{p, q}(\gamma, E) < \pi / 2$ for every
$E > \bar{E}_\gamma^*$, then every solution is constant and the solution is unique. -/
theorem lemma_6_2_i {p q γ : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ)
    (hΘ : ∀ E > minEnergyPQ p q γ,
      Real.pi / 4 < periodThetaPQ p q γ E ∧ periodThetaPQ p q γ E < Real.pi / 2) :
    (∀ φ, IsWeightedHoroMinkowskiSol p q γ φ → ∃ c > 0, ∀ θ, φ θ = c) ∧
      ∃! φ, IsWeightedHoroMinkowskiSol p q γ φ := by
  have hconst_all : ∀ φ, IsWeightedHoroMinkowskiSol p q γ φ → ∃ c > 0, ∀ θ, φ θ = c :=
    fun φ hφ ↦ by
      by_cases hconst : ∃ c : ℝ, ∀ θ, φ θ = c
      · obtain ⟨c, hc⟩ := hconst; exact ⟨c, hc 0 ▸ hφ.2.2.1 0, hc⟩
      · exfalso
        obtain ⟨E, hE, m, hm, hΘ_eq, _⟩ :=
          exists_energy_and_mode_of_nonconst_weightedSol hp hq hγ hφ hconst
        obtain ⟨hgt_quarter, hlt_half⟩ := hΘ E hE; rw [hΘ_eq] at hgt_quarter hlt_half
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hgt_quarter
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hlt_half
        have hm_lt2 : m < 2 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 2)
        have hm_gt1 : 1 < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (1 : ℝ) < (m : ℝ))
        omega
  refine ⟨hconst_all, ?_⟩
  obtain ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, hc₀_uniq⟩ := existsUnique_pos_root_weighted_const_ode hp hq hγ
  refine ⟨fun _ ↦ c₀, (isWeightedHoroMinkowskiSol_const_iff hc₀_pos).mpr hc₀_eq, fun φ hφ ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := hconst_all φ hφ
  have hφ_eq : φ = fun _ ↦ c := funext hc_eq; subst hφ_eq
  rw [hc₀_uniq c ⟨hc_pos, (isWeightedHoroMinkowskiSol_const_iff hc_pos).mp hφ⟩]
/-- Combined weighted period-function uniqueness and periodic-solution existence criteria for
$p \le -1$, $q \ge 1$, and $\gamma > 0$. -/
theorem lemma_6_2 {p q γ : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) (hγ : 0 < γ) :
    ((∀ E > minEnergyPQ p q γ,
        Real.pi / 4 < periodThetaPQ p q γ E ∧ periodThetaPQ p q γ E < Real.pi / 2) →
      (∀ φ, IsWeightedHoroMinkowskiSol p q γ φ → ∃ c > 0, ∀ θ, φ θ = c) ∧
        ∃! φ, IsWeightedHoroMinkowskiSol p q γ φ) ∧
    ∀ {E : ℝ} {m : ℤ}, minEnergyPQ p q γ < E →
      periodThetaPQ p q γ E = Real.pi / (2 * (m : ℝ)) →
      ∃ φ : ℝ → ℝ, IsWeightedHoroMinkowskiSol p q γ φ ∧
        Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧ (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
        ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t :=
  ⟨lemma_6_2_i hp hq hγ, fun hE hΘ ↦ lemma_6_2_ii hp hq hγ hE hΘ⟩

/-! ### Part 5: Unweighted ($q = 1$) Specializations -/

/-- Forward period quantization for non-constant unweighted solutions ($p \le -1$, $\gamma > 0$):
conserved energy $E > E_\gamma^*$ and $\Theta_p(\gamma, E) = \pi / (2m)$ ($m \ge 1$). -/
theorem exists_energy_and_mode_of_nonconst_sol {p γ : ℝ} {φ : ℝ → ℝ} (hp : p ≤ -1) (hγ : 0 < γ)
    (hφ : IsHoroMinkowskiSol p γ φ) (hnc : ¬ ∃ c : ℝ, ∀ θ, φ θ = c) :
    ∃ E > minEnergyP p γ, ∃ m : ℕ, 1 ≤ m ∧ periodThetaP p γ E = Real.pi / (2 * (m : ℝ)) ∧
      ∀ τ, (deriv (fun t ↦ Real.sqrt (φ (2 * t))) τ) ^ 2 +
          (Real.sqrt (φ (2 * τ))) ^ 2 + (Real.sqrt (φ (2 * τ))) ^ (-2 : ℝ) -
        2 * γ / p * (Real.sqrt (φ (2 * τ))) ^ (2 * p) = E := by
  obtain ⟨E, hE, m, hm, hΘ, hcons⟩ := exists_energy_and_mode_of_nonconst_weightedSol hp le_rfl hγ
    (isWeightedHoroMinkowskiSol_one_iff.mpr hφ) hnc
  rw [minEnergyPQ_one] at hE; rw [periodThetaPQ_one] at hΘ
  exact ⟨E, hE, m, hm, hΘ, fun τ ↦ by simpa using hcons τ⟩
/-- Unweighted uniqueness criterion ($p \le -1$, $\gamma > 0$): if $\pi / 4 < \Theta_p(\gamma, E)
< \pi / 2$ for every $E > E_\gamma^*$, then every solution is constant and unique. -/
theorem lemma_2_2_i {p γ : ℝ} (hp : p ≤ -1) (hγ : 0 < γ)
    (hΘ : ∀ E > minEnergyP p γ,
      Real.pi / 4 < periodThetaP p γ E ∧ periodThetaP p γ E < Real.pi / 2) :
    (∀ φ, IsHoroMinkowskiSol p γ φ → ∃ c > 0, ∀ θ, φ θ = c) ∧ ∃! φ, IsHoroMinkowskiSol p γ φ := by
  obtain ⟨hconst, φ₀, hφ₀, huniq⟩ := lemma_6_2_i hp le_rfl hγ fun E hE ↦ by
    rw [minEnergyPQ_one] at hE; rw [periodThetaPQ_one]; exact hΘ E hE
  exact ⟨fun φ hφ ↦ hconst φ (isWeightedHoroMinkowskiSol_one_iff.mpr hφ), φ₀,
    isWeightedHoroMinkowskiSol_one_iff.mp hφ₀,
    fun φ hφ ↦ huniq φ (isWeightedHoroMinkowskiSol_one_iff.mpr hφ)⟩
/-- Unweighted minimal-period construction ($p \le -1$, $\gamma > 0$, $E > E_\gamma^*$): when
$\Theta_p(\gamma, E) = \pi / (2m)$ ($m \ge 1$), there exists a non-constant solution with minimal
positive period $2\pi / m$. -/
theorem exists_periodic_nonconst_sol_with_minimalPeriod {p γ E : ℝ} {m : ℕ}
    (hp : p ≤ -1) (hγ : 0 < γ) (hE : minEnergyP p γ < E) (hm : 1 ≤ m)
    (hΘ : periodThetaP p γ E = Real.pi / (2 * (m : ℝ))) :
    ∃ φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ ∧ (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
      φ 0 < φ (Real.pi / (m : ℝ)) ∧ Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧
      (∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t) ∧
      ∀ θ, φ θ = (uMinusP p γ E) ^ 2 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi / (m : ℝ)) := by
  obtain ⟨φ, hsol, hnc, hlt, hper, hmin, hlocus⟩ :=
    exists_periodic_nonconst_weightedSol_with_minimalPeriod hp le_rfl hγ
      (by rwa [minEnergyPQ_one]) hm (by rwa [periodThetaPQ_one])
  rw [uMinusPQ_one] at hlocus
  exact ⟨φ, isWeightedHoroMinkowskiSol_one_iff.mp hsol, hnc, hlt, hper, hmin, hlocus⟩
/-- Unweighted periodic-solution existence ($p \le -1$, $\gamma > 0$, $E > E_\gamma^*$): when
$\Theta_p(\gamma, E) = \pi / (2m)$ ($m \in \mathbb{Z}$), there exists a non-constant solution with
minimal positive period $2\pi / m$. -/
theorem lemma_2_2_ii {p γ E : ℝ} {m : ℤ}
    (hp : p ≤ -1) (hγ : 0 < γ) (hE : minEnergyP p γ < E)
    (hΘ : periodThetaP p γ E = Real.pi / (2 * (m : ℝ))) :
    ∃ φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ ∧ Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧
      (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
      ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t := by
  obtain ⟨φ, hsol, hper, hnc, hmin⟩ := lemma_6_2_ii hp le_rfl hγ
    (by rwa [minEnergyPQ_one]) (by rwa [periodThetaPQ_one])
  exact ⟨φ, isWeightedHoroMinkowskiSol_one_iff.mp hsol, hper, hnc, hmin⟩
/-- Combined unweighted period-function uniqueness and periodic-solution existence criteria for
$p \le -1$ and $\gamma > 0$. -/
theorem lemma_2_2 {p γ : ℝ} (hp : p ≤ -1) (hγ : 0 < γ) :
    ((∀ E > minEnergyP p γ,
        Real.pi / 4 < periodThetaP p γ E ∧ periodThetaP p γ E < Real.pi / 2) →
      (∀ φ, IsHoroMinkowskiSol p γ φ → ∃ c > 0, ∀ θ, φ θ = c) ∧ ∃! φ, IsHoroMinkowskiSol p γ φ) ∧
    ∀ {E : ℝ} {m : ℤ}, minEnergyP p γ < E → periodThetaP p γ E = Real.pi / (2 * (m : ℝ)) →
      ∃ φ : ℝ → ℝ, IsHoroMinkowskiSol p γ φ ∧ Function.Periodic φ (2 * Real.pi / (m : ℝ)) ∧
        (¬ ∃ c : ℝ, ∀ θ, φ θ = c) ∧
        ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi / (m : ℝ)), ¬ Function.Periodic φ t :=
  ⟨lemma_2_2_i hp hγ, fun hE hΘ ↦ lemma_2_2_ii hp hγ hE hΘ⟩

end Papers.arxiv_2405_04301
