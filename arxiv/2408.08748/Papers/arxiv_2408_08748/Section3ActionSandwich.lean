module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3DiscreteActions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part III-B2): Dynamic Programming Sandwich for `discreteActionIter`

This module proves the piecewise-constant dynamic programming sandwich estimate
`discreteActionIter_sandwich` comparing `discreteActionIter` against `variationalPotential`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

private lemma energyDensity_diff_le {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} {M_b δ βm βp s : ℝ}
    (h1 : βm ≤ shiftedBurgersVel k j (u_b s)) (h2 : shiftedBurgersVel k j (u_b s) ≤ βp)
    (h3 : βp - βm ≤ δ) (h4 : |βm| ≤ M_b) (h5 : |βp| ≤ M_b) :
    (posPart βp) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
    boundaryEnergyDensity k j u_b s - (posPart βm) ^ 2 / 2 ≤ M_b * δ := by
  set βs := shiftedBurgersVel k j (u_b s)
  have hE : boundaryEnergyDensity k j u_b s = (posPart βs) ^ 2 / 2 := by
    rw [boundaryEnergyDensity_def, ← shiftedBurgersVel_eq_add_sign]
  have hM_nn : 0 ≤ M_b := le_trans (abs_nonneg βp) h5
  have hpb_le : ∀ a, |a| ≤ M_b → posPart a ≤ M_b := fun a ha ↦ by
    by_cases h : 0 ≤ a
    · rw [posPart_of_nonneg h]; exact le_trans (le_abs_self a) ha
    · rw [posPart_of_nonpos (not_le.mp h).le]; exact hM_nn
  have hmono : ∀ a b : ℝ, a ≤ b → posPart a ≤ posPart b := fun a b hab ↦ by
    simp_rw [posPart_def]; exact max_le_max hab le_rfl
  have hlip : ∀ a b : ℝ, a ≤ b → posPart b - posPart a ≤ b - a := fun a b hab ↦ by
    have h := posPart_lipschitz.dist_le_mul b a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono a b hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)] at h
    simpa using h
  have hps_le : posPart βs ≤ M_b := le_trans (hmono βs βp h2) (hpb_le βp h5)
  rw [hE]
  constructor
  · have hmul := mul_le_mul (by linarith [hpb_le βp h5] : posPart βp + posPart βs ≤ 2 * M_b)
      (le_trans (hlip βs βp h2) (by linarith : βp - βs ≤ δ))
      (sub_nonneg.mpr (hmono βs βp h2)) (by linarith)
    linarith [show (posPart βp) ^ 2 / 2 - (posPart βs) ^ 2 / 2 =
      (posPart βp + posPart βs) * (posPart βp - posPart βs) / 2 by ring]
  · have hmul := mul_le_mul (by linarith [hpb_le βm h4] : posPart βs + posPart βm ≤ 2 * M_b)
      (le_trans (hlip βm βs h1) (by linarith : βs - βm ≤ δ))
      (sub_nonneg.mpr (hmono βm βs h1)) (by linarith)
    linarith [show (posPart βs) ^ 2 / 2 - (posPart βm) ^ 2 / 2 =
      (posPart βs + posPart βm) * (posPart βs - posPart βm) / 2 by ring]

private lemma constBoundary_eq_00 (β x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    constBoundaryMinAction β x y t = boundaryMinAction 0 0 (fun _ ↦ β) x y t ∧
    constCombinedAction β x y t = combinedAction 0 0 (fun _ ↦ β) x y t ∧
    (∀ s : ℝ, boundaryEnergyDensity 0 0 (fun _ ↦ β) s = (posPart β) ^ 2 / 2) := by
  have h := (constBoundaryMinAction_eq_boundaryMinAction (k := 0) (j := 0) β hx hy ht).symm
  have hsh : shiftedBurgersVel 0 0 β = β := by simp
  rw [hsh] at h
  refine ⟨h, ?_, fun s ↦ ?_⟩
  · rw [constCombinedAction_def, combinedAction_def, h]
  · rw [boundaryEnergyDensity_def, ← shiftedBurgersVel_eq_add_sign, hsh]

private lemma integral_energy_shift_bounds {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {t₁ Δt M_b δ βm βp τ₁' τ₂' : ℝ} (hMb : 0 ≤ M_b) (hδ : 0 ≤ δ)
    (h12 : τ₁' ≤ τ₂') (h1 : 0 ≤ τ₁') (h2 : τ₂' ≤ Δt)
    (hbound : ∀ s ∈ Icc t₁ (t₁ + Δt),
      (posPart βp) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
      boundaryEnergyDensity k j u_b s - (posPart βm) ^ 2 / 2 ≤ M_b * δ) :
    (-(∫ s in (t₁ + τ₁')..(t₁ + τ₂'), boundaryEnergyDensity k j u_b s) ≤
      -(∫ _s in τ₁'..τ₂', (posPart βp) ^ 2 / 2) + M_b * δ * Δt) ∧
    (-(∫ _s in τ₁'..τ₂', (posPart βm) ^ 2 / 2) ≤
      -(∫ s in (t₁ + τ₁')..(t₁ + τ₂'), boundaryEnergyDensity k j u_b s) + M_b * δ * Δt) := by
  have hshift : (∫ s in (t₁ + τ₁')..(t₁ + τ₂'), boundaryEnergyDensity k j u_b s) =
      ∫ u in τ₁'..τ₂', boundaryEnergyDensity k j u_b (u + t₁) := by
    rw [show t₁ + τ₁' = τ₁' + t₁ by ring, show t₁ + τ₂' = τ₂' + t₁ by ring]
    exact (intervalIntegral.integral_comp_add_right
      (fun s ↦ boundaryEnergyDensity k j u_b s) t₁).symm
  have hint : IntervalIntegrable (fun u ↦ boundaryEnergyDensity k j u_b (u + t₁)) volume τ₁' τ₂' :=
    ((continuous_boundaryEnergyDensity (k := k) (j := j) hub).comp
      (continuous_id.add continuous_const)).intervalIntegrable τ₁' τ₂'
  have hmul : (τ₂' - τ₁') * (M_b * δ) ≤ Δt * (M_b * δ) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hMb hδ)
  constructor
  · have hmono := intervalIntegral.integral_mono_on h12 intervalIntegrable_const hint
      (fun u ⟨hu1, hu2⟩ ↦ show (posPart βp) ^ 2 / 2 - M_b * δ ≤
        boundaryEnergyDensity k j u_b (u + t₁) by
        linarith [(hbound (u + t₁) ⟨by linarith, by linarith⟩).1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono ⊢
    rw [mul_sub] at hmono; linarith
  · have hmono := intervalIntegral.integral_mono_on h12 hint intervalIntegrable_const
      (fun u ⟨hu1, hu2⟩ ↦ show boundaryEnergyDensity k j u_b (u + t₁) ≤
        (posPart βm) ^ 2 / 2 + M_b * δ by
        linarith [(hbound (u + t₁) ⟨by linarith, by linarith⟩).2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono ⊢
    rw [mul_add] at hmono; linarith

private lemma combinedAction_sub_step {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {t₁ Δt M_b δ βm βp x z y : ℝ} (ht₁ : 0 < t₁) (hΔt : 0 < Δt)
    (hMb : 0 ≤ M_b) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hbound : ∀ s ∈ Icc t₁ (t₁ + Δt),
      (posPart βp) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
      boundaryEnergyDensity k j u_b s - (posPart βm) ^ 2 / 2 ≤ M_b * δ) :
    combinedAction k j u_b x y (t₁ + Δt) ≤
      constCombinedAction βp x z Δt + combinedAction k j u_b z y t₁ + M_b * δ * Δt := by
  have ht_tot : 0 < t₁ + Δt := by linarith
  have hM_nn : 0 ≤ M_b * δ * Δt := mul_nonneg (mul_nonneg hMb hδ) hΔt.le
  obtain ⟨hconst_eq, _, hE0⟩ := constBoundary_eq_00 βp x z Δt hx hz hΔt
  have h_IA : interiorAction x y (t₁ + Δt) ≤ interiorAction x z Δt + interiorAction z y t₁ := by
    simp_rw [interiorAction_def]
    have h1 := sq_add_div_le (a := z - y) (b := x - z) hΔt.le ht₁ (fun _ ↦ hΔt)
    rwa [show z - y + (x - z) = x - y by ring, add_comm Δt t₁] at h1
  have h_IB : boundaryMinAction k j u_b x y (t₁ + Δt) ≤
      constBoundaryMinAction βp x z Δt + interiorAction z y t₁ + M_b * δ * Δt := by
    rw [hconst_eq]
    suffices h : boundaryMinAction k j u_b x y (t₁ + Δt) - interiorAction z y t₁ - M_b * δ * Δt ≤
        boundaryMinAction 0 0 (fun _ ↦ βp) x z Δt by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty z hΔt).image _) ?_
    rintro _ ⟨⟨τ₁', τ₂'⟩, hp', rfl⟩
    obtain ⟨hτ₁'0, hτ₁'2, hτ₂'Δ, hz_imp⟩ := hp'
    have hB_tot := boundaryMinAction_le_of_mem (k := k) (j := j) hub x hy ht_tot
      (⟨by linarith, by linarith, by linarith, fun _ ↦ by linarith⟩ :
        (t₁ + τ₁', t₁ + τ₂') ∈ admissibleBoundaryTimes y (t₁ + Δt))
    have hdiv := sq_add_div_le (a := y - z) (b := z) hτ₁'0 ht₁
      (fun hne ↦ hz_imp (lt_of_le_of_ne hz (Ne.symm hne)))
    rw [show y - z + z = y by ring, show (y - z) ^ 2 = (z - y) ^ 2 by ring, add_comm τ₁' t₁] at hdiv
    have hsh := (integral_energy_shift_bounds hub hMb hδ hτ₁'2 hτ₁'0 hτ₂'Δ.le hbound).1
    simp_rw [boundaryPathAction_def, hE0] at hB_tot ⊢
    rw [interiorAction_def]
    rw [show t₁ + Δt - (t₁ + τ₂') = Δt - τ₂' by ring] at hB_tot; linarith
  have h_BI : boundaryMinAction k j u_b x y (t₁ + Δt) ≤
      interiorAction x z Δt + boundaryMinAction k j u_b z y t₁ + M_b * δ * Δt := by
    suffices h : boundaryMinAction k j u_b x y (t₁ + Δt) - interiorAction x z Δt - M_b * δ * Δt ≤
        boundaryMinAction k j u_b z y t₁ by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty y ht₁).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    have hB_tot := boundaryMinAction_le_of_mem (k := k) (j := j) hub x hy ht_tot
      ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩
    have hdiv := sq_add_div_le (a := z) (b := x - z) hΔt.le (sub_pos.mpr hp.2.2.1) (fun _ ↦ hΔt)
    rw [show z + (x - z) = x by ring, show Δt + (t₁ - τ₂) = t₁ + Δt - τ₂ by ring] at hdiv
    simp_rw [boundaryPathAction_def] at hB_tot ⊢
    rw [interiorAction_def]; linarith
  have h_BB : boundaryMinAction k j u_b x y (t₁ + Δt) ≤
      constBoundaryMinAction βp x z Δt + boundaryMinAction k j u_b z y t₁ + M_b * δ * Δt := by
    rw [hconst_eq]
    suffices h : boundaryMinAction k j u_b x y (t₁ + Δt) - boundaryMinAction k j u_b z y t₁ -
        M_b * δ * Δt ≤ boundaryMinAction 0 0 (fun _ ↦ βp) x z Δt by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty z hΔt).image _) ?_
    rintro _ ⟨⟨τ₁', τ₂'⟩, hp', rfl⟩
    suffices h2 : boundaryMinAction k j u_b x y (t₁ + Δt) -
        boundaryPathAction 0 0 (fun _ ↦ βp) x z Δt τ₁' τ₂' - M_b * δ * Δt ≤
        boundaryMinAction k j u_b z y t₁ by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty y ht₁).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    obtain ⟨hτ₁0, hτ₁2, hτ₂t₁, hy_imp⟩ := hp; obtain ⟨hτ₁'0, hτ₁'2, hτ₂'Δ, _⟩ := hp'
    have hB_tot := boundaryMinAction_le_of_mem (k := k) (j := j) (τ₁ := τ₁) (τ₂ := t₁ + τ₂')
      hub x hy ht_tot ⟨hτ₁0, by linarith, by linarith, hy_imp⟩
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁ τ₂)
      (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₂ (t₁ + τ₁'))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁ (t₁ + τ₁'))
      (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub (t₁ + τ₁') (t₁ + τ₂'))
    have hmid_nn : 0 ≤ ∫ s in τ₂..(t₁ + τ₁'), boundaryEnergyDensity k j u_b s :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun s _ ↦ boundaryEnergyDensity_nonneg k j u_b s)
    have hsh := (integral_energy_shift_bounds hub hMb hδ hτ₁'2 hτ₁'0 hτ₂'Δ.le hbound).1
    dsimp only at hsh
    simp_rw [boundaryPathAction_def, hE0] at hB_tot ⊢
    rw [show t₁ + Δt - (t₁ + τ₂') = Δt - τ₂' by ring] at hB_tot
    linarith [show 0 ≤ z ^ 2 / (2 * (t₁ - τ₂)) by positivity,
      show 0 ≤ z ^ 2 / (2 * τ₁') by positivity]
  simp_rw [constCombinedAction_def, combinedAction_def]
  rcases le_total (interiorAction x z Δt) (constBoundaryMinAction βp x z Δt) with h1 | h1 <;>
    rcases le_total (interiorAction z y t₁) (boundaryMinAction k j u_b z y t₁) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact le_trans (min_le_left _ _) (by linarith)
  · rw [min_eq_left h1, min_eq_right h2]; exact le_trans (min_le_right _ _) h_BI
  · rw [min_eq_right h1, min_eq_left h2]; exact le_trans (min_le_right _ _) h_IB
  · rw [min_eq_right h1, min_eq_right h2]; exact le_trans (min_le_right _ _) h_BB

private lemma boundaryMinAction_zero_right_le {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {y t₁ τ₁ : ℝ} (hy : 0 ≤ y) (ht₁ : 0 < t₁) (hτ₁0 : 0 ≤ τ₁) (hτ₁_lt : τ₁ < t₁)
    (hy_imp : 0 < y → 0 < τ₁) :
    boundaryMinAction k j u_b 0 y t₁ ≤
      -(∫ s in τ₁..t₁, boundaryEnergyDensity k j u_b s) + y ^ 2 / (2 * τ₁) := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁.le)
    (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s₀
  have hCb_ge0 : 0 ≤ C_b := le_trans (boundaryEnergyDensity_nonneg k j u_b 0)
    (hs₀ ⟨le_refl 0, ht₁.le⟩)
  by_contra hlt
  set d := boundaryMinAction k j u_b 0 y t₁ -
    (-(∫ s in τ₁..t₁, boundaryEnergyDensity k j u_b s) + y ^ 2 / (2 * τ₁))
  have hd_pos : 0 < d := sub_pos.mpr (lt_of_not_ge hlt)
  set ε := min ((t₁ - τ₁) / 2) (d / (2 * (C_b + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hd_pos (by linarith))
  have hε_half : ε ≤ (t₁ - τ₁) / 2 := min_le_left _ _
  have hBm := boundaryMinAction_le_of_mem (k := k) (j := j) (τ₁ := τ₁) (τ₂ := t₁ - ε)
    hub 0 hy ht₁ ⟨hτ₁0, by linarith, by linarith, hy_imp⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁ (t₁ - ε))
    (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub (t₁ - ε) t₁)
  have htail : (∫ s in (t₁ - ε)..t₁, boundaryEnergyDensity k j u_b s) ≤ C_b * ε := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_boundaryEnergyDensity hub (t₁ - ε) t₁) intervalIntegrable_const
      (fun s ⟨hs1, hs2⟩ ↦ hs₀ ⟨by linarith, hs2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have h2 : C_b * ε ≤ d / 2 := by
    have hε_le : ε ≤ d / (2 * (C_b + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (C_b + 1))).mp hε_le
    nlinarith
  simp_rw [boundaryPathAction_def] at hBm
  simp only [zero_pow two_ne_zero, zero_div, add_zero] at hBm; linarith

private lemma discreteActionStep_super_step {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {t₁ Δt M_b δ βm βp err : ℝ} (ht₁ : 0 < t₁) (hΔt : 0 < Δt)
    (hMb : 0 ≤ M_b) (hδ : 0 ≤ δ) {V : ℝ → ℝ}
    (hBddV : ∀ x ≥ 0, BddBelow ((fun z ↦ constCombinedAction βm x z Δt + V z) '' Ici 0))
    (hV : ∀ z ≥ 0, V z ≤ variationalPotential k j u₀ u_b z t₁ + err)
    (hbound : ∀ s ∈ Icc t₁ (t₁ + Δt),
      (posPart βp) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
      boundaryEnergyDensity k j u_b s - (posPart βm) ^ 2 / 2 ≤ M_b * δ) :
    ∀ x ≥ 0, discreteActionStep βm Δt V x ≤
      variationalPotential k j u₀ u_b x (t₁ + Δt) + err + M_b * δ * Δt := by
  intro x hx
  have ht_tot : 0 < t₁ + Δt := by linarith
  have hM_nn : 0 ≤ M_b * δ * Δt := mul_nonneg (mul_nonneg hMb hδ) hΔt.le
  suffices hle : discreteActionStep βm Δt V x - err - M_b * δ * Δt ≤
      variationalPotential k j u₀ u_b x (t₁ + Δt) by linarith
  have hVP : ∀ z s, variationalPotential k j u₀ u_b z s =
      sInf ((fun y : ℝ ↦ combinedAction k j u_b z y s + initialPotential k j u₀ y) '' Ici 0) :=
    fun _ _ ↦ rfl
  rw [hVP]
  refine le_csInf (nonempty_Ici.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hstep_z : ∀ z ≥ 0, discreteActionStep βm Δt V x ≤
      constCombinedAction βm x z Δt + combinedAction k j u_b z y t₁ +
        initialPotential k j u₀ y + err := fun z hz ↦ by
    have h1 : discreteActionStep βm Δt V x ≤ constCombinedAction βm x z Δt + V z := by
      rw [discreteActionStep_def]; exact csInf_le (hBddV x hx) ⟨z, hz, rfl⟩
    have h2 : variationalPotential k j u₀ u_b z t₁ ≤
        combinedAction k j u_b z y t₁ + initialPotential k j u₀ y :=
      csInf_le (bddBelow_variationalObjective_nonneg (k := k) (j := j) hu₀ hub hz ht₁) ⟨y, hy, rfl⟩
    linarith [hV z hz]
  have hA_side : discreteActionStep βm Δt V x ≤
      interiorAction x y (t₁ + Δt) + initialPotential k j u₀ y + err + M_b * δ * Δt := by
    set z := (Δt * y + t₁ * x) / (t₁ + Δt)
    have hz_nn : 0 ≤ z := by dsimp [z]; have : 0 ≤ y := hy; positivity
    have hid : (x - z) ^ 2 / (2 * Δt) + (z - y) ^ 2 / (2 * t₁) =
        (x - y) ^ 2 / (2 * (t₁ + Δt)) := by
      dsimp [z]; field_simp [ht₁.ne', hΔt.ne', ht_tot.ne']; ring
    have hQ1 : constCombinedAction βm x z Δt ≤ (x - z) ^ 2 / (2 * Δt) := by
      rw [constCombinedAction_def, interiorAction_def]; exact min_le_left _ _
    have hQ2 : combinedAction k j u_b z y t₁ ≤ (z - y) ^ 2 / (2 * t₁) := by
      rw [combinedAction_def, interiorAction_def]; exact min_le_left _ _
    rw [interiorAction_def]; linarith [hstep_z z hz_nn]
  have hB_side : discreteActionStep βm Δt V x ≤
      boundaryMinAction k j u_b x y (t₁ + Δt) + initialPotential k j u₀ y + err + M_b * δ * Δt := by
    suffices hle_b : discreteActionStep βm Δt V x - initialPotential k j u₀ y - err - M_b * δ * Δt ≤
        boundaryMinAction k j u_b x y (t₁ + Δt) by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty y ht_tot).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩; obtain ⟨hτ₁0, hτ₁2, hτ₂tot, hy_imp⟩ := hp
    by_cases hτ₂_lt : τ₂ < t₁
    · set z := x * (t₁ - τ₂) / (t₁ + Δt - τ₂)
      have htτ₂ : 0 < t₁ - τ₂ := sub_pos.mpr hτ₂_lt; have htotτ₂ : 0 < t₁ + Δt - τ₂ := by linarith
      have hz_nn : 0 ≤ z := by dsimp [z]; positivity
      have hB1 := boundaryMinAction_le_of_mem (k := k) (j := j)
        hub z hy ht₁ ⟨hτ₁0, hτ₁2, hτ₂_lt, hy_imp⟩
      have hid : (x - z) ^ 2 / (2 * Δt) + z ^ 2 / (2 * (t₁ - τ₂)) =
          x ^ 2 / (2 * (t₁ + Δt - τ₂)) := by
        dsimp [z]; field_simp [hΔt.ne', htτ₂.ne', htotτ₂.ne']; ring
      have hQ1 : constCombinedAction βm x z Δt ≤ (x - z) ^ 2 / (2 * Δt) := by
        rw [constCombinedAction_def, interiorAction_def]; exact min_le_left _ _
      have hQ2 : combinedAction k j u_b z y t₁ ≤ boundaryMinAction k j u_b z y t₁ := by
        rw [combinedAction_def]; exact min_le_right _ _
      simp_rw [boundaryPathAction_def] at hB1 ⊢; linarith [hstep_z z hz_nn]
    · have ht₁_le_τ₂ : t₁ ≤ τ₂ := not_lt.mp hτ₂_lt
      by_cases ht₁_le_τ₁ : t₁ ≤ τ₁
      · have hτ₁_pos : 0 < τ₁ := by linarith
        set z := y * (τ₁ - t₁) / τ₁
        have hz_nn : 0 ≤ z := div_nonneg (mul_nonneg hy (sub_nonneg.mpr ht₁_le_τ₁)) hτ₁_pos.le
        set τ₁' := τ₁ - t₁; set τ₂' := τ₂ - t₁
        have hp' : (τ₁', τ₂') ∈ admissibleBoundaryTimes z Δt := by
          refine ⟨by linarith, by linarith, by linarith, fun hz_pos ↦ ?_⟩
          by_contra hle0
          have hτ₁_eq : τ₁ = t₁ := by dsimp [τ₁'] at hle0; linarith
          have hz0 : z = 0 := by dsimp [z]; rw [hτ₁_eq, sub_self, mul_zero, zero_div]
          linarith
        obtain ⟨_, hconst_comb, hE0⟩ := constBoundary_eq_00 βm x z Δt hx hz_nn hΔt
        have hconst_le : constCombinedAction βm x z Δt ≤
            boundaryPathAction 0 0 (fun _ ↦ βm) x z Δt τ₁' τ₂' := by
          rw [hconst_comb, combinedAction_def]
          exact le_trans (min_le_right _ _)
            (boundaryMinAction_le_of_mem continuous_const x hz_nn hΔt hp')
        have hid : z ^ 2 / (2 * τ₁') + (z - y) ^ 2 / (2 * t₁) = y ^ 2 / (2 * τ₁) := by
          by_cases hτ_eq : τ₁' = 0
          · have hτ₁_eq : τ₁ = t₁ := by dsimp [τ₁'] at hτ_eq; linarith
            have hz0 : z = 0 := by dsimp [z]; rw [hτ₁_eq, sub_self, mul_zero, zero_div]
            rw [hτ_eq, hz0, hτ₁_eq]; simp
          · have hτ₁'_pos : 0 < τ₁' := lt_of_le_of_ne hp'.1 (Ne.symm hτ_eq)
            dsimp [z, τ₁']; field_simp [hτ₁'_pos.ne', ht₁.ne', hτ₁_pos.ne']; ring
        have hsh := (integral_energy_shift_bounds hub hMb hδ hp'.2.1 hp'.1 hp'.2.2.1.le hbound).2
        rw [show t₁ + τ₁' = τ₁ by ring, show t₁ + τ₂' = τ₂ by ring] at hsh
        have hQ2 : combinedAction k j u_b z y t₁ ≤ (z - y) ^ 2 / (2 * t₁) := by
          rw [combinedAction_def, interiorAction_def]; exact min_le_left _ _
        simp_rw [boundaryPathAction_def, hE0] at hconst_le ⊢
        rw [show Δt - τ₂' = t₁ + Δt - τ₂ by dsimp [τ₂']; ring] at hconst_le
        linarith [hstep_z z hz_nn]
      · have hB0 := boundaryMinAction_zero_right_le (k := k) (j := j)
          hub hy ht₁ hτ₁0 (not_le.mp ht₁_le_τ₁) hy_imp
        dsimp only at hB0
        have hQ0 : combinedAction k j u_b 0 y t₁ ≤ boundaryMinAction k j u_b 0 y t₁ := by
          rw [combinedAction_def]; exact min_le_right _ _
        have hV0 := hV 0 (le_refl 0); rw [hVP] at hV0
        have hV0_le : V 0 ≤ -(∫ s in τ₁..t₁, boundaryEnergyDensity k j u_b s) +
            y ^ 2 / (2 * τ₁) + initialPotential k j u₀ y + err :=
          by linarith [hV0,
            csInf_le (bddBelow_variationalObjective_nonneg (k := k) (j := j) hu₀ hub (le_refl 0)
              ht₁) ⟨y, hy, rfl⟩]
        have hstep0 : discreteActionStep βm Δt V x ≤ constCombinedAction βm x 0 Δt + V 0 := by
          rw [discreteActionStep_def]; exact csInf_le (hBddV x hx) ⟨0, le_refl 0, rfl⟩
        have hsplit_t₁ := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁ t₁)
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub t₁ τ₂)).symm
        rcases eq_or_lt_of_le ht₁_le_τ₂ with rfl | ht₁_lt_τ₂
        · have hQ1 : constCombinedAction βm x 0 Δt ≤ x ^ 2 / (2 * Δt) := by
            rw [constCombinedAction_def, interiorAction_def, sub_zero]; exact min_le_left _ _
          rw [intervalIntegral.integral_same, add_zero] at hsplit_t₁
          simp_rw [boundaryPathAction_def]; rw [show t₁ + Δt - t₁ = Δt by ring]; linarith
        · set τ₂' := τ₂ - t₁
          have hp' : (0, τ₂') ∈ admissibleBoundaryTimes 0 Δt :=
            ⟨le_refl 0, by linarith, by linarith, fun h ↦ (lt_irrefl 0 h).elim⟩
          obtain ⟨_, hconst_comb, hE0⟩ := constBoundary_eq_00 βm x 0 Δt hx (le_refl 0) hΔt
          have hconst_le : constCombinedAction βm x 0 Δt ≤
              boundaryPathAction 0 0 (fun _ ↦ βm) x 0 Δt 0 τ₂' := by
            rw [hconst_comb, combinedAction_def]
            exact le_trans (min_le_right _ _)
              (boundaryMinAction_le_of_mem continuous_const x (le_refl 0) hΔt hp')
          have hsh := (integral_energy_shift_bounds hub hMb hδ hp'.2.1 (le_refl 0) hp'.2.2.1.le
            hbound).2
          rw [add_zero, show t₁ + τ₂' = τ₂ by dsimp [τ₂']; ring] at hsh
          simp_rw [boundaryPathAction_def, hE0] at hconst_le ⊢
          simp only [zero_pow two_ne_zero, zero_div, add_zero] at hconst_le
          rw [show Δt - τ₂' = t₁ + Δt - τ₂ by dsimp [τ₂']; ring] at hconst_le; linarith
  dsimp only; rw [combinedAction_def]
  rcases le_total (interiorAction x y (t₁ + Δt)) (boundaryMinAction k j u_b x y (t₁ +
    Δt)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem discreteActionIter_lip_and_low {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {Δt : ℝ} (hΔt : 0 < Δt) (βSeq : ℕ → ℝ) :
    ∀ m : ℕ, ∃ L C : ℝ, 0 ≤ L ∧
      (∀ y₁ ≥ 0, ∀ y₂ ≥ 0,
        |discreteActionIter βSeq Δt (initialPotential k j u₀) m y₁ -
          discreteActionIter βSeq Δt (initialPotential k j u₀) m y₂| ≤ L * |y₁ - y₂|) ∧
      (∀ y ≥ 0, -C - L * y ≤ discreteActionIter βSeq Δt (initialPotential k j u₀) m y) := by
  intro m
  induction m with
  | zero =>
    refine ⟨M₀ + |k|, 0, by linarith [hu₀.1, abs_nonneg k], fun y₁ hy₁ y₂ hy₂ ↦ ?_, fun y hy ↦ ?_⟩
    · simpa [discreteActionIter_zero] using
        abs_initialPotential_sub_le (k := k) (j := j) hu₀ hy₂ hy₁
    · have habs := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (le_refl 0) hy
      rw [show initialPotential k j u₀ 0 = 0 by simp [initialPotential_def], sub_zero, sub_zero,
        abs_of_nonneg hy] at habs
      rw [discreteActionIter_zero]; linarith [(abs_le.mp habs).1]
  | succ m ih =>
    obtain ⟨L, C, hL, hLip, hLow⟩ := ih
    have hstep := discreteActionStep_bddBelow_and_lip (β := βSeq m) hΔt hL hLip hLow
    refine ⟨max L (posPart (βSeq m)), C + (posPart (βSeq m)) ^ 2 * Δt / 2 + L ^ 2 * Δt / 2,
      le_trans hL (le_max_left _ _),
      fun y₁ hy₁ y₂ hy₂ ↦ by simpa [discreteActionIter_succ] using hstep.2.2 y₁ hy₁ y₂ hy₂,
      fun y hy ↦ by
        simpa [discreteActionIter_succ] using
          discreteActionStep_lower_bound (β := βSeq m) hΔt hL hLow y hy⟩

private lemma combinedAction_one_step_sandwich {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {Δt M_b δ βm βp x y : ℝ} (hΔt : 0 < Δt) (hMb : 0 ≤ M_b) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbounds0 : ∀ s ∈ Icc (0 : ℝ) (0 + Δt),
      (posPart βp) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
      boundaryEnergyDensity k j u_b s - (posPart βm) ^ 2 / 2 ≤ M_b * δ) :
    combinedAction k j u_b x y Δt ≤ constCombinedAction βp x y Δt + M_b * δ * Δt ∧
    constCombinedAction βm x y Δt ≤ combinedAction k j u_b x y Δt + M_b * δ * Δt := by
  have hM_nn : 0 ≤ M_b * δ * Δt := mul_nonneg (mul_nonneg hMb hδ) hΔt.le
  obtain ⟨hcb_p, _, hEp⟩ := constBoundary_eq_00 βp x y Δt hx hy hΔt
  obtain ⟨hcb_m, _, hEm⟩ := constBoundary_eq_00 βm x y Δt hx hy hΔt
  have hBp : boundaryMinAction k j u_b x y Δt ≤
    constBoundaryMinAction βp x y Δt + M_b * δ * Δt := by
    rw [hcb_p]
    suffices h : boundaryMinAction k j u_b x y Δt - M_b * δ * Δt ≤
        boundaryMinAction 0 0 (fun _ ↦ βp) x y Δt by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty y hΔt).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    have hBm := boundaryMinAction_le_of_mem (k := k) (j := j) hub x hy hΔt hp
    have hsh := (integral_energy_shift_bounds hub hMb hδ hp.2.1 hp.1 hp.2.2.1.le hbounds0).1
    rw [zero_add, zero_add] at hsh; simp_rw [boundaryPathAction_def, hEp] at hBm ⊢; linarith
  have hBm : constBoundaryMinAction βm x y Δt ≤
    boundaryMinAction k j u_b x y Δt + M_b * δ * Δt := by
    rw [hcb_m]
    suffices h : boundaryMinAction 0 0 (fun _ ↦ βm) x y Δt - M_b * δ * Δt ≤
        boundaryMinAction k j u_b x y Δt by linarith
    refine le_csInf ((admissibleBoundaryTimes_nonempty y hΔt).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    have hBm' := boundaryMinAction_le_of_mem (k := 0) (j := 0) (u_b := fun _ ↦ βm)
      continuous_const x hy hΔt hp
    have hsh := (integral_energy_shift_bounds hub hMb hδ hp.2.1 hp.1 hp.2.2.1.le hbounds0).2
    rw [zero_add, zero_add] at hsh; simp_rw [boundaryPathAction_def, hEm] at hBm' ⊢; linarith
  simp_rw [combinedAction_def, constCombinedAction_def]
  constructor
  · rcases le_total (interiorAction x y Δt) (constBoundaryMinAction βp x y Δt) with h | h
    · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right h]; exact le_trans (min_le_right _ _) hBp
  · rcases le_total (interiorAction x y Δt) (boundaryMinAction k j u_b x y Δt) with h | h
    · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
    · rw [min_eq_right h]; exact le_trans (min_le_right (interiorAction x y Δt) _) hBm

/-- Dynamic programming discretization error bounds comparing `discreteActionIter` against
`variationalPotential`. -/
theorem discreteActionIter_sandwich {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {T M_b δ : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b) (hδ : 0 ≤ δ)
    {N : ℕ} (hN : 0 < N) (βMinus βPlus : ℕ → ℝ)
    (hbounds : ∀ m < N, ∀ s ∈ Icc (m * (T / N)) ((m + 1) * (T / N)),
      βMinus m ≤ shiftedBurgersVel k j (u_b s) ∧
      shiftedBurgersVel k j (u_b s) ≤ βPlus m ∧
      βPlus m - βMinus m ≤ δ ∧ |βMinus m| ≤ M_b ∧ |βPlus m| ≤ M_b) :
    ∀ m, 1 ≤ m → m ≤ N → ∀ x ≥ 0,
      variationalPotential k j u₀ u_b x (m * (T / N)) - M_b * δ * (m * (T / N)) ≤
        discreteActionIter βPlus (T / N) (initialPotential k j u₀) m x ∧
      discreteActionIter βMinus (T / N) (initialPotential k j u₀) m x ≤
        variationalPotential k j u₀ u_b x (m * (T / N)) + M_b * δ * (m * (T / N)) := by
  set Δt := T / N
  have hVP : ∀ z s, variationalPotential k j u₀ u_b z s =
      sInf ((fun y : ℝ ↦ combinedAction k j u_b z y s + initialPotential k j u₀ y) '' Ici 0) :=
    fun _ _ ↦ rfl
  have hΔt : 0 < Δt := div_pos hT (Nat.cast_pos.mpr hN)
  have hed : ∀ m < N, ∀ s ∈ Icc ((m : ℝ) * Δt) (((m : ℝ) + 1) * Δt),
      (posPart (βPlus m)) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
      boundaryEnergyDensity k j u_b s - (posPart (βMinus m)) ^ 2 / 2 ≤ M_b * δ := fun m hm s hs ↦
    let ⟨h1, h2, h3, h4, h5⟩ := hbounds m hm s hs
    energyDensity_diff_le h1 h2 h3 h4 h5
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ hmN x hx
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, Nat.cast_one, one_mul, discreteActionIter_succ, discreteActionIter_zero]
      have hbounds0 : ∀ s ∈ Icc (0 : ℝ) (0 + Δt),
          (posPart (βPlus 0)) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
          boundaryEnergyDensity k j u_b s - (posPart (βMinus 0)) ^ 2 / 2 ≤ M_b * δ :=
        fun s hs ↦ hed 0 hN s (by simpa using hs)
      constructor
      · rw [hVP, discreteActionStep_def]
        refine le_csInf (nonempty_Ici.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hs := (combinedAction_one_step_sandwich hub hΔt hMb hδ hx hy hbounds0).1
        have hU_x := csInf_le
          (bddBelow_variationalObjective_nonneg (k := k) (j := j) hu₀ hub hx hΔt) ⟨y, hy, rfl⟩
        linarith
      · obtain ⟨L₀, C₀, hL₀, _, hLow₀⟩ :=
          discreteActionIter_lip_and_low (k := k) (j := j) hu₀ hΔt βMinus 0
        have hBdd0 : BddBelow ((fun y ↦ constCombinedAction (βMinus 0) x y Δt +
            initialPotential k j u₀ y) '' Ici 0) :=
          ⟨-(C₀ + (posPart (βMinus 0)) ^ 2 * Δt / 2 + L₀ ^ 2 * Δt / 2) -
            (max L₀ (posPart (βMinus 0))) * x, by
            rintro _ ⟨y, hy, rfl⟩
            exact discreteActionStep_pointwise_lower hΔt hL₀
              (fun w hw ↦ by simpa [discreteActionIter_zero] using hLow₀ w hw) hx hy⟩
        suffices hle : discreteActionStep (βMinus 0) Δt (initialPotential k j u₀) x -
            M_b * δ * Δt ≤ variationalPotential k j u₀ u_b x Δt by linarith
        rw [hVP]
        refine le_csInf (nonempty_Ici.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hs := (combinedAction_one_step_sandwich hub hΔt hMb hδ hx hy hbounds0).2
        have hstep_y : discreteActionStep (βMinus 0) Δt (initialPotential k j u₀) x ≤
            constCombinedAction (βMinus 0) x y Δt + initialPotential k j u₀ y := by
          rw [discreteActionStep_def]; exact csInf_le hBdd0 ⟨y, hy, rfl⟩
        linarith
    · have hm_lt : m < N := Nat.lt_of_succ_le hmN
      have hih := ih hm_pos hm_lt.le
      set t₁ : ℝ := (m : ℝ) * Δt
      have ht₁ : 0 < t₁ := mul_pos (Nat.cast_pos.mpr hm_pos) hΔt
      rw [show ((m + 1 : ℕ) : ℝ) * Δt = t₁ + Δt by rw [Nat.cast_add, Nat.cast_one]; ring]
      have hbounds_m : ∀ s ∈ Icc t₁ (t₁ + Δt),
          (posPart (βPlus m)) ^ 2 / 2 - boundaryEnergyDensity k j u_b s ≤ M_b * δ ∧
          boundaryEnergyDensity k j u_b s - (posPart (βMinus m)) ^ 2 / 2 ≤ M_b * δ :=
        fun s hs ↦ hed m hm_lt s (by simpa [t₁, add_mul] using hs)
      have hmul_eq : M_b * δ * (t₁ + Δt) = M_b * δ * t₁ + M_b * δ * Δt := by ring
      constructor
      · rw [discreteActionIter_succ, discreteActionStep_def]
        refine le_csInf (nonempty_Ici.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hsub_tot : variationalPotential k j u₀ u_b x (t₁ + Δt) ≤
            constCombinedAction (βPlus m) x z Δt + variationalPotential k j u₀ u_b z t₁ +
              M_b * δ * Δt := by
          suffices hle : variationalPotential k j u₀ u_b x (t₁ + Δt) -
              constCombinedAction (βPlus m) x z Δt - M_b * δ * Δt ≤
              variationalPotential k j u₀ u_b z t₁ by linarith
          rw [hVP]
          refine le_csInf (nonempty_Ici.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          have ht_tot : 0 < t₁ + Δt := by linarith
          have hU_x := csInf_le
            (bddBelow_variationalObjective_nonneg (k := k) (j := j) hu₀ hub hx ht_tot)
            ⟨y, hy, rfl⟩
          linarith [combinedAction_sub_step hub ht₁ hΔt hMb hδ hx hz hy hbounds_m]
        linarith [(hih z hz).1]
      · obtain ⟨L, C, hL, _, hLow⟩ :=
          discreteActionIter_lip_and_low (k := k) (j := j) hu₀ hΔt βMinus m
        have hBdd : ∀ w ≥ 0, BddBelow ((fun z ↦ constCombinedAction (βMinus m) w z Δt +
            discreteActionIter βMinus Δt (initialPotential k j u₀) m z) '' Ici 0) :=
          fun w hw ↦ ⟨-(C + (posPart (βMinus m)) ^ 2 * Δt / 2 + L ^ 2 * Δt / 2) -
            (max L (posPart (βMinus m))) * w, by
            rintro _ ⟨z, hz, rfl⟩; exact discreteActionStep_pointwise_lower hΔt hL hLow hw hz⟩
        have hsup := discreteActionStep_super_step hu₀ hub ht₁ hΔt hMb hδ hBdd
          (fun z hz ↦ (hih z hz).2) hbounds_m x hx
        rw [discreteActionIter_succ]; linarith

end Papers.arxiv_2408_08748
