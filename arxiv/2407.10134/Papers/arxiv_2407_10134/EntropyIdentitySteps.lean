module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10134.LogarithmicTestCurve
public import Papers.arxiv_2407_10134.TimeCutoff
public import Papers.arxiv_2407_10134.TimeMollification
public import Papers.arxiv_2407_10134.WeakSolution

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_10134.EvolutionTools
import Papers.arxiv_2407_10134.TimeMollificationDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Entropy Identity Approximation Steps: Mollified Identity and `ε → 0⁺` Limit

Formalizes the mollified logarithmic weak-form equation `\eqref{(1)}` and Step 1 (`ε → 0⁺`)
yielding `\eqref{(2)}` (`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».entropy_identity_step0_mollified`:
  mollified entropy relation `\eqref{(1)}` at fixed `0 < ε < σ < T / 4` and `δ > 0`.
* `Papers.«arxiv-2407.10134».entropy_identity_step1_eps`:
  passage to the limit `ε → 0⁺` yielding `\eqref{(2)}` at fixed `0 < σ < T / 4` and `δ > 0`.

## Source correspondence (`main.tex`)

* Mollified logarithmic test identity (`\label{(1)}`, lines 286--342) —
  `entropy_identity_step0_mollified`.
* Step 1 (`\label{(2)}`, lines 346--402) — `entropy_identity_step1_eps`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Step 0 (`\eqref{(1)}`): mollified logarithmic testing -/

section Step0

private lemma isFiniteMeasure_of_isBounded_eps {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma isFiniteMeasure_Ioo_eps (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma memLp_timeCutoffDeriv_smul_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T σ : ℝ} (hσ : 0 < σ) {f : ℝ → E} (hf : Continuous f) :
    MemLp (fun t ↦ timeCutoffDeriv T σ t • f t) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ((memLp_timeCutoffDeriv hσ 2).norm.const_mul (max B 0)).of_le ?_ ?_
  · exact (memLp_timeCutoffDeriv hσ 2).aestronglyMeasurable.smul
      hf.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      (abs_nonneg _)

private lemma real_zero_sub_zero_sub {d c : ℝ} (h : (0 : ℝ) - 0 - d - c = 0) :
    -d - c = 0 := by
  linarith

private lemma step0_ibp_curve_aux {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ} (hT : 0 < T)
    (U : TauCeti.EvolutionSpace (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
    {Ψ : ℝ → TauCeti.W1p volume Ω 2}
    {Ψ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hΨ_cont : Continuous Ψ)
    (hΨ_mem : MemLp Ψ 2 (volume.restrict (Ioo 0 T)))
    (hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo 0 T)))
    (hΨ_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (Ψ t)) Ψ' 1)
    (hΨ_0 : Ψ 0 = 0) (hΨ_T : Ψ T = 0) :
    -(∫ t in Ioo 0 T,
        ⟪Ψ' t, (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          (TauCeti.EvolutionSpace.value U t)⟫_ℝ) -
      (∫ t in Ioo 0 T, TauCeti.EvolutionSpace.timeDeriv U t (Ψ t)) = 0 := by
  have hΨ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (Ψ t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hΨ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (Ψ t)
  let Ψ_cont : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
    ⟨fun t ↦ TauCeti.W1p.value (Ψ t.1), hΨ_val_cont.comp continuous_subtype_val⟩
  have hΨ_ae : (fun t ↦ (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (Ψ t)) =ᵐ[
      volume.restrict (Ioo 0 T)] fun t ↦ Ψ_cont (projIcc 0 T hT.le t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [TauCeti.W1p.valueL_apply]
    dsimp only [Ψ_cont, ContinuousMap.coe_mk]
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]
  have h0_val : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 :=
    (TauCeti.W1p.valueL_apply 0).symm.trans (map_zero _)
  have hΨT_val : Ψ_cont ⟨T, right_mem_Icc.mpr hT.le⟩ = 0 :=
    show TauCeti.W1p.value (Ψ T) = 0 from (congrArg TauCeti.W1p.value hΨ_T).trans h0_val
  have hΨ0_val : Ψ_cont ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 :=
    show TauCeti.W1p.value (Ψ 0) = 0 from (congrArg TauCeti.W1p.value hΨ_0).trans h0_val
  have ha_zero : ⟪TauCeti.EvolutionSpace.toContinuousMap hT U ⟨T, right_mem_Icc.mpr hT.le⟩,
      Ψ_cont ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ = 0 :=
    (congrArg (inner ℝ _) hΨT_val).trans (inner_zero_right _)
  have hb_zero : ⟪TauCeti.EvolutionSpace.toContinuousMap hT U ⟨0, left_mem_Icc.mpr hT.le⟩,
      Ψ_cont ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ = 0 :=
    (congrArg (inner ℝ _) hΨ0_val).trans (inner_zero_right _)
  have hibp := evolutionSpace_ibp_of_hasWeakLineDerivOn
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) hT U (Φ := Ψ) (Φ' := Ψ')
    (Φ_cont := Ψ_cont) hΨ_mem hΨ'_mem
    (hΨ_wd.congr_ae (.of_forall fun t ↦ (TauCeti.W1p.valueL_apply (Ψ t)).symm))
    hΨ_ae ha_zero hb_zero rfl rfl
  exact real_zero_sub_zero_sub hibp

private lemma step0_ibp_val_dt {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T ε σ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hεσ : ε < σ) (hσT : σ < T / 4)
    (U : TauCeti.EvolutionSpace (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) 0 T)
    {ℓ : ℝ → TauCeti.W1p volume Ω 2}
    {ℓ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hℓ_cont : Continuous ℓ) (hℓ'_cont : Continuous ℓ')
    (hℓ_der : ∀ t, HasDerivAt (fun s ↦ TauCeti.W1p.value (ℓ s)) (ℓ' t) t) :
    -(∫ t in Ioo 0 T,
        ⟪timeMollify ε hε T
          (fun t ↦ timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t) t,
          (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
            (TauCeti.EvolutionSpace.value U t)⟫_ℝ) -
      (∫ t in Ioo 0 T,
        TauCeti.EvolutionSpace.timeDeriv U t
          (timeMollify ε hε T (fun t ↦ timeCutoff T σ t • ℓ t) t)) = 0 := by
  let Φ : ℝ → TauCeti.W1p volume Ω 2 := fun t ↦ timeCutoff T σ t • ℓ t
  let Φ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t
  have hσ : 0 < σ := hε.trans hεσ
  have hℓ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (ℓ t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hℓ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (ℓ t)
  have hΦ_cont : Continuous Φ := (continuous_timeCutoff hσ hσT).smul hℓ_cont
  have hΦ_mem : MemLp Φ 2 (volume.restrict (Ioo 0 T)) :=
    hΦ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hΦ_int : IntegrableOn Φ (Ioo 0 T) volume := hΦ_mem.integrable one_le_two
  have hΦ'_mem : MemLp Φ' 2 (volume.restrict (Ioo 0 T)) := by
    have h1 := memLp_timeCutoffDeriv_smul_continuous (T := T) hσ hℓ_val_cont
    have h2 : MemLp (fun t ↦ timeCutoff T σ t • ℓ' t) 2 (volume.restrict (Ioo 0 T)) :=
      ((continuous_timeCutoff hσ hσT).smul hℓ'_cont).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    exact h1.add h2
  have hΦ'_int : IntegrableOn Φ' (Ioo 0 T) volume := hΦ'_mem.integrable one_le_two
  have hΦ_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (Φ t)) Φ' 1 := by
    have hval_eq : (fun t ↦ TauCeti.W1p.value (Φ t)) =
        fun t ↦ timeCutoff T σ t • TauCeti.W1p.value (ℓ t) := funext fun t ↦ by
      simp only [Φ, ← TauCeti.W1p.valueL_apply, map_smul]
    rw [hval_eq]
    exact hasWeakLineDerivOn_smul_of_hasDerivAt hT (hasWeakLineDerivOn_timeCutoff hσ hσT)
      ((memLp_timeCutoffDeriv hσ 1).integrable le_rfl) (continuous_timeCutoff hσ hσT).continuousOn
      (timeCutoff_zero_left hσ hσT) (timeCutoff_right_end hσ hσT) hℓ_der hℓ'_cont
  let Φε : ℝ → TauCeti.W1p volume Ω 2 := timeMollify ε hε T Φ
  let Φε' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    timeMollify ε hε T Φ'
  have hΦ_vanish : ∀ τ ∈ Ioo 0 T, τ ∉ Icc σ (T - σ) → Φ τ = 0 := fun τ _ hτ ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hτ
    rcases hτ with hlt | hgt
    · simp only [Φ, timeCutoff_eq_zero_of_le hσ hσT hlt.le, zero_smul]
    · simp only [Φ, timeCutoff_eq_zero_of_ge hσ hσT hgt.le, zero_smul]
  have hΦε_zero_0 : Φε 0 = 0 :=
    timeMollify_eq_zero_of_notMem hε hΦ_vanish (fun h ↦ by linarith [h.1])
  have hΦε_zero_T : Φε T = 0 :=
    timeMollify_eq_zero_of_notMem hε hΦ_vanish (fun h ↦ by linarith [h.2])
  have hΦ_val_0 : TauCeti.W1p.value (Φ 0) = 0 := by
    rw [← TauCeti.W1p.valueL_apply]
    dsimp only [Φ]
    rw [timeCutoff_zero_left hσ hσT, zero_smul, map_zero]
  have hΦ_val_T : TauCeti.W1p.value (Φ T) = 0 := by
    rw [← TauCeti.W1p.valueL_apply]
    dsimp only [Φ]
    rw [timeCutoff_right_end hσ hσT, zero_smul, map_zero]
  have hΦ_val_cont : ContinuousOn (fun t ↦ TauCeti.W1p.value (Φ t)) (Icc 0 T) :=
    (((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hΦ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (Φ t)).continuousOn
  have hΦε_val_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (Φε t)) Φε' 1 := by
    have heq : (fun t ↦ TauCeti.W1p.value (Φε t)) =
        timeMollify ε hε T (fun t ↦ TauCeti.W1p.value (Φ t)) :=
      funext fun t ↦ timeMollify_value_eq hε hΦ_int t
    rw [heq]
    exact hasWeakLineDerivOn_timeMollify_of_weakDeriv hε hΦ_wd hΦ'_int hΦ_val_cont hΦ_val_0
      hΦ_val_T
  exact step0_ibp_curve_aux hT U (continuous_timeMollify hε hΦ_int)
    (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hΦ_mem)
    (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hΦ'_mem)
    hΦε_val_wd hΦε_zero_0 hΦε_zero_T

private lemma step0_cutoff_log_inner {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T σ δ : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hσT : σ < T / 4) (hδ : 0 < δ)
    {uε uε' : ℝ → TauCeti.W1p volume Ω 2}
    {ℓ : ℝ → TauCeti.W1p volume Ω 2}
    {ℓ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hℓ_cont : Continuous ℓ) (hℓ'_cont : Continuous ℓ')
    (hℓ_val : ∀ t,
      (TauCeti.W1p.value (ℓ t) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ Real.log (TauCeti.W1p.value (uε t) x + δ))
    (hℓ'_ae : ∀ t, (ℓ' t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (TauCeti.W1p.value (uε t) x + δ)⁻¹ * TauCeti.W1p.value (uε' t) x)
    (hℓ_der : ∀ t, HasDerivAt (fun s ↦ TauCeti.W1p.value (ℓ s)) (ℓ' t) t)
    (huε_der : ∀ t, HasDerivAt uε (uε' t) t)
    (huε_cont : Continuous uε) (huε'_cont : Continuous uε')
    (huε_bd : ∀ t, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ TauCeti.W1p.value (uε t) x ∧ TauCeti.W1p.value (uε t) x ≤ 1) :
    (∫ t in Ioo 0 T,
      ⟪timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t,
        TauCeti.W1p.value (uε t)⟫_ℝ) =
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) +
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hℓ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (ℓ t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hℓ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (ℓ t)
  have huε_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (uε t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp huε_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (uε t)
  have huε'_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (uε' t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp huε'_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (uε' t)
  have huε_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (uε t)) 2 (volume.restrict (Ioo 0 T)) :=
    huε_val_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hsplit : (∫ t in Ioo 0 T,
        ⟪timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t,
          TauCeti.W1p.value (uε t)⟫_ℝ) =
      (∫ t in Ioo 0 T, timeCutoffDeriv T σ t *
        ⟪TauCeti.W1p.value (ℓ t), TauCeti.W1p.value (uε t)⟫_ℝ) +
      ∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ := by
    have ha : IntegrableOn (fun t ↦ timeCutoffDeriv T σ t *
        ⟪TauCeti.W1p.value (ℓ t), TauCeti.W1p.value (uε t)⟫_ℝ) (Ioo 0 T) volume := by
      have h1 := memLp_timeCutoffDeriv_smul_continuous (T := T) hσ hℓ_val_cont
      rw [IntegrableOn]
      simpa only [inner_smul_left, conj_trivial] using h1.integrable_inner (𝕜 := ℝ) huε_val_mem
    have hb : IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ)
        (Ioo 0 T) volume :=
      ((continuous_timeCutoff hσ hσT).continuousOn.mul
        (hℓ'_cont.inner (𝕜 := ℝ) huε_val_cont).continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← integral_add ha hb]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [inner_add_left, inner_smul_left, conj_trivial]
  have hsub1 : (∫ t in Ioo 0 T, timeCutoffDeriv T σ t *
        ⟪TauCeti.W1p.value (ℓ t), TauCeti.W1p.value (uε t)⟫_ℝ) =
      (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω,
        TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) -
      (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω,
        TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) := by
    have hg_cont : ContinuousOn
        (fun t ↦ ⟪TauCeti.W1p.value (ℓ t), TauCeti.W1p.value (uε t)⟫_ℝ) (Icc 0 T) :=
      (hℓ_val_cont.inner huε_val_cont).continuousOn
    rw [integral_timeCutoffDeriv_mul_continuous hσ hσT hg_cont]
    have hpt : ∀ t, ⟪TauCeti.W1p.value (ℓ t), TauCeti.W1p.value (uε t)⟫_ℝ =
        ∫ x in ↑Ω, TauCeti.W1p.value (uε t) x *
          Real.log (TauCeti.W1p.value (uε t) x + δ) := fun t ↦ by
      rw [L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ((hℓ_val t).mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, hx]
    simp_rw [hpt]
  let oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) (1 : ℝ)
  have h1_ae : (oneLp : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun _ ↦ (1 : ℝ) :=
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) (1 : ℝ)
  let g₁ : ℝ → ℝ := fun t ↦ ⟪TauCeti.W1p.value (uε t), oneLp⟫_ℝ
  let g₂ : ℝ → ℝ := fun t ↦ ⟪TauCeti.W1p.value (ℓ t), oneLp⟫_ℝ
  have hval_uε_der : ∀ t,
      HasDerivAt (fun s ↦ TauCeti.W1p.value (uε s)) (TauCeti.W1p.value (uε' t)) t := fun t ↦ by
    have h := (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).hasFDerivAt.comp_hasDerivAt
      t (huε_der t)
    rw [show (⇑(TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) ∘ uε) =
        fun s ↦ TauCeti.W1p.value (uε s) from funext fun s ↦ TauCeti.W1p.valueL_apply (uε s),
      TauCeti.W1p.valueL_apply] at h
    exact h
  have hg₁_der : ∀ t, HasDerivAt g₁ ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ t := fun t ↦
    ((innerSL ℝ (E := Lp ℝ 2 _)).flip oneLp).hasFDerivAt.comp_hasDerivAt t (hval_uε_der t)
  have hg₂_der : ∀ t, HasDerivAt g₂ ⟪ℓ' t, oneLp⟫_ℝ t := fun t ↦
    ((innerSL ℝ (E := Lp ℝ 2 _)).flip oneLp).hasFDerivAt.comp_hasDerivAt t (hℓ_der t)
  have hg₁_cd : ContDiff ℝ 1 g₁ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hg₁_der t).differentiableAt, by
      simpa only [show deriv g₁ = fun t ↦ ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ from
        funext fun t ↦ (hg₁_der t).deriv] using
        huε'_val_cont.inner (𝕜 := ℝ) continuous_const⟩
  have hg₂_cd : ContDiff ℝ 1 g₂ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hg₂_der t).differentiableAt, by
      simpa only [show deriv g₂ = fun t ↦ ⟪ℓ' t, oneLp⟫_ℝ from
        funext fun t ↦ (hg₂_der t).deriv] using hℓ'_cont.inner (𝕜 := ℝ) continuous_const⟩
  have hibp1 := (hasWeakLineDerivOn_timeCutoff hσ hσT).integral_deriv_smul_eq_sub
    ((memLp_timeCutoffDeriv hσ 1).integrable le_rfl)
    (continuous_timeCutoff hσ hσT).continuousOn EventuallyEq.rfl hT.le hg₁_cd
  have hibp2 := (hasWeakLineDerivOn_timeCutoff hσ hσT).integral_deriv_smul_eq_sub
    ((memLp_timeCutoffDeriv hσ 1).integrable le_rfl)
    (continuous_timeCutoff hσ hσT).continuousOn EventuallyEq.rfl hT.le hg₂_cd
  rw [timeCutoff_right_end hσ hσT, timeCutoff_zero_left hσ hσT, smul_zero, smul_zero,
    sub_zero, zero_sub] at hibp1 hibp2
  have hinner_id : ∀ t, ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ =
      ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ - δ * ⟪ℓ' t, oneLp⟫_ℝ := fun t ↦ by
    rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ),
      ← integral_const_mul,
      ← integral_sub ((Lp.memLp _).integrable_inner (Lp.memLp oneLp))
        (((Lp.memLp _).integrable_inner (Lp.memLp oneLp)).const_mul δ)]
    refine integral_congr_ae ?_
    filter_upwards [hℓ'_ae t, huε_bd t, h1_ae] with x hℓx hbd h1
    simp only [RCLike.inner_apply, conj_trivial, hℓx, h1, one_mul]
    have hpos : TauCeti.W1p.value (uε t) x + δ ≠ 0 := by linarith [hbd.1]
    field_simp [hpos]
    ring
  have hsub2 : (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ) =
      -(σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω,
        (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) +
      (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω,
        (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) := by
    have hi_a : IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ)
        (Ioo 0 T) volume :=
      ((continuous_timeCutoff hσ hσT).continuousOn.mul
        (huε'_val_cont.inner (𝕜 := ℝ) continuous_const).continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi_b : IntegrableOn (fun t ↦ δ * (timeCutoff T σ t * ⟪ℓ' t, oneLp⟫_ℝ))
        (Ioo 0 T) volume :=
      (((continuous_timeCutoff hσ hσT).continuousOn.mul
        (hℓ'_cont.inner (𝕜 := ℝ) continuous_const).continuousOn).const_mul
        δ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have heq_sub : (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ) =
        (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ) -
          δ * ∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, oneLp⟫_ℝ := by
      rw [← integral_const_mul, ← integral_sub hi_a hi_b]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hinner_id t]
      ring
    have h1_ibp : (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ) =
        -∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₁ t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
      have hl : ∫ t in (0 : ℝ)..T, timeCutoff T σ t * ⟪TauCeti.W1p.value (uε' t), oneLp⟫_ℝ =
          ∫ t in (0 : ℝ)..T, deriv g₁ t • timeCutoff T σ t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [(hg₁_der t).deriv, smul_eq_mul, mul_comm]
      have hr : ∫ t in (0 : ℝ)..T, timeCutoffDeriv T σ t * g₁ t =
          ∫ t in (0 : ℝ)..T, g₁ t • timeCutoffDeriv T σ t :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]
      rw [hl, hr, hibp1]
    have h2_ibp : (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, oneLp⟫_ℝ) =
        -∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₂ t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
      have hl : ∫ t in (0 : ℝ)..T, timeCutoff T σ t * ⟪ℓ' t, oneLp⟫_ℝ =
          ∫ t in (0 : ℝ)..T, deriv g₂ t • timeCutoff T σ t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [(hg₂_der t).deriv, smul_eq_mul, mul_comm]
      have hr : ∫ t in (0 : ℝ)..T, timeCutoffDeriv T σ t * g₂ t =
          ∫ t in (0 : ℝ)..T, g₂ t • timeCutoffDeriv T σ t :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]
      rw [hl, hr, hibp2]
    have hg_comb : (∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₁ t) -
          δ * ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₂ t =
        ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * (g₁ t - δ * g₂ t) := by
      have hga : IntegrableOn (fun t ↦ timeCutoffDeriv T σ t * g₁ t) (Ioo 0 T) volume :=
        (memLp_timeCutoffDeriv_smul_continuous (T := T) hσ hg₁_cd.continuous).integrable
          one_le_two
      have hgb : IntegrableOn (fun t ↦ δ * (timeCutoffDeriv T σ t * g₂ t)) (Ioo 0 T) volume :=
        ((memLp_timeCutoffDeriv_smul_continuous (T := T) hσ hg₂_cd.continuous).integrable
          one_le_two).const_mul δ
      rw [← integral_const_mul, ← integral_sub hga hgb]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      ring
    have hg12_cont : ContinuousOn (fun t ↦ g₁ t - δ * g₂ t) (Icc 0 T) :=
      (hg₁_cd.continuous.sub (continuous_const.mul hg₂_cd.continuous)).continuousOn
    have havg := integral_timeCutoffDeriv_mul_continuous hσ hσT hg12_cont
    have hpt : ∀ t, g₁ t - δ * g₂ t = ∫ x in ↑Ω,
        (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ)) :=
      fun t ↦ by
        dsimp only [g₁, g₂]
        rw [L2.inner_def (𝕜 := ℝ), L2.inner_def (𝕜 := ℝ), ← integral_const_mul,
          ← integral_sub ((Lp.memLp _).integrable_inner (Lp.memLp oneLp))
            (((Lp.memLp _).integrable_inner (Lp.memLp oneLp)).const_mul δ)]
        refine integral_congr_ae ((hℓ_val t).and h1_ae |>.mono fun x ⟨hx, h1⟩ ↦ ?_)
        simp only [RCLike.inner_apply, conj_trivial, hx, h1, one_mul]
    calc (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪ℓ' t, TauCeti.W1p.value (uε t)⟫_ℝ)
        = (-∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₁ t) -
            δ * (-∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₂ t) := by
          rw [heq_sub, h1_ibp, h2_ibp]
      _ = -((∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₁ t) -
            δ * ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g₂ t) := by ring
      _ = -(∫ t in Ioo 0 T, timeCutoffDeriv T σ t * (g₁ t - δ * g₂ t)) := by rw [hg_comb]
      _ = _ := by rw [havg]; simp_rw [hpt]; ring
  rw [hsplit, hsub1, hsub2]
  ring

private lemma step0_real_combine {a b v x d : ℝ} (h1 : -a - b = 0) (h2 : a = v)
    (h3 : v = x) (h4 : b = d) : x + d = 0 := by
  linarith

/-- Mollified entropy identity obtained by testing the Maxwell--Stefan weak formulation against
`φᵢ = (η_σ(t) ln(cᵢ^ε + δ))^ε` for `0 < ε < σ < T / 4` and `δ > 0`. -/
theorem entropy_identity_step0_mollified {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    (i : Fin n) {ε σ δ : ℝ} (hε : 0 < ε) (hεσ : ε < σ) (hσT : σ < T / 4) (hδ : 0 < δ) :
    let uε := timeMollify ε hε T (c i)
    let Jε := timeMollify ε hε T
      (fun τ ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i τ)) (m i τ))
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (uε t) x * Real.log (TauCeti.W1p.value (uε t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) +
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (uε t) x - δ * Real.log (TauCeti.W1p.value (uε t) x + δ))) +
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      timeCutoff T σ t * inner ℝ (Jε t x)
        ((TauCeti.W1p.value (uε t) x + δ)⁻¹ • TauCeti.W1p.gradient (uε t) x)) = 0 := by
  intro uε Jε
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hσ : 0 < σ := hε.trans hεσ
  obtain ⟨U, hU_val, hU_dt, _⟩ := hsol.exists_evolutionSpace i
  let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)
  have hc_mem : MemLp (c i) 2 (volume.restrict (Ioo 0 T)) := hsol.pde.c_memLp i
  have hc_int : IntegrableOn (c i) (Ioo 0 T) volume := hc_mem.integrable one_le_two
  have hc_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (c i t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c i t))
  have hc_val_int : IntegrableOn (fun t ↦ TauCeti.W1p.value (c i t)) (Ioo 0 T) volume :=
    hc_val_mem.integrable one_le_two
  have hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)) :=
    memLp_sqrtClampedSmulLp zero_le_one hc_mem (hsol.pde.m_memLp i)
  have hJ_int : IntegrableOn J (Ioo 0 T) volume := hJ_mem.integrable one_le_two
  obtain ⟨ℓ, ℓ', hℓ_cont, hℓ'_cont, hℓ_val, hℓ_grad, hℓ'_ae, hℓ_der, huε_der, huε_cont,
    huε'_cont, huε_bd⟩ :=
    exists_log_test_curve hΩ hε hδ hc_mem (hsol.pde.c_mem_Icc_ae i)
  let Φ : ℝ → TauCeti.W1p volume Ω 2 := fun t ↦ timeCutoff T σ t • ℓ t
  let Φ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t
  have hΦ_cont : Continuous Φ := (continuous_timeCutoff hσ hσT).smul hℓ_cont
  have hΦ_int : IntegrableOn Φ (Ioo 0 T) volume :=
    (hΦ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).integrable one_le_two
  have hℓ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (ℓ t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hℓ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (ℓ t)
  have hΦ'_int : IntegrableOn Φ' (Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun t ↦ timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t))
        (Ioo 0 T) volume :=
      (memLp_timeCutoffDeriv_smul_continuous (T := T) hσ hℓ_val_cont).integrable one_le_two
    have h2 : IntegrableOn (fun t ↦ timeCutoff T σ t • ℓ' t) (Ioo 0 T) volume :=
      ((continuous_timeCutoff hσ hσT).smul hℓ'_cont).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    exact h1.add h2
  have hibp := step0_ibp_val_dt hT hε hεσ hσT U hℓ_cont hℓ'_cont hℓ_der
  have hdt_eq :
      (∫ t in Ioo 0 T,
        TauCeti.EvolutionSpace.timeDeriv U t
          (timeMollify ε hε T (fun t ↦ timeCutoff T σ t • ℓ t) t)) =
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        timeCutoff T σ t * inner ℝ (Jε t x)
          ((TauCeti.W1p.value (uε t) x + δ)⁻¹ • TauCeti.W1p.gradient (uε t) x) := by
    calc (∫ t in Ioo 0 T,
          TauCeti.EvolutionSpace.timeDeriv U t
            (timeMollify ε hε T (fun t ↦ timeCutoff T σ t • ℓ t) t))
        = ∫ t in Ioo 0 T, ⟪J t, TauCeti.W1p.gradient (timeMollify ε hε T Φ t)⟫_ℝ :=
          integral_congr_ae (hU_dt.mono fun t ht ↦ ht (timeMollify ε hε T Φ t))
      _ = ∫ t in Ioo 0 T, ⟪Jε t, TauCeti.W1p.gradient (Φ t)⟫_ℝ :=
          integral_inner_gradient_timeMollify_eq hε hJ_int hΦ_int
      _ = ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            timeCutoff T σ t * inner ℝ (Jε t x)
              ((TauCeti.W1p.value (uε t) x + δ)⁻¹ • TauCeti.W1p.gradient (uε t) x) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          have hgΦ : TauCeti.W1p.gradient (Φ t) =
              timeCutoff T σ t • TauCeti.W1p.gradient (ℓ t) := by
            simp only [Φ, ← TauCeti.W1p.gradientL_apply, map_smul]
          rw [hgΦ, real_inner_smul_right, L2.inner_def (𝕜 := ℝ), ← integral_const_mul]
          refine integral_congr_ae ((hℓ_grad t).mono fun x hx ↦ ?_)
          dsimp only [uε]
          rw [hx, real_inner_comm]
  have hval_eq : (∫ t in Ioo 0 T,
        ⟪timeMollify ε hε T
          (fun t ↦ timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t) t,
          (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
            (TauCeti.EvolutionSpace.value U t)⟫_ℝ) =
      ∫ t in Ioo 0 T,
        ⟪timeCutoffDeriv T σ t • TauCeti.W1p.value (ℓ t) + timeCutoff T σ t • ℓ' t,
          TauCeti.W1p.value (uε t)⟫_ℝ := by
    calc (∫ t in Ioo 0 T,
          ⟪timeMollify ε hε T Φ' t,
            (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
              (TauCeti.EvolutionSpace.value U t)⟫_ℝ)
        = ∫ t in Ioo 0 T, ⟪timeMollify ε hε T Φ' t, TauCeti.W1p.value (c i t)⟫_ℝ := by
          refine integral_congr_ae (hc_mem.coeFn_toLp.mono fun t ht ↦ ?_)
          dsimp only
          rw [hU_val, ht, TauCeti.W1p.valueL_apply]
      _ = ∫ t in Ioo 0 T, ⟪TauCeti.W1p.value (c i t), timeMollify ε hε T Φ' t⟫_ℝ :=
          integral_congr_ae (.of_forall fun t ↦ real_inner_comm _ _)
      _ = ∫ t in Ioo 0 T, ⟪timeMollify ε hε T (fun τ ↦ TauCeti.W1p.value (c i τ)) t, Φ' t⟫_ℝ :=
          integral_inner_timeMollify_eq hε hc_val_int hΦ'_int
      _ = ∫ t in Ioo 0 T, ⟪Φ' t, TauCeti.W1p.value (uε t)⟫_ℝ := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [uε]
          rw [← timeMollify_value_eq hε hc_int t, real_inner_comm]
  have hlog_eq := step0_cutoff_log_inner hΩ hT hσ hσT hδ hℓ_cont hℓ'_cont hℓ_val hℓ'_ae
    hℓ_der huε_der huε_cont huε'_cont huε_bd
  exact step0_real_combine hibp hval_eq hlog_eq hdt_eq

end Step0

/-! ### Step 1 (`\eqref{(2)}`): passing to the limit `ε → 0⁺` -/

section Step1

private lemma integral_norm_mul_norm_le {α E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (f₁ : Lp E₁ 2 μ) (f₂ : Lp E₂ 2 μ) :
    ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ ≤ ‖f₁‖ * ‖f₂‖ := by
  let n₁ : Lp ℝ 2 μ := (Lp.memLp f₁).norm.toLp fun x ↦ ‖f₁ x‖
  let n₂ : Lp ℝ 2 μ := (Lp.memLp f₂).norm.toLp fun x ↦ ‖f₂ x‖
  have hn₁ : ‖n₁‖ = ‖f₁‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₁), ← Lp.norm_def]
  have hn₂ : ‖n₂‖ = ‖f₂‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f₂), ← Lp.norm_def]
  have heq : ∫ x, ‖f₁ x‖ * ‖f₂ x‖ ∂μ = ⟪n₁, n₂⟫_ℝ := by
    rw [L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f₁).norm.coeFn_toLp, (Lp.memLp f₂).norm.coeFn_toLp] with x h1 h2
    dsimp only [n₁, n₂]
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [heq, ← hn₁, ← hn₂]
  exact real_inner_le_norm n₁ n₂

private lemma tendsto_setIntegral_comp_of_tendsto_Lp {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ} (hf_bd : ∀ r ∈ Icc (0 : ℝ) 1, |f r| ≤ B)
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : Tendsto u atTop (𝓝 u₀))
    (hbd : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ (u k : _ → ℝ) x ∧ (u k : _ → ℝ) x ≤ 1) :
    Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f ((u k : _ → ℝ) x))
      atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f ((u₀ : _ → ℝ) x))) := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max B 0)
    (fun _ ↦ hf_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (integrable_const _) (fun j ↦ ?_) ?_
  · filter_upwards [hbd (ns (ms j))] with x hx
    rw [Real.norm_eq_abs]
    exact (hf_bd _ hx).trans (le_max_left _ _)
  · filter_upwards [hae] with x hx
    exact hf_cont.continuousAt.tendsto.comp hx

private lemma tendsto_timeAvg_comp_timeMollify {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hu_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ (u t : _ → ℝ) x ∧ (u t : _ → ℝ) x ≤ 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {a b : ℝ} (hab : Ioo a b ⊆ Ioo 0 T) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        ∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f ((timeMollify ε hε T u t) x) else 0)
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f ((u t : _ → ℝ) x))) := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hab_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hf_cont.continuousOn
  have hf_bd : ∀ r ∈ Icc (0 : ℝ) 1, |f r| ≤ max B 0 := fun r hr ↦
    (hB r hr).trans (le_max_left _ _)
  have hu_int : IntegrableOn u (Ioo 0 T) volume := hu_mem.integrable one_le_two
  rw [tendsto_iff_seq_tendsto]
  intro e he
  have he_pos : ∀ᶠ k in atTop, 0 < e k := he self_mem_nhdsWithin
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let uε_lp : ℕ → Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) 2
      (volume.restrict (Ioo 0 T)) := fun k ↦
    if hε : 0 < e (ns k) then
      (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hu_mem).toLp
        (timeMollify (e (ns k)) hε T u)
    else 0
  have huε_tend : Tendsto uε_lp atTop (𝓝 (hu_mem.toLp u)) :=
    (tendsto_toLp_timeMollify hu_mem).comp (he.comp hns)
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp huε_tend).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hmeas_t : ∀ j, AEStronglyMeasurable (fun t ↦ ∫ x in ↑Ω,
      f (if hε : 0 < e (ns (ms j)) then
        (timeMollify (e (ns (ms j))) hε T u t) x else (0 : ℝ)))
      (volume.restrict (Ioo a b)) := fun j ↦ by
    by_cases hε : 0 < e (ns (ms j))
    · have hcont : Continuous
          (fun t ↦ ∫ x in ↑Ω, f ((timeMollify (e (ns (ms j))) hε T u t) x)) :=
        continuous_iff_seqContinuous.mpr fun t t₀ ht ↦
          tendsto_setIntegral_comp_of_tendsto_Lp hΩ hf_cont hf_bd
            ((continuous_timeMollify hε hu_int).tendsto t₀ |>.comp ht)
            (fun k ↦ ae_mem_Icc_timeMollify hε hu_int hu_bd (t k))
      exact (hcont.congr fun t ↦ by simp only [dite_eq_left hε]).aestronglyMeasurable
    · simp only [dite_eq_right hε]
      exact aestronglyMeasurable_const
  have hconv : Tendsto (fun j ↦ ∫ t in Ioo a b, ∫ x in ↑Ω,
      f (if hε : 0 < e (ns (ms j)) then
        (timeMollify (e (ns (ms j))) hε T u t) x else (0 : ℝ)))
      atTop (𝓝 (∫ t in Ioo a b, ∫ x in ↑Ω, f ((u t : _ → ℝ) x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (max B 0) * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal)
      hmeas_t (integrable_const _) (fun j ↦ ?_) ?_
    · refine Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hε : 0 < e (ns (ms j))
      · simp only [dite_eq_left hε]
        have hint_f : Integrable (fun x ↦ |f ((timeMollify (e (ns (ms j))) hε T u t) x)|)
            (volume.restrict ↑Ω) := by
          refine (integrable_const (max B 0)).mono'
            (hf_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).norm ?_
          filter_upwards [ae_mem_Icc_timeMollify hε hu_int hu_bd t] with x hx
          rw [Real.norm_eq_abs, abs_abs]
          exact hf_bd _ hx
        calc |∫ x in ↑Ω, f ((timeMollify (e (ns (ms j))) hε T u t) x)|
            ≤ ∫ x in ↑Ω, |f ((timeMollify (e (ns (ms j))) hε T u t) x)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in ↑Ω, max B 0 := by
              refine integral_mono_ae hint_f (integrable_const _) ?_
              filter_upwards [ae_mem_Icc_timeMollify hε hu_int hu_bd t] with x hx
              exact hf_bd _ hx
          _ = max B 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      · simp only [dite_eq_right hε, setIntegral_const, Measure.real, smul_eq_mul]
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bd 0 ⟨le_rfl, zero_le_one⟩) ENNReal.toReal_nonneg
    · have hco_all : ∀ j, uε_lp (ms j) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
          if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u t else 0 := fun j ↦ by
        dsimp only [uε_lp]
        split_ifs with hε
        · exact (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hu_mem).coeFn_toLp
        · exact Lp.coeFn_zero _ 2 _
      have hgood : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          Tendsto (fun j ↦ ∫ x in ↑Ω, f (if hε : 0 < e (ns (ms j)) then
            (timeMollify (e (ns (ms j))) hε T u t) x else (0 : ℝ)))
            atTop (𝓝 (∫ x in ↑Ω, f ((u t : _ → ℝ) x))) := by
        filter_upwards [hae, hu_mem.coeFn_toLp, ae_all_iff.mpr hco_all] with t ht_lim hu_t hco
        rw [hu_t] at ht_lim
        have ht_lim' : Tendsto (fun j ↦ if hε : 0 < e (ns (ms j)) then
            timeMollify (e (ns (ms j))) hε T u t else 0) atTop (𝓝 (u t)) :=
          ht_lim.congr fun j ↦ hco j
        have hcomp := tendsto_setIntegral_comp_of_tendsto_Lp hΩ hf_cont hf_bd ht_lim' fun j ↦ by
          split_ifs with hε
          · exact ae_mem_Icc_timeMollify hε hu_int hu_bd t
          · exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono
              fun x hx ↦ by rw [hx]; exact ⟨le_rfl, zero_le_one⟩
        refine hcomp.congr fun j ↦ integral_congr_ae ?_
        by_cases hε : 0 < e (ns (ms j))
        · simp only [dite_eq_left hε]; exact .rfl
        · simp only [dite_eq_right hε]
          exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono
            fun x hx ↦ by simp only [hx, Pi.zero_apply]
      exact ae_restrict_of_ae_restrict_of_subset hab hgood
  exact hconv.congr' (((hns.comp hms.tendsto_atTop).eventually he_pos).mono fun j hj ↦ by
    dsimp only [Function.comp_apply] at hj ⊢
    simp only [dite_eq_left hj])

private lemma integrableOn_timeCutoff_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4)
    {f₁ f₂ : ℝ → H} (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪f₁ t, f₂ t⟫_ℝ) (Ioo 0 T) volume := by
  have hi : Integrable (fun t ↦ ⟪f₁ t, f₂ t⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
    hf₁.integrable_inner hf₂
  refine hi.norm.mono'
    ((continuous_timeCutoff hσ hσT).aestronglyMeasurable.restrict.mul hi.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc |timeCutoff T σ t| * |⟪f₁ t, f₂ t⟫_ℝ|
      ≤ 1 * |⟪f₁ t, f₂ t⟫_ℝ| :=
        mul_le_mul_of_nonneg_right (abs_timeCutoff_le_one hσ hσT t) (abs_nonneg _)
    _ = |⟪f₁ t, f₂ t⟫_ℝ| := one_mul _

private lemma norm_integral_timeCutoff_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4)
    {f₁ f₂ : ℝ → H} (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T))) :
    |∫ t in Ioo 0 T, timeCutoff T σ t * ⟪f₁ t, f₂ t⟫_ℝ| ≤
      ‖hf₁.toLp f₁‖ * ‖hf₂.toLp f₂‖ := by
  calc |∫ t in Ioo 0 T, timeCutoff T σ t * ⟪f₁ t, f₂ t⟫_ℝ|
      ≤ ∫ t in Ioo 0 T, ‖timeCutoff T σ t * ⟪f₁ t, f₂ t⟫_ℝ‖ := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo 0 T, ‖hf₁.toLp f₁ t‖ * ‖hf₂.toLp f₂ t‖ := by
          refine integral_mono_ae
            (integrableOn_timeCutoff_inner hσ hσT hf₁ hf₂).norm
            ((Lp.memLp (hf₁.toLp f₁)).norm.integrable_mul (Lp.memLp (hf₂.toLp f₂)).norm) ?_
          filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with t h1 h2
          rw [Real.norm_eq_abs, abs_mul, h1, h2]
          calc |timeCutoff T σ t| * |⟪f₁ t, f₂ t⟫_ℝ|
              ≤ 1 * (‖f₁ t‖ * ‖f₂ t‖) :=
                mul_le_mul (abs_timeCutoff_le_one hσ hσT t) (abs_real_inner_le_norm _ _)
                  (abs_nonneg _) zero_le_one
            _ = ‖f₁ t‖ * ‖f₂ t‖ := one_mul _
    _ ≤ ‖hf₁.toLp f₁‖ * ‖hf₂.toLp f₂‖ := integral_norm_mul_norm_le (hf₁.toLp f₁) (hf₂.toLp f₂)

private lemma norm_invAddClampedSmulLp_toLp_le {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {g : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ‖(memLp_invAddClampedSmulLp hδ hu hg).toLp (fun t ↦ invAddClampedSmulLp δ hδ (u t) (g t))‖ ≤
      δ⁻¹ * ‖hg.toLp g‖ := by
  let K_lp := (memLp_invAddClampedSmulLp hδ hu hg).toLp
    (fun t ↦ invAddClampedSmulLp δ hδ (u t) (g t))
  have he1 : eLpNorm K_lp 2 (volume.restrict (Ioo 0 T)) ≤
      eLpNorm (δ⁻¹ • hg.toLp g) 2 (volume.restrict (Ioo 0 T)) := by
    refine (eLpNorm_congr_ae (memLp_invAddClampedSmulLp hδ hu hg).coeFn_toLp).trans_le ?_
    refine (eLpNorm_mono_ae (memLp_invAddClampedSmulLp hδ hu hg).aestronglyMeasurable ?_).trans_eq
      (eLpNorm_congr_ae (Lp.coeFn_smul δ⁻¹ (hg.toLp g)).symm)
    filter_upwards [hg.coeFn_toLp] with t ht
    rw [Pi.smul_apply, ht, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact norm_invAddClampedSmulLp_le δ hδ _ _
  have hle1 := ENNReal.toReal_mono (Lp.eLpNorm_lt_top (δ⁻¹ • hg.toLp g)).ne he1
  simpa only [← Lp.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] using hle1

private lemma continuous_setIntegral_comp_clamped {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f (max 0 (min 1 (u x)))) := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  let fc : ℝ → ℝ := fun r ↦ f (max 0 (min 1 r))
  have hfc_cont : Continuous fc :=
    hf.comp ((continuous_const (y := (0 : ℝ))).max (continuous_const.min continuous_id))
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hf.continuousOn
  have hfc_bd : ∀ r : ℝ, |fc r| ≤ max B 0 := fun r ↦
    (hB (max 0 (min 1 r)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans
      (le_max_left _ _)
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ max B 0)
    (fun _ ↦ hfc_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (integrable_const _) (fun j ↦ .of_forall fun x ↦ ?_) ?_
  · rw [Real.norm_eq_abs]; exact hfc_bd _
  · filter_upwards [hae] with x hx
    exact hfc_cont.continuousAt.tendsto.comp hx

private lemma integrableOn_setIntegral_clamped {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)))
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : Ioo a b ⊆ Ioo 0 T) :
    IntegrableOn (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      f (max 0 (min 1 ((u t : _ → ℝ) x)))) (Ioo a b) volume := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have hab_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hf.continuousOn
  let fc : ℝ → ℝ := fun r ↦ f (max 0 (min 1 r))
  have hfc_cont : Continuous fc :=
    hf.comp ((continuous_const (y := (0 : ℝ))).max (continuous_const.min continuous_id))
  have hfc_bd : ∀ r : ℝ, |fc r| ≤ max B 0 := fun r ↦
    (hB (max 0 (min 1 r)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans
      (le_max_left _ _)
  refine (integrable_const (max B 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal)).mono'
    ((continuous_setIntegral_comp_clamped hΩ hf).comp_aestronglyMeasurable
      (hu.mono_measure (Measure.restrict_mono hab le_rfl))) (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |∫ x in ↑Ω, fc ((u t : _ → ℝ) x)|
      ≤ ∫ x in ↑Ω, |fc ((u t : _ → ℝ) x)| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in ↑Ω, max B 0 :=
        integral_mono_ae ((integrable_const _).mono'
          (hfc_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).norm
          (.of_forall fun x ↦ by simp only [Real.norm_eq_abs, abs_abs]; exact hfc_bd _))
          (integrable_const _) (.of_forall fun x ↦ hfc_bd _)
    _ = max B 0 * (volume (Ω : Set (EuclideanSpace ℝ (Fin N)))).toReal := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]

private lemma step1_flux_grad_dom_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T σ δ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (hδ : 0 < δ)
    {u_val : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {J g : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu_mem : MemLp u_val 2 (volume.restrict (Ioo 0 T)))
    (hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)))
    (hg_mem : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    let K : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      fun t ↦ invAddClampedSmulLp δ hδ (u_val t) (g t);
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        ∫ t in Ioo 0 T, timeCutoff T σ t *
          ⟪J t, invAddClampedSmulLp δ hδ (timeMollify ε hε T u_val t) (g t) - K t⟫_ℝ
      else 0) (𝓝[>] 0) (𝓝 0) := by
  intro K
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hK_mem : MemLp K 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ hu_mem hg_mem
  rw [tendsto_iff_seq_tendsto]
  intro e he
  have he_pos : ∀ᶠ k in atTop, 0 < e k := he self_mem_nhdsWithin
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let uε_lp : ℕ → Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) 2
      (volume.restrict (Ioo 0 T)) := fun k ↦
    if hε : 0 < e (ns k) then
      (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hu_mem).toLp
        (timeMollify (e (ns k)) hε T u_val)
    else 0
  have huε_tend : Tendsto uε_lp atTop (𝓝 (hu_mem.toLp u_val)) :=
    (tendsto_toLp_timeMollify hu_mem).comp (he.comp hns)
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp huε_tend).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hco_all : ∀ j, uε_lp (ms j) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
      if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u_val t else 0 := fun j ↦ by
    dsimp only [uε_lp]
    split_ifs with hε
    · exact (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hu_mem).coeFn_toLp
    · exact Lp.coeFn_zero _ 2 _
  have hdom_t : Integrable (fun t ↦ (2 * δ⁻¹) * (‖J t‖ * ‖g t‖)) (volume.restrict (Ioo 0 T)) :=
    (hJ_mem.norm.integrable_mul hg_mem.norm).const_mul (2 * δ⁻¹)
  let F : ℕ → ℝ → ℝ := fun j t ↦
    if hε : 0 < e (ns (ms j)) then
      timeCutoff T σ t *
        ⟪J t, invAddClampedSmulLp δ hδ (timeMollify (e (ns (ms j))) hε T u_val t) (g t) - K t⟫_ℝ
    else 0
  have hmeas_C : ∀ j, AEStronglyMeasurable (F j) (volume.restrict (Ioo 0 T)) := fun j ↦ by
    dsimp only [F]
    by_cases hε : 0 < e (ns (ms j))
    · simp only [dite_eq_left hε]
      have hM : MemLp
          (fun t ↦ invAddClampedSmulLp δ hδ (timeMollify (e (ns (ms j))) hε T u_val t) (g t))
          2 (volume.restrict (Ioo 0 T)) :=
        memLp_invAddClampedSmulLp hδ
          (memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hu_mem) hg_mem
      exact (continuous_timeCutoff hσ hσT).aestronglyMeasurable.restrict.mul
        (hJ_mem.aestronglyMeasurable.inner
          (hM.aestronglyMeasurable.sub hK_mem.aestronglyMeasurable))
    · simp only [dite_eq_right hε]; exact aestronglyMeasurable_const
  have hconv : Tendsto (fun j ↦ ∫ t in Ioo 0 T, F j t) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (fun t ↦ (2 * δ⁻¹) * (‖J t‖ * ‖g t‖))
      hmeas_C hdom_t (fun j ↦ .of_forall fun t ↦ ?_) ?_).trans_eq (by rw [integral_zero])
    · dsimp only [F]
      by_cases hε : 0 < e (ns (ms j))
      · simp only [dite_eq_left hε, Real.norm_eq_abs, abs_mul]
        have hsub_bd : ‖invAddClampedSmulLp δ hδ
            (timeMollify (e (ns (ms j))) hε T u_val t) (g t) - K t‖ ≤ 2 * δ⁻¹ * ‖g t‖ := by
          calc ‖invAddClampedSmulLp δ hδ
                (timeMollify (e (ns (ms j))) hε T u_val t) (g t) - K t‖
              ≤ ‖invAddClampedSmulLp δ hδ (timeMollify (e (ns (ms j))) hε T u_val t) (g t)‖ +
                ‖K t‖ := norm_sub_le _ _
            _ ≤ δ⁻¹ * ‖g t‖ + δ⁻¹ * ‖g t‖ :=
                add_le_add (norm_invAddClampedSmulLp_le δ hδ _ _)
                  (norm_invAddClampedSmulLp_le δ hδ _ _)
            _ = 2 * δ⁻¹ * ‖g t‖ := by ring
        calc |timeCutoff T σ t| * |⟪J t,
              invAddClampedSmulLp δ hδ (timeMollify (e (ns (ms j))) hε T u_val t) (g t) - K t⟫_ℝ|
            ≤ 1 * (‖J t‖ * (2 * δ⁻¹ * ‖g t‖)) :=
              mul_le_mul (abs_timeCutoff_le_one hσ hσT t)
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left hsub_bd (norm_nonneg _)))
                (abs_nonneg _) zero_le_one
          _ = 2 * δ⁻¹ * (‖J t‖ * ‖g t‖) := by ring
      · simp only [dite_eq_right hε, norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hev_t : ∀ᶠ j in atTop, 0 < e (ns (ms j)) :=
        (hns.comp hms.tendsto_atTop).eventually he_pos
      filter_upwards [hae, hu_mem.coeFn_toLp, ae_all_iff.mpr hco_all] with t ht hu_t hco
      rw [hu_t] at ht
      have ht' : Tendsto (fun j ↦ if hε : 0 < e (ns (ms j)) then
          timeMollify (e (ns (ms j))) hε T u_val t else 0) atTop (𝓝 (u_val t)) :=
        ht.congr fun j ↦ hco j
      have hpair : Tendsto (fun j ↦ (if hε : 0 < e (ns (ms j)) then
          timeMollify (e (ns (ms j))) hε T u_val t else 0, g t))
          atTop (𝓝 (u_val t, g t)) := by
        rw [nhds_prod_eq]
        exact ht'.prodMk (tendsto_const_nhds (x := g t))
      have hK_cont : Tendsto (fun j ↦ invAddClampedSmulLp δ hδ
          (if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u_val t else 0)
          (g t)) atTop (𝓝 (K t)) :=
        (continuous_invAddClampedSmulLp δ hδ).continuousAt.tendsto.comp hpair
      have hK_lim : Tendsto (fun j ↦ invAddClampedSmulLp δ hδ
          (if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u_val t else 0)
          (g t) - K t) atTop (𝓝 0) := by
        simpa only [sub_self] using hK_cont.sub_const (K t)
      have h_inn0 : Tendsto (fun j ↦ ⟪J t, invAddClampedSmulLp δ hδ
          (if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u_val t else 0)
          (g t) - K t⟫_ℝ) atTop (𝓝 0) := by
        simpa only [inner_zero_right] using (tendsto_const_nhds (x := J t)).inner hK_lim
      have h_inn : Tendsto (fun j ↦ timeCutoff T σ t * ⟪J t, invAddClampedSmulLp δ hδ
          (if hε : 0 < e (ns (ms j)) then timeMollify (e (ns (ms j))) hε T u_val t else 0)
          (g t) - K t⟫_ℝ) atTop (𝓝 0) := by
        simpa only [mul_zero] using h_inn0.const_mul (timeCutoff T σ t)
      refine h_inn.congr' (hev_t.mono fun j hj ↦ ?_)
      dsimp only [Function.comp_apply] at hj ⊢
      simp only [F, dite_eq_left hj]
  refine hconv.congr' (((hns.comp hms.tendsto_atTop).eventually he_pos).mono fun j hj ↦ ?_)
  dsimp only [Function.comp_apply] at hj ⊢
  simp only [F, dite_eq_left hj]

private lemma step1_flux_grad_tendsto {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T σ δ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (hδ : 0 < δ)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    {m : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hm_mem : MemLp m 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1) :
    let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      fun t ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c t)) (m t);
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
      ∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), timeCutoff T σ t *
        inner ℝ (timeMollify ε hε T J t x)
          ((TauCeti.W1p.value (timeMollify ε hε T c t) x + δ)⁻¹ •
            TauCeti.W1p.gradient (timeMollify ε hε T c t) x) else 0)
      (𝓝[>] 0)
      (𝓝 (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), timeCutoff T σ t *
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
          ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x))) := by
  intro J
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hc_int : IntegrableOn c (Ioo 0 T) volume := hc_mem.integrable one_le_two
  let u_val : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ TauCeti.W1p.value (c t)
  let g : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ TauCeti.W1p.gradient (c t)
  have hc_val_mem : MemLp u_val 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hc_val_int : IntegrableOn u_val (Ioo 0 T) volume := hc_val_mem.integrable one_le_two
  have hg_mem : MemLp g 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.gradientL_apply (c t))
  have hJ_mem : MemLp J 2 (volume.restrict (Ioo 0 T)) :=
    memLp_sqrtClampedSmulLp zero_le_one hc_mem hm_mem
  let K : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ invAddClampedSmulLp δ hδ (u_val t) (g t)
  have hK_mem : MemLp K 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ hc_val_mem hg_mem
  let T3 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    ∫ t in Ioo 0 T, ∫ x in ↑Ω, timeCutoff T σ t *
      inner ℝ (timeMollify ε hε T J t x)
        ((TauCeti.W1p.value (timeMollify ε hε T c t) x + δ)⁻¹ •
          TauCeti.W1p.gradient (timeMollify ε hε T c t) x) else 0
  let L3 : ℝ := ∫ t in Ioo 0 T, ∫ x in ↑Ω, timeCutoff T σ t *
    inner ℝ (Real.sqrt (TauCeti.W1p.value (c t) x) • m t x)
      ((TauCeti.W1p.value (c t) x + δ)⁻¹ • TauCeti.W1p.gradient (c t) x)
  have hL3_eq : L3 = ∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, K t⟫_ℝ := by
    refine integral_congr_ae (hc_bd.mono fun t ht ↦ ?_)
    dsimp only
    rw [L2.inner_def (𝕜 := ℝ), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtClampedSmulLp_apply_ae zero_le_one ht (m t),
      invAddClampedSmulLp_apply_ae hδ ht (g t)] with x hJx hKx
    rw [hJx, hKx, real_inner_comm]
  have hT3_eq : ∀ (ε : ℝ) (hε : 0 < ε),
      T3 ε = ∫ t in Ioo 0 T, timeCutoff T σ t *
        ⟪timeMollify ε hε T J t,
          invAddClampedSmulLp δ hδ (timeMollify ε hε T u_val t) (timeMollify ε hε T g t)⟫_ℝ := by
    intro ε hε
    simp only [T3, dite_eq_left hε]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [L2.inner_def (𝕜 := ℝ), ← integral_const_mul]
    have hval : timeMollify ε hε T u_val t = TauCeti.W1p.value (timeMollify ε hε T c t) :=
      (timeMollify_value_eq hε hc_int t).symm
    have hgrad : timeMollify ε hε T g t = TauCeti.W1p.gradient (timeMollify ε hε T c t) :=
      (timeMollify_gradient_eq hε hc_int t).symm
    have hbd_ε := ae_mem_Icc_timeMollify hε hc_val_int hc_bd t
    have hKx_ae := invAddClampedSmulLp_apply_ae hδ hbd_ε (timeMollify ε hε T g t)
    refine integral_congr_ae (hKx_ae.mono fun x hKx ↦ ?_)
    dsimp only
    rw [hKx, hval, hgrad]
  change Tendsto T3 (𝓝[>] 0) (𝓝 L3)
  rw [hL3_eq, tendsto_iff_norm_sub_tendsto_zero]
  let g_Lp := hg_mem.toLp g
  let J_Lp := hJ_mem.toLp J
  let A : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    ‖(memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hJ_mem).toLp
      (timeMollify ε hε T J) - J_Lp‖ * (δ⁻¹ * ‖g_Lp‖) else 0
  let B : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    ‖J_Lp‖ * (δ⁻¹ * ‖(memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hg_mem).toLp
      (timeMollify ε hε T g) - g_Lp‖) else 0
  let C : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    ∫ t in Ioo 0 T, timeCutoff T σ t *
      ⟪J t, invAddClampedSmulLp δ hδ (timeMollify ε hε T u_val t) (g t) - K t⟫_ℝ else 0
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_norm_toLp_timeMollify_sub hJ_mem).mul_const (δ⁻¹ * ‖g_Lp‖)
    simpa only [zero_mul] using h0.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [A, J_Lp, dite_eq_left hε]
      · simp only [A, J_Lp, dite_eq_right hε, zero_mul]
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((tendsto_norm_toLp_timeMollify_sub hg_mem).const_mul δ⁻¹).const_mul ‖J_Lp‖
    simpa only [mul_zero] using h0.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [B, g_Lp, dite_eq_left hε]
      · simp only [B, g_Lp, dite_eq_right hε, mul_zero]
  have hC_lim : Tendsto C (𝓝[>] 0) (𝓝 0) :=
    step1_flux_grad_dom_tendsto hΩ hσ hσT hδ hc_val_mem hJ_mem hg_mem
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero, abs_zero] using (hA_lim.add hB_lim).add hC_lim.abs)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [hT3_eq ε hε]
  let Jε := timeMollify ε hε T J
  let uε := timeMollify ε hε T u_val
  let gε := timeMollify ε hε T g
  have hJε_mem : MemLp Jε 2 (volume.restrict (Ioo 0 T)) :=
    memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hJ_mem
  have huε_mem : MemLp uε 2 (volume.restrict (Ioo 0 T)) :=
    memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hc_val_mem
  have hgε_mem : MemLp gε 2 (volume.restrict (Ioo 0 T)) :=
    memLp_timeMollify_restrict ENNReal.ofNat_ne_top hε hg_mem
  let Kε := fun t ↦ invAddClampedSmulLp δ hδ (uε t) (gε t)
  let Kdiff := fun t ↦ invAddClampedSmulLp δ hδ (uε t) (gε t - g t)
  let Mε := fun t ↦ invAddClampedSmulLp δ hδ (uε t) (g t)
  have hKε_mem : MemLp Kε 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ huε_mem hgε_mem
  have hKdiff_mem : MemLp Kdiff 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ huε_mem (hgε_mem.sub hg_mem)
  have hMε_mem : MemLp Mε 2 (volume.restrict (Ioo 0 T)) :=
    memLp_invAddClampedSmulLp hδ huε_mem hg_mem
  have hsplit_int :
      (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t, Kε t⟫_ℝ) -
        (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, K t⟫_ℝ) =
      (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ) +
        (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ) +
        (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Mε t - K t⟫_ℝ) := by
    have hi1 : IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ) (Ioo 0 T) volume :=
      integrableOn_timeCutoff_inner hσ hσT (hJε_mem.sub hJ_mem) hKε_mem
    have hi2 : IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ) (Ioo 0 T) volume :=
      integrableOn_timeCutoff_inner hσ hσT hJ_mem hKdiff_mem
    have hi12 : IntegrableOn
        (fun t ↦ timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ +
          timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ) (Ioo 0 T) volume := hi1.add hi2
    have hi3 : IntegrableOn (fun t ↦ timeCutoff T σ t * ⟪J t, Mε t - K t⟫_ℝ) (Ioo 0 T) volume :=
      integrableOn_timeCutoff_inner hσ hσT hJ_mem (hMε_mem.sub hK_mem)
    rw [← integral_sub (integrableOn_timeCutoff_inner hσ hσT hJε_mem hKε_mem)
        (integrableOn_timeCutoff_inner hσ hσT hJ_mem hK_mem),
      ← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hK_eq : Kdiff t = Kε t - Mε t := (invAddClampedSmulLp_sub_right δ hδ _ _ _).symm
    rw [hK_eq, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hA_bd : |∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ| ≤ A ε := by
    have h1 := norm_integral_timeCutoff_inner_le hσ hσT (hJε_mem.sub hJ_mem) hKε_mem
    have hJ_norm : ‖(hJε_mem.sub hJ_mem).toLp (Jε - J)‖ = ‖hJε_mem.toLp Jε - J_Lp‖ :=
      congrArg norm <| Lp.ext <| by
        filter_upwards [(hJε_mem.sub hJ_mem).coeFn_toLp, hJε_mem.coeFn_toLp,
          hJ_mem.coeFn_toLp, Lp.coeFn_sub (hJε_mem.toLp Jε) J_Lp] with t h0 h1 h2 hsub
        rw [h0, Pi.sub_apply, hsub, Pi.sub_apply, h1, h2]
    have hgε_le : ‖hgε_mem.toLp gε‖ ≤ ‖g_Lp‖ := by
      have he2 : eLpNorm (hgε_mem.toLp gε) 2 (volume.restrict (Ioo 0 T)) ≤
          eLpNorm g_Lp 2 (volume.restrict (Ioo 0 T)) :=
        (eLpNorm_congr_ae hgε_mem.coeFn_toLp).trans_le <|
          (eLpNorm_timeMollify_restrict_le ENNReal.ofNat_ne_top hε hg_mem).trans_eq
            (eLpNorm_congr_ae hg_mem.coeFn_toLp.symm)
      simpa only [← Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top g_Lp).ne he2
    have hK_norm : ‖hKε_mem.toLp Kε‖ ≤ δ⁻¹ * ‖g_Lp‖ :=
      (norm_invAddClampedSmulLp_toLp_le hδ huε_mem hgε_mem).trans
        (mul_le_mul_of_nonneg_left hgε_le (inv_nonneg.mpr hδ.le))
    simp only [A, dite_eq_left hε]
    rw [← hJ_norm]
    exact h1.trans (mul_le_mul_of_nonneg_left hK_norm (norm_nonneg _))
  have hB_bd : |∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ| ≤ B ε := by
    have h1 := norm_integral_timeCutoff_inner_le hσ hσT hJ_mem hKdiff_mem
    have hg_sub_eq : ‖(hgε_mem.sub hg_mem).toLp (gε - g)‖ = ‖hgε_mem.toLp gε - g_Lp‖ :=
      congrArg norm <| Lp.ext <| by
        filter_upwards [(hgε_mem.sub hg_mem).coeFn_toLp, hgε_mem.coeFn_toLp,
          hg_mem.coeFn_toLp, Lp.coeFn_sub (hgε_mem.toLp gε) g_Lp] with t h0 h1 h2 hsub
        rw [h0, Pi.sub_apply, hsub, Pi.sub_apply, h1, h2]
    have hKdiff_norm : ‖hKdiff_mem.toLp Kdiff‖ ≤ δ⁻¹ * ‖hgε_mem.toLp gε - g_Lp‖ := by
      rw [← hg_sub_eq]
      exact norm_invAddClampedSmulLp_toLp_le hδ huε_mem (hgε_mem.sub hg_mem)
    simp only [B, dite_eq_left hε]
    exact h1.trans (mul_le_mul_of_nonneg_left hKdiff_norm (norm_nonneg _))
  have hC_eq : ∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Mε t - K t⟫_ℝ = C ε := by
    simp only [C, dite_eq_left hε]
    rfl
  rw [Real.norm_eq_abs, hsplit_int, hC_eq]
  calc |(∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ) +
        (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ) + C ε|
      ≤ |(∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ) +
          (∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ)| + |C ε| := abs_add_le _ _
    _ ≤ (|∫ t in Ioo 0 T, timeCutoff T σ t * ⟪Jε t - J t, Kε t⟫_ℝ| +
          |∫ t in Ioo 0 T, timeCutoff T σ t * ⟪J t, Kdiff t⟫_ℝ|) + |C ε| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ A ε + B ε + |C ε| := add_le_add (add_le_add hA_bd hB_bd) le_rfl

private lemma step1_boundary_avg_rewrite {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T δ : ℝ} (hδ : 0 < δ)
    {u_val : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu_mem : MemLp u_val 2 (volume.restrict (Ioo 0 T)))
    (hu_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ (u_val t : _ → ℝ) x ∧ (u_val t : _ → ℝ) x ≤ 1)
    {a b : ℝ} (hab : Ioo a b ⊆ Ioo 0 T) :
    let f₁ : ℝ → ℝ := fun r ↦ r * Real.log (max r 0 + δ);
    let f₂ : ℝ → ℝ := fun r ↦ r - δ * Real.log (max r 0 + δ);
    (∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f₁ (u_val t x)) -
      (∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f₂ (u_val t x)) =
    (∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (u_val t x + δ) * Real.log (u_val t x + δ)) -
    (∫ t in Ioo a b, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), u_val t x) := by
  intro f₁ f₂
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have hab_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hlog_pos : ∀ r : ℝ, max r 0 + δ ∈ ({0}ᶜ : Set ℝ) := fun r ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [le_max_right r (0 : ℝ)]
  have hmax_cont : Continuous (fun r : ℝ ↦ max r 0 + δ) :=
    ((continuous_id : Continuous fun r : ℝ ↦ r).max continuous_const).add continuous_const
  have hlog_cont : Continuous (fun r : ℝ ↦ Real.log (max r 0 + δ)) :=
    Real.continuousOn_log.comp_continuous hmax_cont hlog_pos
  have hf₁_cont : Continuous f₁ := continuous_id.mul hlog_cont
  have hf₂_cont : Continuous f₂ := continuous_id.sub (continuous_const.mul hlog_cont)
  let g₁ : ℝ → ℝ := fun r ↦ (max r 0 + δ) * Real.log (max r 0 + δ)
  have hg₁_cont : Continuous g₁ := hmax_cont.mul hlog_cont
  have hbd_sub := ae_restrict_of_ae_restrict_of_subset hab hu_bd
  have hint_f1 : IntegrableOn (fun t ↦ ∫ x in ↑Ω, f₁ (max 0 (min 1 (u_val t x))))
      (Ioo a b) volume :=
    integrableOn_setIntegral_clamped hΩ hu_mem.aestronglyMeasurable hf₁_cont hab
  have hint_f2 : IntegrableOn (fun t ↦ ∫ x in ↑Ω, f₂ (max 0 (min 1 (u_val t x))))
      (Ioo a b) volume :=
    integrableOn_setIntegral_clamped hΩ hu_mem.aestronglyMeasurable hf₂_cont hab
  have hint_g1 : IntegrableOn (fun t ↦ ∫ x in ↑Ω, g₁ (max 0 (min 1 (u_val t x))))
      (Ioo a b) volume :=
    integrableOn_setIntegral_clamped hΩ hu_mem.aestronglyMeasurable hg₁_cont hab
  have hint_id : IntegrableOn (fun t ↦ ∫ x in ↑Ω, id (max 0 (min 1 (u_val t x))))
      (Ioo a b) volume :=
    integrableOn_setIntegral_clamped hΩ hu_mem.aestronglyMeasurable continuous_id hab
  have hcongr : ∀ (φ : ℝ → ℝ) (hφ_eq : ∀ r ∈ Icc (0 : ℝ) 1, φ r = φ (max 0 (min 1 r))),
      (∫ t in Ioo a b, ∫ x in ↑Ω, φ (u_val t x)) =
      ∫ t in Ioo a b, ∫ x in ↑Ω, φ (max 0 (min 1 (u_val t x))) := fun φ hφ_eq ↦
    integral_congr_ae (hbd_sub.mono fun t ht ↦ integral_congr_ae (ht.mono fun x hx ↦ hφ_eq _ hx))
  have hid_clamp : ∀ r ∈ Icc (0 : ℝ) 1, r = max 0 (min 1 r) := fun r hr ↦ by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hc_f1 := hcongr f₁ fun r hr ↦ by rw [← hid_clamp r hr]
  have hc_f2 := hcongr f₂ fun r hr ↦ by rw [← hid_clamp r hr]
  have hc_g1 : (∫ t in Ioo a b, ∫ x in ↑Ω, (u_val t x + δ) * Real.log (u_val t x + δ)) =
      ∫ t in Ioo a b, ∫ x in ↑Ω, g₁ (max 0 (min 1 (u_val t x))) := by
    refine integral_congr_ae (hbd_sub.mono fun t ht ↦ integral_congr_ae (ht.mono fun x hx ↦ ?_))
    dsimp only
    rw [← hid_clamp _ hx]
    simp only [g₁, max_eq_left hx.1]
  have hc_id : (∫ t in Ioo a b, ∫ x in ↑Ω, u_val t x) =
      ∫ t in Ioo a b, ∫ x in ↑Ω, id (max 0 (min 1 (u_val t x))) :=
    integral_congr_ae (hbd_sub.mono fun t ht ↦ integral_congr_ae (ht.mono fun x hx ↦ by
      simp only [id_eq, ← hid_clamp _ hx]))
  have hint_x : ∀ (t : ℝ) (φ : ℝ → ℝ), Continuous φ →
      Integrable (fun x ↦ φ (max 0 (min 1 (u_val t x)))) (volume.restrict ↑Ω) := fun t φ hφ ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
      hφ.continuousOn
    have hcmp : Continuous fun r : ℝ ↦ φ (max 0 (min 1 r)) :=
      hφ.comp ((continuous_const (y := (0 : ℝ))).max (continuous_const.min continuous_id))
    refine (integrable_const (max B 0)).mono'
      (hcmp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (u_val t))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hB _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans (le_max_left _ _)
  rw [hc_f1, hc_f2, hc_g1, hc_id, ← integral_sub hint_f1 hint_f2, ← integral_sub hint_g1 hint_id]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_sub (hint_x t f₁ hf₁_cont) (hint_x t f₂ hf₂_cont),
    ← integral_sub (hint_x t g₁ hg₁_cont) (hint_x t id continuous_id)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  set y := max 0 (min 1 (u_val t x))
  have hy0 : 0 ≤ y := le_max_left _ _
  simp only [f₁, f₂, g₁, id_eq, max_eq_left hy0]
  ring

private lemma step1_real_combine {a1 a2 a3 a4 b1 b2 b3 b4 L : ℝ}
    (h0 : a1 - a2 - a3 + a4 + L = 0) (hL : a1 - a3 = b1 - b3) (hR : a2 - a4 = b2 - b4) :
    b1 - b2 - b3 + b4 + L = 0 := by
  linarith

/-- Mollification limit `ε → 0⁺` of the regularized entropy balance at fixed `0 < σ < T / 4`
and `δ > 0`. -/
theorem entropy_identity_step1_eps {N n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} {hT : 0 < T} {D : Fin n → Fin n → ℝ}
    {c₀ : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {c s : Fin n → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin n → ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : Fin n → C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hsol : IsWeakMaxwellStefanSolution Ω hT D c₀ c s m w)
    (i : Fin n) {σ δ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (hδ : 0 < δ) :
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (c i t) x + δ) * Real.log (TauCeti.W1p.value (c i t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      (TauCeti.W1p.value (c i t) x + δ) * Real.log (TauCeti.W1p.value (c i t) x + δ)) -
    (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c i t) x) +
    (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (c i t) x) +
    (∫ t in Ioo 0 T, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      timeCutoff T σ t * inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        ((TauCeti.W1p.value (c i t) x + δ)⁻¹ • TauCeti.W1p.gradient (c i t) x)) = 0 := by
  have := isFiniteMeasure_of_isBounded_eps hΩ
  have := isFiniteMeasure_Ioo_eps T
  have hc_mem : MemLp (c i) 2 (volume.restrict (Ioo 0 T)) := hsol.pde.c_memLp i
  have hc_int : IntegrableOn (c i) (Ioo 0 T) volume := hc_mem.integrable one_le_two
  let u_val : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ TauCeti.W1p.value (c i t)
  have hc_val_mem : MemLp u_val 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c i t))
  have hc_val_int : IntegrableOn u_val (Ioo 0 T) volume := hc_val_mem.integrable one_le_two
  have hc_bd := hsol.pde.c_mem_Icc_ae i
  let f₁ : ℝ → ℝ := fun r ↦ r * Real.log (max r 0 + δ)
  let f₂ : ℝ → ℝ := fun r ↦ r - δ * Real.log (max r 0 + δ)
  have hlog_pos : ∀ r : ℝ, max r 0 + δ ∈ ({0}ᶜ : Set ℝ) := fun r ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith [le_max_right r (0 : ℝ)]
  have hmax_cont : Continuous (fun r : ℝ ↦ max r 0 + δ) :=
    ((continuous_id : Continuous fun r : ℝ ↦ r).max continuous_const).add continuous_const
  have hlog_cont : Continuous (fun r : ℝ ↦ Real.log (max r 0 + δ)) :=
    Real.continuousOn_log.comp_continuous hmax_cont hlog_pos
  have hf₁_cont : Continuous f₁ := continuous_id.mul hlog_cont
  have hf₂_cont : Continuous f₂ := continuous_id.sub (continuous_const.mul hlog_cont)
  have hsubL : Ioo σ (2 * σ) ⊆ Ioo 0 T := fun t ht ↦ ⟨hσ.trans ht.1, by linarith [ht.2]⟩
  have hsubR : Ioo (T - 2 * σ) (T - σ) ⊆ Ioo 0 T :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht1a := (tendsto_timeAvg_comp_timeMollify hΩ hc_val_mem hc_bd hf₁_cont hsubL).const_mul σ⁻¹
  have ht1b := (tendsto_timeAvg_comp_timeMollify hΩ hc_val_mem hc_bd hf₁_cont hsubR).const_mul σ⁻¹
  have ht2a := (tendsto_timeAvg_comp_timeMollify hΩ hc_val_mem hc_bd hf₂_cont hsubL).const_mul σ⁻¹
  have ht2b := (tendsto_timeAvg_comp_timeMollify hΩ hc_val_mem hc_bd hf₂_cont hsubR).const_mul σ⁻¹
  have hT3 := step1_flux_grad_tendsto hΩ hσ hσT hδ hc_mem (hsol.pde.m_memLp i) hc_bd
  let A1 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₁ ((timeMollify ε hε T u_val t) x) else 0
  let A2 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₁ ((timeMollify ε hε T u_val t) x) else 0
  let A3 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₂ ((timeMollify ε hε T u_val t) x) else 0
  let A4 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₂ ((timeMollify ε hε T u_val t) x) else 0
  let J : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun t ↦ sqrtClampedSmulLp 1 zero_le_one (TauCeti.W1p.value (c i t)) (m i t)
  let A5 : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then
    ∫ t in Ioo 0 T, ∫ x in ↑Ω, timeCutoff T σ t *
      inner ℝ (timeMollify ε hε T J t x)
        ((TauCeti.W1p.value (timeMollify ε hε T (c i) t) x + δ)⁻¹ •
          TauCeti.W1p.gradient (timeMollify ε hε T (c i) t) x) else 0
  have hA1 : Tendsto A1 (𝓝[>] 0)
      (𝓝 (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₁ (u_val t x))) :=
    ht1a.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [A1, dite_eq_left hε]
      · simp only [A1, dite_eq_right hε, mul_zero]
  have hA2 : Tendsto A2 (𝓝[>] 0)
      (𝓝 (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₁ (u_val t x))) :=
    ht1b.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [A2, dite_eq_left hε]
      · simp only [A2, dite_eq_right hε, mul_zero]
  have hA3 : Tendsto A3 (𝓝[>] 0)
      (𝓝 (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₂ (u_val t x))) :=
    ht2a.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [A3, dite_eq_left hε]
      · simp only [A3, dite_eq_right hε, mul_zero]
  have hA4 : Tendsto A4 (𝓝[>] 0)
      (𝓝 (σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₂ (u_val t x))) :=
    ht2b.congr fun ε ↦ by
      by_cases hε : 0 < ε
      · simp only [A4, dite_eq_left hε]
      · simp only [A4, dite_eq_right hε, mul_zero]
  have hcomb_lim := (((hA1.sub hA2).sub hA3).add hA4).add hT3
  have hev_zero : (fun ε ↦ A1 ε - A2 ε - A3 ε + A4 ε + A5 ε) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT hσ] with ε ⟨hε, hεσ⟩
    simp only [A1, A2, A3, A4, A5, dite_eq_left hε, Pi.zero_apply]
    have hs1 : ∀ a b : ℝ,
        (∫ t in Ioo a b, ∫ x in ↑Ω, f₁ ((timeMollify ε hε T u_val t) x)) =
        ∫ t in Ioo a b, ∫ x in ↑Ω,
          TauCeti.W1p.value (timeMollify ε hε T (c i) t) x *
            Real.log (TauCeti.W1p.value (timeMollify ε hε T (c i) t) x + δ) := fun a b ↦ by
      refine integral_congr_ae (.of_forall fun t ↦ integral_congr_ae ?_)
      have hval := timeMollify_value_eq hε hc_int t
      filter_upwards [ae_mem_Icc_timeMollify hε hc_val_int hc_bd t] with x hx
      rw [← hval] at hx ⊢
      simp only [f₁, max_eq_left hx.1]
    have hs2 : ∀ a b : ℝ,
        (∫ t in Ioo a b, ∫ x in ↑Ω, f₂ ((timeMollify ε hε T u_val t) x)) =
        ∫ t in Ioo a b, ∫ x in ↑Ω,
          (TauCeti.W1p.value (timeMollify ε hε T (c i) t) x -
            δ * Real.log (TauCeti.W1p.value (timeMollify ε hε T (c i) t) x + δ)) := fun a b ↦ by
      refine integral_congr_ae (.of_forall fun t ↦ integral_congr_ae ?_)
      have hval := timeMollify_value_eq hε hc_int t
      filter_upwards [ae_mem_Icc_timeMollify hε hc_val_int hc_bd t] with x hx
      rw [← hval] at hx ⊢
      simp only [f₂, max_eq_left hx.1]
    rw [hs1 σ (2 * σ), hs1 (T - 2 * σ) (T - σ), hs2 σ (2 * σ), hs2 (T - 2 * σ) (T - σ)]
    exact entropy_identity_step0_mollified hΩ hsol i hε hεσ hσT hδ
  have hlim_zero := tendsto_nhds_unique hcomb_lim (tendsto_const_nhds.congr' hev_zero.symm)
  have hL := step1_boundary_avg_rewrite hΩ hδ hc_val_mem hc_bd hsubL
  have hR := step1_boundary_avg_rewrite hΩ hδ hc_val_mem hc_bd hsubR
  dsimp only at hL hR hlim_zero
  have hL' : σ⁻¹ * (∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₁ (u_val t x)) -
      σ⁻¹ * (∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, f₂ (u_val t x)) =
      σ⁻¹ * (∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, (u_val t x + δ) * Real.log (u_val t x + δ)) -
      σ⁻¹ * (∫ t in Ioo σ (2 * σ), ∫ x in ↑Ω, u_val t x) := by
    rw [← mul_sub, hL, mul_sub]
  have hR' : σ⁻¹ * (∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₁ (u_val t x)) -
      σ⁻¹ * (∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, f₂ (u_val t x)) =
      σ⁻¹ * (∫ t in Ioo (T - 2 * σ) (T - σ),
        ∫ x in ↑Ω, (u_val t x + δ) * Real.log (u_val t x + δ)) -
      σ⁻¹ * (∫ t in Ioo (T - 2 * σ) (T - σ), ∫ x in ↑Ω, u_val t x) := by
    rw [← mul_sub, hR, mul_sub]
  exact step1_real_combine hlim_zero hL' hR'

end Step1

end Papers.arxiv_2407_10134
