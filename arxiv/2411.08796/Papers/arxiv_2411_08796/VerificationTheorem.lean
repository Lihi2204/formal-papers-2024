module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Generator
public import Papers.arxiv_2411_08796.VerificationTheorem.Basic
public import Papers.arxiv_2411_08796.VerificationTheorem.GreenLemmas

/-!
# Verification Theorem 2.2, Corollary 2.3, and Literal Theorem 2.2(iv) Counterexample

This module formalizes Section 2 Main Results (`Theorem 2.2`, `Corollary 2.3`, lines 489–545), the
Section 3 proofs (lines 560–732), and the formal counterexample to the literal printed statement of
Theorem 2.2(iv) of Fabián Crocce and Ernesto Mordecki, *"Optimal stopping for Markov processes with
positive jumps"* (`arXiv:2411.08796v1`):

* **Theorem 2.2** (repaired `(iv)`: `x ≤ x*`):
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.optimalStopping_of_greenKernel_threshold`.
* **Counterexample to literal printed Theorem 2.2(iv) (`x ≥ x*` at line 502)**:
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.counterexample_literal_huntVerif_iv`.
* **Corollary 2.3** (lines 524–545):
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.optimalStopping_of_killedExtendedDomain` and
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.optimalStopping_of_extendedDomain`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, lines
  456–732).

## Formalization notes

* **Theorem 2.2(iv) (line 502)**: the printed hypothesis reads `for x ≥ x*` instead of
  `for x ≤ x*` (compare line 477, Corollary 2.3 line 543, and line 649 of the proof). In
  `optimalStopping_of_greenKernel_threshold`, we formalize the intended repaired hypothesis
  `∀ x ≤ xStar, ...`, and in `counterexample_literal_huntVerif_iv` we prove that the literal
  printed statement fails for every standard Markov process without negative jumps.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

namespace IsStandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

private lemma integrable_stoppedDiscountedReward_of_le (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} {g V : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) (hg_le : ∀ x : ℝ, g x ≤ V x)
    (hV_sup : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ x : ℝ,
      Integrable (fun ω ↦ expNegDiscount α (τ ω) * V (stoppedValue X τ ω)) (P x))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
    Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P x) := by
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hexp_m : Measurable (fun ω ↦ expNegDiscount α (τ ω)) :=
    ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
  refine (hV_sup τ hτ x).mono (hexp_m.mul (hg_meas.comp hstop_m)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hle_V : 0 ≤ V (stoppedValue X τ ω) := (hg_nonneg _).trans (hg_le _)
  rw [Real.norm_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) (hg_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) hle_V)]
  exact mul_le_mul_of_nonneg_left (hg_le _) (expNegDiscount_nonneg α _)

private lemma integrable_stopped_greenPotential (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ} (hh : Measurable h) (hh_nn : ∀ y : ℝ, 0 ≤ h y)
    (hint : ∀ x : ℝ, Integrable h (greenMeasure P X α x))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
    let u : ℝ → ℝ := fun y ↦ ∫ z, h z ∂(greenMeasure P X α y)
    Integrable (fun ω ↦ expNegDiscount α (τ ω) * u (stoppedValue X τ ω)) (P x) := by
  intro u
  have := hM.isProbabilityMeasure x
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hexp_m : Measurable (fun ω ↦ expNegDiscount α (τ ω)) :=
    ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
  have hu_m : Measurable u := hM.measurable_integral_greenMeasure hα hh
  have hu_nn (y : ℝ) : 0 ≤ u y := integral_nonneg hh_nn
  have hsplit := hM.lintegral_greenMeasure_eq_preTau_add_postTau α hτ
    (ENNReal.measurable_ofReal.comp hh) x
  have hl_fin : (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α x)) < ⊤ := by
    have hi := (hint x).2
    rw [hasFiniteIntegral_iff_eNorm] at hi
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn _)] using hi
  have hpost_fin : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)) < ⊤ :=
    (le_add_left le_rfl |>.trans_eq hsplit.symm).trans_lt hl_fin
  refine ⟨(hexp_m.mul (hu_m.comp hstop_m)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hpost_fin
  rw [Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) (hu_nn _)),
    ENNReal.ofReal_mul (expNegDiscount_nonneg α _)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hgu : u (stoppedValue X τ ω) =
      (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α (stoppedValue X τ ω))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nn) hh.aestronglyMeasurable
  rw [hgu]; exact ENNReal.ofReal_toReal_le

private noncomputable def truncStopping (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (u : ℝ → ℝ) (N : ℕ) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ) then τ ω else ⊤

private lemma isStoppingTime_truncStopping (hM : IsStandardMarkovProcess ℱ P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {u : ℝ → ℝ} (hu : Measurable u) (N : ℕ) :
    IsStoppingTime ℱ (truncStopping X τ u N) := by
  let S : Set Ω := {ω | τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ)}
  have hS_τ : MeasurableSet[hτ.measurableSpace] S :=
    (isStoppingTime_measurableSet_ne_top hτ).inter
      ((hu.comp (hM.measurable_stoppedValue hτ)) measurableSet_Iic)
  intro t
  have heq : {ω | truncStopping X τ u N ω ≤ (t : WithTop ℝ≥0)} =
      S ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    classical
    by_cases hω : ω ∈ S
    · have hc : τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ) := hω
      simp only [truncStopping, ite_eq_left hc, mem_ofPred_eq, mem_inter_iff, hω, true_and]
    · have hc : ¬ (τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ)) := hω
      simp only [truncStopping, ite_eq_right hc, mem_ofPred_eq, mem_inter_iff, hω, false_and,
        iff_false]
      exact not_le.mpr (WithTop.coe_lt_top t)
  rw [heq]; exact hS_τ.2 t

private lemma stoppedDiscountedReward_le_of_majorant (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {g u : ℝ → ℝ} (hg_nn : ∀ y, 0 ≤ g y) (hgu : ∀ y, g y ≤ u y)
    (hu_m : Measurable u) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {x : ℝ}
    (hg_int : Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P x))
    (hsup : ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ →
      stoppedDiscountedReward P X α u σ x ≤ u x) :
    stoppedDiscountedReward P X α g τ x ≤ u x := by
  have := hM.isProbabilityMeasure x
  let τN : ℕ → Ω → WithTop ℝ≥0 := fun N ↦ truncStopping X τ u N
  have hτN_stop (N : ℕ) : IsStoppingTime ℱ (τN N) :=
    hM.isStoppingTime_truncStopping hτ hu_m N
  have hstep (N : ℕ) :
      (∫ ω, {ω' | τ ω' ≠ ⊤ ∧ u (stoppedValue X τ ω') ≤ (N : ℝ)}.indicator
        (fun ω' ↦ expNegDiscount α (τ ω') * g (stoppedValue X τ ω')) ω ∂(P x)) ≤ u x := by
    let S : Set Ω := {ω' | τ ω' ≠ ⊤ ∧ u (stoppedValue X τ ω') ≤ (N : ℝ)}
    have hS_m : MeasurableSet S := hτ.measurableSpace_le S
      ((isStoppingTime_measurableSet_ne_top hτ).inter
        ((hu_m.comp (hM.measurable_stoppedValue hτ)) measurableSet_Iic))
    have h_u_eq (ω : Ω) :
        expNegDiscount α (τN N ω) * u (stoppedValue X (τN N) ω) =
          S.indicator (fun ω' ↦ expNegDiscount α (τ ω') * u (stoppedValue X τ ω')) ω := by
      classical
      by_cases hω : ω ∈ S
      · have hc : τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ) := hω
        have ht : τN N ω = τ ω := ite_eq_left hc
        have hs : stoppedValue X (τN N) ω = stoppedValue X τ ω := by
          dsimp only [stoppedValue]; rw [ht]
        rw [indicator_of_mem hω, ht, hs]
      · have hc : ¬ (τ ω ≠ ⊤ ∧ u (stoppedValue X τ ω) ≤ (N : ℝ)) := hω
        have ht : τN N ω = ⊤ := ite_eq_right hc
        rw [indicator_of_notMem hω, ht, expNegDiscount_top, zero_mul]
    have hu_N_int : Integrable
        (fun ω ↦ expNegDiscount α (τN N ω) * u (stoppedValue X (τN N) ω)) (P x) := by
      have hstop_m : Measurable (stoppedValue X τ) :=
        (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
      have hexp_m : Measurable (fun ω ↦ expNegDiscount α (τ ω)) :=
        ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
      have hm_ind : Measurable (S.indicator
          (fun ω' ↦ expNegDiscount α (τ ω') * u (stoppedValue X τ ω'))) :=
        (hexp_m.mul (hu_m.comp hstop_m)).indicator hS_m
      refine (Integrable.of_bound hm_ind.aestronglyMeasurable (N : ℝ)
        (ae_of_all _ fun ω ↦ ?_)).congr (ae_of_all _ fun ω ↦ (h_u_eq ω).symm)
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω]
        have hu_nn : 0 ≤ u (stoppedValue X τ ω) := (hg_nn _).trans (hgu _)
        rw [Real.norm_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) hu_nn)]
        calc
          expNegDiscount α (τ ω) * u (stoppedValue X τ ω)
            ≤ 1 * (N : ℝ) := mul_le_mul (expNegDiscount_le_one hα.le _) hω.2
                hu_nn zero_le_one
          _ = (N : ℝ) := one_mul _
      · rw [indicator_of_notMem hω, norm_zero]; exact Nat.cast_nonneg N
    have hg_N_int : Integrable (S.indicator
        (fun ω' ↦ expNegDiscount α (τ ω') * g (stoppedValue X τ ω'))) (P x) :=
      hg_int.indicator hS_m
    have hle_N : (∫ ω, S.indicator
        (fun ω' ↦ expNegDiscount α (τ ω') * g (stoppedValue X τ ω')) ω ∂(P x)) ≤
        stoppedDiscountedReward P X α u (τN N) x := by
      rw [stoppedDiscountedReward_def]
      refine integral_mono hg_N_int hu_N_int fun ω ↦ ?_
      rw [h_u_eq ω]
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω, indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left (hgu _) (expNegDiscount_nonneg α _)
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    exact hle_N.trans (hsup (τN N) (hτN_stop N))
  have hlim : Tendsto (fun N : ℕ ↦
      ∫ ω, {ω' | τ ω' ≠ ⊤ ∧ u (stoppedValue X τ ω') ≤ (N : ℝ)}.indicator
        (fun ω' ↦ expNegDiscount α (τ ω') * g (stoppedValue X τ ω')) ω ∂(P x))
      atTop (𝓝 (stoppedDiscountedReward P X α g τ x)) := by
    rw [stoppedDiscountedReward_def]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω))
      (fun N ↦ hg_int.aestronglyMeasurable.indicator (hτ.measurableSpace_le _
        ((isStoppingTime_measurableSet_ne_top hτ).inter
          ((hu_m.comp (hM.measurable_stoppedValue hτ))
          measurableSet_Iic))))
      hg_int
      (fun N ↦ ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ {ω' | τ ω' ≠ ⊤ ∧ u (stoppedValue X τ ω') ≤ (N : ℝ)}
        · rw [indicator_of_mem hω, Real.norm_of_nonneg
            (mul_nonneg (expNegDiscount_nonneg α _) (hg_nn _))]
        · rw [indicator_of_notMem hω, norm_zero]
          exact mul_nonneg (expNegDiscount_nonneg α _) (hg_nn _))
      (ae_of_all _ fun ω ↦ ?_)
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (u (stoppedValue X τ ω))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      have hm : ω ∈ {ω' | τ ω' ≠ ⊤ ∧ u (stoppedValue X τ ω') ≤ (N : ℝ)} :=
        ⟨htop, hN₀.trans (Nat.cast_le.mpr hN)⟩
      exact (indicator_of_mem hm
        (fun ω' ↦ expNegDiscount α (τ ω') * g (stoppedValue X τ ω'))).symm
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

/-- **Theorem 2.2 (repaired `(iv)`: `x ≤ xStar`)**:
for a standard Markov process without negative jumps, non-negative continuous reward `g`, Borel
`f`, auxiliary function `gTilde`, and threshold `xStar` satisfying `(i)`–`(v)` (with repaired
`(iv)`: `g x ≤ ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)` for `x ≤ xStar`), the hitting time
`τStar := hittingAfter X (Ici xStar) 0` is optimal and
`Vα x := ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)` is the value function of `Eq. (1)`,
characterized as the least α-excessive majorant of `g` (satisfying the stopping-time
supermartingale inequality). -/
theorem optimalStopping_of_greenKernel_threshold (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α)
    {g f gTilde : ℝ → ℝ} {xStar : ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_meas : Measurable f) (hf_int : ∀ x, Integrable f (greenMeasure P X α x))
    (hi : ∀ x, gTilde x = ∫ y, f y ∂(greenMeasure P X α x))
    (hii : gTilde xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar))
    (hiii : ∀ x ≥ xStar, 0 ≤ f x)
    (hiv : ∀ x ≤ xStar, g x ≤ ∫ y in Ici xStar, f y ∂(greenMeasure P X α x))
    (hv : ∀ x ≥ xStar, g x = gTilde x) :
    let τStar := hittingAfter X (Ici xStar) 0
    let Vα := fun x ↦ ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)
    IsStoppingTime ℱ τStar ∧
      (∀ x, BddAbove (stoppedDiscountedRewardSet ℱ P X α g x)) ∧
      (∀ x (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
        Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P x)) ∧
      (∀ x, optimalStoppingValue ℱ P X α g x = Vα x ∧
        stoppedDiscountedReward P X α g τStar x = Vα x) ∧
      IsAlphaExcessive ℱ P X α Vα ∧
      (∀ x, g x ≤ Vα x) ∧
      (∀ u : ℝ → ℝ, Measurable u → (∀ x, g x ≤ u x) →
        (∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ x,
          stoppedDiscountedReward P X α u τ x ≤ u x) →
        ∀ x, Vα x ≤ u x) := by
  intro τStar Vα
  let hPos : ℝ → ℝ := (Ici xStar).indicator f
  have hhPos_m : Measurable hPos := hf_meas.indicator measurableSet_Ici
  have hhPos_nn (y : ℝ) : 0 ≤ hPos y := by
    dsimp only [hPos]
    by_cases hy : y ∈ Ici xStar
    · rw [indicator_of_mem hy]; exact hiii y hy
    · rw [indicator_of_notMem hy]
  have hhPos_int (y : ℝ) : Integrable hPos (greenMeasure P X α y) :=
    (hf_int y).indicator measurableSet_Ici
  have hV_eq (y : ℝ) : Vα y = ∫ z, hPos z ∂(greenMeasure P X α y) :=
    (integral_indicator measurableSet_Ici).symm
  have hV_exc : IsAlphaExcessive ℱ P X α Vα := by
    have h1 := hM.isAlphaExcessive_greenPotential hα hhPos_m hhPos_nn hhPos_int
    simpa only [← hV_eq] using h1
  have hV_super (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
      stoppedDiscountedReward P X α Vα τ x ≤ Vα x := by
    have h1 := hM.stoppedDiscountedReward_greenPotential_le hα hhPos_m hhPos_nn hhPos_int hτ x
    simpa only [stoppedDiscountedReward_def, ← hV_eq] using h1
  have hV_int (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
      Integrable (fun ω ↦ expNegDiscount α (τ ω) * Vα (stoppedValue X τ ω)) (P x) := by
    have h1 := hM.integrable_stopped_greenPotential hα hhPos_m hhPos_nn hhPos_int hτ x
    simpa only [← hV_eq] using h1
  have hV_eq_g (x : ℝ) (hx : xStar ≤ x) : g x = Vα x := by
    rw [hv x hx]
    exact hM.eq_setIntegral_Ici_greenMeasure_of_le hJ hα hf_int hi hii hx
  have hg_le_V (x : ℝ) : g x ≤ Vα x := by
    rcases le_or_gt x xStar with hx | hx
    · exact hiv x hx
    · exact (hV_eq_g x hx.le).le
  have hg_int (x : ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
      Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P x) :=
    hM.integrable_stoppedDiscountedReward_of_le hg_cont.measurable hg_nonneg hg_le_V hV_int hτ x
  have h_upper (x : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
      stoppedDiscountedReward P X α g τ x ≤ Vα x := by
    have hle : stoppedDiscountedReward P X α g τ x ≤ stoppedDiscountedReward P X α Vα τ x := by
      rw [stoppedDiscountedReward_def, stoppedDiscountedReward_def]
      refine integral_mono (hg_int x τ hτ) (hV_int τ hτ x) fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_left (hg_le_V _) (expNegDiscount_nonneg α _)
    exact hle.trans (hV_super τ hτ x)
  have h_bdd (x : ℝ) : BddAbove (stoppedDiscountedRewardSet ℱ P X α g x) := by
    rw [stoppedDiscountedRewardSet_def]
    exact ⟨Vα x, fun r ⟨τ, hτ, hr⟩ ↦ hr ▸ h_upper x hτ⟩
  have hτ_stop : IsStoppingTime ℱ τStar := hM.isStoppingTime_hittingAfter measurableSet_Ici 0
  have hV_attained (x : ℝ) :
      stoppedDiscountedReward P X α g τStar x = Vα x := by
    have h_ion : ∀ y : ℝ, IntegrableOn f (Ici xStar) (greenMeasure P X α y) := fun y ↦
      (hf_int y).integrableOn
    have h_lem34 := hM.setIntegral_greenMeasure_eq_integral_hittingAfter hα hf_meas
      measurableSet_Ici h_ion x
    have heq_integrand (ω : Ω) :
        expNegDiscount α (τStar ω) * g (stoppedValue X τStar ω) =
          expNegDiscount α (τStar ω) * Vα (stoppedValue X τStar ω) := by
      by_cases hfin : τStar ω = ⊤
      · simp [hfin]
      · have hge : xStar ≤ stoppedValue X τStar ω :=
          le_stoppedValue_hittingAfter_Ici_of_isRightContinuous (hM.isRightContinuous_path ω) hfin
        rw [hV_eq_g _ hge]
    rw [stoppedDiscountedReward_def]
    simp_rw [heq_integrand]
    exact h_lem34.symm
  have h_opt (x : ℝ) :
      optimalStoppingValue ℱ P X α g x = Vα x ∧
        stoppedDiscountedReward P X α g τStar x = Vα x := by
    refine ⟨le_antisymm ?_ ?_, hV_attained x⟩
    · rw [optimalStoppingValue_def]
      refine csSup_le (stoppedDiscountedRewardSet_nonempty ℱ P X α g x) ?_
      rw [stoppedDiscountedRewardSet_def]
      rintro r ⟨τ, hτ, rfl⟩; exact h_upper x hτ
    · rw [← hV_attained x, optimalStoppingValue_def]
      exact stoppedDiscountedReward_le_optimalStoppingValue (h_bdd x) hτ_stop
  have h_least (u : ℝ → ℝ) (hu_m : Measurable u) (hgu : ∀ x, g x ≤ u x)
      (hsup : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ x,
        stoppedDiscountedReward P X α u τ x ≤ u x) (x : ℝ) :
      Vα x ≤ u x := by
    rw [← hV_attained x]
    exact hM.stoppedDiscountedReward_le_of_majorant hα hg_nonneg hgu hu_m hτ_stop
      (hg_int x τStar hτ_stop) (fun σ hσ ↦ hsup σ hσ x)
  exact ⟨hτ_stop, h_bdd, hg_int, h_opt, hV_exc, hg_le_V, h_least⟩

/-! ### 2. Counterexample to Literal Printed Theorem 2.2(iv) (line 502) -/

/-- **Counterexample to literal printed Theorem 2.2(iv) (line 502)**:
for ANY standard Markov process `(ℱ, P, X)` (in particular, any standard Markov process without
negative jumps) and `α > 0`, taking `g x := min (max (-x) 0) 1`, `gTilde := 0`, `f := 0`, and
`xStar := 0` satisfies all hypotheses of Theorem 2.2 with the literal printed item `(iv)`
(`∀ x ≥ xStar, ...`), yet
`optimalStoppingValue ℱ P X α g (-1) = 1 ≠ 0 = ∫ y in Ici xStar, f y ∂(greenMeasure P X α (-1))`. -/
theorem counterexample_literal_huntVerif_iv (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) :
    let g : ℝ → ℝ := fun x ↦ min (max (-x) 0) 1
    let gTilde : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 0
    let xStar : ℝ := 0
    Continuous g ∧
      (∀ x, 0 ≤ g x) ∧
      Measurable f ∧
      (∀ x, Integrable f (greenMeasure P X α x)) ∧
      (∀ x, gTilde x = ∫ y, f y ∂(greenMeasure P X α x)) ∧
      (gTilde xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar)) ∧
      (∀ x ≥ xStar, 0 ≤ f x) ∧
      (∀ x ≥ xStar, g x ≤ ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)) ∧
      (∀ x ≥ xStar, g x = gTilde x) ∧
      BddAbove (stoppedDiscountedRewardSet ℱ P X α g (-1)) ∧
      optimalStoppingValue ℱ P X α g (-1) = 1 ∧
      (∫ y in Ici xStar, f y ∂(greenMeasure P X α (-1))) = 0 ∧
      optimalStoppingValue ℱ P X α g (-1) ≠
        ∫ y in Ici xStar, f y ∂(greenMeasure P X α (-1)) := by
  intro g gTilde f xStar
  have hg_cont : Continuous g :=
    ((continuous_id.neg).max continuous_const).min continuous_const
  have hg_nn (x : ℝ) : 0 ≤ g x := le_min (le_max_right _ _) zero_le_one
  have hg_le1 (x : ℝ) : g x ≤ 1 := min_le_right _ _
  have hg_ge0 {x : ℝ} (hx : x ≥ xStar) : g x = 0 := by
    have hnx : -x ≤ 0 := by dsimp only [xStar] at hx; linarith
    simp [g, max_eq_right hnx]
  have hg_neg1 : g (-1) = 1 := by norm_num [g]
  have h_reward_le_one {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
      stoppedDiscountedReward P X α g τ (-1) ≤ 1 := by
    have := hM.isProbabilityMeasure (-1)
    have hstop_m : Measurable (stoppedValue X τ) :=
      (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hexp_m : Measurable (fun ω ↦ expNegDiscount α (τ ω)) :=
      ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
    have hint : Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P (-1)) :=
      Integrable.of_bound (hexp_m.mul (hg_cont.measurable.comp hstop_m)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) (hg_nn _))]
          calc
            expNegDiscount α (τ ω) * g (stoppedValue X τ ω)
              ≤ 1 * 1 := mul_le_mul (expNegDiscount_le_one hα.le _) (hg_le1 _)
                  (hg_nn _) zero_le_one
            _ = 1 := one_mul 1)
    have h1 : (∫ _, (1 : ℝ) ∂(P (-1))) = 1 := by
      rw [integral_const, probReal_univ, one_smul]
    rw [stoppedDiscountedReward_def]
    refine (integral_mono hint (integrable_const 1) fun ω ↦ ?_).trans_eq h1
    calc
      expNegDiscount α (τ ω) * g (stoppedValue X τ ω)
        ≤ 1 * 1 := mul_le_mul (expNegDiscount_le_one hα.le _) (hg_le1 _) (hg_nn _) zero_le_one
      _ = 1 := one_mul 1
  have hbdd : BddAbove (stoppedDiscountedRewardSet ℱ P X α g (-1)) := by
    rw [stoppedDiscountedRewardSet_def]
    exact ⟨1, fun r ⟨τ, hτ, hr⟩ ↦ hr ▸ h_reward_le_one hτ⟩
  have hval : optimalStoppingValue ℱ P X α g (-1) = 1 := by
    rw [optimalStoppingValue_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (stoppedDiscountedRewardSet_nonempty ℱ P X α g (-1)) ?_
      rw [stoppedDiscountedRewardSet_def]
      rintro r ⟨τ, hτ, rfl⟩; exact h_reward_le_one hτ
    · have hτ0 : IsStoppingTime ℱ (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) := isStoppingTime_const ℱ 0
      have h0 := stoppedDiscountedReward_le_optimalStoppingValue hbdd hτ0
      rwa [hM.stoppedDiscountedReward_zero α g (-1), hg_neg1] at h0
  have hint0 : (∫ y in Ici xStar, f y ∂(greenMeasure P X α (-1))) = 0 := by simp [f]
  refine ⟨hg_cont, hg_nn, measurable_const, fun _ ↦ integrable_zero _ _ _,
    fun _ ↦ by simp [gTilde, f], by simp [gTilde, f], fun _ _ ↦ le_rfl,
    fun x hx ↦ by simp [hg_ge0 hx, f], fun x hx ↦ by simp [hg_ge0 hx, gTilde],
    hbdd, hval, hint0, ?_⟩
  rw [hval, hint0]; exact one_ne_zero

/-! ### 3. Corollary 2.3 (lines 524–545) -/

/-- **Corollary 2.3 (killed extended domain `𝒟_α` form)**:
if `g` is non-negative, continuous, and belongs to `InKilledExtendedDomain ℱ P X α g Aαg` (`𝒟_α`)
satisfying `(i)` `lim_{t → ∞} E_x[e^{-α t} g(X_t)] = 0` and
`(ii)` `∫_0^∞ e^{-α s} E_x[|Aαg(X_s)|] ds < ∞`, and `xStar` solves
`g(xStar) = ∫_{xStar}^∞ (-Aαg)(y) G_α(xStar, dy)` with `-Aαg ≥ 0` on `[xStar, ∞)` and
`Vα(x) ≥ g(x)` for `x ≤ xStar`, then `τStar = hittingAfter X (Ici xStar) 0` and
`Vα(x) = ∫_{xStar}^∞ (-Aαg)(y) G_α(x, dy)` solve `Eq. (1)`. -/
theorem optimalStopping_of_killedExtendedDomain (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α)
    {g Aαg : ℝ → ℝ} {xStar : ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hdom : InKilledExtendedDomain ℱ P X α g Aαg)
    (htend : ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (-α * (t : ℝ)) * g (X t ω) ∂(P x))
      atTop (𝓝 0))
    (hint : ∀ x : ℝ, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω, ENNReal.ofReal |Aαg (X s ω)| ∂(P x)) ∂TauCeti.nnvolume < ⊤)
    (hroot : g xStar = ∫ y in Ici xStar, (-Aαg y) ∂(greenMeasure P X α xStar))
    (hpos : ∀ y ≥ xStar, 0 ≤ -Aαg y)
    (hdom_le : ∀ x ≤ xStar, g x ≤ ∫ y in Ici xStar, (-Aαg y) ∂(greenMeasure P X α x)) :
    let τStar := hittingAfter X (Ici xStar) 0
    let Vα := fun x ↦ ∫ y in Ici xStar, (-Aαg y) ∂(greenMeasure P X α x)
    IsStoppingTime ℱ τStar ∧
      (∀ y, BddAbove (stoppedDiscountedRewardSet ℱ P X α g y)) ∧
      (∀ y (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
        Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P y)) ∧
      (∀ y, optimalStoppingValue ℱ P X α g y = Vα y ∧
        stoppedDiscountedReward P X α g τStar y = Vα y) ∧
      IsAlphaExcessive ℱ P X α Vα ∧ (∀ y, g y ≤ Vα y) ∧
      (∀ u : ℝ → ℝ, Measurable u → (∀ y, g y ≤ u y) →
        (∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ y,
          stoppedDiscountedReward P X α u τ y ≤ u y) → ∀ y, Vα y ≤ u y) := by
  have hinv := fun x ↦ hM.eq_integral_neg_killedGenerator_greenMeasure hα hdom htend hint x
  exact hM.optimalStopping_of_greenKernel_threshold hJ hα hg_cont hg_nonneg
    hdom.measurable_Aαf.neg (fun x ↦ (hinv x).1) (fun x ↦ (hinv x).2.1)
    hroot hpos hdom_le (fun _ _ ↦ rfl)

/-- **Corollary 2.3 (unkilled extended domain `𝒟` form)**:
specialization to `InExtendedDomain ℱ P X g Ag` (`𝒟 ⊆ 𝒟_α` with `-A_α g = α g - Ag`, matching
`(\alpha - A)g` on lines 526, 535–540). -/
theorem optimalStopping_of_extendedDomain (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α)
    {g Ag : ℝ → ℝ} {xStar : ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hdom : InExtendedDomain ℱ P X g Ag)
    (hloc : ∀ (x : ℝ) (t : ℝ≥0),
      ∫⁻ s in Iic t,
        (∫⁻ ω, ENNReal.ofReal (|g (X s ω)| + |Ag (X s ω)|) ∂(P x)) ∂TauCeti.nnvolume < ⊤)
    (htend : ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Real.exp (-α * (t : ℝ)) * g (X t ω) ∂(P x))
      atTop (𝓝 0))
    (hint : ∀ x : ℝ, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω, ENNReal.ofReal |α * g (X s ω) - Ag (X s ω)| ∂(P x)) ∂TauCeti.nnvolume < ⊤)
    (hroot : g xStar = ∫ y in Ici xStar, (α * g y - Ag y) ∂(greenMeasure P X α xStar))
    (hpos : ∀ y ≥ xStar, 0 ≤ α * g y - Ag y)
    (hdom_le : ∀ x ≤ xStar, g x ≤ ∫ y in Ici xStar, (α * g y - Ag y) ∂(greenMeasure P X α x)) :
    let τStar := hittingAfter X (Ici xStar) 0
    let Vα := fun x ↦ ∫ y in Ici xStar, (α * g y - Ag y) ∂(greenMeasure P X α x)
    IsStoppingTime ℱ τStar ∧
      (∀ z, BddAbove (stoppedDiscountedRewardSet ℱ P X α g z)) ∧
      (∀ z (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ →
        Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P z)) ∧
      (∀ z, optimalStoppingValue ℱ P X α g z = Vα z ∧
        stoppedDiscountedReward P X α g τStar z = Vα z) ∧
      IsAlphaExcessive ℱ P X α Vα ∧ (∀ z, g z ≤ Vα z) ∧
      (∀ u : ℝ → ℝ, Measurable u → (∀ z, g z ≤ u z) →
        (∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ z,
          stoppedDiscountedReward P X α u τ z ≤ u z) → ∀ z, Vα z ≤ u z) := by
  have hkilled : InKilledExtendedDomain ℱ P X α g (fun y ↦ Ag y - α * g y) :=
    hM.inKilledExtendedDomain_of_inExtendedDomain α hdom hloc
  have hneg : (fun y ↦ -(Ag y - α * g y)) = fun y ↦ α * g y - Ag y := by ext y; ring
  have hint' : ∀ x : ℝ, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω, ENNReal.ofReal |Ag (X s ω) - α * g (X s ω)| ∂(P x)) ∂TauCeti.nnvolume < ⊤ := by
    intro x; simpa only [abs_sub_comm] using hint x
  have hres := hM.optimalStopping_of_killedExtendedDomain hJ hα hg_cont hg_nonneg hkilled
    htend hint' (by simpa only [hneg] using hroot)
    (fun y hy ↦ by linarith [hpos y hy])
    (fun x hx ↦ by simpa only [hneg] using hdom_le x hx)
  simpa only [hneg] using hres

end IsStandardMarkovProcess

end Papers.arxiv_2411_08796
