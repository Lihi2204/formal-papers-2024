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

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Dynkin

/-!
# Discounted Optimal Stopping Problem and α-Excessive Functions

This module formalizes the discounted optimal stopping setup (`Eq. (1)`, lines 180–183) and
α-excessive functions and Green potentials (lines 250–266) of Fabián Crocce and Ernesto Mordecki,
*"Optimal stopping for Markov processes with positive jumps"* (`arXiv:2411.08796v1`):

* `Papers.«arxiv-2411.08796».stoppedDiscountedReward`,
  `Papers.«arxiv-2411.08796».stoppedDiscountedRewardENNReal`,
  `Papers.«arxiv-2411.08796».stoppedDiscountedRewardSet`, and
  `Papers.«arxiv-2411.08796».optimalStoppingValue` (`Eq. (1)`, lines 180–183).
* `Papers.«arxiv-2411.08796».IsAlphaExcessive` (lines 250–266),
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.stoppedDiscountedReward_greenPotential_le`,
  and `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.isAlphaExcessive_greenPotential`:
  α-excessiveness and the stopping-time supermartingale inequality for nonnegative Green
  potentials via `dynkin_formula_resolvent`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, lines
  180–183, 250–266).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

/-! ### 1. Discounted optimal stopping problem and α-excessive functions -/

section OptimalStoppingAndExcessive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Discounted stopped reward `E_x[e^{-α τ} g(X_τ)]` for a stopping time `τ : Ω → WithTop ℝ≥0`
(`expNegDiscount α ⊤ = 0`, matching `e^{-α ∞} g(X_∞) = 0` in `Eq. (1)`). Note: for
nonnegative measurable `u : ℝ → ℝ` that is not `P x`-integrable at `τ`, the Bochner integral
defaults to `0`, whereas the extended `ℝ≥0∞` expectation `stoppedDiscountedRewardENNReal` is `∞`. -/
noncomputable def stoppedDiscountedReward (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (g : ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) (x : ℝ) : ℝ :=
  ∫ ω, expNegDiscount α (τ ω) * g (stoppedValue X τ ω) ∂(P x)

/-- Extended nonnegative (`ℝ≥0∞`) discounted stopped reward `E_x[e^{-α τ} g(X_τ)]`, equal to `⊤`
when the nonnegative stopped reward has infinite expectation. -/
noncomputable def stoppedDiscountedRewardENNReal (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (g : ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) ∂(P x)

theorem stoppedDiscountedReward_def (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ)
    (τ : Ω → WithTop ℝ≥0) (x : ℝ) :
    stoppedDiscountedReward P X α g τ x =
      ∫ ω, expNegDiscount α (τ ω) * g (stoppedValue X τ ω) ∂(P x) := by
  rw [stoppedDiscountedReward]

theorem stoppedDiscountedRewardENNReal_def (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (g : ℝ → ℝ) (τ : Ω → WithTop ℝ≥0) (x : ℝ) :
    stoppedDiscountedRewardENNReal P X α g τ x =
      ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) ∂(P x) := by
  rw [stoppedDiscountedRewardENNReal]

theorem stoppedDiscountedReward_le_of_ennreal {P : ℝ → Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (α : ℝ) {g u : ℝ → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hgu : ∀ y, g y ≤ u y)
    (τ : Ω → WithTop ℝ≥0) (x : ℝ)
    (hint_g : Integrable (fun ω ↦ expNegDiscount α (τ ω) * g (stoppedValue X τ ω)) (P x))
    (h_enn : stoppedDiscountedRewardENNReal P X α u τ x ≤ ENNReal.ofReal (u x))
    (hu_nn : 0 ≤ u x) :
    stoppedDiscountedReward P X α g τ x ≤ u x := by
  have hle_enn : stoppedDiscountedRewardENNReal P X α g τ x ≤
      stoppedDiscountedRewardENNReal P X α u τ x :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hgu _) (expNegDiscount_nonneg α _))
  have hg_enn : ENNReal.ofReal (stoppedDiscountedReward P X α g τ x) =
      stoppedDiscountedRewardENNReal P X α g τ x :=
    ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_of_all _ fun ω ↦ mul_nonneg (expNegDiscount_nonneg α _) (hg_nn _))
  rw [← hg_enn] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff hu_nn).mp (hle_enn.trans h_enn)

@[simp] theorem stoppedDiscountedReward_zero (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    stoppedDiscountedReward P X α g (fun _ ↦ 0) x = ∫ ω, g (X 0 ω) ∂(P x) := by
  rw [stoppedDiscountedReward_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hstop : stoppedValue X (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) ω = X 0 ω := rfl
  rw [expNegDiscount_zero, one_mul, hstop]

@[simp] theorem stoppedDiscountedReward_top (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    stoppedDiscountedReward P X α g (fun _ ↦ ⊤) x = 0 := by
  simp [stoppedDiscountedReward_def]

theorem IsStandardMarkovProcess.stoppedDiscountedReward_zero {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hM : IsStandardMarkovProcess ℱ P X) (α : ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    stoppedDiscountedReward P X α g (fun _ ↦ 0) x = g x := by
  have := hM.isProbabilityMeasure x
  rw [Papers.arxiv_2411_08796.stoppedDiscountedReward_zero]
  have hae : (fun ω ↦ g (X 0 ω)) =ᵐ[P x] fun _ ↦ g x :=
    (hM.init_ae x).mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Achievable discounted expected rewards `{E_x[e^{-α τ} g(X_τ)] : τ stopping time}`
(`Eq. (1)`). -/
def stoppedDiscountedRewardSet (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {r : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
    r = stoppedDiscountedReward P X α g τ x}

theorem stoppedDiscountedRewardSet_def (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    stoppedDiscountedRewardSet ℱ P X α g x =
      {r : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        r = stoppedDiscountedReward P X α g τ x} := by
  rw [stoppedDiscountedRewardSet]

@[grind =] theorem mem_stoppedDiscountedRewardSet_iff {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {g : ℝ → ℝ} {x r : ℝ} :
    r ∈ stoppedDiscountedRewardSet ℱ P X α g x ↔
      ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        r = stoppedDiscountedReward P X α g τ x := Iff.rfl

theorem stoppedDiscountedRewardSet_nonempty (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    (stoppedDiscountedRewardSet ℱ P X α g x).Nonempty :=
  ⟨stoppedDiscountedReward P X α g (fun _ ↦ 0) x, fun _ ↦ 0, isStoppingTime_const ℱ 0, rfl⟩

theorem stoppedDiscountedReward_le_optimalStoppingValue {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hbdd : BddAbove (stoppedDiscountedRewardSet ℱ P X α g x))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedDiscountedReward P X α g τ x ≤
      sSup (stoppedDiscountedRewardSet ℱ P X α g x) :=
  le_csSup hbdd ⟨τ, hτ, rfl⟩

/-- Value function `V_α(x) = sup_τ E_x[e^{-α τ} g(X_τ)]` of the discounted optimal stopping
problem (`Eq. (1)`, lines 180–183). -/
noncomputable def optimalStoppingValue (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (stoppedDiscountedRewardSet ℱ P X α g x)

theorem optimalStoppingValue_def (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    optimalStoppingValue ℱ P X α g x = sSup (stoppedDiscountedRewardSet ℱ P X α g x) := by
  rw [optimalStoppingValue]

/-- **α-excessive function** (lines 250–266): Borel measurable `u ≥ 0` with `P x`-integrable
`u (X t ·)`, `e^{-α t} E_x[u(X_t)] ≤ u(x)` for all `t ≥ 0, x ∈ ℝ`, and
`e^{-α t} E_x[u(X_t)] → u(x)` as `t ↓ 0`. -/
def IsAlphaExcessive (_ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (α : ℝ) (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ (∀ x : ℝ, 0 ≤ u x) ∧
    (∀ (t : ℝ≥0) (x : ℝ), Integrable (fun ω ↦ u (X t ω)) (P x)) ∧
    (∀ (t : ℝ≥0) (x : ℝ), Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)) ≤ u x) ∧
    ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)))
      (𝓝[>] 0) (𝓝 (u x))

theorem isAlphaExcessive_def (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (α : ℝ) (u : ℝ → ℝ) :
    IsAlphaExcessive ℱ P X α u ↔
      Measurable u ∧ (∀ x : ℝ, 0 ≤ u x) ∧
      (∀ (t : ℝ≥0) (x : ℝ), Integrable (fun ω ↦ u (X t ω)) (P x)) ∧
      (∀ (t : ℝ≥0) (x : ℝ), Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)) ≤ u x) ∧
      ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)))
        (𝓝[>] 0) (𝓝 (u x)) := Iff.rfl

@[grind =] theorem isAlphaExcessive_iff {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {α : ℝ} {u : ℝ → ℝ} :
    IsAlphaExcessive ℱ P X α u ↔
      Measurable u ∧ (∀ x : ℝ, 0 ≤ u x) ∧
      (∀ (t : ℝ≥0) (x : ℝ), Integrable (fun ω ↦ u (X t ω)) (P x)) ∧
      (∀ (t : ℝ≥0) (x : ℝ), Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)) ≤ u x) ∧
      ∀ x : ℝ, Tendsto (fun t : ℝ≥0 ↦ Real.exp (-α * (t : ℝ)) * (∫ ω, u (X t ω) ∂(P x)))
        (𝓝[>] 0) (𝓝 (u x)) := Iff.rfl

namespace IsStandardMarkovProcess

variable {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- Stopping-time supermartingale inequality for any nonnegative α-potential
`u x = ∫ y, h y ∂(greenMeasure P X α x)` (`h ≥ 0`): via `dynkin_formula_resolvent`,
`E_x[e^{-α τ} u(X_τ)] ≤ u(x)` for every stopping time `τ`. -/
theorem stoppedDiscountedReward_greenPotential_le (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ} (hh : Measurable h) (hh_nn : ∀ y : ℝ, 0 ≤ h y)
    (hint : ∀ x : ℝ, Integrable h (greenMeasure P X α x))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
    let u : ℝ → ℝ := fun y ↦ ∫ z, h z ∂(greenMeasure P X α y)
    stoppedDiscountedReward P X α u τ x ≤ u x := by
  intro u
  have hdyn := hM.dynkin_formula_resolvent hα hh hint hτ x
  have hpre_nn : 0 ≤ ∫ ω, (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
      (fun s ↦ Real.exp (-α * (s : ℝ)) * h (X s ω)) t ∂TauCeti.nnvolume) ∂(P x) :=
    integral_nonneg fun ω ↦ integral_nonneg fun t ↦
      indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hh_nn _)) t
  dsimp only [stoppedDiscountedReward]
  dsimp only at hdyn
  linarith

/-- Any nonnegative α-potential `u x = ∫ y, h y ∂(greenMeasure P X α x)` (`h ≥ 0`) is
α-excessive (`IsAlphaExcessive ℱ P X α u`). -/
theorem isAlphaExcessive_greenPotential (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {h : ℝ → ℝ} (hh : Measurable h) (hh_nn : ∀ y : ℝ, 0 ≤ h y)
    (hint : ∀ x : ℝ, Integrable h (greenMeasure P X α x)) :
    IsAlphaExcessive ℱ P X α (fun x ↦ ∫ y, h y ∂(greenMeasure P X α x)) := by
  let u : ℝ → ℝ := fun x ↦ ∫ y, h y ∂(greenMeasure P X α x)
  have hu_int (t : ℝ≥0) (x : ℝ) : Integrable (fun ω ↦ u (X t ω)) (P x) := by
    have := hM.isProbabilityMeasure x
    have hu_m : Measurable u := hM.measurable_integral_greenMeasure hα hh
    have hu_nn (y : ℝ) : 0 ≤ u y := integral_nonneg hh_nn
    have hsplit := hM.lintegral_greenMeasure_eq_preTau_add_postTau α (isStoppingTime_const ℱ t)
      (ENNReal.measurable_ofReal.comp hh) x
    have hl_fin : (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α x)) < ⊤ := by
      have hi := (hint x).2
      rw [hasFiniteIntegral_iff_eNorm] at hi
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn _)] using hi
    have hpost_fin : (∫⁻ ω, ENNReal.ofReal (Real.exp (-α * (t : ℝ))) *
        (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α (X t ω))) ∂(P x)) < ⊤ := by
      have hsub := (le_add_left le_rfl |>.trans_eq hsplit.symm).trans_lt hl_fin
      simpa only [expNegDiscount_coe, stoppedValue_const, Function.comp_apply] using hsub
    have h_mul_int : Integrable (fun ω ↦ Real.exp (-α * (t : ℝ)) * u (X t ω)) (P x) := by
      refine ⟨(measurable_const.mul (hu_m.comp (hM.measurable_eval t))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hpost_fin
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn _)),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hgu : u (X t ω) =
          (∫⁻ z, ENNReal.ofReal (h z) ∂(greenMeasure P X α (X t ω))).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh_nn) hh.aestronglyMeasurable
      rw [hgu]; exact ENNReal.ofReal_toReal_le
    have h_eq : (fun ω ↦ Real.exp (α * (t : ℝ)) * (Real.exp (-α * (t : ℝ)) * u (X t ω))) =
        fun ω ↦ u (X t ω) := by
      ext ω; rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    exact h_eq ▸ h_mul_int.const_mul (Real.exp (α * (t : ℝ)))
  refine ⟨hM.measurable_integral_greenMeasure hα hh, fun x ↦ integral_nonneg hh_nn,
    hu_int, fun t x ↦ ?_, fun x ↦ ?_⟩
  · have hτ : IsStoppingTime ℱ (fun _ : Ω ↦ (t : WithTop ℝ≥0)) := isStoppingTime_const ℱ t
    have hle := hM.stoppedDiscountedReward_greenPotential_le hα hh hh_nn hint hτ x
    simpa only [stoppedDiscountedReward_def, expNegDiscount_coe, stoppedValue_const,
      integral_const_mul] using hle
  · have := hM.isProbabilityMeasure x
    let g_e : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
    have hg_e : Measurable g_e := ENNReal.measurable_ofReal.comp hh
    have hsplit (t : ℝ≥0) :
        u x = (∫ ω, (∫ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r ω)) s ∂TauCeti.nnvolume) ∂(P x)) +
          Real.exp (-α * (t : ℝ)) * ∫ ω, u (X t ω) ∂(P x) := by
      have hdyn := hM.dynkin_formula_resolvent hα hh hint (isStoppingTime_const ℱ t) x
      simpa only [WithTop.coe_lt_coe, expNegDiscount_coe, stoppedValue_const,
        integral_const_mul] using hdyn
    have hpre_bound (t : ℝ≥0) :
        ∫ ω, (∫ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r ω)) s ∂TauCeti.nnvolume) ∂(P x) =
        u x - Real.exp (-α * (t : ℝ)) * ∫ ω, u (X t ω) ∂(P x) := by
      linarith [hsplit t]
    have hl_fin : (∫⁻ y, g_e y ∂(greenMeasure P X α x)) < ⊤ := by
      have hi := (hint x).2
      rw [hasFiniteIntegral_iff_eNorm] at hi
      simpa only [g_e, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn _)] using hi
    let H : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ))) * g_e (X p.1 p.2)
    have hH_m : Measurable H :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const (y := -α)).mul NNReal.continuous_coe)).measurable).comp measurable_fst
        |>.mul (hg_e.comp hM.measurable_uncurry)
    have h_int_H : (∫⁻ ω, (∫⁻ s : ℝ≥0, H (s, ω) ∂TauCeti.nnvolume) ∂(P x)) < ⊤ := by
      have hsw := lintegral_lintegral_swap (f := fun (s : ℝ≥0) (ω : Ω) ↦ H (s, ω))
        (μ := TauCeti.nnvolume) (ν := P x) hH_m.aemeasurable
      have h_eq : (∫⁻ s : ℝ≥0, ∫⁻ ω, H (s, ω) ∂(P x) ∂TauCeti.nnvolume) =
          ∫⁻ y, g_e y ∂(greenMeasure P X α x) := by
        rw [hM.lintegral_greenMeasure α x hg_e]
        refine lintegral_congr fun s ↦ ?_
        exact lintegral_const_mul (ENNReal.ofReal (Real.exp (-α * (s : ℝ))))
          (hg_e.comp (hM.measurable_eval s))
      rw [← hsw, h_eq]; exact hl_fin
    have h_pre_toReal (t : ℝ≥0) :
        (∫ ω, (∫ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r ω)) s ∂TauCeti.nnvolume) ∂(P x)) =
        (∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)).toReal := by
      have hpre_fin : (∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)) < ⊤ := by
        refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono fun r ↦ ?_) h_int_H
        exact indicator_le_self _ _ _
      have hlt_t : MeasurableSet {p : ℝ≥0 × Ω | p.1 < t} :=
        measurableSet_lt measurable_fst measurable_const
      have hm_lt (ω : Ω) : {r : ℝ≥0 | r < t}.indicator (fun r ↦ H (r, ω)) =
          fun r ↦ {p : ℝ≥0 × Ω | p.1 < t}.indicator H (r, ω) := by
        ext r; by_cases hr : r < t
        · have hm : (r, ω) ∈ {p : ℝ≥0 × Ω | p.1 < t} := hr
          rw [indicator_of_mem hr, indicator_of_mem hm]
        · have hm : (r, ω) ∉ {p : ℝ≥0 × Ω | p.1 < t} := hr
          rw [indicator_of_notMem hr, indicator_of_notMem hm]
      have hm_pre : Measurable (fun ω ↦ ∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) := by
        simp_rw [hm_lt]
        exact (hH_m.indicator hlt_t).lintegral_prod_left'
      have hpre_ae : ∀ᵐ ω ∂(P x), (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) < ⊤ :=
        ae_lt_top hm_pre hpre_fin.ne
      have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦
          {r : ℝ≥0 | r < t}.indicator (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r p.2)) p.1)
          (TauCeti.nnvolume.prod (P x)) := by
        have hm_p : Measurable (fun p : ℝ≥0 × Ω ↦
            {r : ℝ≥0 | r < t}.indicator (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r p.2)) p.1) :=
          (((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
            NNReal.continuous_coe)).measurable.comp measurable_fst).mul
            (hh.comp hM.measurable_uncurry)).indicator
              (measurableSet_lt measurable_fst measurable_const)
        refine ⟨hm_p.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm
          (fun p : ℝ≥0 × Ω ↦ ‖{r : ℝ≥0 | r < t}.indicator
            (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r p.2)) p.1‖ₑ)
          hm_p.eNorm.aemeasurable]
        refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono fun r ↦ ?_) hpre_fin
        by_cases hr : r < t
        · rw [indicator_of_mem hr, indicator_of_mem hr, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hh_nn _)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · rw [indicator_of_notMem hr, indicator_of_notMem hr, eNorm_zero]
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ integral_nonneg fun s ↦
          indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hh_nn _)) s)
          hprod_int.integral_prod_right.aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (hpre_ae.mono fun ω hω ↦ ?_)
      have h_slice : Integrable (fun s : ℝ≥0 ↦ {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r ω)) s) TauCeti.nnvolume := by
        refine ⟨(((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
            NNReal.continuous_coe)).measurable.mul (hh.comp (hM.measurable_uncurry.comp
            (measurable_id.prodMk measurable_const)))).indicator
              measurableSet_Iio).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (lintegral_mono fun r ↦ ?_) hω
        by_cases hr : r < t
        · rw [indicator_of_mem hr, indicator_of_mem hr, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hh_nn _)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · rw [indicator_of_notMem hr, indicator_of_notMem hr, eNorm_zero]
      have heq_f := ofReal_integral_eq_lintegral_ofReal h_slice (ae_of_all _ fun s ↦
        indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hh_nn _)) s)
      change ENNReal.ofReal (∫ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ Real.exp (-α * (r : ℝ)) * h (X r ω)) s ∂TauCeti.nnvolume) = _
      rw [heq_f]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r < t
      · rw [indicator_of_mem hr, indicator_of_mem hr, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, ENNReal.ofReal_zero]
    have h_pre_tendsto : Tendsto (fun t : ℝ≥0 ↦
        (∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)).toReal) (𝓝[>] 0) (𝓝 0) := by
      have h_enn : Tendsto (fun t : ℝ≥0 ↦
          ∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
            (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)) (𝓝[>] 0) (𝓝 0) := by
        have h_zero0 : (∫⁻ ω, (∫⁻ s : ℝ≥0, ({r : ℝ≥0 | r < (0 : ℝ≥0)}.indicator
            (fun r ↦ H (r, ω)) s) ∂TauCeti.nnvolume) ∂(P x)) = 0 := by
          simp
        rw [← h_zero0]
        refine tendsto_lintegral_filter_of_dominated_convergence
          (fun ω ↦ ∫⁻ s : ℝ≥0, H (s, ω) ∂TauCeti.nnvolume)
          (Eventually.of_forall fun t ↦ by
            have hlt_t : MeasurableSet {p : ℝ≥0 × Ω | p.1 < t} :=
              measurableSet_lt measurable_fst measurable_const
            have hm_lt (ω : Ω) : {r : ℝ≥0 | r < t}.indicator (fun r ↦ H (r, ω)) =
                fun r ↦ {p : ℝ≥0 × Ω | p.1 < t}.indicator H (r, ω) := by
              ext r; by_cases hr : r < t
              · have hm : (r, ω) ∈ {p : ℝ≥0 × Ω | p.1 < t} := hr
                rw [indicator_of_mem hr, indicator_of_mem hm]
              · have hm : (r, ω) ∉ {p : ℝ≥0 × Ω | p.1 < t} := hr
                rw [indicator_of_notMem hr, indicator_of_notMem hm]
            simp_rw [hm_lt]
            exact (hH_m.indicator hlt_t).lintegral_prod_left')
          (Eventually.of_forall fun t ↦ ae_of_all _ fun ω ↦
            lintegral_mono fun r ↦ indicator_le_self _ _ _)
          h_int_H.ne ?_
        filter_upwards [ae_lt_top (hH_m.comp measurable_swap).lintegral_prod_right' h_int_H.ne]
          with ω hω
        have h_zero_ω : (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < (0 : ℝ≥0)}.indicator
            (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) =
            ∫⁻ s : ℝ≥0, (0 : ℝ≥0∞) ∂TauCeti.nnvolume := by simp
        rw [h_zero_ω]
        refine tendsto_lintegral_filter_of_dominated_convergence (fun s ↦ H (s, ω))
          (Eventually.of_forall fun t ↦
            (hH_m.comp (measurable_id.prodMk measurable_const)).indicator
              (measurableSet_Iio (a := t)))
          (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦
            indicator_le_self (Iio t) (fun r ↦ H (r, ω)) s)
          hω.ne ?_
        have h0m : ∀ᵐ s : ℝ≥0 ∂TauCeti.nnvolume, 0 < s := by
          rw [ae_iff]
          have hset : {s : ℝ≥0 | ¬ 0 < s} = Iic 0 := by ext s; simp
          rw [hset, TauCeti.nnvolume_Iic]; simp
        filter_upwards [h0m] with s hs_pos
        have hev : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ¬ s < t := by
          filter_upwards [Ioo_mem_nhdsGT hs_pos] with t ht
          exact not_lt.mpr ht.2.le
        exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by
          have h0n : s ∉ {r : ℝ≥0 | r < t} := ht
          exact (indicator_of_notMem h0n (f := fun r ↦ H (r, ω))).symm)
      have h_res : Tendsto (fun t : ℝ≥0 ↦ (∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)).toReal)
          (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_enn
      simpa only [ENNReal.toReal_zero] using h_res
    have h_diff : Tendsto (fun t : ℝ≥0 ↦
        u x - (∫⁻ ω, (∫⁻ s : ℝ≥0, {r : ℝ≥0 | r < t}.indicator
          (fun r ↦ H (r, ω)) s ∂TauCeti.nnvolume) ∂(P x)).toReal) (𝓝[>] 0) (𝓝 (u x)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h_pre_tendsto
    refine h_diff.congr (fun t ↦ ?_)
    rw [← h_pre_toReal t, hpre_bound t]; ring

end IsStandardMarkovProcess

end OptimalStoppingAndExcessive

end Papers.arxiv_2411_08796
