module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Data.EReal.Operations

/-!
# Auxiliary Poisson Large Deviation Principle and Product-Transfer Lemmas

Self-contained univariate scaled Poisson LDP (`hasLDP_scaled_poissonMeasure`) with explicit rate
`poissonIncrementRate` and basic finite-product/pushforward LDP transfer lemmas in
`Papers.arxiv_2406_12493` (`arXiv:2406.12493v1`), used across the Section 4 Poisson sample-path
proofs.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2406_12493

/-! ### 1. Scaled Poisson Increment Rate and Univariate LDP -/

/-- Single-increment Poisson Cramér rate function
`x ↦ Δ * ℓ(x / Δ)` for `x ≥ 0` and `⊤` for `x < 0`. -/
def poissonIncrementRate (Δ : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal ((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))) else ⊤

/-- Definitional expansion of `poissonIncrementRate`. -/
theorem poissonIncrementRate_def (Δ : ℝ≥0) (x : ℝ) :
    poissonIncrementRate Δ x =
      if 0 ≤ x then ENNReal.ofReal ((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))) else ⊤ := by
  rw [poissonIncrementRate]

/-- Evaluation of `poissonIncrementRate` at `x ≥ 0`. -/
@[simp, grind =]
theorem poissonIncrementRate_of_nonneg (Δ : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    poissonIncrementRate Δ x = ENNReal.ofReal ((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))) := by
  rw [poissonIncrementRate]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `poissonIncrementRate` at `x < 0`. -/
@[simp, grind =]
theorem poissonIncrementRate_of_neg (Δ : ℝ≥0) {x : ℝ} (hx : x < 0) :
    poissonIncrementRate Δ x = ⊤ := by
  rw [poissonIncrementRate]
  exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim

/-- Lower semicontinuity of `poissonIncrementRate Δ` for `Δ > 0`. -/
theorem lowerSemicontinuous_poissonIncrementRate {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    LowerSemicontinuous (poissonIncrementRate Δ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  have hg_cont : ContinuousOn
      (fun x : ℝ ↦ ENNReal.ofReal ((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ)))) (Set.Ici 0) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul
        (continuousOn_poissonEntropy.comp (continuous_id.div_const (Δ : ℝ)).continuousOn
          fun x hx ↦ div_nonneg hx hΔ_pos.le))
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro α
  rcases eq_or_ne α ⊤ with rfl | hα
  · convert isClosed_univ; ext x; simp
  · have heq : poissonIncrementRate Δ ⁻¹' Set.Iic α =
        Set.Ici (0 : ℝ) ∩ (fun x : ℝ ↦
          ENNReal.ofReal ((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ)))) ⁻¹' Set.Iic α := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      constructor
      · intro hle
        by_cases hx : 0 ≤ x
        · exact ⟨hx, by simpa [poissonIncrementRate_of_nonneg Δ hx] using hle⟩
        · exact absurd (by simpa [poissonIncrementRate_of_neg Δ (lt_of_not_ge hx)] using hle) hα
      · rintro ⟨hx, hle⟩
        rwa [poissonIncrementRate_of_nonneg Δ hx]
    rw [heq]
    exact hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

private lemma poissonMeasure_le_exp_of_forall {r : ℝ≥0} (θ : ℝ) {S : Set ℕ} {a : ℝ}
    (hS : ∀ k ∈ S, a ≤ θ * (k : ℝ)) :
    ProbabilityTheory.poissonMeasure r S ≤
      ENNReal.ofReal (Real.exp (-a + (r : ℝ) * (Real.exp θ - 1))) := by
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      Real.exp (θ * (k : ℝ))) (Real.exp ((Real.exp θ - 1) * (r : ℝ))) := by
    have h1 := hasSum_pow_poissonMeasure r (Real.exp θ)
    have hfun : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
        (Real.exp θ) ^ k) =
        fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
          Real.exp (θ * (k : ℝ)) := by
      funext k
      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) θ]
    rwa [← hfun]
  have hlint : ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := by
    rw [lintegral_ofReal_poissonMeasure (fun k ↦ (Real.exp_pos _).le) r hsum, mul_comm]
  have hsub : S ⊆ {k : ℕ | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} :=
    fun k hk ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hS k hk))
  have hmarkov : ENNReal.ofReal (Real.exp a) * ProbabilityTheory.poissonMeasure r S ≤
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) :=
    calc ENNReal.ofReal (Real.exp a) * ProbabilityTheory.poissonMeasure r S
        ≤ ENNReal.ofReal (Real.exp a) * ProbabilityTheory.poissonMeasure r
            {k : ℕ | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (θ * (k : ℝ)))} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ k, ENNReal.ofReal (Real.exp (θ * (k : ℝ))) ∂ProbabilityTheory.poissonMeasure r :=
          mul_meas_ge_le_lintegral₀ measurable_from_top.aemeasurable _
      _ = ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp θ - 1))) := hlint
  have hmul := mul_le_mul_of_nonneg_left hmarkov
    (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-a)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  exact hmul

private lemma log_factorial_le (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hlog_div : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
        ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
    rw [Real.log_div hk1.ne' hk2.ne'] at hlog_div
    have hmul := mul_le_mul_of_nonneg_left hlog_div hk2.le
    have hsimp : ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2) - 1) = -1 := by
      field_simp [hk2.ne']; ring
    rw [hsimp, mul_sub] at hmul
    rw [hfac, Real.log_mul hk1.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    push_cast
    have hexp : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hexp]
    linarith

private lemma limsup_scaled_poisson_upper {Δ : ℝ≥0} (hΔ : 0 < Δ) (F : Set ℝ) (hF : IsClosed F) :
    limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
      ENNReal.log (((ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map
        (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ))) F)) atTop ≤
      -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  have htend_N : Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
    tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop
  have hpos_N : ∀ᶠ N : ℕ in atTop, 0 < invSpeedReal (N : ℝ) :=
    (eventually_ge_atTop 1).mono fun _ hN ↦ invSpeedReal_pos (Nat.cast_pos.mpr hN)
  let μ : ℕ → Measure ℝ := fun N ↦
    (ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ))
  let F₁ : Set ℝ := F ∩ Set.Icc 0 (Δ : ℝ)
  let F₂ : Set ℝ := F ∩ Set.Ici (Δ : ℝ)
  have hF₁_cl : IsClosed F₁ := hF.inter isClosed_Icc
  have hF₂_cl : IsClosed F₂ := hF.inter isClosed_Ici
  have hcov : ∀ N : ℕ, μ N F ≤ μ N (F₁ ∪ F₂) := fun N ↦ by
    rw [Measure.map_apply measurable_from_top hF.measurableSet,
      Measure.map_apply measurable_from_top (hF₁_cl.union hF₂_cl).measurableSet]
    refine measure_mono fun k hk ↦ ?_
    have hk_nn : 0 ≤ (N : ℝ)⁻¹ * (k : ℝ) := by positivity
    rcases le_or_gt ((N : ℝ)⁻¹ * (k : ℝ)) (Δ : ℝ) with hle | hgt
    · exact Or.inl ⟨hk, hk_nn, hle⟩
    · exact Or.inr ⟨hk, hgt.le⟩
  have hupper_one : ∀ c : ℝ, 0 ≤ c → c ∈ F →
      ∀ (S : Set ℝ), MeasurableSet S →
      (∀ N : ℕ, 1 ≤ N →
        μ N S ≤ ENNReal.ofReal (Real.exp (-(N : ℝ) * ((Δ : ℝ) * poissonEntropy (c / (Δ : ℝ)))))) →
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N S)) atTop ≤
        -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := by
    intro c hc hcF S _ hS
    have hrate_le : -((poissonIncrementRate Δ c : ℝ≥0∞) : EReal) ≤
        -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le c hcF))
    have hlim : limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (μ N S)) atTop ≤
        ((-((Δ : ℝ) * poissonEntropy (c / (Δ : ℝ))) : ℝ) : EReal) := by
      refine limsup_mul_ennrealLog_le_of_eventually_le_exp hpos_N ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (-((Δ : ℝ) * poissonEntropy (c / (Δ : ℝ)))) / (invSpeedReal (N : ℝ) : ℝ) =
          -(N : ℝ) * ((Δ : ℝ) * poissonEntropy (c / (Δ : ℝ))) := by
        rw [coe_invSpeedReal_of_nonneg hN_pos.le, div_inv_eq_mul]
        ring
      rw [hdiv]
      exact hS N hN
    have hr_eq : ((-((Δ : ℝ) * poissonEntropy (c / (Δ : ℝ))) : ℝ) : EReal) =
        -((poissonIncrementRate Δ c : ℝ≥0∞) : EReal) := by
      rw [poissonIncrementRate_of_nonneg Δ hc, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hΔ_pos.le (poissonEntropy_nonneg (div_nonneg hc hΔ_pos.le))),
        EReal.coe_neg]
    exact hlim.trans (hr_eq ▸ hrate_le)
  have h1 : limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
      ENNReal.log (μ N F₁)) atTop ≤ -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := by
    rcases F₁.eq_empty_or_nonempty with h1_empty | h1_ne
    · rw [h1_empty]
      have hev : ∀ᶠ N : ℕ in atTop,
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N ∅) = ⊥ :=
        hpos_N.mono fun N hN ↦ by
          rw [measure_empty, ENNReal.log_zero,
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hN))]
      rw [limsup_congr hev, limsup_const_bot]
      exact bot_le
    · let a : ℝ := sSup F₁
      have ha_bdd : BddAbove F₁ := ⟨(Δ : ℝ), fun _ hx ↦ hx.2.2⟩
      have ha_mem : a ∈ F₁ := hF₁_cl.csSup_mem h1_ne ha_bdd
      have ha0 : 0 ≤ a := ha_mem.2.1
      refine hupper_one a ha0 ha_mem.1 F₁ hF₁_cl.measurableSet fun N hN ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [Measure.map_apply measurable_from_top hF₁_cl.measurableSet]
      rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
      · have hpre : (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) ⁻¹' F₁ ⊆ ({0} : Set ℕ) := by
          intro k hk
          have hkle : (N : ℝ)⁻¹ * (k : ℝ) ≤ 0 := ha_eq ▸ le_csSup ha_bdd hk
          have hk0 : (k : ℝ) ≤ 0 := by
            have h := mul_le_mul_of_nonneg_left hkle hN_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, mul_zero] at h
          exact Set.mem_singleton_iff.mpr (Nat.eq_zero_of_le_zero (by exact_mod_cast hk0))
        refine (measure_mono hpre).trans ?_
        rw [ProbabilityTheory.poissonMeasure_singleton]
        simp [← ha_eq, poissonEntropy_zero]
      · let θ : ℝ := Real.log (a / (Δ : ℝ))
        have hθ_nonpos : θ ≤ 0 :=
          Real.log_nonpos (div_nonneg ha0 hΔ_pos.le) ((div_le_one hΔ_pos).mpr ha_mem.2.2)
        have hS : ∀ k ∈ (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) ⁻¹' F₁,
            θ * ((N : ℝ) * a) ≤ θ * (k : ℝ) := fun k hk ↦ by
          have hk_le : (k : ℝ) ≤ (N : ℝ) * a := by
            have h1 := le_csSup ha_bdd hk
            have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
            simpa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne'] using h2
          exact mul_le_mul_of_nonpos_left hk_le hθ_nonpos
        refine (poissonMeasure_le_exp_of_forall θ hS).trans (ENNReal.ofReal_le_ofReal ?_)
        refine Real.exp_le_exp.mpr ?_
        have hexpθ : Real.exp θ = a / (Δ : ℝ) := Real.exp_log (div_pos ha_pos hΔ_pos)
        rw [poissonEntropy_of_pos (div_pos ha_pos hΔ_pos), hexpθ]
        dsimp only [θ]
        push_cast
        field_simp [hΔ_pos.ne']
        ring_nf
        exact le_rfl
  have h2 : limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
      ENNReal.log (μ N F₂)) atTop ≤ -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := by
    rcases F₂.eq_empty_or_nonempty with h2_empty | h2_ne
    · rw [h2_empty]
      have hev : ∀ᶠ N : ℕ in atTop,
          ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N ∅) = ⊥ :=
        hpos_N.mono fun N hN ↦ by
          rw [measure_empty, ENNReal.log_zero,
            EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hN))]
      rw [limsup_congr hev, limsup_const_bot]
      exact bot_le
    · let b : ℝ := sInf F₂
      have hb_bdd : BddBelow F₂ := ⟨(Δ : ℝ), fun _ hx ↦ hx.2⟩
      have hb_mem : b ∈ F₂ := hF₂_cl.csInf_mem h2_ne hb_bdd
      have hb_ge : (Δ : ℝ) ≤ b := hb_mem.2
      have hb_pos : 0 < b := hΔ_pos.trans_le hb_ge
      refine hupper_one b hb_pos.le hb_mem.1 F₂ hF₂_cl.measurableSet fun N hN ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [Measure.map_apply measurable_from_top hF₂_cl.measurableSet]
      let θ : ℝ := Real.log (b / (Δ : ℝ))
      have hθ_nonneg : 0 ≤ θ := Real.log_nonneg ((one_le_div hΔ_pos).mpr hb_ge)
      have hS : ∀ k ∈ (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) ⁻¹' F₂,
          θ * ((N : ℝ) * b) ≤ θ * (k : ℝ) := fun k hk ↦ by
        have hk_ge : (N : ℝ) * b ≤ (k : ℝ) := by
          have h1 := csInf_le hb_bdd hk
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          simpa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne'] using h2
        exact mul_le_mul_of_nonneg_left hk_ge hθ_nonneg
      refine (poissonMeasure_le_exp_of_forall θ hS).trans (ENNReal.ofReal_le_ofReal ?_)
      refine Real.exp_le_exp.mpr ?_
      have hexpθ : Real.exp θ = b / (Δ : ℝ) := Real.exp_log (div_pos hb_pos hΔ_pos)
      rw [poissonEntropy_of_pos (div_pos hb_pos hΔ_pos), hexpθ]
      dsimp only [θ]
      push_cast
      field_simp [hΔ_pos.ne']
      ring_nf
      exact le_rfl
  calc limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N F)) atTop
      ≤ limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (μ N (F₁ ∪ F₂))) atTop :=
        limsup_le_limsup (Eventually.of_forall fun N ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hcov N))
            (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg))
    _ = max (limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (μ N F₁)) atTop)
          (limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (μ N F₂)) atTop) :=
        limsup_mul_log_measure_union htend_N μ F₁ F₂
    _ ≤ -((⨅ x ∈ F, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := max_le h1 h2

private lemma liminf_scaled_poisson_lower {Δ : ℝ≥0} (hΔ : 0 < Δ) (G : Set ℝ) (hG : IsOpen G) :
    -((⨅ x ∈ G, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (((ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map
          (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ))) G)) atTop := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  have hpos_N : ∀ᶠ N : ℕ in atTop, 0 < invSpeedReal (N : ℝ) :=
    (eventually_ge_atTop 1).mono fun _ hN ↦ invSpeedReal_pos (Nat.cast_pos.mpr hN)
  let μ : ℕ → Measure ℝ := fun N ↦
    (ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ))
  have hpt : ∀ x ∈ G, -((poissonIncrementRate Δ x : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N G)) atTop := by
    intro x hxG
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [poissonIncrementRate_of_neg Δ hx_neg]
      simp
    · rw [poissonIncrementRate_of_nonneg Δ le_rfl, zero_div, poissonEntropy_zero, mul_one,
        EReal.coe_ennreal_ofReal, max_eq_left hΔ_pos.le, ← EReal.coe_neg]
      refine coe_le_liminf_mul_ennrealLog_of_eventually_exp_le hpos_N ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (-(Δ : ℝ)) / (invSpeedReal (N : ℝ) : ℝ) = -((N : ℝ) * (Δ : ℝ)) := by
        rw [coe_invSpeedReal_of_nonneg hN_pos.le, div_inv_eq_mul]
        ring
      rw [hdiv, Measure.map_apply measurable_from_top hG.measurableSet]
      have hsub : ({0} : Set ℕ) ⊆ (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) ⁻¹' G := by
        intro k hk
        rw [Set.mem_singleton_iff] at hk
        simpa [hk] using hxG
      refine le_trans ?_ (measure_mono hsub)
      rw [ProbabilityTheory.poissonMeasure_singleton]
      simp [mul_comm]
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hxG
      let k : ℕ → ℕ := fun N ↦ ⌊(N : ℝ) * x⌋₊
      have hk_lim : Tendsto (fun N : ℕ ↦ (k N : ℝ) / (N : ℝ)) atTop (𝓝 x) := by
        have hlo : Tendsto (fun N : ℕ ↦ x - (N : ℝ)⁻¹) atTop (𝓝 x) := by
          simpa using (tendsto_const_nhds (x := x)).sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hlt := Nat.lt_floor_add_one ((N : ℝ) * x)
          have h1 := div_lt_div_of_pos_right hlt hN_pos
          have h2 : ((k N : ℝ) + 1) / (N : ℝ) = (k N : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by ring
          have h3 : ((N : ℝ) * x) / (N : ℝ) = x := mul_div_cancel_left₀ x hN_pos.ne'
          linarith
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          exact (div_le_iff₀ hN_pos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      have hk1_lim : Tendsto (fun N : ℕ ↦ (((k N : ℝ) + 1) / (N : ℝ)) / (Δ : ℝ)) atTop
          (𝓝 (x / (Δ : ℝ))) := by
        have h1 : Tendsto (fun N : ℕ ↦ (k N : ℝ) / (N : ℝ) + (N : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
          hk_lim.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1
        have h2 : (fun N : ℕ ↦ ((k N : ℝ) + 1) / (N : ℝ)) =
            fun N ↦ (k N : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := funext fun N ↦ by ring
        rw [← h2] at h1
        exact h1.div_const (Δ : ℝ)
      have hrem_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log ((k N : ℝ) + 1)) atTop (𝓝 0) := by
        have hup : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (x / (N : ℝ) + ((N : ℝ) ^ 2)⁻¹)) atTop
            (𝓝 0) := by
          have h0 : Tendsto (fun N : ℕ ↦ x / (N : ℝ) + ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 (0 + 0)) :=
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
              ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                tendsto_natCast_atTop_atTop |> tendsto_inv_atTop_zero.comp)
          simpa using (tendsto_const_nhds.mul (h0.sqrt))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N _
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (k N : ℝ) from Nat.cast_nonneg _]))
        · filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hk_le : (k N : ℝ) + 1 ≤ (N : ℝ) * x + 1 := by
            linarith [Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * x)]
          have ht_pos : 0 < (N : ℝ) * x + 1 := by positivity
          have hs_pos : 0 < Real.sqrt ((N : ℝ) * x + 1) := Real.sqrt_pos.mpr ht_pos
          have hlog_sq : Real.log ((N : ℝ) * x + 1) ≤ 2 * Real.sqrt ((N : ℝ) * x + 1) := by
            have h1 := Real.log_le_sub_one_of_pos hs_pos
            have h2 : Real.log ((N : ℝ) * x + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) * x + 1)) := by
              rw [← Real.sq_sqrt ht_pos.le, Real.log_pow]
              norm_num
            linarith
          have hlog_le : Real.log ((k N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) * x + 1) :=
            (Real.log_le_log (by positivity) hk_le).trans hlog_sq
          have hsqrt_eq : (N : ℝ)⁻¹ * (2 * Real.sqrt ((N : ℝ) * x + 1)) =
              2 * Real.sqrt (x / (N : ℝ) + ((N : ℝ) ^ 2)⁻¹) := by
            have hpos_sq : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
            rw [mul_left_comm, ← Real.sqrt_sq (inv_nonneg.mpr hN_pos.le),
              ← Real.sqrt_mul hpos_sq]
            congr 2
            field_simp [hN_pos.ne']
          exact (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hN_pos.le)).trans_eq hsqrt_eq
      let g : ℕ → ℝ := fun N ↦ -(Δ : ℝ) - ((k N : ℝ) / (N : ℝ)) *
          Real.log ((((k N : ℝ) + 1) / (N : ℝ)) / (Δ : ℝ)) -
          (N : ℝ)⁻¹ * Real.log ((k N : ℝ) + 1) + (k N : ℝ) / (N : ℝ)
      have hg_lim : Tendsto g atTop (𝓝 (-((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))))) := by
        have hlog_lim : Tendsto (fun N : ℕ ↦ Real.log ((((k N : ℝ) + 1) / (N : ℝ)) / (Δ : ℝ)))
            atTop (𝓝 (Real.log (x / (Δ : ℝ)))) :=
          (Real.continuousAt_log (div_pos hx_pos hΔ_pos).ne').tendsto.comp hk1_lim
        have hlim :=
          (((tendsto_const_nhds (x := -(Δ : ℝ))).sub (hk_lim.mul hlog_lim)).sub hrem_lim).add
            hk_lim
        have hval : -(Δ : ℝ) - x * Real.log (x / (Δ : ℝ)) - 0 + x =
            -((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))) := by
          rw [sub_zero, poissonEntropy_of_pos (div_pos hx_pos hΔ_pos)]
          field_simp [hΔ_pos.ne']
          ring
        exact hval ▸ hlim
      have hN₀ : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 1 / ε < (N₀ : ℝ) ∧ 1 / x < (N₀ : ℝ) := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (max (1 / ε) (1 / x)))
        exact ⟨N₀, by exact_mod_cast (le_max_left 1 _).trans hN₀.le,
          ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN₀,
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN₀⟩
      obtain ⟨N₀, hN₀_1, hN₀_ε, hN₀_x⟩ := hN₀
      have hev_le : ∀ᶠ N : ℕ in atTop,
          (g N : EReal) ≤ ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N G) := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hN1 : 1 ≤ N := hN₀_1.trans hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hN_ε : 1 / ε < (N : ℝ) := hN₀_ε.trans_le (by exact_mod_cast hN)
        have hN_x : 1 / x < (N : ℝ) := hN₀_x.trans_le (by exact_mod_cast hN)
        have hk_pos : 0 < k N := Nat.floor_pos.mpr (by
          have := (div_lt_iff₀ hx_pos).mp hN_x
          linarith)
        have hmem_ball : (N : ℝ)⁻¹ * (k N : ℝ) ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hfl_le : (k N : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by positivity)
          have hlt_fl : (N : ℝ) * x < (k N : ℝ) + 1 := Nat.lt_floor_add_one _
          have hinv_lt : (N : ℝ)⁻¹ < ε := by
            rw [inv_eq_one_div, div_lt_iff₀ hN_pos]
            have := (div_lt_iff₀ hε).mp hN_ε
            linarith
          have h1 : (N : ℝ)⁻¹ * (k N : ℝ) ≤ x := by
            have := mul_le_mul_of_nonneg_left hfl_le (inv_nonneg.mpr hN_pos.le)
            simpa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne'] using this
          have h2 : x - (N : ℝ)⁻¹ < (N : ℝ)⁻¹ * (k N : ℝ) := by
            have := mul_lt_mul_of_pos_left hlt_fl (inv_pos.mpr hN_pos)
            have h3 : (N : ℝ)⁻¹ * ((N : ℝ) * x) = x := by
              rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
            linarith
          exact ⟨by linarith, by linarith⟩
        have hmem_G : (N : ℝ)⁻¹ * (k N : ℝ) ∈ G := hball hmem_ball
        have hmeas_ge : ENNReal.ofReal (Real.exp (-((N : ℝ) * (Δ : ℝ))) *
            ((N : ℝ) * (Δ : ℝ)) ^ k N / ((k N).factorial : ℝ)) ≤ μ N G := by
          rw [Measure.map_apply measurable_from_top hG.measurableSet]
          have hsub : ({k N} : Set ℕ) ⊆ (fun j : ℕ ↦ (N : ℝ)⁻¹ * (j : ℝ)) ⁻¹' G := by
            intro j hj
            rw [Set.mem_singleton_iff] at hj
            simpa [hj] using hmem_G
          refine le_trans ?_ (measure_mono hsub)
          rw [ProbabilityTheory.poissonMeasure_singleton]
          simp
        have hp_pos : 0 < Real.exp (-((N : ℝ) * (Δ : ℝ))) *
            ((N : ℝ) * (Δ : ℝ)) ^ k N / ((k N).factorial : ℝ) := by positivity
        have hlog_ge : g N ≤ (N : ℝ)⁻¹ * Real.log (Real.exp (-((N : ℝ) * (Δ : ℝ))) *
            ((N : ℝ) * (Δ : ℝ)) ^ k N / ((k N).factorial : ℝ)) := by
          have hNΔ_pos : 0 < (N : ℝ) * (Δ : ℝ) := mul_pos hN_pos hΔ_pos
          have hfac_pos : (0 : ℝ) < ((k N).factorial : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          rw [Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hNΔ_pos _)).ne' hfac_pos.ne',
            Real.log_mul (Real.exp_pos _).ne' (pow_pos hNΔ_pos _).ne', Real.log_exp, Real.log_pow]
          have hfac := log_factorial_le (k N)
          have hlog_eq : Real.log ((((k N : ℝ) + 1) / (N : ℝ)) / (Δ : ℝ)) =
              Real.log ((k N : ℝ) + 1) - Real.log ((N : ℝ) * (Δ : ℝ)) := by
            have hk1_pos : (0 : ℝ) < (k N : ℝ) + 1 := by positivity
            rw [Real.log_div (div_pos hk1_pos hN_pos).ne' hΔ_pos.ne',
              Real.log_div hk1_pos.ne' hN_pos.ne',
              Real.log_mul hN_pos.ne' hΔ_pos.ne']
            ring
          dsimp only [g]
          rw [hlog_eq]
          have h1 : (N : ℝ)⁻¹ * (-(N : ℝ) * (Δ : ℝ) + (k N : ℝ) * Real.log ((N : ℝ) * (Δ : ℝ)) -
              (((k N : ℝ) + 1) * Real.log ((k N : ℝ) + 1) - (k N : ℝ))) =
              -(Δ : ℝ) - ((k N : ℝ) / (N : ℝ)) * (Real.log ((k N : ℝ) + 1) -
                Real.log ((N : ℝ) * (Δ : ℝ))) - (N : ℝ)⁻¹ * Real.log ((k N : ℝ) + 1) +
                (k N : ℝ) / (N : ℝ) := by
            field_simp [hN_pos.ne']
            ring
          rw [← h1]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
          linarith
        have hstep1 : ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (Real.exp (-((N : ℝ) * (Δ : ℝ))) *
              ((N : ℝ) * (Δ : ℝ)) ^ k N / ((k N).factorial : ℝ))) ≤
            ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N G) :=
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone hmeas_ge)
            (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg)
        conv_lhs at hstep1 =>
          rw [coe_invSpeedReal_of_nonneg hN_pos.le, ENNReal.log_ofReal_of_pos hp_pos,
            ← EReal.coe_mul]
        exact (EReal.coe_le_coe_iff.mpr hlog_ge).trans hstep1
      have hlim_eq : ((-((Δ : ℝ) * poissonEntropy (x / (Δ : ℝ))) : ℝ) : EReal) =
          -((poissonIncrementRate Δ x : ℝ≥0∞) : EReal) := by
        have hnn : 0 ≤ (Δ : ℝ) * poissonEntropy (x / (Δ : ℝ)) :=
          mul_nonneg hΔ_pos.le (poissonEntropy_nonneg (div_nonneg hx_pos.le hΔ_pos.le))
        rw [poissonIncrementRate_of_nonneg Δ hx_pos.le, EReal.coe_ennreal_ofReal,
          max_eq_left hnn, EReal.coe_neg]
      rw [← hlim_eq, ← (EReal.tendsto_coe.mpr hg_lim).liminf_eq]
      exact liminf_le_liminf hev_le
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf]
  refine le_iInf₂ fun x hx ↦ EReal.neg_le.mp (hpt x hx)

/-- Full large deviation principle at speed `N⁻¹` for a scaled Poisson random variable of rate
`N * Δ` (`Δ > 0`), with explicit rate function `poissonIncrementRate Δ`. -/
theorem hasLDP_scaled_poissonMeasure {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (fun N ↦ (ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map
        (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)))
      (poissonIncrementRate Δ) where
  lowerSemicontinuous := lowerSemicontinuous_poissonIncrementRate hΔ
  lower_bound := liminf_scaled_poisson_lower hΔ
  upper_bound := limsup_scaled_poisson_upper hΔ

/-! ### 2. Product and Exponential-Tightness Transfer Lemmas -/

section ProductTransfer

variable {ι X Y : Type*}

/-- Sum rate function `(x, y) ↦ I x + J y` on the product space `X × Y`. -/
def sumRate (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) (p : X × Y) : ℝ≥0∞ :=
  I p.1 + J p.2

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) :
    sumRate I J = fun p ↦ I p.1 + J p.2 := by
  funext p
  rw [sumRate]

/-- Pointwise evaluation of `sumRate`. -/
@[simp, grind =]
theorem sumRate_apply (I : X → ℝ≥0∞) (J : Y → ℝ≥0∞) (x : X) (y : Y) :
    sumRate I J (x, y) = I x + J y := by
  rw [sumRate]

private lemma exists_split_of_lt_add {α : ℝ≥0} {a b : ℝ≥0∞} (h : (α : ℝ≥0∞) < a + b) :
    ∃ u v : ℝ≥0, α ≤ u + v ∧ (u = 0 ∨ (u : ℝ≥0∞) < a) ∧ (v = 0 ∨ (v : ℝ≥0∞) < b) := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at h; exact ⟨0, α, by simp, Or.inl rfl, Or.inr h⟩
  by_cases hb0 : b = 0
  · rw [hb0, add_zero] at h; exact ⟨α, 0, by simp, Or.inr h, Or.inl rfl⟩
  by_cases ha_top : a = ∞
  · exact ⟨α, 0, by simp, Or.inr (ha_top ▸ ENNReal.coe_lt_top), Or.inl rfl⟩
  by_cases hb_top : b = ∞
  · exact ⟨0, α, by simp, Or.inl rfl, Or.inr (hb_top ▸ ENNReal.coe_lt_top)⟩
  lift a to ℝ≥0 using ha_top with s
  lift b to ℝ≥0 using hb_top with t
  have hst : (α : ℝ) < (s : ℝ) + (t : ℝ) := by
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add] at h
    exact h
  have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast ha0))
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hb0))
  set η : ℝ := ((s : ℝ) + (t : ℝ) - (α : ℝ)) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  let u : ℝ≥0 := ⟨max 0 ((s : ℝ) - η), le_max_left _ _⟩
  let v : ℝ≥0 := ⟨max 0 ((t : ℝ) - η), le_max_left _ _⟩
  refine ⟨u, v, ?_, Or.inr ?_, Or.inr ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_add]
    have h1 : (s : ℝ) - η ≤ u := le_max_right _ _
    have h2 : (t : ℝ) - η ≤ v := le_max_right _ _
    dsimp [η] at *; linarith
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; exact max_lt hs_pos (by linarith)
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; exact max_lt ht_pos (by linarith)

private lemma neg_iInf₂_ereal {α : Type*} (S : Set α) (f : α → EReal) :
    -(⨅ x ∈ S, f x) = ⨆ x ∈ S, -f x :=
  le_antisymm
    (EReal.neg_le.2 (le_iInf₂ fun x hx ↦ EReal.neg_le.1 (le_iSup₂_of_le x hx le_rfl)))
    (iSup₂_le fun x hx ↦ EReal.neg_le_neg_iff.2 (iInf₂_le x hx))

private lemma limsup_mul_log_prob_ne_top [MeasurableSpace X] {l : Filter ι} [l.NeBot]
    {ε : ι → ℝ≥0} {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] (S : Set X) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i S)) l ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top 0)
    ((limsup_le_limsup (Eventually.of_forall fun i ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
        (ENNReal.log_le_zero_iff.2 prob_le_one))).trans_eq (limsup_const 0))

/-- `sumRate I J` is lower semicontinuous whenever `I` and `J` are lower semicontinuous. -/
theorem lowerSemicontinuous_sumRate [TopologicalSpace X] [TopologicalSpace Y]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞} (hI : LowerSemicontinuous I) (hJ : LowerSemicontinuous J) :
    LowerSemicontinuous (sumRate I J) := by
  intro ⟨x, y⟩ a ha
  have ha' : a < I x + J y := ha
  have ha_ne_top : a ≠ ∞ := ne_top_of_lt ha'
  lift a to ℝ≥0 using ha_ne_top with r
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [ENNReal.coe_zero] at ha'
    have hpos_or : 0 < I x ∨ 0 < J y := by
      by_contra h0; push Not at h0
      exact ha'.ne' (by simp [nonpos_iff_eq_zero.1 h0.1, nonpos_iff_eq_zero.1 h0.2])
    rcases hpos_or with hIx | hJy
    · rw [nhds_prod_eq]
      exact ((hI x 0 hIx).prod_mk (Eventually.of_forall fun _ : Y ↦ trivial)).mono
        fun _ ⟨h1, _⟩ ↦ lt_of_lt_of_le h1 le_self_add
    · rw [nhds_prod_eq]
      exact ((Eventually.of_forall fun _ : X ↦ trivial).prod_mk
        (hJ y 0 hJy)).mono fun _ ⟨_, h2⟩ ↦ lt_of_lt_of_le h2 le_add_self
  · obtain ⟨u, v, huv, hu, hv⟩ := exists_split_of_lt_add ha'
    have hU : ∀ᶠ x' in 𝓝 x, (u : ℝ≥0∞) ≤ I x' ∧ (u = 0 ∨ (u : ℝ≥0∞) < I x') := by
      rcases hu with rfl | hu_lt
      · exact Eventually.of_forall fun _ ↦ ⟨zero_le, Or.inl rfl⟩
      · exact (hI x u hu_lt).mono fun _ h ↦ ⟨le_of_lt h, Or.inr h⟩
    have hV : ∀ᶠ y' in 𝓝 y, (v : ℝ≥0∞) ≤ J y' ∧ (v = 0 ∨ (v : ℝ≥0∞) < J y') := by
      rcases hv with rfl | hv_lt
      · exact Eventually.of_forall fun _ ↦ ⟨zero_le, Or.inl rfl⟩
      · exact (hJ y v hv_lt).mono fun _ h ↦ ⟨le_of_lt h, Or.inr h⟩
    have hnb : ∀ᶠ p : X × Y in 𝓝 (x, y),
        ((u : ℝ≥0∞) ≤ I p.1 ∧ (u = 0 ∨ (u : ℝ≥0∞) < I p.1)) ∧
        ((v : ℝ≥0∞) ≤ J p.2 ∧ (v = 0 ∨ (v : ℝ≥0∞) < J p.2)) := by
      rw [nhds_prod_eq]; exact hU.prod_mk hV
    filter_upwards [hnb] with p ⟨⟨hp1_le, hp1_lt⟩, ⟨hp2_le, hp2_lt⟩⟩
    change (r : ℝ≥0∞) < I p.1 + J p.2
    have huv' : (r : ℝ≥0∞) ≤ (u : ℝ≥0∞) + (v : ℝ≥0∞) := by exact_mod_cast huv
    rcases hp1_lt with rfl | h1
    · rcases hp2_lt with rfl | h2
      · rw [zero_add] at huv; exact absurd (le_zero_iff.1 huv) hr0
      · exact lt_of_le_of_lt huv' (by simpa using lt_of_lt_of_le h2 le_add_self)
    · exact lt_of_le_of_lt huv' (ENNReal.add_lt_add_of_lt_of_le ENNReal.coe_ne_top h1 hp2_le)

/-- `sumRate I J` is a good rate function on `X × Y` whenever `I` and `J` are good rate
functions. -/
theorem isGoodRateFunction_sumRate [TopologicalSpace X] [TopologicalSpace Y]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞} (hI : IsGoodRateFunction I) (hJ : IsGoodRateFunction J) :
    IsGoodRateFunction (sumRate I J) := by
  have hlsc := lowerSemicontinuous_sumRate hI.lowerSemicontinuous hJ.lowerSemicontinuous
  refine ⟨hlsc, fun α hα ↦ ?_⟩
  refine ((hI.isCompact_sublevel α hα).prod (hJ.isCompact_sublevel α hα)).of_isClosed_subset
    (hlsc.isClosed_preimage α) fun p hp ↦ ?_
  have hp' : I p.1 + J p.2 ≤ α := hp
  exact ⟨le_trans le_self_add hp', le_trans le_add_self hp'⟩

/-- Preservation of exponential tightness under continuous maps into a Hausdorff Borel space. -/
theorem isExponentiallyTight_map_of_continuous [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {f : X → Y}
    (hf : Continuous f) (ht : IsExponentiallyTight l ε μ) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).map f) := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K, hK, hKc⟩ := (isExponentiallyTight_def l ε μ).1 ht M
  refine ⟨f '' K, hK.image hf, lt_of_le_of_lt ?_ hKc⟩
  refine limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone ?_) (EReal.coe_nonneg.2 (ε i).2))
  rw [Measure.map_apply hf.measurable (hK.image hf).isClosed.isOpen_compl.measurableSet]
  exact measure_mono fun x hx hxK ↦ hx (mem_image_of_mem f hxK)

/-- Preservation of exponential tightness under binary product measures. -/
theorem isExponentiallyTight_prod [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    IsExponentiallyTight l ε (fun i ↦ (μ i).prod (ν i)) := by
  rw [isExponentiallyTight_def]
  intro M
  obtain ⟨K₁, hK₁, hK₁c⟩ := (isExponentiallyTight_def l ε μ).1 htμ M
  obtain ⟨K₂, hK₂, hK₂c⟩ := (isExponentiallyTight_def l ε ν).1 htν M
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁ᶜ ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ K₂ᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_compl_iff, mem_prod, not_and_or] at hxy
    exact hxy.imp (fun hx ↦ ⟨hx, trivial⟩) (fun hy ↦ ⟨trivial, hy⟩)
  have hmeas : ∀ i, ((μ i).prod (ν i)) (K₁ ×ˢ K₂)ᶜ ≤ μ i K₁ᶜ + ν i K₂ᶜ := fun i ↦ by
    calc ((μ i).prod (ν i)) (K₁ ×ˢ K₂)ᶜ
      _ ≤ ((μ i).prod (ν i)) ((K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ)) := measure_mono hsub
      _ ≤ ((μ i).prod (ν i)) (K₁ᶜ ×ˢ Set.univ) + ((μ i).prod (ν i)) (Set.univ ×ˢ K₂ᶜ) :=
          measure_union_le _ _
      _ = μ i K₁ᶜ + ν i K₂ᶜ := by
          rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  refine ((limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (hmeas i)) (EReal.coe_nonneg.2 (ε i).2))).trans_eq
    (limsup_mul_log_add hε _ _)).trans_lt (max_lt hK₁c hK₂c)

/-- Preservation of exponential tightness under finite-indexed products. -/
theorem isExponentiallyTight_pi_finite {α : Type*} [Finite α] {X : α → Type*}
    [∀ a, TopologicalSpace (X a)] [∀ a, T2Space (X a)]
    [∀ a, MeasurableSpace (X a)] [∀ a, BorelSpace (X a)]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure (∀ a, X a)}
    (ht : ∀ a : α, IsExponentiallyTight l ε (fun i ↦ (μ i).map (Function.eval a))) :
    IsExponentiallyTight l ε μ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [isExponentiallyTight_def]
  intro M
  choose K hK_cpt hK_bound using fun a ↦ (isExponentiallyTight_def l ε _).1 (ht a) M
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_cpt, ?_⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ a ∈ (Finset.univ : Finset α),
      (Function.eval a) ⁻¹' (K a)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_univ_pi, not_forall] at hx
    obtain ⟨a, ha⟩ := hx
    exact mem_biUnion (Finset.mem_univ a) ha
  have hlim : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Set.univ.pi K)ᶜ)) l ≤
      (Finset.univ : Finset α).sup (fun a ↦ limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (μ i ((Function.eval a) ⁻¹' (K a)ᶜ))) l) :=
    (limsup_le_limsup (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (measure_mono hsub)) (EReal.coe_nonneg.2 (ε i).2))).trans_eq
      (limsup_mul_log_measure_biUnion_finset hε hε_pos μ Finset.univ _)
  refine hlim.trans_lt ?_
  rw [Finset.sup_lt_iff (by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _)]
  intro a _
  have heq : ∀ i, μ i ((Function.eval a) ⁻¹' (K a)ᶜ) =
      ((μ i).map (Function.eval a)) (K a)ᶜ := fun i ↦
    (Measure.map_apply (measurable_pi_apply a)
      (hK_cpt a).isClosed.isOpen_compl.measurableSet).symm
  simpa only [heq] using hK_bound a

private lemma product_weakLDP_sumRate [TopologicalSpace X] [RegularSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [MeasurableSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞}
    (hμ : HasWeakLDP l ε μ I) (hν : HasWeakLDP l ε ν J) :
    HasWeakLDP l ε (fun i ↦ (μ i).prod (ν i)) (sumRate I J) := by
  refine ⟨lowerSemicontinuous_sumRate hμ.lowerSemicontinuous hν.lowerSemicontinuous,
    fun G hG ↦ ?_, fun K hK ↦ ?_⟩
  · rw [sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf]
    rw [neg_iInf₂_ereal]
    refine iSup₂_le fun ⟨x, y⟩ hxy ↦ ?_
    obtain ⟨U, V, hU, hV, hxU, hyV, hUVG⟩ := isOpen_prod_iff.1 hG x y hxy
    have hlow_U := hμ.lower_bound U hU
    have hlow_V := hν.lower_bound V hV
    rw [sInf_image] at hlow_U hlow_V
    have hIx : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ x' ∈ U, I x' : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le x hxU))
    have hJy : -((J y : ℝ≥0∞) : EReal) ≤ -((⨅ y' ∈ V, J y' : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le y hyV))
    have hsum_neg : -((sumRate I J (x, y) : ℝ≥0∞) : EReal) =
        -((I x : ℝ≥0∞) : EReal) + -((J y : ℝ≥0∞) : EReal) := by
      rw [sumRate_apply, EReal.coe_ennreal_add, EReal.neg_add (Or.inl (EReal.coe_ennreal_ne_bot _))
        (Or.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]
    calc -((sumRate I J (x, y) : ℝ≥0∞) : EReal)
        _ = -((I x : ℝ≥0∞) : EReal) + -((J y : ℝ≥0∞) : EReal) := hsum_neg
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l +
              liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i V)) l :=
            add_le_add (hIx.trans hlow_U) (hJy.trans hlow_V)
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
              ((ε i : ℝ) : EReal) * ENNReal.log (ν i V)) l := EReal.le_liminf_add
        _ ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) G)) l := by
            refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
            have hmul : ((ε i : ℝ) : EReal) * ENNReal.log (μ i U) +
                ((ε i : ℝ) : EReal) * ENNReal.log (ν i V) =
                ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (U ×ˢ V)) := by
              rw [Measure.prod_prod, ENNReal.log_mul_add,
                EReal.left_distrib_of_nonneg_of_ne_top
                  (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _)]
            rw [hmul]
            exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hUVG))
              (EReal.coe_nonneg.2 (ε i).2)
  · rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simpa only [measure_empty, Set.image_empty, sInf_empty] using hμ.upper_bound ∅ isCompact_empty
    · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
      rw [sInf_image] at hz
      rcases le_or_gt 0 z with hz_nn | hz_neg
      · refine (limsup_le_limsup (Eventually.of_forall fun i ↦
          mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε i).2)
            (ENNReal.log_le_zero_iff.2 prob_le_one))).trans ?_
        rw [limsup_const]
        exact EReal.coe_nonneg.2 hz_nn
      · set α : ℝ≥0 := ⟨-z, neg_nonneg.2 hz_neg.le⟩
        have hα_lt : (α : ℝ≥0∞) < ⨅ p ∈ K, sumRate I J p := by
          rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_nnreal_eq_coe_real]
          have hz_eq : ((α : ℝ) : EReal) = -(z : EReal) := by rw [← EReal.coe_neg]; rfl
          rw [hz_eq]
          exact EReal.neg_lt_of_neg_lt hz
        set K₁ : Set X := Prod.fst '' K
        set K₂ : Set Y := Prod.snd '' K
        have hK₁ : IsCompact K₁ := hK.image continuous_fst
        have hK₂ : IsCompact K₂ := hK.image continuous_snd
        have hpt : ∀ p ∈ K, ∃ (A : Set X) (B : Set Y),
            IsClosed A ∧ A ∈ 𝓝 p.1 ∧ IsClosed B ∧ B ∈ 𝓝 p.2 ∧
            ∃ (u v : ℝ≥0), (α : ℝ≥0) ≤ u + v ∧
              (∀ x' ∈ A, (u : ℝ≥0∞) ≤ I x') ∧ (∀ y' ∈ B, (v : ℝ≥0∞) ≤ J y') := by
          intro ⟨x, y⟩ hxy
          have hxy_lt : (α : ℝ≥0∞) < I x + J y := lt_of_lt_of_le hα_lt (iInf₂_le (x, y) hxy)
          obtain ⟨u, v, huv, hu, hv⟩ := exists_split_of_lt_add hxy_lt
          obtain ⟨A, hA_mem, hA_cl, hA_sub⟩ :
              ∃ A ∈ 𝓝 x, IsClosed A ∧ ∀ x' ∈ A, (u : ℝ≥0∞) ≤ I x' := by
            rcases hu with rfl | hu_lt
            · exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, fun _ _ ↦ zero_le⟩
            · obtain ⟨A, ⟨hA_mem, hA_cl⟩, hA_sub⟩ :=
                (closed_nhds_basis x).mem_iff.1 (hμ.lowerSemicontinuous x u hu_lt)
              exact ⟨A, hA_mem, hA_cl, fun x' hx' ↦ le_of_lt (hA_sub hx')⟩
          obtain ⟨B, hB_mem, hB_cl, hB_sub⟩ :
              ∃ B ∈ 𝓝 y, IsClosed B ∧ ∀ y' ∈ B, (v : ℝ≥0∞) ≤ J y' := by
            rcases hv with rfl | hv_lt
            · exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, fun _ _ ↦ zero_le⟩
            · obtain ⟨B, ⟨hB_mem, hB_cl⟩, hB_sub⟩ :=
                (closed_nhds_basis y).mem_iff.1 (hν.lowerSemicontinuous y v hv_lt)
              exact ⟨B, hB_mem, hB_cl, fun y' hy' ↦ le_of_lt (hB_sub hy')⟩
          exact ⟨A, B, hA_cl, hA_mem, hB_cl, hB_mem, u, v, huv, hA_sub, hB_sub⟩
        choose A B hA_cl hA_mem hB_cl hB_mem u v huv hA_sub hB_sub using hpt
        have hopen_cover : K ⊆ ⋃ (p : K), interior (A p.1 p.2) ×ˢ interior (B p.1 p.2) := by
          intro p hp
          refine Set.mem_iUnion.2 ⟨⟨p, hp⟩, ?_, ?_⟩
          · exact mem_interior_iff_mem_nhds.2 (hA_mem p hp)
          · exact mem_interior_iff_mem_nhds.2 (hB_mem p hp)
        obtain ⟨t, ht⟩ := hK.elim_finite_subcover
          (fun p : K ↦ interior (A p.1 p.2) ×ˢ interior (B p.1 p.2))
          (fun p ↦ isOpen_interior.prod isOpen_interior) hopen_cover
        have ht_ne : t.Nonempty := by
          rcases t.eq_empty_or_nonempty with rfl | hne
          · obtain ⟨p, hp⟩ := hK_ne
            have := ht hp; simp at this
          · exact hne
        let R : K → Set (X × Y) := fun p ↦ (A p.1 p.2 ∩ K₁) ×ˢ (B p.1 p.2 ∩ K₂)
        have hK_sub : K ⊆ ⋃ p ∈ t, R p := by
          intro p hp
          obtain ⟨q, hqt, hqp⟩ := Set.mem_iUnion₂.1 (ht hp)
          refine Set.mem_biUnion hqt ⟨⟨interior_subset hqp.1, ⟨p, hp, rfl⟩⟩,
            ⟨interior_subset hqp.2, ⟨p, hp, rfl⟩⟩⟩
        have hR_bound : ∀ p ∈ t, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
            ENNReal.log (((μ i).prod (ν i)) (R p))) l ≤ (z : EReal) := fun p _ ↦ by
          have hup_A := hμ.upper_bound (A p.1 p.2 ∩ K₁) (hK₁.inter_left (hA_cl p.1 p.2))
          have hup_B := hν.upper_bound (B p.1 p.2 ∩ K₂) (hK₂.inter_left (hB_cl p.1 p.2))
          rw [sInf_image] at hup_A hup_B
          have hu_le : -((⨅ x' ∈ A p.1 p.2 ∩ K₁, I x' : ℝ≥0∞) : EReal) ≤
              -((u p.1 p.2 : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (le_iInf₂ fun x' hx' ↦ hA_sub p.1 p.2 x' hx'.1))
          have hv_le : -((⨅ y' ∈ B p.1 p.2 ∩ K₂, J y' : ℝ≥0∞) : EReal) ≤
              -((v p.1 p.2 : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (le_iInf₂ fun y' hy' ↦ hB_sub p.1 p.2 y' hy'.1))
          have hprod_eq : ∀ i, ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) (R p)) =
              ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁)) +
              ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂)) := fun i ↦ by
            dsimp [R]
            rw [Measure.prod_prod, ENNReal.log_mul_add,
              EReal.left_distrib_of_nonneg_of_ne_top
                (EReal.coe_nonneg.2 (NNReal.coe_nonneg _)) (EReal.coe_ne_top _)]
          simp_rw [hprod_eq]
          calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁)) +
                ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂))) l
              _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (A p.1 p.2 ∩ K₁))) l +
                    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (ν i (B p.1 p.2 ∩ K₂))) l :=
                  EReal.limsup_add_le (Or.inr (limsup_mul_log_prob_ne_top _))
                    (Or.inl (limsup_mul_log_prob_ne_top _))
              _ ≤ -((u p.1 p.2 : ℝ≥0∞) : EReal) + -((v p.1 p.2 : ℝ≥0∞) : EReal) :=
                  add_le_add (hup_A.trans hu_le) (hup_B.trans hv_le)
              _ ≤ (z : EReal) := by
                  rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
                    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
                  have huv' : (α : ℝ) ≤ (u p.1 p.2 : ℝ) + (v p.1 p.2 : ℝ) := by
                    exact_mod_cast huv p.1 p.2
                  change -(u p.1 p.2 : ℝ) + -(v p.1 p.2 : ℝ) ≤ z
                  have : (α : ℝ) = -z := rfl
                  linarith
        calc limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).prod (ν i)) K)) l
            _ ≤ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
                  ENNReal.log (((μ i).prod (ν i)) (⋃ p ∈ t, R p))) l :=
                limsup_le_limsup (Eventually.of_forall fun i ↦
                  mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hK_sub))
                    (EReal.coe_nonneg.2 (ε i).2))
            _ = t.sup fun p ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) *
                  ENNReal.log (((μ i).prod (ν i)) (R p))) l :=
                limsup_mul_log_measure_biUnion_finset_of_nonempty hε _ ht_ne R
            _ ≤ (z : EReal) := Finset.sup_le hR_bound

/-- Full product-LDP tensorization under marginal exponential tightness. -/
theorem product_ldp_sumRate [TopologicalSpace X] [RegularSpace X] [T2Space X] [MeasurableSpace X]
    [TopologicalSpace Y] [RegularSpace Y] [T2Space Y] [MeasurableSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {I : X → ℝ≥0∞} {J : Y → ℝ≥0∞}
    (hμ : HasLDP l ε μ I) (hν : HasLDP l ε ν J)
    (htμ : IsExponentiallyTight l ε μ) (htν : IsExponentiallyTight l ε ν) :
    HasLDP l ε (fun i ↦ (μ i).prod (ν i)) (sumRate I J) ∧ IsGoodRateFunction (sumRate I J) := by
  have hw := product_weakLDP_sumRate hε hμ.hasWeakLDP hν.hasWeakLDP
  have ht := isExponentiallyTight_prod hε htμ htν
  exact ⟨hw.hasLDP_of_isExponentiallyTight hε ht,
    hw.isGoodRateFunction_of_isExponentiallyTight ht⟩

end ProductTransfer

end Papers.arxiv_2406_12493
