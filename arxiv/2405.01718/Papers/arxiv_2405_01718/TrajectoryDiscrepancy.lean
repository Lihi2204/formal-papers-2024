module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.PredeterminedAmbiguity

/-!
# Trajectory-Level vs. Kernel-Level Likelihood-Ratio Dual Discrepancy (Eq. (3))

Concrete `Bool × Bool` Markov decision process counterexample demonstrating that constraining
one-step transition kernel Radon–Nikodym ratios $Q(x' \mid x, a) / \tilde{P}(x' \mid x, a) \le
\alpha^{-1}$ independently at every step (`kernelRobustCVaRPolicyVal`) compounds multiplicatively
across horizons and can strictly exceed the true trajectory-level dual objective
(`dualTrajRobustCVaRPolicyVal = robustCVaRPolicyVal`) in Equation (3) (`\eqref{eq:dual_prob}`) of
Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk* (`arXiv:2405.01718v1`).

## Main declarations

* `uniformBoolKernel`, `indicatorTrueBoolCost`,
  `robustCVaRPolicyVal_lt_kernelRobustCVaRPolicyVal_bool`,
  `exists_kernelRobustCVaRPolicyVal_gt_robustCVaRPolicyVal_bool`,
  `robustCVaROptVal_lt_kernelRobustCVaROptVal_bool`.

## Source correspondence

* Section 3, Equation (3) (`\eqref{eq:dual_prob}`): trajectory-level versus
  one-step kernel-level likelihood-ratio budget discrepancy.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

universe u

section TrajectoryVsKernelDiscrepancy

private def histInit0 (h : MDP.History Bool Bool 0) : Bool := h
private def histInit1 (h : MDP.History Bool Bool 1) : Bool := h.1
private def histInit2 (h : (Bool × Bool × Bool) × Bool × Bool) : Bool := h.1.1

private lemma prefixPMF_zero_apply (P : Bool → Bool → PMF Bool)
    (π : MDP.HistoryPolicy Bool Bool) (x₀ : Bool) (h : MDP.History Bool Bool 0) :
    MDP.prefixPMF P π x₀ 0 h = if histInit0 h = x₀ then 1 else 0 := by
  classical
  change (PMF.pure x₀ : PMF Bool) (histInit0 h) = _
  rw [PMF.pure_apply]; congr

private def histPrev {S A : Type u} {t : ℕ} (h : MDP.History S A (t + 1)) :
    MDP.History S A t := h.1
private def histAct {S A : Type u} {t : ℕ} (h : MDP.History S A (t + 1)) : A := h.2.1
private def histLast {S A : Type u} {t : ℕ} (h : MDP.History S A (t + 1)) : S := h.2.2

private lemma prefixPMF_succ_apply {S A : Type u}
    (P : S → A → PMF S) (π : MDP.HistoryPolicy S A) (x₀ : S) (t : ℕ)
    (h : MDP.History S A (t + 1)) :
    MDP.prefixPMF P π x₀ (t + 1) h =
      MDP.prefixPMF P π x₀ t (histPrev h) *
        (π t (histPrev h) (histAct h) * P (histPrev h).lastState (histAct h) (histLast h)) := by
  classical
  let h₁ : MDP.History S A t := histPrev h; let a₀ : A := histAct h; let x₁ : S := histLast h
  change ((MDP.prefixPMF P π x₀ t).bind fun h₁' ↦
    (π t h₁').bind fun a ↦ (P h₁'.lastState a).map fun x' ↦ (h₁', a, x')) (h₁, a₀, x₁) =
    MDP.prefixPMF P π x₀ t h₁ * (π t h₁ a₀ * P h₁.lastState a₀ x₁)
  simp only [PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
  have h1 : ∀ h₁' : MDP.History S A t, ∀ a : A,
      (∑' x' : S, if h₁ = h₁' ∧ a₀ = a ∧ x₁ = x' then P h₁'.lastState a x' else 0) =
        if h₁ = h₁' ∧ a₀ = a then P h₁'.lastState a x₁ else 0 := fun h₁' a ↦ by
    by_cases h1' : h₁ = h₁' <;> by_cases ha' : a₀ = a <;> simp [h1', ha']
  simp_rw [h1]
  have h2 : ∀ h₁' : MDP.History S A t,
      (∑' a : A, π t h₁' a * if h₁ = h₁' ∧ a₀ = a then P h₁'.lastState a x₁ else 0) =
        if h₁ = h₁' then π t h₁' a₀ * P h₁'.lastState a₀ x₁ else 0 := fun h₁' ↦ by
    by_cases h' : h₁ = h₁' <;> simp [h', mul_ite, mul_zero]
  simp_rw [h2, mul_ite, mul_zero, tsum_ite_eq']

/-- Uniform transition kernel on `Bool` assigning probability $1/2$ to each next state
$x' \in \{\mathrm{false}, \mathrm{true}\}$. -/
noncomputable def uniformBoolKernel : Bool → Bool → PMF Bool :=
  fun _ _ ↦ PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])

lemma uniformBoolKernel_def : uniformBoolKernel =
    fun _ _ ↦ PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]) := by rfl

@[simp, grind =]
lemma uniformBoolKernel_apply (x a x' : Bool) : uniformBoolKernel x a x' = (2 : ℝ≥0∞)⁻¹ := by
  rfl

private noncomputable def pureTrueBoolKernel : Bool → Bool → PMF Bool := fun _ _ ↦ PMF.pure true

@[simp]
private lemma pureTrueBoolKernel_apply (x a x' : Bool) :
    pureTrueBoolKernel x a x' = if x' = true then 1 else 0 := by
  simp [pureTrueBoolKernel, PMF.pure_apply]

/-- Indicator stage cost on `Bool` equal to $1$ at state `true` and $0$ at state `false`. -/
def indicatorTrueBoolCost : Bool → Bool → ℝ := fun x _ ↦ if x then 1 else 0

lemma indicatorTrueBoolCost_def : indicatorTrueBoolCost = fun x _ ↦ if x then 1 else 0 := by
  rfl

@[simp, grind =]
lemma indicatorTrueBoolCost_apply (x a : Bool) :
    indicatorTrueBoolCost x a = if x then 1 else 0 := by rfl

private lemma abs_indicatorTrueBoolCost_le (x a : Bool) : |indicatorTrueBoolCost x a| ≤ 1 := by
  cases x <;> norm_num [indicatorTrueBoolCost]

private noncomputable def constTrueStatPolicy : MDP.StationaryPolicy Bool Bool :=
  fun _ ↦ PMF.pure true

private lemma pureTrueBoolKernel_mem_rnKernelAmbiguitySet :
    pureTrueBoolKernel ∈ rnKernelAmbiguitySet uniformBoolKernel (fun _ _ ↦ (1 / 2 : ℝ)⁻¹) := by
  rw [mem_rnKernelAmbiguitySet_iff]; intro x a x'
  cases x' <;>
    simp only [pureTrueBoolKernel_apply, ↓reduceIte, ENNReal.toReal_one,
      uniformBoolKernel_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Bool.false_eq_true, ENNReal.toReal_zero] <;> norm_num

private lemma trajMeasure_init_ne_false_eq_zero (P : Bool → Bool → PMF Bool)
    (π : MDP.HistoryPolicy Bool Bool) :
    MDP.trajMeasure P π false {ω | (ω 0).1 ≠ false} = 0 := by
  classical
  have hmap := MDP.map_trajMeasure_eq_prefixPMF P π false 0
  let S0 : Set (MDP.History Bool Bool 0) := {h | h ≠ false}
  have h0 : (MDP.prefixPMF P π false 0).toMeasure S0 = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with h1
    · rw [prefixPMF_zero_apply]
      simp [show histInit0 h ≠ false from h1]
    · rfl
  have hpre : (Measure.map (MDP.trajToHistory 0) (MDP.trajMeasure P π false)) S0 =
      (MDP.prefixPMF P π false 0).toMeasure S0 := by rw [hmap]
  rw [Measure.map_apply (MDP.measurable_trajToHistory 0) (MeasurableSet.of_discrete), h0] at hpre
  exact hpre

private lemma integral_pureTrueBoolKernel_eq_one (π : MDP.HistoryPolicy Bool Bool) :
    ∫ ω, MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω
      ∂(MDP.trajMeasure pureTrueBoolKernel π false) = 1 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have h_eval0 : ∀ᵐ ω ∂(MDP.trajMeasure pureTrueBoolKernel π false), (ω 0).1 = false := by
    rw [ae_iff]; exact trajMeasure_init_ne_false_eq_zero pureTrueBoolKernel π
  have h_eval_pos : ∀ t : ℕ,
      ∀ᵐ ω ∂(MDP.trajMeasure pureTrueBoolKernel π false), (ω (t + 1)).1 = true := fun t ↦ by
    have hmap := MDP.map_trajMeasure_eq_prefixPMF pureTrueBoolKernel π false (t + 1)
    let Sbad : Set (MDP.History Bool Bool (t + 1)) := {h | h.lastState ≠ true}
    have hSbad_zero : (MDP.prefixPMF pureTrueBoolKernel π false (t + 1)).toMeasure Sbad = 0 := by
      rw [PMF.toMeasure_apply_fintype]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hbad
      · rw [prefixPMF_succ_apply, pureTrueBoolKernel_apply]
        change _ * (_ * if h.lastState = true then 1 else 0) = 0
        simp [show h.lastState ≠ true from hbad]
      · rfl
    have hpre : (Measure.map (MDP.trajToHistory (t + 1))
        (MDP.trajMeasure pureTrueBoolKernel π false)) Sbad =
        (MDP.prefixPMF pureTrueBoolKernel π false (t + 1)).toMeasure Sbad := by rw [hmap]
    rw [Measure.map_apply (MDP.measurable_trajToHistory (t + 1)) (MeasurableSet.of_discrete),
      hSbad_zero] at hpre
    rw [ae_iff]; exact hpre
  have hae_all : ∀ᵐ ω ∂(MDP.trajMeasure pureTrueBoolKernel π false),
      (ω 0).1 = false ∧ ∀ t : ℕ, (ω (t + 1)).1 = true :=
    h_eval0.and (ae_all_iff.mpr h_eval_pos)
  have hae_ret : ∀ᵐ ω ∂(MDP.trajMeasure pureTrueBoolKernel π false),
      MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω = 1 := by
    filter_upwards [hae_all] with ω ⟨h0, hsucc⟩
    rw [MDP.discountedReturn_apply,
      (MDP.summable_discountedReturn hγ₀ hγ₁ abs_indicatorTrueBoolCost_le ω).tsum_eq_zero_add]
    have hterm0 : (1 / 2 : ℝ) ^ 0 * indicatorTrueBoolCost (ω 0).1 (ω 0).2 = 0 := by
      simp [indicatorTrueBoolCost, h0]
    have hterms : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 1) *
        indicatorTrueBoolCost (ω (t + 1)).1 (ω (t + 1)).2) =
        fun t : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
      ext t
      have hcost : indicatorTrueBoolCost (ω (t + 1)).1 (ω (t + 1)).2 = 1 := by
        simp [indicatorTrueBoolCost, hsucc t]
      rw [hcost, mul_one, pow_succ']
    rw [hterm0, zero_add, hterms, tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁]; norm_num
  rw [integral_congr_ae hae_ret, integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma one_le_kernelRobustCVaRPolicyVal_bool (π : MDP.HistoryPolicy Bool Bool) :
    1 ≤ kernelRobustCVaRPolicyVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2)
      π false := by
  rw [kernelRobustCVaRPolicyVal_apply, Set.image_singleton, csSup_singleton]
  have hbdd : BddAbove ((fun Q : Bool → Bool → PMF Bool ↦
      ∫ ω, MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω ∂MDP.trajMeasure Q π false) ''
        rnKernelAmbiguitySet uniformBoolKernel (fun _ _ ↦ (1 / 2 : ℝ)⁻¹)) :=
    ⟨max 1 0 / (1 - 1 / 2), by
      rintro _ ⟨Q, _, rfl⟩
      exact (le_abs_self _).trans (abs_integral_discountedReturn_le (by norm_num) (by norm_num)
        abs_indicatorTrueBoolCost_le (MDP.trajMeasure Q π false))⟩
  exact (integral_pureTrueBoolKernel_eq_one π).symm.trans_le
    (le_csSup hbdd ⟨pureTrueBoolKernel, pureTrueBoolKernel_mem_rnKernelAmbiguitySet, rfl⟩)

private lemma discountedReturn_indicatorTrueBoolCost_le_three_term (ω : ℕ → Bool × Bool) :
    MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω ≤
      indicatorTrueBoolCost (ω 0).1 (ω 0).2 +
        (1 / 2 : ℝ) * indicatorTrueBoolCost (ω 1).1 (ω 1).2 +
        (1 / 4 : ℝ) * indicatorTrueBoolCost (ω 2).1 (ω 2).2 + 1 / 4 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hsum : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t *
      indicatorTrueBoolCost (ω t).1 (ω t).2) :=
    MDP.summable_discountedReturn hγ₀ hγ₁ abs_indicatorTrueBoolCost_le ω
  have hgeo : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one hγ₀ hγ₁
  rw [MDP.discountedReturn_apply, ← hsum.sum_add_tsum_nat_add 3,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have htail : (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) *
      indicatorTrueBoolCost (ω (t + 3)).1 (ω (t + 3)).2) ≤ 1 / 4 := by
    calc (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) *
            indicatorTrueBoolCost (ω (t + 3)).1 (ω (t + 3)).2)
        ≤ ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 3) := by
          refine (hsum.comp_injective (add_left_injective 3)).tsum_le_tsum (fun t ↦ ?_)
            (hgeo.comp_injective (add_left_injective 3))
          have hle1 : indicatorTrueBoolCost (ω (t + 3)).1 (ω (t + 3)).2 ≤ 1 := by
            cases (ω (t + 3)).1 <;> norm_num [indicatorTrueBoolCost]
          exact mul_le_of_le_one_right (by positivity) hle1
      _ = (1 / 8 : ℝ) * ∑' t : ℕ, (1 / 2 : ℝ) ^ t := by
          rw [← tsum_mul_left]; refine tsum_congr fun t ↦ by ring
      _ = 1 / 4 := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁]; norm_num
  norm_num at htail ⊢; linarith

private lemma prefixPMF_uniformBoolKernel_two_true_true (π : MDP.HistoryPolicy Bool Bool) :
    ((MDP.prefixPMF uniformBoolKernel π false 2).toMeasure
      {h : MDP.History Bool Bool 2 | histInit2 h = false ∧ h.1.2.2 = true ∧ h.2.2 = true}).toReal =
      1 / 4 := by
  let E₂ : Set (MDP.History Bool Bool 2) :=
    {h : MDP.History Bool Bool 2 | histInit2 h = false ∧ h.1.2.2 = true ∧ h.2.2 = true}
  have hpmf1 : ∀ h₁ : MDP.History Bool Bool 1,
      MDP.prefixPMF uniformBoolKernel π false 1 h₁ =
        if histInit1 h₁ = false then (π 0 false (histAct h₁)) * (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro h₁
    rw [prefixPMF_succ_apply, prefixPMF_zero_apply, uniformBoolKernel_apply]
    split_ifs with h01 h02 h03
    · rw [show histPrev h₁ = false from h01, one_mul]
    · exact (h02 h01).elim
    · exact (h01 h03).elim
    · rw [zero_mul]
  have hpmf2 : ∀ h₂ : MDP.History Bool Bool 2,
      MDP.prefixPMF uniformBoolKernel π false 2 h₂ =
        if histInit2 h₂ = false then
          (π 0 false h₂.1.2.1) * (2 : ℝ≥0∞)⁻¹ * (π 1 h₂.1 h₂.2.1) * (2 : ℝ≥0∞)⁻¹
        else 0 := by
    intro h₂
    rw [prefixPMF_succ_apply, hpmf1 (histPrev h₂), uniformBoolKernel_apply]
    split_ifs with h01 h02 h03
    · change (π 0 false h₂.1.2.1 * 2⁻¹) * (π 1 h₂.1 h₂.2.1 * 2⁻¹) = _; ring
    · exact (h02 h01).elim
    · exact (h01 h03).elim
    · ring
  rw [PMF.toMeasure_apply_fintype]
  have hsum : (∑ h₂ : MDP.History Bool Bool 2,
      E₂.indicator (MDP.prefixPMF uniformBoolKernel π false 2) h₂) =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    have h0 : (π 0 false true) + (π 0 false false) = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using (π 0 false).tsum_coe
    have h1t : (π 1 (false, true, true) true) + (π 1 (false, true, true) false) = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using (π 1 (false, true, true)).tsum_coe
    have h1f : (π 1 (false, false, true) true) + (π 1 (false, false, true) false) = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using (π 1 (false, false, true)).tsum_coe
    simp_rw [Set.indicator_apply, E₂, Set.mem_ofPred_eq, hpmf2]
    rw [show (∑ h₂ : MDP.History Bool Bool 2, _) =
      ∑ h₂ : (Bool × Bool × Bool) × Bool × Bool, _ from rfl, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [histInit2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      false_and, and_false, and_self, add_zero, zero_add]
    calc (π 0 false true * 2⁻¹ * π 1 (false, true, true) true * 2⁻¹ +
            π 0 false true * 2⁻¹ * π 1 (false, true, true) false * 2⁻¹) +
          (π 0 false false * 2⁻¹ * π 1 (false, false, true) true * 2⁻¹ +
            π 0 false false * 2⁻¹ * π 1 (false, false, true) false * 2⁻¹)
        = (π 0 false true * (π 1 (false, true, true) true + π 1 (false, true, true) false) +
            π 0 false false * (π 1 (false, false, true) true + π 1 (false, false, true) false)) *
            (2⁻¹ * 2⁻¹) := by ring
      _ = 2⁻¹ * 2⁻¹ := by rw [h1t, h1f, mul_one, mul_one, h0, one_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num

private lemma robustCVaRPolicyVal_uniformBoolKernel_le (π : MDP.HistoryPolicy Bool Bool) :
    robustCVaRPolicyVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) π false ≤
      7 / 8 := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal {uniformBoolKernel}
      hγ₀ hγ₁ abs_indicatorTrueBoolCost_le hα π false,
    dualTrajRobustCVaRPolicyVal_apply, Set.image_singleton, csSup_singleton]
  let μ := MDP.trajMeasure uniformBoolKernel π false
  refine csSup_le ⟨_, ⟨μ, self_mem_rnRiskBudget μ (by norm_num), rfl⟩⟩ ?_
  rintro _ ⟨Q, ⟨hQ_prob, hQμ, hrn⟩, rfl⟩
  let E : Set (ℕ → Bool × Bool) :=
    {ω | (ω 0).1 = false ∧ (ω 1).1 = true ∧ (ω 2).1 = true}
  have hE_meas : MeasurableSet E :=
    ((measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton false)).inter
      (((measurable_fst.comp (measurable_pi_apply 1)) (measurableSet_singleton true)).inter
        ((measurable_fst.comp (measurable_pi_apply 2)) (measurableSet_singleton true)))
  have hQ0 : ∀ᵐ ω ∂Q, (ω 0).1 = false := by
    rw [ae_iff]; exact hQμ (trajMeasure_init_ne_false_eq_zero uniformBoolKernel π)
  have hpt_ae : ∀ᵐ ω ∂Q,
      MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω ≤
        3 / 4 + E.indicator (fun _ ↦ (1 / 4 : ℝ)) ω := by
    filter_upwards [hQ0] with ω hω0
    have h3 := discountedReturn_indicatorTrueBoolCost_le_three_term ω
    have h0 : indicatorTrueBoolCost (ω 0).1 (ω 0).2 = 0 := by simp [hω0]
    have h1 : indicatorTrueBoolCost (ω 1).1 (ω 1).2 ≤ 1 := by cases (ω 1).1 <;> simp
    have h2 : indicatorTrueBoolCost (ω 2).1 (ω 2).2 ≤ 1 := by cases (ω 2).1 <;> simp
    rw [Set.indicator_apply]
    by_cases hE : ω ∈ E
    · simp only [hE, ↓reduceIte]; linarith
    · simp only [hE, ↓reduceIte, add_zero]
      simp only [E, Set.mem_ofPred_eq, hω0, true_and, not_and_or] at hE
      rcases hE with h1not | h2not
      · have h1_0 : indicatorTrueBoolCost (ω 1).1 (ω 1).2 = 0 := by
          simp [Bool.eq_false_iff.mpr h1not]
        linarith
      · have h2_0 : indicatorTrueBoolCost (ω 2).1 (ω 2).2 = 0 := by
          simp [Bool.eq_false_iff.mpr h2not]
        linarith
  have hZ_int : Integrable (MDP.discountedReturn indicatorTrueBoolCost (1 / 2)) Q :=
    (integrable_exp_mul_of_measurable_of_bdd Q 1
      (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ abs_indicatorTrueBoolCost_le)
      ⟨max 1 0 / (1 - 1 / 2),
        MDP.abs_discountedReturn_le hγ₀ hγ₁ abs_indicatorTrueBoolCost_le⟩).1
  have hbound_int : Integrable (fun ω ↦ (3 / 4 : ℝ) + E.indicator (fun _ ↦ (1 / 4 : ℝ)) ω) Q :=
    (integrable_const (3 / 4 : ℝ)).add ((integrable_const (1 / 4 : ℝ)).indicator hE_meas)
  have hint_le : ∫ ω, MDP.discountedReturn indicatorTrueBoolCost (1 / 2) ω ∂Q ≤
      3 / 4 + (1 / 4 : ℝ) * (Q E).toReal := by
    refine (integral_mono_ae hZ_int hbound_int hpt_ae).trans_eq ?_
    rw [integral_add (integrable_const (3 / 4 : ℝ))
      ((integrable_const (1 / 4 : ℝ)).indicator hE_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm (Q.real E), Measure.real]
  have hμE : (μ E).toReal = 1 / 4 := by
    let E₂ : Set (MDP.History Bool Bool 2) :=
      {h : MDP.History Bool Bool 2 | histInit2 h = false ∧ h.1.2.2 = true ∧ h.2.2 = true}
    have hmap := MDP.map_trajMeasure_eq_prefixPMF uniformBoolKernel π false 2
    have hpre : ((Measure.map (MDP.trajToHistory 2)
        (MDP.trajMeasure uniformBoolKernel π false)) E₂).toReal =
        ((MDP.prefixPMF uniformBoolKernel π false 2).toMeasure E₂).toReal := by rw [hmap]
    rw [Measure.map_apply (MDP.measurable_trajToHistory 2) (MeasurableSet.of_discrete),
      prefixPMF_uniformBoolKernel_two_true_true π] at hpre
    exact hpre
  have hQE_le : (Q E).toReal ≤ 2 * (μ E).toReal := by
    have hQ_eq := Measure.withDensity_rnDeriv_eq Q μ hQμ
    have hle_enn : Q E ≤ ∫⁻ ω in E, (2 : ℝ≥0∞) ∂μ := by
      conv_lhs => rw [← hQ_eq, withDensity_apply _ hE_meas]
      refine setLIntegral_mono_ae aemeasurable_const ?_
      filter_upwards [hrn, Q.rnDeriv_lt_top μ] with ω hω htop _
      rw [← ENNReal.ofReal_toReal htop.ne]
      exact (ENNReal.ofReal_le_ofReal hω).trans_eq (by norm_num)
    rw [setLIntegral_const] at hle_enn
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (measure_ne_top μ E))
      hle_enn).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat])
  linarith

/-- **Strict discrepancy between trajectory-level and kernel-level dual robust $\mathrm{CVaR}$
(`\eqref{eq:dual_prob}`)** on `S = Bool`, `A = Bool`: for every policy $\pi$, the trajectory-level
robust $\mathrm{CVaR}_{1/2}$ is at most $7/8$, whereas the kernel-level formulation is at least
$1$. -/
theorem robustCVaRPolicyVal_lt_kernelRobustCVaRPolicyVal_bool (π : MDP.HistoryPolicy Bool Bool) :
    robustCVaRPolicyVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) π false <
      kernelRobustCVaRPolicyVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2)
        π false :=
  (robustCVaRPolicyVal_uniformBoolKernel_le π).trans_lt
    ((by norm_num : (7 / 8 : ℝ) < 1).trans_le (one_le_kernelRobustCVaRPolicyVal_bool π))

/-- Existential witness on `Bool` showing that the kernel-level dual formulation in
`\eqref{eq:dual_prob}` can strictly exceed the trajectory-level primal/dual robust
$\mathrm{CVaR}$ objective. -/
theorem exists_kernelRobustCVaRPolicyVal_gt_robustCVaRPolicyVal_bool :
    ∃ (Pcal : Set (Bool → Bool → PMF Bool)) (C : Bool → Bool → ℝ) (γ α : ℝ)
      (π : MDP.HistoryPolicy Bool Bool) (x₀ : Bool),
      Pcal.Nonempty ∧ 0 ≤ γ ∧ γ < 1 ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      robustCVaRPolicyVal Pcal C γ α π x₀ < kernelRobustCVaRPolicyVal Pcal C γ α π x₀ :=
  ⟨{uniformBoolKernel}, indicatorTrueBoolCost, 1 / 2, 1 / 2,
    constTrueStatPolicy.toHistoryPolicy, false, Set.singleton_nonempty _, by norm_num,
    by norm_num, ⟨by norm_num, by norm_num⟩,
    robustCVaRPolicyVal_lt_kernelRobustCVaRPolicyVal_bool _⟩

/-- **Strict discrepancy between optimal trajectory-level and kernel-level robust $\mathrm{CVaR}$
values** on `S = Bool`, `A = Bool`. -/
theorem robustCVaROptVal_lt_kernelRobustCVaROptVal_bool :
    robustCVaROptVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) false <
      kernelRobustCVaROptVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) false := by
  let π₀ : MDP.HistoryPolicy Bool Bool := constTrueStatPolicy.toHistoryPolicy
  have hbdd : BddBelow (Set.range fun π : MDP.HistoryPolicy Bool Bool ↦
      robustCVaRPolicyVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) π false) :=
    ⟨-(max 1 0 / (1 - 1 / 2)), by
      rintro _ ⟨π, rfl⟩
      exact (abs_le.mp (abs_robustCVaRPolicyVal_le (Set.singleton_nonempty _) (by norm_num)
        (by norm_num) abs_indicatorTrueBoolCost_le ⟨by norm_num, by norm_num⟩ π false)).1⟩
  have hle : robustCVaROptVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) false ≤
      7 / 8 := by
    rw [robustCVaROptVal_apply]
    exact (csInf_le hbdd ⟨π₀, rfl⟩).trans (robustCVaRPolicyVal_uniformBoolKernel_le π₀)
  have hge : 1 ≤
      kernelRobustCVaROptVal {uniformBoolKernel} indicatorTrueBoolCost (1 / 2) (1 / 2) false := by
    rw [kernelRobustCVaROptVal_apply]
    refine le_csInf ⟨_, ⟨π₀, rfl⟩⟩ ?_
    rintro _ ⟨π, rfl⟩; exact one_le_kernelRobustCVaRPolicyVal_bool π
  exact hle.trans_lt ((by norm_num : (7 / 8 : ℝ) < 1).trans_le hge)

end TrajectoryVsKernelDiscrepancy

end Papers.arxiv_2405_01718
