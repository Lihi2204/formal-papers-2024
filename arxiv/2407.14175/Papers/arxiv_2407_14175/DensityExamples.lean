module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.DensityApproximation
public import Papers.arxiv_2407_14175.DensityBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Return-Density Examples: Geometric Hitting-Time MDP and Coin-Toss MDPs

This module formalizes Section 5.2 Examples 1 and 2 (`\label{sec:densities}`, lines 871–883) of
`arXiv:2407.14175v1`, covering geometric hitting times with bounded and Hölder-continuous return
densities (`geomHittingMDP`) and coin-toss MDPs exhibiting uniform vs. singular return laws
(`bernoulliCoinMDP`), together with a concrete joint witness for Section 5 density bounds.

## Main declarations

- `Papers.«arxiv-2407.14175».geomGset`, `Papers.«arxiv-2407.14175».geomHittingMDP`,
  `Papers.«arxiv-2407.14175».geomHittingMDP_hittingTime_prob`,
  `Papers.«arxiv-2407.14175».geomHittingMDP_hittingTimeMgf_lt_top_iff`,
  `Papers.«arxiv-2407.14175».geomHittingMDP_returnDist_eq_withDensity`,
  `Papers.«arxiv-2407.14175».geomHittingMDP_returnPdf_bounded_of_lt`,
  `Papers.«arxiv-2407.14175».geomHittingMDP_returnPdf_holder_of_lt`: Example 1.
- `Papers.«arxiv-2407.14175».bernoulliCoinReward`,
  `Papers.«arxiv-2407.14175».bernoulliCoinMDP`,
  `Papers.«arxiv-2407.14175».bernoulliCoinMDP_fair_returnDist_eq_uniform`,
  `Papers.«arxiv-2407.14175».bernoulliCoinMDP_holderWith_cdf`,
  `Papers.«arxiv-2407.14175».bernoulliCoinMDP_not_hasPDF`: Example 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`), Section 5.2
(`\label{sec:densities}`, lines 871–883).

## Formalization notes

None for the Section 5.2 examples.
-/

public section
noncomputable section

open ENNReal (ofReal)
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

private lemma cdf_sub_cdf_eq_measureReal_Ioc (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a ≤ b) : cdf ν b - cdf ν a = ν.real (Ioc a b) := by
  rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring

/-! ### 5. Section 5.2 Examples: Geometric Hitting-Time MDP and Coin-Toss MDPs -/

/-- Hitting set $\mathcal{G} = \{(0,0,1),(1,0,1)\}$ for Example 1 (`\label{sec:densities}`). -/
def geomGset : Set (Fin 2 × Unit × Fin 2) := {(0, (), 1), (1, (), 1)}
lemma mem_geomGset_iff (tr : Fin 2 × Unit × Fin 2) : tr ∈ geomGset ↔ tr.2.2 = 1 := by
  rcases tr with ⟨s, ⟨⟩, s'⟩; unfold geomGset
  simp only [mem_insert_iff, mem_singleton_iff]; revert s s'; decide
/-- Example 1 (`\label{sec:densities}`, lines 871–877): two-state geometric hitting-time MDP. -/
def geomHittingMDP (α γ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (p₁ : PMF
    (Fin 2)) (μ₁ : ProbabilityMeasure ℝ) : DistributionalMDP (Fin 2) Unit where
  p s _ := if s = 0 then PMF.ofFintype
      (fun s' : Fin 2 ↦ if s' = 0 then ofReal (1 - α) else ofReal α)
      (by simp only [Fin.sum_univ_two, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide]
          rw [← ENNReal.ofReal_add (by linarith) hα0.le, sub_add_cancel, ENNReal.ofReal_one])
    else p₁
  π _ := PMF.pure (); γ := γ; γ_pos := hγ0; γ_lt_one := hγ1
  r _ _ s' := if s' = 0 then diracProb 0 else μ₁
/-- Geometric hitting-time law $\mathbb{P}_0[\tau_{\mathcal{G}}=k] = \alpha(1-\alpha)^k$
(`\label{sec:densities}`). -/
theorem geomHittingMDP_hittingTime_prob {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 :
    γ < 1) (p₁ : PMF (Fin 2)) (μ₁ : ProbabilityMeasure ℝ) (k : ℕ) : (geomHittingMDP α γ hα0 hα1
    hγ0 hγ1 p₁ μ₁).mdpPathMeasure 0 {ω | hittingTime geomGset ω = (k : ℕ∞)} = ofReal (α * (1 - α)
    ^ k) := by
  let mdp := geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁; induction k with
  | zero =>
    have hmU : MeasurableSet {tr : MdpTransition (Fin 2) Unit | tr.nextState = 1} := .of_discrete
    have hpre : {ω : MdpOutcome (Fin 2) Unit | hittingTime geomGset ω = ((0 : ℕ) : ℕ∞)} =
        decomposeStep ⁻¹' ({tr | tr.nextState = 1} ×ˢ (Set.univ ×ˢ Set.univ)) := by
      ext ω; rw [mem_ofPred, hittingTime_eq_nat_iff, mem_geomGset_iff]; simp [decomposeStep_def]
    change mdp.mdpPathMeasure 0 {ω | hittingTime geomGset ω = ((0 : ℕ) : ℕ∞)} = _; rw [hpre, ←
      Measure.map_apply measurable_decomposeStep (hmU.prod (MeasurableSet.univ.prod
      MeasurableSet.univ)), mdp.mdpPathMeasure_decompose 0]; simp [Fin.sum_univ_two,
      Measure.prod_prod, Measure.dirac_apply' _ hmU, DistributionalMDP.transitionEWeight_def, mdp,
      geomHittingMDP]
  | succ k ih =>
    have hmU : MeasurableSet {tr : MdpTransition (Fin 2) Unit | tr.nextState = 0} := .of_discrete
    have hmW : MeasurableSet {ω' : MdpOutcome (Fin 2) Unit | hittingTime geomGset ω' = (k : ℕ∞)} :=
      (MeasurableSet.of_discrete : MeasurableSet {(k : ℕ∞)}).preimage (measurable_hittingTime _)
    have hfin2_ne_one (x : Fin 2) : x ≠ 1 ↔ x = 0 := by revert x; decide
    have hpre : {ω : MdpOutcome (Fin 2) Unit | hittingTime geomGset ω = ((k + 1 : ℕ) : ℕ∞)} =
      decomposeStep ⁻¹' ({tr | tr.nextState = 0} ×ˢ (Set.univ ×ˢ {ω' | hittingTime geomGset ω' =
        (k : ℕ∞)})) := by
      ext ω; simp only [mem_ofPred, mem_preimage, mem_prod, mem_univ, true_and, decomposeStep_def,
        shiftPath_def, hittingTime_eq_nat_iff, mem_geomGset_iff, hfin2_ne_one]; refine ⟨fun ⟨hk1,
        hall⟩ ↦ ⟨hall 0 (Nat.zero_lt_succ k), hk1, fun j hj ↦ hall (j + 1) (Nat.succ_lt_succ hj)⟩,
        fun ⟨h0, hk1, hall⟩ ↦ ⟨hk1, fun j hj ↦ ?_⟩⟩
      cases j with | zero => exact h0 | succ m => exact hall m (Nat.lt_of_succ_lt_succ hj)
    change mdp.mdpPathMeasure 0 {ω | hittingTime geomGset ω = ((k + 1 : ℕ) : ℕ∞)} = _; rw [hpre, ←
      Measure.map_apply measurable_decomposeStep (hmU.prod (MeasurableSet.univ.prod hmW)),
      mdp.mdpPathMeasure_decompose 0]; simp only [Fintype.sum_unique, Fin.sum_univ_two,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.dirac_apply' _ hmU]; rw [indicator_of_mem (rfl : (⟨0, default, 0⟩
      : MdpTransition (Fin 2) Unit) ∈ _), indicator_of_notMem
      (by decide : (⟨0, default, 1⟩ : MdpTransition (Fin 2) Unit) ∉ _)]; simp only [Pi.one_apply,
      measure_univ, one_mul, zero_mul, mul_zero, add_zero]; change mdp.transitionEWeight 0 () 0 *
      mdp.mdpPathMeasure 0 _ = _; rw [ih, DistributionalMDP.transitionEWeight_def]; simp only
      [mdp, geomHittingMDP, PMF.pure_apply, ↓reduceIte, PMF.ofFintype_apply, one_mul, ←
      ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le)]; congr 1; ring
/-- Finiteness criterion $\Psi(z) < \infty \iff e^z (1 - \alpha) < 1$ (`\label{sec:densities}`). -/
theorem geomHittingMDP_hittingTimeMgf_lt_top_iff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 <
    γ) (hγ1 : γ < 1) (p₁ : PMF (Fin 2)) (μ₁ : ProbabilityMeasure ℝ) (z : ℝ) : (geomHittingMDP α γ
    hα0 hα1 hγ0 hγ1 p₁ μ₁).hittingTimeMgf geomGset 0 z < ∞ ↔ Real.exp z * (1 - α) < 1 := by
  let mdp := geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁
  let E (k : ℕ) : Set (MdpOutcome (Fin 2) Unit) := {ω | hittingTime geomGset ω = (k : ℕ∞)}
  have hEk (k : ℕ) : mdp.mdpPathMeasure 0 (E k) = ofReal (α * (1 - α) ^ k) :=
    geomHittingMDP_hittingTime_prob hα0 hα1 hγ0 hγ1 p₁ μ₁ k
  have hmE (k : ℕ) : MeasurableSet (E k) :=
    (MeasurableSet.of_discrete : MeasurableSet {(k : ℕ∞)}).preimage (measurable_hittingTime _)
  have hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ (hi : _ = _) (hj : _ = _) ↦
      hij (Nat.cast_injective (hi.symm.trans hj))
  have hunion : {ω | hittingTime geomGset ω < ⊤} = ⋃ k : ℕ, E k := by
    ext ω; simp only [mem_ofPred, mem_iUnion, E]
    exact ⟨fun h ↦ ⟨(hittingTime geomGset ω).toNat, (ENat.natCast_toNat h.ne).symm⟩, fun ⟨k, hk⟩ ↦
      hk ▸ ENat.natCast_lt_top k⟩
  have hae_lt : ∀ᵐ ω ∂(mdp.mdpPathMeasure 0), hittingTime geomGset ω < ⊤ := by
    have hprob1 : mdp.mdpPathMeasure 0 {ω | hittingTime geomGset ω < ⊤} = 1 := by
      rw [hunion, measure_iUnion hdisj hmE]; simp_rw [hEk]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
        ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left α), tsum_mul_left,
        tsum_geometric_of_lt_one (by linarith) (by linarith),
        show α * (1 - (1 - α))⁻¹ = 1 by ring_nf; exact mul_inv_cancel₀ hα0.ne', ENNReal.ofReal_one]
    have hsum := measure_add_measure_compl (μ := mdp.mdpPathMeasure 0) (hunion ▸
      MeasurableSet.iUnion hmE)
    rw [hprob1, measure_univ] at hsum; exact ae_iff.mpr ((ENNReal.add_right_inj
      ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm))
  have hmgf_eq : mdp.hittingTimeMgf geomGset 0 z = ofReal α * (1 - ofReal (Real.exp z * (1 -
      α)))⁻¹ := by
    rw [DistributionalMDP.hittingTimeMgf_def]
    have hae_eq : (fun ω ↦ if hittingTime geomGset ω = ⊤ then if 0 < z then ∞ else if z = 0 then 1
      else 0 else ofReal (Real.exp (z * ((hittingTime geomGset ω).toNat : ℝ))))
      =ᵐ[mdp.mdpPathMeasure 0] fun ω ↦ ∑' k : ℕ, (E k).indicator (fun _ ↦ ofReal (Real.exp (z *
        (k : ℝ)))) ω := by
      filter_upwards [hae_lt] with ω hω
      rw [ite_eq_right hω.ne]; lift hittingTime geomGset ω to ℕ using hω.ne with k₀ hk₀
      rw [tsum_eq_single k₀]
      · have hm : ω ∈ E k₀ := hk₀.symm; rw [indicator_of_mem hm, ENat.toNat_natCast]
      · exact fun k hk ↦ indicator_of_notMem (s := E k) (fun h ↦ hk (Nat.cast_injective
          (h.symm.trans hk₀.symm))) _
    rw [lintegral_congr_ae hae_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hmE
      k)).aemeasurable]
    simp_rw [fun k : ℕ ↦ show (∫⁻ ω, (E k).indicator (fun _ ↦ ofReal (Real.exp (z * (k : ℝ)))) ω
        ∂(mdp.mdpPathMeasure 0)) = ofReal α * (ofReal (Real.exp z * (1 - α))) ^ k by
      rw [lintegral_indicator_const (hmE k), hEk, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ←
        ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hα0.le]; congr 1
      rw [mul_comm z, Real.exp_nat_mul, mul_pow]; ring]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [hmgf_eq, ENNReal.mul_lt_top_iff]; have hinv_ne0 : (1 - ofReal (Real.exp z * (1 - α)))⁻¹ ≠ 0
    := ENNReal.inv_ne_zero.mpr (tsub_le_self.trans_lt ENNReal.one_lt_top).ne; simp
    [ENNReal.ofReal_lt_top, (ENNReal.ofReal_pos.mpr hα0).ne', hinv_ne0, tsub_pos_iff_lt]
/-- In Example 1, $\mathbb{E}_0[\tau_{\mathcal{G}}] < \infty$ (`\label{sec:densities}`). -/
theorem geomHittingMDP_hittingTime_lintegral_ne_top {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0
    < γ) (hγ1 : γ < 1) (p₁ : PMF (Fin 2)) (μ₁ : ProbabilityMeasure ℝ) : (∫⁻ ω, (hittingTime
    geomGset ω : ℝ≥0∞) ∂((geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).mdpPathMeasure 0)) ≠ ∞ := by
  let z₀ : ℝ := Real.log ((1 - α / 2) / (1 - α))
  have hz₀ : 0 < z₀ := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hprod : Real.exp z₀ * (1 - α) < 1 := by
    dsimp [z₀]; rw [Real.exp_log (div_pos (by linarith) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]; linarith
  exact (geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).hittingTime_lintegral_ne_top_of_mgf_ne_top hz₀
    ((geomHittingMDP_hittingTimeMgf_lt_top_iff hα0 hα1 hγ0 hγ1 p₁ μ₁ z₀).mpr hprod).ne
/-- Example 1 (`\label{sec:densities}`, lines 871–877): two-state geometric hitting-time MDP. -/
theorem geomHittingMDP_returnDist_eq_withDensity {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 <
    γ) (hγ1 : γ < 1) (p₁ : PMF (Fin 2)) {μ₁ : ProbabilityMeasure ℝ} {f : ℝ → ℝ} (hlog₁ :
    Integrable (fun x : ℝ ↦ Real.log (max 1 |x|)) (μ₁ : Measure ℝ)) (hf_meas : Measurable f)
    (hf_nn : ∀ u : ℝ, 0 ≤ f u) (hμ₁ : (μ₁ : Measure ℝ) = volume.withDensity (fun u ↦ ofReal (f
    u))) : ((geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).returnDist 0 : Measure ℝ) =
    volume.withDensity (fun x ↦ ofReal ((geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).returnPdf
    geomGset (fun _ ↦ f) 0 x)) := by
  let mdp := geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁; have hlog : mdp.HasLogMoment := by
    rw [DistributionalMDP.hasLogMoment_iff]; intro s a s'; by_cases hs' : s' = 0
    · subst hs'; simpa [mdp, geomHittingMDP, coe_diracProb] using
        (integrable_dirac (f := fun x : ℝ ↦ Real.log (max 1 |x|)) (a := 0) (by simp))
    · simpa [mdp, geomHittingMDP, hs'] using hlog₁
  exact mdp.returnDist_eq_withDensity_returnPdf hlog
    (geomHittingMDP_hittingTime_lintegral_ne_top hα0 hα1 hγ0 hγ1 p₁ μ₁) (fun _ _ ↦ hf_meas)
    (fun _ _ ↦ hf_nn) fun tr htr ↦
      by simpa [mdp, geomHittingMDP, (mem_geomGset_iff tr).mp htr] using hμ₁
/-- Example 1 (`\label{sec:densities}`, lines 871–877): two-state geometric hitting-time MDP. -/
theorem geomHittingMDP_returnPdf_bounded_of_lt {α γ M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 <
    γ) (hγ1 : γ < 1) (hM : 0 ≤ M) (hlt : 1 - α < γ) (p₁ : PMF (Fin 2)) (μ₁ : ProbabilityMeasure ℝ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ u : ℝ, 0 ≤ f u) (hf_le : ∀ u : ℝ, f u ≤ M) : ∃
    B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, (geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).returnPdf geomGset (fun _ ↦
    f) 0 x ≤ B := by
  let mdp := geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁
  have hmgf : mdp.hittingTimeMgf geomGset 0 (Real.log (1 / γ)) ≠ ∞ := by
    refine ((geomHittingMDP_hittingTimeMgf_lt_top_iff hα0 hα1 hγ0 hγ1 p₁ μ₁ _).mpr ?_).ne
    rw [Real.exp_log (one_div_pos.mpr hγ0), one_div_mul_eq_div, div_lt_one hγ0]; exact hlt
  exact ⟨M * (mdp.hittingTimeMgf geomGset 0 (Real.log (1 / γ))).toReal, by positivity, fun x ↦
    mdp.returnPdf_le_of_bounded hM (fun _ _ ↦ hf_meas) (fun _ _ ↦ hf_nn) (fun _ _ ↦ hf_le) hmgf x⟩
/-- Example 1 (`\label{sec:densities}`, lines 871–877): two-state geometric hitting-time MDP. -/
theorem geomHittingMDP_returnPdf_holder_of_lt {α γ C τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 <
    γ) (hγ1 : γ < 1) (hC : 0 ≤ C) (hτ : 0 < τ) (hlt : 1 - α < γ ^ (τ + 1)) (p₁ : PMF (Fin 2)) {μ₁
    : ProbabilityMeasure ℝ} {f : ℝ → ℝ} (hf_nn : ∀ u : ℝ, 0 ≤ f u) (hμ₁ : (μ₁ : Measure ℝ) =
    volume.withDensity (fun u ↦ ofReal (f u))) (hf_hold : ∀ u v : ℝ, |f u - f v| ≤ C * |u - v| ^
    τ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, |(geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).returnPdf
    geomGset (fun _ ↦ f) 0 x - (geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁).returnPdf geomGset (fun
    _ ↦ f) 0 y| ≤ K * |x - y| ^ τ := by
  let mdp := geomHittingMDP α γ hα0 hα1 hγ0 hγ1 p₁ μ₁
  have hmgf : mdp.hittingTimeMgf geomGset 0 ((τ + 1) * Real.log (1 / γ)) ≠ ∞ := by
    refine ((geomHittingMDP_hittingTimeMgf_lt_top_iff hα0 hα1 hγ0 hγ1 p₁ μ₁ _).mpr ?_).ne
    have hexp : Real.exp ((τ + 1) * Real.log (1 / γ)) = (γ ^ (τ + 1))⁻¹ := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hγ0), one_div, Real.inv_rpow hγ0.le]
    rw [hexp, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hγ0 _), mul_one]; exact hlt
  refine ⟨C * (mdp.hittingTimeMgf geomGset 0 ((τ + 1) * Real.log (1 / γ))).toReal,
    by positivity, fun x y ↦ mdp.abs_returnPdf_sub_le_of_holder hC hτ (fun _ _ ↦ hf_nn)
      (fun tr htr ↦ ?_) (fun _ _ ↦ hf_hold) hmgf x y⟩
  simpa [mdp, geomHittingMDP, (mem_geomGset_iff tr).mp htr] using hμ₁
/-- Coin-toss reward distribution $q \delta_0 + (1 - q) \delta_1$ (`\label{sec:densities}`). -/
def bernoulliCoinReward (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : ProbabilityMeasure ℝ :=
  ⟨ofReal q • Measure.dirac 0 + ofReal (1 - q) • Measure.dirac 1, ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; rw [← ENNReal.ofReal_add hq0.le (sub_nonneg.mpr hq1.le),
      add_sub_cancel, ENNReal.ofReal_one]⟩⟩
@[simp] lemma coe_bernoulliCoinReward (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : (bernoulliCoinReward q
    hq0 hq1 : Measure ℝ) = ofReal q • Measure.dirac 0 + ofReal (1 - q) • Measure.dirac 1 := by
  unfold bernoulliCoinReward; rfl
private lemma bernoulliCoinReward_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : Set ℝ} (hs :
    MeasurableSet s) : (bernoulliCoinReward q hq0 hq1 : Measure ℝ) s = ofReal q * s.indicator 1 0
    + ofReal (1 - q) * s.indicator 1 1 := by
  simp [coe_bernoulliCoinReward, Measure.dirac_apply' _ hs]
/-- Example 2 (`\label{sec:densities}`, lines 881–883): single-state coin-toss MDP ($\gamma =
1/2$). -/
def bernoulliCoinMDP (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : DistributionalMDP Unit Unit where
  p _ _ := PMF.pure (); π _ := PMF.pure ()
  γ := 1 / 2; γ_pos := (by norm_num); γ_lt_one := (by norm_num)
  r _ _ _ := bernoulliCoinReward q hq0 hq1
@[simp] private lemma bernoulliCoinMDP_r (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : (bernoulliCoinMDP q
    hq0 hq1).r () () () = bernoulliCoinReward q hq0 hq1 := by unfold bernoulliCoinMDP; rfl
@[simp] private lemma bernoulliCoinMDP_γ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliCoinMDP q hq0 hq1).γ = 1 / 2 := by unfold bernoulliCoinMDP; rfl
/-- The atomic reward distribution $q \delta_0 + (1 - q) \delta_1$ has no Lebesgue PDF. -/
theorem not_hasPDF_bernoulliCoinReward {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ¬ HasPDF (id : ℝ → ℝ)
    ((bernoulliCoinMDP q hq0 hq1).r () () () : Measure ℝ) volume := by
  intro hpdf; have hmap := map_eq_withDensity_pdf (id : ℝ → ℝ)
    ((bernoulliCoinMDP q hq0 hq1).r () () () : Measure ℝ) volume; rw [Measure.map_id] at hmap
  have h0 : (bernoulliCoinReward q hq0 hq1 : Measure ℝ) {(0 : ℝ)} = 0 := by
    rw [← bernoulliCoinMDP_r q hq0 hq1, hmap]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  rw [bernoulliCoinReward_apply hq0 hq1 (measurableSet_singleton 0), indicator_of_mem (rfl : (0 :
    ℝ) ∈ {(0 : ℝ)}), indicator_of_notMem (by norm_num : (1 : ℝ) ∉ {(0 : ℝ)})] at h0
  simp at h0; linarith
/-- The coin-toss MDP satisfies `(A2.Fin)` (`HasFiniteSupportRewards`) with support `{0, 1}`. -/
theorem bernoulliCoinMDP_hasFiniteSupportRewards {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliCoinMDP q hq0 hq1).HasFiniteSupportRewards := by
  rw [DistributionalMDP.hasFiniteSupportRewards_def]
  intro s a s'
  refine ⟨{0, 1}, ?_⟩
  rw [bernoulliCoinMDP_r, bernoulliCoinReward_apply hq0 hq1 (Finset.measurableSet _).compl]
  simp
private lemma bernoulliCoinMDP_hasBoundedRewards {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliCoinMDP q hq0 hq1).HasBoundedRewards 0 1 := by
  rw [(bernoulliCoinMDP q hq0 hq1).hasBoundedRewards_def]; refine ⟨zero_le_one, fun ⟨⟩ ⟨⟩ ⟨⟩ ↦
    ae_iff.mpr ?_⟩; rw [bernoulliCoinMDP_r]
  change (bernoulliCoinReward q hq0 hq1 : Measure ℝ) ((Icc (0 : ℝ) 1)ᶜ) = 0; rw
    [bernoulliCoinReward_apply hq0 hq1 measurableSet_Icc.compl]; simp
private lemma bernoulliCoinMDP_hasLogMoment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
  (bernoulliCoinMDP q hq0 hq1).HasLogMoment := (bernoulliCoinMDP q hq0
  hq1).hasLogMoment_of_hasPolyMoment zero_lt_one ((bernoulliCoinMDP q hq0
  hq1).hasPolyMoment_of_hasExpMoment zero_lt_one zero_lt_one ((bernoulliCoinMDP q hq0
  hq1).hasExpMoment_of_hasBoundedRewards (bernoulliCoinMDP_hasBoundedRewards hq0 hq1)
  zero_le_one))
private lemma cdf_dbo_bernoulliCoinMDP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (η : Unit → ProbabilityMeasure ℝ) (x : ℝ) :
    cdf ↑((bernoulliCoinMDP q hq0 hq1).dbo η ()) x =
      q * cdf ↑(η ()) (2 * x) + (1 - q) * cdf ↑(η ()) (2 * x - 2) := by
  rw [DistributionalMDP.cdf_dbo_eq_integral, Fintype.sum_unique, Fintype.sum_unique]
  have htw : (bernoulliCoinMDP q hq0 hq1).transitionWeight () () () = 1 := by
    rw [DistributionalMDP.transitionWeight_def]; unfold bernoulliCoinMDP; simp
  have hrcdf (z : ℝ) : (bernoulliCoinMDP q hq0 hq1).rewardCdf () () ()
      (x - (bernoulliCoinMDP q hq0 hq1).γ * z) =
      q * (Iic (2 * x)).indicator 1 z + (1 - q) * (Iic (2 * x - 2)).indicator 1 z := by
    rw [DistributionalMDP.rewardCdf_apply, bernoulliCoinMDP_r, bernoulliCoinMDP_γ, cdf_eq_real,
      measureReal_def, bernoulliCoinReward_apply hq0 hq1 measurableSet_Iic]
    have h0 : ((0 : ℝ) ∈ Iic (x - 1 / 2 * z)) ↔ z ∈ Iic (2 * x) :=
      ⟨fun h ↦ mem_Iic.mpr (by linarith [mem_Iic.mp h]),
       fun h ↦ mem_Iic.mpr (by linarith [mem_Iic.mp h])⟩
    have h1 : ((1 : ℝ) ∈ Iic (x - 1 / 2 * z)) ↔ z ∈ Iic (2 * x - 2) :=
      ⟨fun h ↦ mem_Iic.mpr (by linarith [mem_Iic.mp h]),
       fun h ↦ mem_Iic.mpr (by linarith [mem_Iic.mp h])⟩
    by_cases hz1 : z ∈ Iic (2 * x - 2)
    · have hz0 : z ∈ Iic (2 * x) := mem_Iic.mpr (by linarith [mem_Iic.mp hz1])
      rw [indicator_of_mem (h0.mpr hz0), indicator_of_mem (h1.mpr hz1), indicator_of_mem hz0,
        indicator_of_mem hz1]; simp [ENNReal.toReal_add, ENNReal.toReal_ofReal hq0.le,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hq1.le)]
    · by_cases hz0 : z ∈ Iic (2 * x)
      · rw [indicator_of_mem (h0.mpr hz0), indicator_of_notMem (mt h1.mp hz1),
          indicator_of_mem hz0, indicator_of_notMem hz1]; simp [ENNReal.toReal_ofReal hq0.le]
      · rw [indicator_of_notMem (mt h0.mp hz0), indicator_of_notMem (mt h1.mp hz1),
          indicator_of_notMem hz0, indicator_of_notMem hz1]; simp
  rw [htw, one_mul]; simp_rw [hrcdf]
  have hint (a : ℝ) : Integrable ((Iic a).indicator (1 : ℝ → ℝ)) ↑(η ()) :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const (measure_ne_top _ _))
  rw [integral_add ((hint _).const_mul q) ((hint _).const_mul (1 - q)), integral_const_mul,
    integral_const_mul, integral_indicator_one measurableSet_Iic,
    integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]
private lemma cdf_bernoulliCoinMDP_self_sim {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) :
    cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ()) x =
      q * cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ()) (2 * x) +
        (1 - q) * cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ()) (2 * x - 2) := by
  conv_lhs =>
    rw [← (bernoulliCoinMDP q hq0 hq1).dbo_returnDist (bernoulliCoinMDP_hasLogMoment hq0 hq1)]
  exact cdf_dbo_bernoulliCoinMDP hq0 hq1 _ x
private lemma cdf_bernoulliCoinMDP_boundary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let F := cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ())
    (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ 2, F x = 1) := by
  intro F; let μ : Measure ℝ := ↑((bernoulliCoinMDP q hq0 hq1).returnDist ())
  have hae := (bernoulliCoinMDP q hq0 hq1).returnDist_ae_mem_Icc_of_hasBoundedRewards
    (bernoulliCoinMDP_hasBoundedRewards hq0 hq1) ()
  have hcompl : μ ((Icc (0 : ℝ) 2)ᶜ) = 0 := by
    have heq : Icc ((0 : ℝ) / (1 - (bernoulliCoinMDP q hq0 hq1).γ))
        (1 / (1 - (bernoulliCoinMDP q hq0 hq1).γ)) = Icc 0 2 := by rw [bernoulliCoinMDP_γ]; norm_num
    exact ae_iff.mp (heq ▸ hae)
  have hneg (x : ℝ) (hx : x < 0) : F x = 0 := by
    dsimp [F, μ] at *; rw [cdf_eq_real, measureReal_def, measure_mono_null (s := Iic x)
      (t := (Icc (0 : ℝ) 2)ᶜ) (fun y (hy : y ≤ x) (h : y ∈ Icc (0 : ℝ) 2) ↦ by linarith [h.1])
      hcompl, ENNReal.toReal_zero]
  have hzero : F 0 = 0 := by
    have h0 := cdf_bernoulliCoinMDP_self_sim hq0 hq1 0
    change F 0 = q * F (2 * 0) + (1 - q) * F (2 * 0 - 2) at h0
    rw [mul_zero, zero_sub, hneg (-2) (by norm_num), mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp (by linarith : (1 - q) * F 0 = 0)).resolve_left (by linarith)
  refine ⟨fun x hx ↦ le_antisymm (hzero ▸ monotone_cdf μ hx) (cdf_nonneg μ x), fun x hx ↦ ?_⟩
  dsimp [F]; rw [cdf_eq_real, measureReal_def]
  have hc : μ ((Iic x)ᶜ) = 0 := measure_mono_null (s := (Iic x)ᶜ) (t := (Icc (0 : ℝ) 2)ᶜ)
    (fun y (hy : y ∉ Iic x) (h : y ∈ Icc (0 : ℝ) 2) ↦ hy (mem_Iic.mpr (h.2.trans hx))) hcompl
  have hsum := measure_add_measure_compl (μ := μ) (s := Iic x) measurableSet_Iic
  rw [hc, add_zero, measure_univ] at hsum; rw [hsum, ENNReal.toReal_one]
/-- Continuous uniform PDF $\frac{1}{2}\mathbf{1}_{[0, 2]}(x)$ (`\label{sec:densities}`). -/
def unifZeroTwoPdf (x : ℝ) : ℝ := if x ∈ Icc (0 : ℝ) 2 then (1 / 2 : ℝ) else 0
/-- Example 2 (`\label{sec:densities}`, lines 881–883): single-state coin-toss MDP ($\gamma =
1/2$). -/
theorem bernoulliCoinMDP_fair_returnDist_eq_uniform :
    let mdp := bernoulliCoinMDP (1 / 2) (by norm_num) (by norm_num)
    (mdp.returnDist () : Measure ℝ) =
      volume.withDensity (fun x ↦ ofReal (unifZeroTwoPdf x)) ∧
    HasPDF (id : ℝ → ℝ) (mdp.returnDist () : Measure ℝ) volume ∧
    (∀ x : ℝ, 0 ≤ unifZeroTwoPdf x ∧ unifZeroTwoPdf x ≤ 1 / 2) ∧
    ¬ HasPDF (id : ℝ → ℝ) (mdp.r () () () : Measure ℝ) volume := by
  intro mdp
  have hind : (fun x : ℝ ↦ ofReal (unifZeroTwoPdf x)) =
      (Icc (0 : ℝ) 2).indicator (fun _ ↦ ofReal (1 / 2)) := by
    ext x; unfold unifZeroTwoPdf; split_ifs with hx
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]
  let νU : ProbabilityMeasure ℝ := ⟨volume.withDensity (fun x ↦ ofReal (unifZeroTwoPdf x)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hind,
          lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩⟩
  have hcdf_U (x : ℝ) : cdf ↑νU x = max 0 (min 1 (x / 2)) := by
    rw [cdf_eq_real, measureReal_def]; change (volume.withDensity (fun u ↦ ofReal (unifZeroTwoPdf
      u)) (Iic x)).toReal = _
    rw [withDensity_apply _ measurableSet_Iic, hind, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      show Icc (0 : ℝ) 2 ∩ Iic x = Icc 0 (min 2 x) by ext u; simp [le_min_iff, and_assoc],
      Real.volume_Icc, sub_zero]
    by_cases hx0 : x ≤ 0
    · rw [ENNReal.ofReal_of_nonpos (min_le_of_right_le hx0), mul_zero, ENNReal.toReal_zero,
        max_eq_left (min_le_of_right_le (by linarith))]
    · rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
        (le_min (by norm_num) (le_of_not_ge hx0)))]
      simp only [max_def, min_def]; split_ifs <;> linarith
  have hfix : mdp.dbo (fun _ ↦ νU) = fun _ ↦ νU := by
    ext ⟨⟩ : 1; apply ProbabilityMeasure.toMeasure_injective
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_dbo_bernoulliCoinMDP (by norm_num) (by norm_num), hcdf_U, hcdf_U, hcdf_U]
    simp only [max_def, min_def]; split_ifs <;> linarith
  have hwd : (mdp.returnDist () : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (unifZeroTwoPdf
    x)) := congrArg ProbabilityMeasure.toMeasure (congrArg (fun f ↦ f ())
    ((mdp.eq_returnDist_of_dbo_eq (bernoulliCoinMDP_hasLogMoment (by norm_num) (by norm_num))).mp
    hfix).symm)
  have hm_enn : AEMeasurable (fun x : ℝ ↦ ofReal (unifZeroTwoPdf x)) volume :=
    (hind ▸ measurable_const.indicator measurableSet_Icc).aemeasurable
  refine ⟨hwd, hasPDF_of_map_eq_withDensity aemeasurable_id _ hm_enn (by simpa using hwd),
    fun x ↦ ?_, not_hasPDF_bernoulliCoinReward (by norm_num) (by norm_num)⟩
  unfold unifZeroTwoPdf; split_ifs <;> constructor <;> norm_num
private def dyadicInc (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m k : ℕ) : ℝ :=
  let F := cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ())
  F (((k : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ m)) - F ((k : ℝ) * (2 * (1 / 2 : ℝ) ^ m))
private lemma dyadicInc_props {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : (∀ m k, 0 ≤ dyadicInc q hq0
    hq1 m k) ∧ dyadicInc q hq0 hq1 0 0 = 1 ∧ (∀ m k, k < 2 ^ m → dyadicInc q hq0 hq1 (m + 1) k = q
    * dyadicInc q hq0 hq1 m k ∧ dyadicInc q hq0 hq1 (m + 1) (2 ^ m + k) = (1 - q) * dyadicInc q
    hq0 hq1 m k) ∧ (∀ m k, dyadicInc q hq0 hq1 m k ≤ max q (1 - q) ^ m) := by
  obtain ⟨hF0, hF2⟩ := cdf_bernoulliCoinMDP_boundary hq0 hq1
  have hnn (m k : ℕ) : 0 ≤ dyadicInc q hq0 hq1 m k :=
    sub_nonneg.mpr (monotone_cdf _ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have h00 : dyadicInc q hq0 hq1 0 0 = 1 := by
    dsimp [dyadicInc]; norm_num [hF2 2 le_rfl, hF0 0 le_rfl]
  have hpow2 (m : ℕ) : (2 : ℝ) ^ m * (2 * (1 / 2 : ℝ) ^ m) = 2 := by
    rw [← mul_assoc, mul_comm (2 ^ m) 2, mul_assoc, ← mul_pow]; norm_num
  have hrec (m k : ℕ) (hk : k < 2 ^ m) : dyadicInc q hq0 hq1 (m + 1) k = q * dyadicInc q hq0 hq1 m
      k ∧ dyadicInc q hq0 hq1 (m + 1) (2 ^ m + k) = (1 - q) * dyadicInc q hq0 hq1 m k := by
    let h : ℝ := 2 * (1 / 2 : ℝ) ^ m; have hh_nn : 0 ≤ h := by dsimp [h]; positivity
    have h2 (u : ℝ) : 2 * (u * (2 * (1 / 2 : ℝ) ^ (m + 1))) = u * h := by dsimp [h]; ring
    have hkp1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt hk
    have hle0_b : ((k : ℝ) + 1) * h - 2 ≤ 0 := by nlinarith [hpow2 m]
    have hle0_a : (k : ℝ) * h - 2 ≤ 0 := by linarith
    have hge2_a : 2 ≤ ((2 : ℝ) ^ m + (k : ℝ)) * h := by nlinarith [hpow2 m]
    have hge2_b : 2 ≤ ((2 : ℝ) ^ m + (k : ℝ) + 1) * h := by nlinarith [hpow2 m]
    constructor
    · dsimp [dyadicInc]; rw [cdf_bernoulliCoinMDP_self_sim hq0 hq1 (((k : ℝ) + 1) * _),
        cdf_bernoulliCoinMDP_self_sim hq0 hq1 ((k : ℝ) * _),
        h2 ((k : ℝ) + 1), h2 (k : ℝ), hF0 _ hle0_a, hF0 _ hle0_b]; ring
    · dsimp [dyadicInc]; rw [cdf_bernoulliCoinMDP_self_sim hq0 hq1 (((2 ^ m + k : ℕ) + 1 : ℝ) * _),
        cdf_bernoulliCoinMDP_self_sim hq0 hq1 ((2 ^ m + k : ℕ) * _)]; push_cast
      rw [h2 (2 ^ m + (k : ℝ) + 1), h2 (2 ^ m + (k : ℝ)), hF2 _ hge2_a, hF2 _ hge2_b,
        show (2 ^ m + (k : ℝ) + 1) * h - 2 = ((k : ℝ) + 1) * h by nlinarith [hpow2 m],
        show (2 ^ m + (k : ℝ)) * h - 2 = (k : ℝ) * h by nlinarith [hpow2 m]]; ring
  have hbdd : ∀ m k, dyadicInc q hq0 hq1 m k ≤ max q (1 - q) ^ m := by
    intro m; induction m with
    | zero =>
      intro k; rcases k.eq_zero_or_pos with rfl | hk; · simp [h00]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        dsimp [dyadicInc]; rw [hF2 _ (by linarith), hF2 _ (by linarith)]; simp
    | succ m ih =>
      intro k; by_cases hk2 : k < 2 ^ (m + 1)
      · by_cases hk : k < 2 ^ m
        · rw [(hrec m k hk).1, pow_succ']
          exact mul_le_mul (le_max_left _ _) (ih k) (hnn m k) (le_max_of_le_left hq0.le)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
          rw [(hrec m j (by rw [pow_succ, mul_two] at hk2; omega)).2, pow_succ']
          exact mul_le_mul (le_max_right _ _) (ih j) (hnn m j) (le_max_of_le_left hq0.le)
      · have hge2 : 2 ≤ (k : ℝ) * (2 * (1 / 2 : ℝ) ^ (m + 1)) := by
          linarith [mul_le_mul_of_nonneg_right
            (by exact_mod_cast not_lt.mp hk2 : (2 : ℝ) ^ (m + 1) ≤ k)
            (by positivity : 0 ≤ 2 * (1 / 2 : ℝ) ^ (m + 1)), hpow2 (m + 1)]
        dsimp [dyadicInc]
        rw [hF2 _ hge2, hF2 _ (by nlinarith [hpow2 (m + 1)]), sub_self]; positivity
  exact ⟨hnn, h00, hrec, hbdd⟩
/-- Example 2 (`\label{sec:densities}`, lines 881–883): single-state coin-toss MDP ($\gamma =
1/2$). -/
theorem bernoulliCoinMDP_holderWith_cdf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let ϱ : ℝ := -Real.log (max q (1 - q)) / Real.log 2
    ∃ hϱ : 0 < ϱ, HolderWith 2 ⟨ϱ, hϱ.le⟩
      (cdf ((bernoulliCoinMDP q hq0 hq1).returnDist () : Measure ℝ)) := by
  classical
  intro ϱ; let p : ℝ := max q (1 - q); have hp0 : 0 < p := lt_max_of_lt_left hq0
  have hp1 : p < 1 := max_lt hq1 (by linarith); have hlog2 : 0 < Real.log 2 := Real.log_pos
    (by norm_num); have hϱ : 0 < ϱ := div_pos (neg_pos.mpr (Real.log_neg hp0 hp1)) hlog2
  refine ⟨hϱ, holderWith_iff_abs_sub_le.mpr fun x y ↦ ?_⟩; simp only [NNReal.coe_ofNat]
  let F := cdf ↑((bernoulliCoinMDP q hq0 hq1).returnDist ()); change |F x - F y| ≤ 2 * |x - y| ^ ϱ
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ hxy)), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr hxy)]; obtain ⟨hF0, hF2⟩ := cdf_bernoulliCoinMDP_boundary hq0 hq1
  obtain ⟨_, _, _, hbdd⟩ := dyadicInc_props hq0 hq1; let cl : ℝ → ℝ := fun u ↦ max 0 (min 2 u)
  have hcl_F (u : ℝ) : F (cl u) = F u := by
    dsimp [cl]; by_cases hu0 : u ≤ 0
    · rw [max_eq_left (min_le_of_right_le hu0), hF0 0 le_rfl, hF0 u hu0]
    · by_cases hu2 : 2 ≤ u
      · rw [min_eq_left hu2, max_eq_right (by norm_num), hF2 2 le_rfl, hF2 u hu2]
      · rw [min_eq_right (le_of_not_ge hu2), max_eq_right (le_of_not_ge hu0)]
  have hcl_diff : cl y - cl x ≤ y - x := by simp only [cl, max_def, min_def]; split_ifs <;> linarith
  rw [← hcl_F y, ← hcl_F x]; have hcl_le : cl x ≤ cl y := max_le_max le_rfl (min_le_min le_rfl hxy)
  rcases eq_or_lt_of_le hcl_le with heq | hlt
  · change F (cl y) - F (cl x) ≤ _; rw [heq, sub_self]; positivity
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < cl y - cl x := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).2 (cl y - cl x)
    (sub_pos.mpr hlt)).exists
  let m : ℕ := Nat.find hex; have hm_lt : (1 / 2 : ℝ) ^ m < cl y - cl x := Nat.find_spec hex
  have hm_le : cl y - cl x ≤ 2 * (1 / 2 : ℝ) ^ m := by
    rcases m.eq_zero_or_pos with hm0 | hm_pos
    · rw [hm0]; simp; linarith [max_le (by norm_num : (0 : ℝ) ≤ 2) (min_le_left 2 y),
        le_max_left 0 (min 2 x)]
    · have hge := not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
      linarith [show 2 * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - 1) by
        (conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]); ring]
  let h : ℝ := 2 * (1 / 2 : ℝ) ^ m; have hh_pos : 0 < h := by dsimp [h]; positivity
  let k : ℕ := ⌊cl x / h⌋₊; have hk_le : (k : ℝ) * h ≤ cl x := (le_div_iff₀ hh_pos).mp
    (Nat.floor_le (div_nonneg (le_max_left 0 _) hh_pos.le))
  have hy_le : cl y ≤ (((k + 1 : ℕ) : ℝ) + 1) * h := by
    have hx_lt : cl x < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)
    push_cast; linarith [hm_le]
  have hF_step : F (cl y) - F (cl x) ≤ 2 * p ^ m := by
    have hmon := sub_le_sub (F.mono hy_le) (F.mono hk_le)
    rw [show F (((k + 1 : ℕ) + 1 : ℝ) * h) - F ((k : ℝ) * h) = dyadicInc q hq0 hq1 m k +
      dyadicInc q hq0 hq1 m (k + 1) by dsimp [dyadicInc, F, h]; push_cast; ring] at hmon
    linarith [hbdd m k, hbdd m (k + 1)]
  have hp_pow : p ^ m = ((1 / 2 : ℝ) ^ m) ^ ϱ := by
    have half_rpow : (1 / 2 : ℝ) ^ ϱ = p := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv,
        show -Real.log 2 * ϱ = Real.log p by dsimp [ϱ, p]; have := hlog2.ne'; field_simp,
        Real.exp_log hp0]
    rw [← Real.rpow_natCast (1 / 2) m, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul
      (by norm_num), Real.rpow_natCast, half_rpow]
  exact hF_step.trans (hp_pow ▸ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (hm_lt.le.trans hcl_diff) hϱ.le) zero_le_two)
/-- Example 2 (`\label{sec:densities}`, lines 881–883): single-state coin-toss MDP ($\gamma =
1/2$). -/
theorem bernoulliCoinMDP_not_hasPDF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq_ne : q ≠ 1 / 2) : ¬
    HasPDF (id : ℝ → ℝ) ((bernoulliCoinMDP q hq0 hq1).returnDist () : Measure ℝ) volume := by
  intro hpdf; let μ : Measure ℝ := ↑((bernoulliCoinMDP q hq0 hq1).returnDist ())
  have hmap := map_eq_withDensity_pdf (id : ℝ → ℝ) μ volume; rw [Measure.map_id] at hmap
  obtain ⟨hnn, h00, hrec, _⟩ := dyadicInc_props hq0 hq1; obtain ⟨hF0, hF2⟩ :=
    cdf_bernoulliCoinMDP_boundary hq0 hq1; let θ : ℝ := (Real.sqrt q + Real.sqrt (1 - q)) /
    Real.sqrt 2; have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    have hne_sq : Real.sqrt q ≠ Real.sqrt (1 - q) := fun heq ↦ hq_ne (by
      have hsq := congrArg (· ^ 2) heq; rw [Real.sq_sqrt hq0.le, Real.sq_sqrt (by linarith)] at hsq
      linarith)
    have hlt_sq : (Real.sqrt q + Real.sqrt (1 - q)) ^ 2 < Real.sqrt 2 ^ 2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne_sq), Real.sq_sqrt hq0.le, Real.sq_sqrt
        (sub_nonneg.mpr hq1.le), Real.sq_sqrt zero_le_two]
    exact (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr (by
      simpa [abs_of_pos (by positivity : 0 < Real.sqrt q + Real.sqrt (1 - q)), abs_of_pos
        (Real.sqrt_pos.mpr zero_lt_two)] using sq_lt_sq.mp hlt_sq)
  have hhell (m : ℕ) : ∑ k ∈ Finset.range (2 ^ m), Real.sqrt (dyadicInc q hq0 hq1 m k * (1 / 2 :
      ℝ) ^ m) = θ ^ m := by
    induction m with | zero => simp [h00] | succ m ih =>
      have hsc (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℕ) (hf : ∀ k < 2 ^ m, dyadicInc q hq0 hq1 (m + 1) (f
          k) = c * dyadicInc q hq0 hq1 m k) : ∑ k ∈ Finset.range (2 ^ m), Real.sqrt (dyadicInc q
          hq0 hq1 (m + 1) (f k) * (1 / 2 : ℝ) ^ (m + 1)) = (Real.sqrt c / Real.sqrt 2) * ∑ k ∈
            Finset.range (2 ^ m), Real.sqrt (dyadicInc q hq0 hq1 m k * (1 / 2 : ℝ) ^ m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hf k (Finset.mem_range.mp hk), show c * dyadicInc q hq0 hq1 m k * (1 / 2 : ℝ) ^ (m + 1)
          = (c / 2) * (dyadicInc q hq0 hq1 m k * (1 / 2 : ℝ) ^ m) by ring,
          Real.sqrt_mul (div_nonneg hc zero_le_two), Real.sqrt_div hc]
      rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Finset.sum_range_add,
        hsc q hq0.le (fun k ↦ k) fun k hk ↦ (hrec m k hk).1,
        hsc (1 - q) (by linarith) (2 ^ m + ·) fun k hk ↦ (hrec m k hk).2, ih, pow_succ']
      dsimp [θ]; ring
  have hcov_le (m : ℕ) : (volume.withDensity fun x ↦ pdf (id : ℝ → ℝ) μ volume x ^ (1 / 2 : ℝ))
      (Ioc 0 2) ≤ ofReal (Real.sqrt 2) * ofReal θ ^ m := by
    let st : ℝ := 2 * (1 / 2 : ℝ) ^ m; have hst_pos : 0 < st := by dsimp [st]; positivity
    let Iv (k : ℕ) : Set ℝ := Ioc ((k : ℝ) * st) (((k : ℝ) + 1) * st)
    have hcov : Ioc (0 : ℝ) 2 ⊆ ⋃ k ∈ Finset.range (2 ^ m), Iv k := fun x hx ↦ by
      let c : ℕ := ⌈x / st⌉₊; have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
        (div_pos hx.1 hst_pos)).ne'
      have hc_le : c ≤ 2 ^ m := Nat.ceil_le.mpr ((div_le_iff₀ hst_pos).mpr (by
        have h2 : ((2 ^ m : ℕ) : ℝ) * st = 2 := by
          push_cast; dsimp [st]; rw [← mul_assoc, mul_comm ((2 : ℝ) ^ m) 2, mul_assoc, ← mul_pow]
          norm_num
        linarith [hx.2, h2]))
      exact mem_biUnion (Finset.mem_range.mpr (by omega : c - 1 < 2 ^ m)) ⟨(lt_div_iff₀
        hst_pos).mp (Nat.lt_ceil.mp (by omega : c - 1 < c)), (div_le_iff₀ hst_pos).mp (by
          rw [show ((c - 1 : ℕ) : ℝ) + 1 = c by exact_mod_cast Nat.sub_add_cancel hc1]
          exact Nat.le_ceil _)⟩
    have hIv (k : ℕ) : (volume.withDensity fun x ↦ pdf (id : ℝ → ℝ) μ volume x ^ (1 / 2 : ℝ))
        (Iv k) ≤ ofReal (Real.sqrt 2 * Real.sqrt (dyadicInc q hq0 hq1 m k * (1 / 2 : ℝ) ^ m)) := by
      rw [withDensity_apply _ measurableSet_Ioc]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Iv k)) (p := 2) (q := 2)
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) (f := fun x ↦ pdf (id : ℝ → ℝ)
          μ volume x ^ (1 / 2 : ℝ)) (g := 1)
        ((measurable_pdf _ _ _).pow_const _).aemeasurable aemeasurable_const
      simp only [Pi.mul_apply, Pi.one_apply, mul_one, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1
        by norm_num, ENNReal.rpow_one, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ, one_mul] at hcs
      have hg_int : (∫⁻ a in Iv k, pdf (id : ℝ → ℝ) μ volume a) =
          ofReal (dyadicInc q hq0 hq1 m k) := by
        rw [← withDensity_apply _ measurableSet_Ioc, ← hmap]; dsimp [dyadicInc]
        rw [cdf_sub_cdf_eq_measureReal_Ioc μ (mul_le_mul_of_nonneg_right (by linarith) hst_pos.le
          : (k : ℝ) * st ≤ ((k : ℝ) + 1) * st), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine hcs.trans_eq ?_; rw [hg_int, show volume (Iv k) = ofReal st by
          dsimp [Iv]; rw [Real.volume_Ioc]; congr 1; ring,
        ENNReal.ofReal_rpow_of_nonneg (hnn m k) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hst_pos.le (by norm_num), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; congr 1
      dsimp [st]; rw [← Real.sqrt_mul (hnn m k),
        show dyadicInc q hq0 hq1 m k * (2 * (1 / 2 : ℝ) ^ m) =
          2 * (dyadicInc q hq0 hq1 m k * (1 / 2 : ℝ) ^ m) by ring, Real.sqrt_mul zero_le_two]
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hIv k).trans_eq ?_))
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum, hhell m,
      ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ENNReal.ofReal_pow hθ0.le]
  have hlim : Tendsto (fun m : ℕ ↦ ofReal (Real.sqrt 2) * ofReal θ ^ m) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.ofReal_lt_one.mpr hθ1)) (Or.inr ENNReal.ofReal_ne_top))
  have hν0 : (volume.withDensity fun x ↦ pdf (id : ℝ → ℝ) μ volume x ^ (1 / 2 : ℝ)) (Ioc 0 2) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim hcov_le)
  rw [withDensity_apply _ measurableSet_Ioc,
    lintegral_eq_zero_iff ((measurable_pdf _ _ _).pow_const _)] at hν0
  have hμ0 : μ (Ioc 0 2) = 0 := by
    rw [hmap, withDensity_apply _ measurableSet_Ioc, lintegral_eq_zero_iff (measurable_pdf _ _ _)]
    exact hν0.mono fun x hx ↦ (ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)).mp hx
  have hdiff := cdf_sub_cdf_eq_measureReal_Ioc μ (zero_le_two : (0 : ℝ) ≤ 2)
  rw [hF2 2 le_rfl, hF0 0 le_rfl, sub_zero, measureReal_def, hμ0, ENNReal.toReal_zero] at hdiff
  norm_num at hdiff

/-! ### 6. Joint Non-Vacuity Witness for Section 5 Density Bounds -/

/-- Symmetric unit tent PDF $f(x) = \max(1 - |x|, 0)$ on $[-1, 1]$. -/
def tentPdf (x : ℝ) : ℝ := max (1 - |x|) 0

lemma tentPdf_def (x : ℝ) : tentPdf x = max (1 - |x|) 0 := by unfold tentPdf; rfl

private lemma tentPdf_nonneg (x : ℝ) : 0 ≤ tentPdf x := le_max_right _ _

private lemma tentPdf_le_one (x : ℝ) : tentPdf x ≤ 1 := by
  rw [tentPdf_def]; exact max_le (by linarith [abs_nonneg x]) zero_le_one

private lemma tentPdf_holder (x y : ℝ) : |tentPdf x - tentPdf y| ≤ 1 * |x - y| ^ (1 : ℝ) := by
  rw [tentPdf_def, tentPdf_def, one_mul, Real.rpow_one]
  have habs1 : (1 - |x|) - (1 - |y|) ≤ |(1 - |x|) - (1 - |y|)| := le_abs_self _
  have habs2 : (1 - |y|) - (1 - |x|) ≤ |(1 - |x|) - (1 - |y|)| :=
    (le_abs_self _).trans_eq (abs_sub_comm _ _)
  have habs0 : 0 ≤ |(1 - |x|) - (1 - |y|)| := abs_nonneg _
  have hmax : |max (1 - |x|) (0 : ℝ) - max (1 - |y|) (0 : ℝ)| ≤ |(1 - |x|) - (1 - |y|)| := by
    rcases max_cases (1 - |x|) (0 : ℝ) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases max_cases (1 - |y|) (0 : ℝ) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rw [hx1, hy1, abs_sub_le_iff] <;> constructor <;> linarith
  have hlin : |(1 - |x|) - (1 - |y|)| = |(|y| - |x|)| := by
    rw [show (1 - |x|) - (1 - |y|) = |y| - |x| by ring]
  exact hmax.trans (hlin ▸ (abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x))

private lemma tentPdf_eq_zero_of_not_mem_Icc {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    tentPdf x = 0 := by
  rw [tentPdf_def]; apply max_eq_right
  have h1 : 1 ≤ |x| := by
    rcases lt_or_ge x (-1) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have hgt : 1 < x := by
        by_contra hle; exact hx ⟨hge, not_lt.mp hle⟩
      rw [abs_of_pos (by linarith)]; linarith
  linarith

private lemma tentPdf_eq_zero_of_not_mem_Ioc {x : ℝ} (hx : x ∉ Ioc (-1 : ℝ) 1) :
    tentPdf x = 0 := by
  by_cases hxm1 : x = -1
  · subst hxm1; norm_num [tentPdf_def]
  · exact tentPdf_eq_zero_of_not_mem_Icc fun h ↦ hx ⟨lt_of_le_of_ne h.1 (Ne.symm hxm1), h.2⟩

private lemma continuous_tentPdf : Continuous tentPdf := by
  unfold tentPdf; exact (continuous_const.sub continuous_abs).max continuous_const

private lemma lintegral_tentPdf_eq_one : (∫⁻ x : ℝ, ofReal (tentPdf x)) = 1 := by
  have hint_Ioc : IntegrableOn tentPdf (Ioc (-1 : ℝ) 1) volume :=
    continuous_tentPdf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hind : (Ioc (-1 : ℝ) 1).indicator tentPdf = tentPdf := by
    ext x; by_cases hx : x ∈ Ioc (-1 : ℝ) 1
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, tentPdf_eq_zero_of_not_mem_Ioc hx]
  have hint_all : Integrable tentPdf volume :=
    hind ▸ (integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc
  have hleft : ∫ x in (-1 : ℝ)..0, tentPdf x = 1 / 2 := by
    have heq : EqOn tentPdf (fun x ↦ 1 + x) (uIcc (-1 : ℝ) 0) := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      rw [tentPdf_def, abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_left (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr heq,
      show ∫ x in (-1 : ℝ)..0, (1 + x) =
          (∫ _x in (-1 : ℝ)..0, (1 : ℝ)) + ∫ x in (-1 : ℝ)..0, x from
        intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hright : ∫ x in (0 : ℝ)..1, tentPdf x = 1 / 2 := by
    have heq : EqOn tentPdf (fun x ↦ 1 - x) (uIcc (0 : ℝ) 1) := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [tentPdf_def, abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2])]
    rw [intervalIntegral.integral_congr heq,
      show ∫ x in (0 : ℝ)..1, (1 - x) =
          (∫ _x in (0 : ℝ)..1, (1 : ℝ)) - ∫ x in (0 : ℝ)..1, x from
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hint_one : ∫ x : ℝ, tentPdf x = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx ↦ tentPdf_eq_zero_of_not_mem_Ioc hx,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_tentPdf.intervalIntegrable (-1) 0)
        (continuous_tentPdf.intervalIntegrable 0 1), hleft, hright]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hint_all (.of_forall tentPdf_nonneg), hint_one,
    ENNReal.ofReal_one]

/-- Symmetric unit tent probability measure with continuous bounded Lipschitz PDF `tentPdf`. -/
def tentProb : ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x ↦ ofReal (tentPdf x)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_tentPdf_eq_one]⟩⟩

@[simp] lemma coe_tentProb : (tentProb : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (tentPdf
    x)) := by unfold tentProb; rfl

/-- Joint non-vacuity witness for Section 5: on the non-degenerate two-state MDP
`geomHittingMDP (1/2) (3/4) _ _ _ _ (PMF.pure 1) tentProb`, every state satisfies Theorem 23
(`returnDist_eq_withDensity_returnPdf`, `hasPDF_returnDist`), Corollary 24(a)–(b) (bounded and
$1$-Lipschitz return density), finite $w_1$ distance to a Dirac baseline, and Corollary 21(a)–(b)
(KS and uniform finite-difference density bounds). -/
theorem geomHittingMDP_tent_joint_witness :
    let α : ℝ := 1 / 2
    let γ : ℝ := 3 / 4
    let mdp := geomHittingMDP α γ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (PMF.pure 1) tentProb
    let η : Fin 2 → ProbabilityMeasure ℝ := fun _ ↦ diracProb 0
    let fStar : Fin 2 → ℝ → ℝ := fun s x ↦ mdp.returnPdf geomGset (fun _ ↦ tentPdf) s x
    (∀ s : Fin 2,
      (mdp.returnDist s : Measure ℝ) = volume.withDensity (fun x ↦ ofReal (fStar s x)) ∧
      HasPDF (id : ℝ → ℝ) (mdp.returnDist s : Measure ℝ) volume) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ s x, 0 ≤ fStar s x ∧ fStar s x ≤ B) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ s x y, |fStar s x - fStar s y| ≤ K * |x - y| ^ (1 : ℝ)) ∧
    stateSupDist (wOT 1) η mdp.returnDist ≠ ∞ ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (s : Fin 2) (x : ℝ), ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧
      (∀ u, 0 ≤ fStar s u ∧ fStar s u ≤ B) ∧
      (∀ u v, |fStar s u - fStar s v| ≤ K * |u - v| ^ (1 : ℝ)) ∧
      |approxPdf (η s) δ x - fStar s x| ≤ (1 / δ) * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        B ^ (1 - (1 / 2 : ℝ)) * (stateSupDist (wOT 1) η mdp.returnDist).toReal ^ (1 / 2 : ℝ)) +
        K * δ ^ (1 : ℝ)) := by
  intro α γ mdp η fStar
  have hbdd : mdp.HasBoundedRewards (-1) 1 := by
    rw [mdp.hasBoundedRewards_def]; refine ⟨by norm_num, fun s _ s' ↦ ?_⟩
    dsimp [mdp, geomHittingMDP]; split_ifs
    · rw [coe_diracProb]; exact (ae_dirac_iff measurableSet_Icc).mpr (by norm_num)
    · rw [ae_iff, coe_tentProb]; change (volume.withDensity _) (Icc (-1 : ℝ) 1)ᶜ = 0
      rw [withDensity_apply _ measurableSet_Icc.compl]
      exact (setLIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ by
        rw [tentPdf_eq_zero_of_not_mem_Icc hx, ENNReal.ofReal_zero]).trans (by simp)
  have hpoly1 : mdp.HasPolyMoment 1 := mdp.hasPolyMoment_of_hasExpMoment zero_lt_one zero_lt_one
    (mdp.hasExpMoment_of_hasBoundedRewards hbdd (by norm_num))
  have hlog : mdp.HasLogMoment := mdp.hasLogMoment_of_hasPolyMoment zero_lt_one hpoly1
  have hw1_fin : stateSupDist (wOT 1) η mdp.returnDist ≠ ∞ := by
    rw [stateSupDist_def, ← lt_top_iff_ne_top, Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro s _; rw [lt_top_iff_ne_top]; dsimp [η]; rw [wOT_symm]
    exact (inMetricSpace_iff _ _).mp ((inMetricSpace_wOT_iff zero_lt_one _).mpr
      (mdp.hasPolyMoment_returnDist_of_hasPolyMoment zero_lt_one hpoly1 s).1)
  have hhit1 : mdp.mdpPathMeasure 1 {ω | hittingTime geomGset ω = (0 : ℕ∞)} = 1 := by
    have hmU : MeasurableSet {tr : MdpTransition (Fin 2) Unit | tr.nextState = 1} := .of_discrete
    have hpre : {ω : MdpOutcome (Fin 2) Unit | hittingTime geomGset ω = ((0 : ℕ) : ℕ∞)} =
        decomposeStep ⁻¹' ({tr | tr.nextState = 1} ×ˢ (Set.univ ×ˢ Set.univ)) := by
      ext ω; rw [mem_ofPred, hittingTime_eq_nat_iff, mem_geomGset_iff]; simp [decomposeStep_def]
    change mdp.mdpPathMeasure 1 {ω | hittingTime geomGset ω = ((0 : ℕ) : ℕ∞)} = _
    rw [hpre, ← Measure.map_apply measurable_decomposeStep (hmU.prod (MeasurableSet.univ.prod
      MeasurableSet.univ)), mdp.mdpPathMeasure_decompose 1]
    simp [Measure.prod_prod, Measure.dirac_apply' _ hmU, DistributionalMDP.transitionEWeight_def,
      mdp, geomHittingMDP]
  have hae1 : ∀ᵐ ω ∂(mdp.mdpPathMeasure 1), hittingTime geomGset ω = (0 : ℕ∞) := by
    have hm0 : MeasurableSet {ω : MdpOutcome (Fin 2) Unit | hittingTime geomGset ω = (0 : ℕ∞)} :=
      (MeasurableSet.of_discrete : MeasurableSet {(0 : ℕ∞)}).preimage (measurable_hittingTime _)
    have hsum := measure_add_measure_compl (μ := mdp.mdpPathMeasure 1) hm0
    rw [hhit1, measure_univ] at hsum
    exact ae_iff.mpr ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm))
  have hmgf1 (z : ℝ) : mdp.hittingTimeMgf geomGset 1 z = 1 := by
    rw [mdp.hittingTimeMgf_def]
    have hae : (fun ω ↦ if hittingTime geomGset ω = ⊤ then if 0 < z then ∞ else if z = 0 then 1
        else 0 else ofReal (Real.exp (z * ((hittingTime geomGset ω).toNat : ℝ)))) =ᵐ[
        mdp.mdpPathMeasure 1] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hae1] with ω hω; rw [hω]; simp
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
  have htau (s : Fin 2) : (∫⁻ ω, (hittingTime geomGset ω : ℝ≥0∞) ∂(mdp.mdpPathMeasure s)) ≠ ∞ := by
    fin_cases s
    · exact geomHittingMDP_hittingTime_lintegral_ne_top (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (PMF.pure 1) tentProb
    · exact mdp.hittingTime_lintegral_ne_top_of_mgf_ne_top zero_lt_one (by
        change mdp.hittingTimeMgf geomGset 1 1 ≠ ∞; rw [hmgf1]; exact ENNReal.one_ne_top)
  have hpdf_all : ∀ s : Fin 2, (mdp.returnDist s : Measure ℝ) =
      volume.withDensity (fun x ↦ ofReal (fStar s x)) ∧
      HasPDF (id : ℝ → ℝ) (mdp.returnDist s : Measure ℝ) volume := fun s ↦ by
    have htr : ∀ tr ∈ geomGset, (mdp.r tr.1 tr.2.1 tr.2.2 : Measure ℝ) =
        volume.withDensity (fun u ↦ ofReal (tentPdf u)) := fun tr htr ↦ by
      simp [mdp, geomHittingMDP, (mem_geomGset_iff tr).mp htr]
    exact ⟨mdp.returnDist_eq_withDensity_returnPdf hlog (htau s) (fun _ _ ↦
        continuous_tentPdf.measurable) (fun _ _ ↦ tentPdf_nonneg) htr,
      (mdp.hasPDF_returnDist hlog (htau s) (fun _ _ ↦ continuous_tentPdf.measurable)
        (fun _ _ ↦ tentPdf_nonneg) htr).1⟩
  have hmgf_b (s : Fin 2) : mdp.hittingTimeMgf geomGset s (Real.log (1 / mdp.γ)) ≠ ∞ := by
    fin_cases s
    · refine ((geomHittingMDP_hittingTimeMgf_lt_top_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (PMF.pure 1) tentProb _).mpr ?_).ne
      rw [Real.exp_log (by dsimp [mdp, geomHittingMDP]; norm_num)]; dsimp [mdp, geomHittingMDP]
      norm_num
    · change mdp.hittingTimeMgf geomGset 1 _ ≠ ∞; rw [hmgf1]; exact ENNReal.one_ne_top
  have hmgf_k (s : Fin 2) :
      mdp.hittingTimeMgf geomGset s (((1 : ℝ) + 1) * Real.log (1 / mdp.γ)) ≠ ∞ := by
    fin_cases s
    · refine ((geomHittingMDP_hittingTimeMgf_lt_top_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (PMF.pure 1) tentProb _).mpr ?_).ne
      have h12 : (((1 : ℝ) + 1) * Real.log (1 / mdp.γ)) = Real.log ((1 / mdp.γ) ^ (2 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [h12, Real.exp_log (by dsimp [mdp, geomHittingMDP]; norm_num)]
      dsimp [mdp, geomHittingMDP]; norm_num
    · change mdp.hittingTimeMgf geomGset 1 _ ≠ ∞; rw [hmgf1]; exact ENNReal.one_ne_top
  let B₀ : ℝ := max 1 (max ((mdp.hittingTimeMgf geomGset 0 (Real.log (1 / mdp.γ))).toReal)
    ((mdp.hittingTimeMgf geomGset 1 (Real.log (1 / mdp.γ))).toReal))
  let K₀ : ℝ := max ((mdp.hittingTimeMgf geomGset 0 ((1 + 1) * Real.log (1 / mdp.γ))).toReal)
    ((mdp.hittingTimeMgf geomGset 1 ((1 + 1) * Real.log (1 / mdp.γ))).toReal)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB₀_bd : ∀ s x, 0 ≤ fStar s x ∧ fStar s x ≤ B₀ := fun s x ↦ by
    refine ⟨mdp.returnPdf_nonneg geomGset (fun _ _ ↦ tentPdf_nonneg) s x, ?_⟩
    have hle := mdp.returnPdf_le_of_bounded zero_le_one (fun _ _ ↦ continuous_tentPdf.measurable)
      (fun _ _ ↦ tentPdf_nonneg) (fun _ _ ↦ tentPdf_le_one) (hmgf_b s) x
    rw [one_mul] at hle
    exact hle.trans (by fin_cases s <;> [exact (le_max_left _ _).trans (le_max_right _ _);
      exact (le_max_right _ _).trans (le_max_right _ _)])
  have hK₀_nn : 0 ≤ K₀ := le_max_of_le_left ENNReal.toReal_nonneg
  have hK₀_bd : ∀ s x y, |fStar s x - fStar s y| ≤ K₀ * |x - y| ^ (1 : ℝ) := fun s x y ↦ by
    have hle := mdp.abs_returnPdf_sub_le_of_holder zero_le_one zero_lt_one
      (fun _ _ ↦ tentPdf_nonneg) (fun tr htr ↦ by
        simp [mdp, geomHittingMDP, (mem_geomGset_iff tr).mp htr])
      (fun _ _ ↦ tentPdf_holder) (hmgf_k s) x y
    rw [one_mul] at hle
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
    fin_cases s <;> [exact le_max_left _ _; exact le_max_right _ _]
  refine ⟨hpdf_all, ⟨B₀, hB₀_pos, hB₀_bd⟩, ⟨K₀, hK₀_nn, hK₀_bd⟩, hw1_fin, fun δ hδ s x ↦
    ⟨B₀, K₀, hB₀_pos, hK₀_nn, hB₀_bd s, hK₀_bd s, ?_⟩⟩
  have hcor := mdp.abs_approxPdf_sub_returnPdf_le_of_bounded_pdf η hK₀_nn zero_lt_one hB₀_pos
    zero_lt_one hδ hw1_fin (fun s' u ↦ (hB₀_bd s' u).1) (fun s' u ↦ (hB₀_bd s' u).2)
    (fun s' ↦ (hpdf_all s').1) hK₀_bd s x
  simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    show ((1 : ℝ) / (1 + 1)) * max 1 1 = 1 / 2 by norm_num] using hcor

end Papers.arxiv_2407_14175
