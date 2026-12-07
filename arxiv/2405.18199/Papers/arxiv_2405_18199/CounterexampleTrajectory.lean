module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v2), https://arxiv.org/abs/2405.18199v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.CounterexampleObjective

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Counterexample Trajectory: Kolmogorov Bound and Sign-Locking Induction

This module proves Kolmogorov's maximal inequality for centered unit-exponential stepsize sums
(`expMartingale`), constructs the high-probability good event `ceGoodEvent` (`P ≥ 1 - 10⁻⁴`), and
establishes by strong induction that `scaleFreeFTRLAlg ceD` locks to `+ceD` at every round
`1 ≤ k < ceT0` on `ceGoodEvent`, all under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Part 1: Kolmogorov Maximal Inequality and High-Probability Good Event -/

section Kolmogorov

/-- Trajectory probability measure `o2ncMeasure (Measure.dirac ())` for the 1D counterexample. -/
abbrev ceMu : Measure (ℕ → ℝ × Unit) := o2ncMeasure (Measure.dirac ())

/-- Centered cumulative stepsize martingale `∑ j < k, ((ω j).1 - 1)`. -/
def expMartingale (k : ℕ) (ω : ℕ → ℝ × Unit) : ℝ := ∑ j ∈ Finset.range k, ((ω j).1 - 1)

private lemma measurable_expMartingale (k : ℕ) : Measurable (expMartingale k) :=
  Finset.measurable_sum _ fun j _ ↦
    (measurable_fst.comp (measurable_pi_apply j)).sub measurable_const

private lemma measurableSet_forall_abs_le {α : Type*} [MeasurableSpace α] (k : ℕ) (r : ℝ)
    (f : ℕ → α → ℝ) (hf : ∀ j < k, Measurable (f j)) :
    MeasurableSet {x : α | ∀ j < k, |f j x| ≤ r} := by
  rw [show {x : α | ∀ j < k, |f j x| ≤ r} = ⋂ j, ⋂ (_ : j < k), {x | |f j x| ≤ r} by ext; simp]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
    measurableSet_le (continuous_abs.measurable.comp (hf j hj)) measurable_const

private lemma exp1_sub_one_props :
    Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) ∧
    Integrable (fun x : ℝ ↦ (x - 1) ^ 2) (expMeasure 1) ∧
    ∫ x, (x - 1) ∂(expMeasure 1) = 0 ∧ ∫ x, (x - 1) ^ 2 ∂(expMeasure 1) = 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  have h2 := TauCeti.Probability.integrable_pow_expMeasure one_pos 2
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * x) (expMeasure 1) := h2.sub (h1.const_mul 2)
  refine ⟨h1.sub (integrable_const 1), (hsub.add (integrable_const (1 : ℝ))).congr
    (Eventually.of_forall fun x ↦ by dsimp; ring), ?_, ?_⟩
  · rw [integral_sub h1 (integrable_const 1), TauCeti.Probability.integral_id_expMeasure one_pos,
      integral_const, probReal_univ]; norm_num
  · rw [show (fun x : ℝ ↦ (x - 1) ^ 2) = fun x ↦ (x ^ 2 - 2 * x) + 1 by funext x; ring,
      integral_add hsub (integrable_const (1 : ℝ)), integral_sub h2 (h1.const_mul 2),
      integral_const_mul, TauCeti.Probability.integral_sq_expMeasure one_pos,
      TauCeti.Probability.integral_id_expMeasure one_pos, integral_const, probReal_univ]; norm_num

private lemma memLp_coord_sub_one (j : ℕ) :
    MemLp (fun ω : ℕ → ℝ × Unit ↦ (ω j).1 - 1) 2 ceMu := by
  have hmeas : Measurable (fun ω : ℕ → ℝ × Unit ↦ (ω j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  have hsq : Integrable (fun ω : ℕ → ℝ × Unit ↦ ‖(ω j).1 - 1‖ ^ 2) ceMu := by
    rw [show (fun ω : ℕ → ℝ × Unit ↦ ‖(ω j).1 - 1‖ ^ 2) =
      (fun x : ℝ ↦ (x - 1) ^ 2) ∘ (fun ω ↦ (ω j).1) by funext ω; simp [Real.norm_eq_abs, sq_abs]]
    exact (integrable_map_measure ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      hmeas.aemeasurable).1 (by rw [o2ncMeasure_map_eval_fst]; exact exp1_sub_one_props.2.1)
  exact (memLp_two_iff_integrable_sq_norm (hmeas.sub measurable_const).aestronglyMeasurable).2 hsq

private lemma memLp_expMartingale (k : ℕ) : MemLp (expMartingale k) 2 ceMu := by
  induction k with
  | zero =>
    rw [show expMartingale 0 = fun _ ↦ (0 : ℝ) by funext ω; simp [expMartingale]]
    exact memLp_const 0
  | succ k ih =>
    rw [show expMartingale (k + 1) = fun ω ↦ expMartingale k ω + ((ω k).1 - 1) by
      funext ω; rw [expMartingale, Finset.sum_range_succ]; rfl]
    exact ih.add (memLp_coord_sub_one k)

private lemma integrable_expMartingale_sq (k : ℕ) :
    Integrable (fun ω ↦ (expMartingale k ω) ^ 2) ceMu := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
    (measurable_expMartingale k).aestronglyMeasurable).1 (memLp_expMartingale k)

private lemma integral_past_mul_exp_sub_one (j : ℕ) {h : (Fin j → ℝ × Unit) → ℝ}
    (hm : Measurable h) (hint : Integrable (fun ω ↦ h (o2ncPast j ω)) ceMu) :
    ∫ ω, h (o2ncPast j ω) * ((ω j).1 - 1) ∂ceMu = 0 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hexp_int : Integrable (fun p : ℝ × Unit ↦ p.1 - 1)
      ((expMeasure 1).prod (Measure.dirac ())) := exp1_sub_one_props.1.comp_fst (Measure.dirac ())
  have hexp_mean : ∫ p : ℝ × Unit, (p.1 - 1) ∂((expMeasure 1).prod (Measure.dirac ())) = 0 := by
    rw [integral_prod _ hexp_int]; simp only [integral_dirac]; exact exp1_sub_one_props.2.2.1
  have hprod_int : Integrable (Function.uncurry fun past (p : ℝ × Unit) ↦ h past * (p.1 - 1))
      ((ceMu.map (o2ncPast j)).prod ((expMeasure 1).prod (Measure.dirac ()))) :=
    ((integrable_map_measure hm.aestronglyMeasurable
      (measurable_o2ncPast j).aemeasurable).2 hint).mul_prod hexp_int
  have hint_ω : Integrable (fun ω ↦ h (o2ncPast j ω) * ((ω j).1 - 1)) ceMu :=
    (integrable_past_prod_exp_noise_iff (ν := Measure.dirac ()) j
      hprod_int.aestronglyMeasurable).2 hprod_int
  rw [integral_past_prod_exp_noise (ν := Measure.dirac ()) j hprod_int.aestronglyMeasurable hint_ω]
  simp_rw [integral_const_mul, hexp_mean, mul_zero, integral_zero]

private lemma integral_expMartingale_sq (T : ℕ) : ∫ ω, (expMartingale T ω) ^ 2 ∂ceMu = (T : ℝ) := by
  induction T with
  | zero => simp [expMartingale]
  | succ k ih =>
    have hexp : (fun ω ↦ (expMartingale (k + 1) ω) ^ 2) = fun ω ↦
        ((expMartingale k ω) ^ 2 + 2 * (expMartingale k ω * ((ω k).1 - 1))) +
          ((ω k).1 - 1) ^ 2 := by
      funext ω; rw [show expMartingale (k + 1) ω = expMartingale k ω + ((ω k).1 - 1) by
        rw [expMartingale, Finset.sum_range_succ]; rfl]; ring
    have h1 := integrable_expMartingale_sq k
    have h2 : Integrable (fun ω ↦ expMartingale k ω * ((ω k).1 - 1)) ceMu :=
      (memLp_expMartingale k).integrable_mul (memLp_coord_sub_one k)
    have h12 : Integrable (fun ω ↦ (expMartingale k ω) ^ 2 +
        2 * (expMartingale k ω * ((ω k).1 - 1))) ceMu := h1.add (h2.const_mul 2)
    have h3 : Integrable (fun ω ↦ ((ω k).1 - 1) ^ 2) ceMu := by
      simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
        ((measurable_fst.comp (measurable_pi_apply k)).sub measurable_const).aestronglyMeasurable
        ).1 (memLp_coord_sub_one k)
    have hcross : ∫ ω, expMartingale k ω * ((ω k).1 - 1) ∂ceMu = 0 := by
      let hk : (Fin k → ℝ × Unit) → ℝ := fun past ↦ ∑ j : Fin k, ((past j).1 - 1)
      have hhk : ∀ ω, expMartingale k ω = hk (o2ncPast k ω) := fun ω ↦ by
        rw [expMartingale, ← Fin.sum_univ_eq_sum_range]; rfl
      simp_rw [hhk]
      refine integral_past_mul_exp_sub_one k (Finset.measurable_sum _ fun j _ ↦
        (measurable_fst.comp (measurable_pi_apply j)).sub measurable_const) ?_
      simpa only [← hhk] using (memLp_expMartingale k).integrable one_le_two
    have hcoord_sq : ∫ ω, ((ω k).1 - 1) ^ 2 ∂ceMu = 1 := by
      have hmeas : Measurable (fun ω : ℕ → ℝ × Unit ↦ (ω k).1) :=
        measurable_fst.comp (measurable_pi_apply k)
      have hmap := integral_map (μ := ceMu) hmeas.aemeasurable (f := fun x : ℝ ↦ (x - 1) ^ 2)
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      rw [o2ncMeasure_map_eval_fst] at hmap; rw [← hmap]; exact exp1_sub_one_props.2.2.2
    rw [hexp, integral_add h12 h3, integral_add h1 (h2.const_mul 2), integral_const_mul, hcross,
      mul_zero, add_zero, ih, hcoord_sq]; push_cast; ring

private lemma kolmogorov_max_ineq_expMartingale (T : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ceMu.real {ω | ∃ k ≤ T, r < |expMartingale k ω|} ≤ (T : ℝ) := by
  let A : ℕ → Set (ℕ → ℝ × Unit) :=
    fun k ↦ {ω | r < |expMartingale k ω| ∧ ∀ j < k, |expMartingale j ω| ≤ r}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_expMartingale k))
      ).inter (measurableSet_forall_abs_le k r expMartingale fun j _ ↦ measurable_expMartingale j)
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.range (T + 1)) : Set ℕ) A := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · linarith [h1.1, h2.2 k₁ hlt]
    · linarith [h2.1, h1.2 k₂ hlt]
  have hU_eq : {ω | ∃ k ≤ T, r < |expMartingale k ω|} = ⋃ k ∈ Finset.range (T + 1), A k := by
    ext ω; constructor
    · rintro ⟨k, hkT, hkr⟩; classical
      have hex : ∃ n, r < |expMartingale n ω| := ⟨k, hkr⟩
      exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Nat.find_min' hex hkr).trans hkT)))
        ⟨Nat.find_spec hex, fun j hj ↦ not_lt.1 (Nat.find_min hex hj)⟩
    · intro hω; rcases Set.mem_iUnion₂.1 hω with ⟨k, hk, hAk⟩
      exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hAk.1⟩
  have hMT_sq := integrable_expMartingale_sq T
  have hpiece : ∀ k ∈ Finset.range (T + 1),
      r ^ 2 * ceMu.real (A k) ≤ ∫ ω in A k, (expMartingale T ω) ^ 2 ∂ceMu := by
    intro k hk; have hkT : k ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hMk_sq := integrable_expMartingale_sq k
    have hcross_int : Integrable (fun ω ↦ expMartingale k ω *
        (expMartingale T ω - expMartingale k ω)) ceMu :=
      (memLp_expMartingale k).integrable_mul ((memLp_expMartingale T).sub (memLp_expMartingale k))
    have hcross_zero :
        ∫ ω in A k, expMartingale k ω * (expMartingale T ω - expMartingale k ω) ∂ceMu = 0 := by
      have hdiff : ∀ ω, expMartingale T ω - expMartingale k ω =
          ∑ j ∈ Finset.Ico k T, ((ω j).1 - 1) := fun ω ↦ by
        have := Finset.sum_range_add_sum_Ico (fun j ↦ (ω j).1 - 1) hkT
        unfold expMartingale; linarith
      simp_rw [hdiff, Finset.mul_sum]
      have hint_j : ∀ j ∈ Finset.Ico k T,
          Integrable (fun ω ↦ expMartingale k ω * ((ω j).1 - 1)) (ceMu.restrict (A k)) := fun j _ ↦
        ((memLp_expMartingale k).integrable_mul (memLp_coord_sub_one j)).integrableOn
      rw [integral_finsetSum (Finset.Ico k T) hint_j]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hkj : k ≤ j := (Finset.mem_Ico.1 hj).1; rw [← integral_indicator (hA_meas k)]
      let pastSum : ℕ → (Fin j → ℝ × Unit) → ℝ :=
        fun m p ↦ ∑ i ∈ Finset.range m, if h : i < j then (p ⟨i, h⟩).1 - 1 else 0
      have hpast_eq : ∀ m ≤ j, ∀ ω, expMartingale m ω = pastSum m (o2ncPast j ω) := fun m hm ω ↦
        Finset.sum_congr rfl fun i hi ↦ by
          have hij : i < j := lt_of_lt_of_le (Finset.mem_range.1 hi) hm; simp [hij, o2ncPast_def]
      have hpast_meas : ∀ m, Measurable (pastSum m) := fun m ↦
        Finset.measurable_sum _ fun i _ ↦ by
          by_cases h : i < j
          · simp only [h, ↓reduceDIte]
            exact (measurable_fst.comp (measurable_pi_apply (⟨i, h⟩ : Fin j))).sub measurable_const
          · simp only [h, ↓reduceDIte]; exact measurable_const
      let Apast : Set (Fin j → ℝ × Unit) := {p | r < |pastSum k p| ∧ ∀ i < k, |pastSum i p| ≤ r}
      have hApast_meas : MeasurableSet Apast :=
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hpast_meas k))).inter
          (measurableSet_forall_abs_le k r pastSum fun i _ ↦ hpast_meas i)
      have hA_pre : ∀ ω, ω ∈ A k ↔ o2ncPast j ω ∈ Apast := fun ω ↦ by
        simp only [A, Apast, Set.mem_ofPred_eq, hpast_eq k hkj ω]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ by rw [← hpast_eq i (by omega) ω]; exact h2 i hi⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ by rw [hpast_eq i (by omega) ω]; exact h2 i hi⟩⟩
      let hfn : (Fin j → ℝ × Unit) → ℝ := Set.indicator Apast (pastSum k)
      have heq_ind : (fun ω ↦ hfn (o2ncPast j ω)) = Set.indicator (A k) (expMartingale k) := by
        funext ω; by_cases hω : ω ∈ A k
        · simp [hfn, hω, (hA_pre ω).1 hω, hpast_eq k hkj ω]
        · simp [hfn, hω, mt (hA_pre ω).2 hω]
      simp_rw [show ∀ ω, Set.indicator (A k) (fun ω ↦ expMartingale k ω * ((ω j).1 - 1)) ω =
          hfn (o2ncPast j ω) * ((ω j).1 - 1) from fun ω ↦ by
        rw [congrFun heq_ind ω]; by_cases hω : ω ∈ A k <;> simp [hω]]
      refine integral_past_mul_exp_sub_one j ((hpast_meas k).indicator hApast_meas) ?_
      rw [heq_ind]; exact ((memLp_expMartingale k).integrable one_le_two).indicator (hA_meas k)
    have hlow : r ^ 2 * ceMu.real (A k) ≤ ∫ ω in A k, (expMartingale k ω) ^ 2 ∂ceMu := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (r ^ 2)]
      refine setIntegral_mono_on (integrable_const _).integrableOn hMk_sq.integrableOn
        (hA_meas k) fun ω hω ↦ by simpa [sq_abs] using pow_le_pow_left₀ hr.le hω.1.le 2
    have hsum : Integrable (fun ω ↦ (expMartingale k ω) ^ 2 +
        2 * (expMartingale k ω * (expMartingale T ω - expMartingale k ω))) ceMu :=
      hMk_sq.add (hcross_int.const_mul 2)
    have hmono := setIntegral_mono_on hsum.integrableOn hMT_sq.integrableOn (hA_meas k) fun ω _ ↦ by
      nlinarith [sq_nonneg (expMartingale T ω - expMartingale k ω)]
    rw [integral_add hMk_sq.integrableOn (hcross_int.const_mul 2).integrableOn, integral_const_mul,
      hcross_zero, mul_zero, add_zero] at hmono
    exact hlow.trans hmono
  rw [hU_eq, measureReal_biUnion_finset hA_disj (fun k _ ↦ hA_meas k), Finset.mul_sum]
  exact ((Finset.sum_le_sum hpiece).trans_eq (integral_biUnion_finset _ (fun k _ ↦ hA_meas k)
    hA_disj (fun k _ ↦ hMT_sq.integrableOn)).symm).trans ((setIntegral_le_integral hMT_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq (integral_expMartingale_sq T))

/-- Drift tolerance `ceDelta = 1 / 10000`. -/
def ceDelta : ℝ := (1 : ℝ) / 10000

/-- Good probability event on which all stepsizes `j < ceT` are nonnegative and all scaled
cumulative deviations `ceD * |expMartingale k ω|` (`k ≤ ceT`) stay within `ceDelta / 2`. -/
def ceGoodEvent : Set (ℕ → ℝ × Unit) :=
  {ω | (∀ j < ceT, 0 ≤ (ω j).1) ∧ (∀ k ≤ ceT, |expMartingale k ω| ≤ ceDelta / (2 * ceD))}

/-- Measurability of `ceGoodEvent`. -/
theorem measurableSet_ceGoodEvent : MeasurableSet ceGoodEvent := by
  have h1 : MeasurableSet {ω : ℕ → ℝ × Unit | ∀ j < ceT, 0 ≤ (ω j).1} := by
    rw [show {ω : ℕ → ℝ × Unit | ∀ j < ceT, 0 ≤ (ω j).1} =
      ⋂ j, ⋂ (_ : j < ceT), {ω : ℕ → ℝ × Unit | 0 ≤ (ω j).1} by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (measurable_fst.comp (measurable_pi_apply j))
  have h2 : MeasurableSet {ω : ℕ → ℝ × Unit | ∀ k ≤ ceT,
      |expMartingale k ω| ≤ ceDelta / (2 * ceD)} := by
    simpa [Nat.lt_succ_iff] using measurableSet_forall_abs_le (ceT + 1) (ceDelta / (2 * ceD))
      expMartingale fun k _ ↦ measurable_expMartingale k
  exact h1.inter h2

/-- High-probability bound `ceMu.real ceGoodEvent ≥ 1 - 1 / 10000`. -/
theorem measureReal_ceGoodEvent_ge : 1 - (1 : ℝ) / 10000 ≤ ceMu.real ceGoodEvent := by
  let r : ℝ := ceDelta / (2 * ceD)
  have hr : 0 < r := div_pos (by unfold ceDelta; norm_num) (by linarith [ceD_pos])
  let P : Set (ℕ → ℝ × Unit) := {ω | ∀ j < ceT, 0 ≤ (ω j).1}
  let B : Set (ℕ → ℝ × Unit) := {ω | ∃ k ≤ ceT, r < |expMartingale k ω|}
  have hPc_null : ceMu Pᶜ = 0 := by
    have hsub : Pᶜ ⊆ ⋃ j ∈ (Finset.range ceT : Set ℕ), {ω : ℕ → ℝ × Unit | (ω j).1 < 0} := by
      intro ω hω; simp only [P, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      rcases hω with ⟨j, hj, hlt⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) hlt
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun j _ ↦ ?_)
    have hmeas : Measurable (fun ω : ℕ → ℝ × Unit ↦ (ω j).1) :=
      measurable_fst.comp (measurable_pi_apply j)
    rw [show {ω : ℕ → ℝ × Unit | (ω j).1 < 0} = (fun ω ↦ (ω j).1) ⁻¹' Set.Iio 0 from rfl,
      ← Measure.map_apply hmeas measurableSet_Iio, o2ncMeasure_map_eval_fst]
    exact measure_mono_null (fun x (hx : x < 0) ↦ not_lt.2 hx.le)
      (ae_iff.1 (TauCeti.Probability.ae_pos_expMeasure 1))
  have hcompl_sub : ceGoodEventᶜ ⊆ Pᶜ ∪ B := fun ω hω ↦ by
    by_cases hP : ω ∈ P
    · right; have hnot : ¬ ∀ k ≤ ceT, |expMartingale k ω| ≤ r := fun h ↦ hω ⟨hP, h⟩
      push Not at hnot; exact hnot
    · exact Or.inl hP
  have hcompl_le : ceMu.real ceGoodEventᶜ ≤ ceMu.real B :=
    ((ENNReal.toReal_mono (measure_ne_top ceMu _) (measure_mono hcompl_sub)).trans
      (measureReal_union_le _ _)).trans_eq (by simp [Measure.real, hPc_null])
  have hB_le : ceMu.real B ≤ (ceT : ℝ) / r ^ 2 := by
    rw [le_div_iff₀ (pow_pos hr 2), mul_comm]; exact kolmogorov_max_ineq_expMartingale ceT hr
  have hnum : (ceT : ℝ) / r ^ 2 ≤ (1 : ℝ) / 10000 := by
    dsimp [r]; unfold ceDelta; rw [ceT_cast, ceD_val]; norm_num
  have htot := measureReal_add_measureReal_compl (μ := ceMu) measurableSet_ceGoodEvent
  simp only [probReal_univ] at htot; linarith

end Kolmogorov

/-! ### Part 2: Discrete Cosine Sum and Sign-Locking Induction -/

section SignLocking

private abbrev ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma finOne_inner_ceE0 (v : EuclideanSpace ℝ (Fin 1)) : ⟪ceE0, v⟫ = v 0 := by
  simp [ceE0, PiLp.inner_apply]

private lemma finOne_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 1)) :
    (∑ i ∈ s, f i) 0 = ∑ i ∈ s, f i 0 := by
  simp only [← finOne_inner_ceE0, inner_sum]

/-- Trajectory iterate sequence for the counterexample. -/
abbrev ceX := o2ncX (0 : EuclideanSpace ℝ (Fin 1)) ceStoGrad ceBeta (scaleFreeFTRLAlg ceD)
/-- Increment sequence for the counterexample. -/
abbrev ceZ := o2ncZ (0 : EuclideanSpace ℝ (Fin 1)) ceStoGrad ceBeta (scaleFreeFTRLAlg ceD)
private abbrev ceGSeq :=
  o2ncG (0 : EuclideanSpace ℝ (Fin 1)) ceStoGrad ceBeta (scaleFreeFTRLAlg ceD)
/-- Model EMA iterate sequence for the counterexample. -/
abbrev ceXBar :=
  o2ncXBar (0 : EuclideanSpace ℝ (Fin 1)) ceStoGrad ceBeta (scaleFreeFTRLAlg ceD)

/-- Cutover horizon `ceT0 = ⌊(ceM - 1) / ceD⌋` staying inside `[0, ceM]` on `ceGoodEvent`. -/
def ceT0 : ℕ := Nat.floor ((ceM - 1) / ceD)

private lemma ceD_mul_ceT0_le : ceD * (ceT0 : ℝ) ≤ ceM - 1 := by
  rw [mul_comm]; exact (le_div_iff₀ ceD_pos).1
    (Nat.floor_le (div_nonneg (by linarith [ceM_bounds.2, ceN_cast]) ceD_pos.le))

/-- Upper bound `ceM - 1 < ceD * (ceT0 + 1)`. -/
theorem ceM_sub_one_lt_ceD_mul_ceT0_succ : ceM - 1 < ceD * ((ceT0 : ℝ) + 1) := by
  rw [mul_comm]; exact (div_lt_iff₀ ceD_pos).1 (Nat.lt_floor_add_one _)

/-- Strict horizon ordering `ceT0 < ceT`. -/
theorem ceT0_lt_ceT : ceT0 < ceT := Nat.cast_lt.1 (lt_of_mul_lt_mul_left (by
  rw [ceD_mul_ceT]; linarith [ceD_mul_ceT0_le, ceM_bounds.1] : ceD * (ceT0 : ℝ) < ceD * (ceT : ℝ))
  ceD_pos.le)

private lemma cos_geom_sum_sq_le (β t α : ℝ) (k : ℕ) :
    (1 - 2 * β * Real.cos α + β ^ 2) *
      (∑ u ∈ Finset.range k, β ^ u * Real.cos (t - α * (u : ℝ))) ^ 2 ≤ (1 + |β ^ k|) ^ 2 := by
  let z : ℂ := (β : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I)
  let S : ℂ := ∑ u ∈ Finset.range k, z ^ u
  have hre : (Complex.exp ((t : ℂ) * Complex.I) * S).re =
      ∑ u ∈ Finset.range k, β ^ u * Real.cos (t - α * (u : ℝ)) := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hz : z ^ u = ((β ^ u : ℝ) : ℂ) * Complex.exp (((-α * (u : ℝ) : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [hz, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
      show (t : ℂ) * Complex.I + ((-α * (u : ℝ) : ℝ) : ℂ) * Complex.I =
        ((t - α * (u : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_pow, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hA : |∑ u ∈ Finset.range k, β ^ u * Real.cos (t - α * (u : ℝ))| ≤ ‖S‖ := by
    rw [← hre]; exact (Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hnorm_z : ‖z‖ = |β| := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hmul : ‖1 - z‖ * ‖S‖ ≤ 1 + |β ^ k| := by
    rw [← norm_mul, show (1 - z) * S = 1 - z ^ k by
      dsimp [S]; rw [← neg_sub z 1, neg_mul, mul_comm (z - 1), geom_sum_mul]; ring]
    exact (norm_sub_le 1 (z ^ k)).trans (by rw [norm_one, norm_pow, hnorm_z, abs_pow])
  have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * β * Real.cos α + β ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz_exp : z = (β : ℂ) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) := by
      dsimp [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hzr : z.re = β * Real.cos α := by
      rw [hz_exp]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hzi : z.im = -(β * Real.sin α) := by
      rw [hz_exp]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hzr, hzi]
    linear_combination β ^ 2 * Real.sin_sq_add_cos_sq α
  rw [← hsq, ← sq_abs (∑ u ∈ Finset.range k, _), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans hmul) 2

/-- Exponential decay bound `ceBeta ^ k ≤ exp (-ceTheta * k)`. -/
theorem ceBeta_pow_le_exp (k : ℕ) : ceBeta ^ k ≤ Real.exp (-ceTheta * (k : ℝ)) := by
  have h1 : ceBeta ≤ Real.exp (-ceTheta) := by
    rw [ceBeta_eq]; linarith [Real.add_one_le_exp (-ceTheta)]
  calc ceBeta ^ k ≤ (Real.exp (-ceTheta)) ^ k := pow_le_pow_left₀ ceBeta_pos.le h1 k
    _ = Real.exp (-ceTheta * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma ceGoodEvent_noise_bound {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) {s : ℕ}
    (hs : s < ceT) : |ceD * (expMartingale (s + 1) ω - expMartingale 1 ω)| ≤ ceDelta := by
  have hsub : |expMartingale (s + 1) ω - expMartingale 1 ω| ≤ ceDelta / ceD :=
    (abs_sub _ _).trans ((add_le_add (hω.2 (s + 1) (Nat.succ_le_of_lt hs))
      (hω.2 1 ceOne_le_ceT)).trans_eq (by ring))
  rw [abs_mul, abs_of_pos ceD_pos]
  exact (mul_le_mul_of_nonneg_left hsub ceD_pos.le).trans_eq (mul_div_cancel₀ ceDelta ceD_pos.ne')

private lemma ceX_of_ceZ {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) {s : ℕ} (hs : s < ceT0)
    (hZ : ∀ j, 1 ≤ j → j ≤ s → ceZ j ω = EuclideanSpace.single 0 ceD) :
    ceX (s + 1) ω 0 = ∑ j ∈ Finset.Ico 1 (s + 1), (ω j).1 * ceD ∧
    ceX (s + 1) ω 0 = ceD * (s : ℝ) + ceD * (expMartingale (s + 1) ω - expMartingale 1 ω) ∧
    0 ≤ ceX (s + 1) ω 0 ∧ ceX (s + 1) ω 0 ≤ ceM := by
  have hsum : ceX (s + 1) ω 0 = ∑ j ∈ Finset.Ico 1 (s + 1), (ω j).1 * ceD := by
    have htel := o2ncX_sub_o2ncX_eq_sum (x₀ := (0 : EuclideanSpace ℝ (Fin 1))) ceStoGrad ceBeta
      (scaleFreeFTRLAlg ceD) (Nat.zero_le (s + 1)) ω
    simp only [o2ncX_zero, sub_zero] at htel
    have h0 : o2ncZ 0 ceStoGrad ceBeta (scaleFreeFTRLAlg ceD) 0 ω = 0 := by
      simp [o2ncZ_eq, scaleFreeFTRLAlg_def]
    dsimp only [ceX]; rw [htel, show ∑ m ∈ Finset.Ico 0 (s + 1),
      (ω m).1 • o2ncZ 0 ceStoGrad ceBeta (scaleFreeFTRLAlg ceD) m ω =
      ∑ m ∈ Finset.Ico 1 (s + 1), (ω m).1 • EuclideanSpace.single 0 ceD by
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s), h0, smul_zero, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj; exact congrArg ((ω j).1 • ·) (hZ j hj1 (by omega)),
      finOne_sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hdrift : ceX (s + 1) ω 0 =
      ceD * (s : ℝ) + ceD * (expMartingale (s + 1) ω - expMartingale 1 ω) := by
    rw [hsum, show expMartingale (s + 1) ω - expMartingale 1 ω =
        ∑ j ∈ Finset.Ico 1 (s + 1), ((ω j).1 - 1) by
      have := Finset.sum_range_add_sum_Ico (fun j ↦ (ω j).1 - 1) (Nat.succ_le_succ (Nat.zero_le s))
      unfold expMartingale; linarith,
      Finset.mul_sum, show ceD * (s : ℝ) = ∑ _j ∈ Finset.Ico 1 (s + 1), ceD by simp; ring,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hsum, hdrift, ?_, ?_⟩
  · rw [hsum]; exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hω.1 j (lt_trans
      (Finset.mem_Ico.1 hj).2 (lt_of_le_of_lt (Nat.succ_le_of_lt hs) ceT0_lt_ceT))) ceD_pos.le
  · have hnoise := (abs_le.1 (ceGoodEvent_noise_bound hω (lt_trans hs ceT0_lt_ceT))).2
    have hds := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hs.le) ceD_pos.le
    have hdel : ceDelta ≤ 1 := by unfold ceDelta; norm_num
    linarith [ceD_mul_ceT0_le]

private lemma clipBall_pos_smul_ceE0 {c : ℝ} (hc : ceD ≤ c) :
    Optimization.clipBall ceD (c • ceE0) = EuclideanSpace.single 0 ceD := by
  have hcpos : 0 < c := lt_of_lt_of_le ceD_pos hc
  have hnorm : ‖c • ceE0‖ = c := by simp [ceE0, norm_smul, abs_of_pos hcpos]
  rw [show EuclideanSpace.single 0 ceD = ceD • ceE0 by ext i; fin_cases i; simp [ceE0]]
  rcases hc.eq_or_lt with rfl | hlt
  · exact Optimization.clipBall_of_norm_le hnorm.le
  · rw [Optimization.clipBall_of_lt_norm (hnorm.symm ▸ hlt), hnorm, smul_smul,
      div_mul_cancel₀ ceD hcpos.ne']

/-- Sign-locking induction: on `ceGoodEvent`, every increment `ceZ k ω` (`1 ≤ k < ceT0`)
saturates at `+ceD • e₀`. -/
theorem ceZ_eq_single_ceD {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) :
    ∀ k, 1 ≤ k → k < ceT0 → ceZ k ω = EuclideanSpace.single 0 ceD := by
  have hne0 : ‖ceE0‖ = 1 := by simp [ceE0]
  have hW_pos : 0 < ceW := by rw [ceW_eq]; norm_num
  have hB_pos : 0 ≤ ceB := by rw [ceB_eq]; norm_num
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 hkT0
    have hX : ∀ s < k,
        ceX (s + 1) ω 0 = ∑ j ∈ Finset.Ico 1 (s + 1), (ω j).1 * ceD ∧
        ceX (s + 1) ω 0 = ceD * (s : ℝ) + ceD * (expMartingale (s + 1) ω - expMartingale 1 ω) ∧
        0 ≤ ceX (s + 1) ω 0 ∧ ceX (s + 1) ω 0 ≤ ceM := fun s hs ↦
      ceX_of_ceZ hω (lt_trans hs hkT0) fun j hj1 hjs ↦ ih j (by omega) hj1 (by omega)
    let a : ℕ → ℝ := fun s ↦ 1 + ceB * Real.cos (ceW * ceX (s + 1) ω 0)
    have hG_eq : ∀ s < k, ceGSeq s ω = (-a s) • ceE0 := fun s hs ↦ by
      dsimp only [ceGSeq]
      rw [o2ncG_eq, ceStoGrad_apply, gradient_ceF_eq,
        ceF1Deriv_on_Icc (hX s hs).2.2.1 (hX s hs).2.2.2]
      congr 1; dsimp [a]; ring
    let S : ℝ := ∑ s ∈ Finset.range k, ceBeta ^ (k - 1 - s) * a s
    let R : ℝ := Real.sqrt (∑ s ∈ Finset.range k, ceBeta ^ (2 * (k - 1 - s)) * (a s) ^ 2)
    have hR_pos : 0 < R := by
      refine Real.sqrt_pos.2 (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun s _ ↦ mul_nonneg (pow_nonneg ceBeta_pos.le _) (sq_nonneg _))
        (Finset.mem_range.2 (by omega : 0 < k))))
      have hx1 : ceX 1 ω 0 = 0 := by rw [(hX 0 (by omega)).1]; simp
      have ha0 : a 0 = 1 + ceB := by simp [a, hx1]
      rw [ha0]; have hβ := ceBeta_pos; rw [ceB_eq]; positivity
    have hR_le_S : R ≤ S := by
      by_cases hcase : ceX k ω 0 ≤ 18 / 10
      · have ha_pos : ∀ s ∈ Finset.range k, 0 ≤ ceBeta ^ (k - 1 - s) * a s := fun s hs ↦ by
          have hsk : s < k := Finset.mem_range.1 hs
          have hx_le : ceX (s + 1) ω 0 ≤ 18 / 10 := by
            have hxk : ceX k ω 0 = ∑ j ∈ Finset.Ico 1 k, (ω j).1 * ceD := by
              simpa [Nat.sub_add_cancel hk1] using (hX (k - 1) (by omega)).1
            rw [(hX s hsk).1]
            linarith [Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (le_refl 1) (Nat.succ_le_of_lt hsk)) fun j hj _ ↦
                mul_nonneg (hω.1 j (lt_trans (Finset.mem_Ico.1 hj).2 (lt_trans hkT0 ceT0_lt_ceT)))
                  ceD_pos.le]
          have hcos_ge : -Real.sqrt 3 / 2 ≤ Real.cos (ceW * ceX (s + 1) ω 0) := by
            rw [show -Real.sqrt 3 / 2 = Real.cos (5 * Real.pi / 6) by
              rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
                Real.cos_pi_div_six]; ring]
            exact Real.cos_le_cos_of_nonneg_of_le_pi
              (mul_nonneg hW_pos.le (hX s hsk).2.2.1)
              (by linarith [Real.pi_pos]) (by rw [ceW_eq]; linarith [Real.pi_gt_d2])
          have hlt : ceB * Real.sqrt 3 / 2 < 1 := by
            rw [ceB_eq]; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
          exact mul_nonneg (pow_nonneg ceBeta_pos.le _) (by dsimp [a]; nlinarith)
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg ha_pos, ?_⟩
        rw [show ∑ s ∈ Finset.range k, ceBeta ^ (2 * (k - 1 - s)) * (a s) ^ 2 =
            ∑ s ∈ Finset.range k, (ceBeta ^ (k - 1 - s) * a s) ^ 2 from
          Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, ← pow_mul']]
        exact Finset.sum_sq_le_sq_sum_of_nonneg ha_pos
      · push Not at hcase
        have hθk : 7 < ceTheta * (k : ℝ) := by
          have hxk : ceX k ω 0 = ceD * ((k - 1 : ℕ) : ℝ) +
              ceD * (expMartingale k ω - expMartingale 1 ω) := by
            simpa [Nat.sub_add_cancel hk1] using (hX (k - 1) (by omega)).2.1
          have hnoise := (abs_le.1 (ceGoodEvent_noise_bound hω (s := k - 1)
            (lt_trans (by omega) ceT0_lt_ceT))).2
          rw [Nat.sub_add_cancel hk1] at hnoise
          have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (Nat.sub_le k 1)
          have hdel : ceDelta = 1 / 10000 := rfl
          rw [ceD_eq] at hxk hnoise; nlinarith [ceTheta_pos]
        have hβk : ceBeta ^ k < 1 / 1000 := by
          have hpow : (27 / 10 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * 1 = (7 : ℝ) by norm_num] at hpow
          refine (ceBeta_pow_le_exp k).trans_lt
            ((Real.exp_lt_exp.2 (by linarith : -ceTheta * (k : ℝ) < -7)).trans ?_)
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 7) (by norm_num)]
          linarith [show (1000 : ℝ) < (27 / 10 : ℝ) ^ 7 by norm_num]
        let α : ℝ := ceW * ceD; let t : ℝ := ceW * ceD * ((k - 1 : ℕ) : ℝ)
        let A : ℝ := ∑ u ∈ Finset.range k, ceBeta ^ u * Real.cos (t - α * (u : ℝ))
        have hα_eq : α = (7 / 20 : ℝ) * ceTheta := by dsimp [α]; rw [ceD_eq, ceW_eq]; ring
        have hden : ((529 / 500 : ℝ) * ceTheta) ^ 2 ≤ 1 - 2 * ceBeta * Real.cos α + ceBeta ^ 2 := by
          have hα_pos : 0 < α := by rw [hα_eq]; linarith [ceTheta_pos]
          have hα_lt : α ≤ 1 / 100 := by rw [hα_eq, ceTheta_eq]; norm_num
          have hsin : (999 / 2000 : ℝ) * α ≤ Real.sin (α / 2) := by
            have := Real.sin_ge_sub_cube (x := α / 2) (by positivity); nlinarith [sq_nonneg α]
          have h1cos : 2 * ((999 / 2000 : ℝ) * α) ^ 2 ≤ 1 - Real.cos α := by
            rw [one_sub_cos_eq]; nlinarith [pow_le_pow_left₀ (by positivity) hsin 2]
          have hβ_ge : (999 / 1000 : ℝ) ≤ ceBeta := by rw [ceBeta_eq, ceTheta_eq]; norm_num
          rw [show 1 - 2 * ceBeta * Real.cos α + ceBeta ^ 2 =
            ceTheta ^ 2 + 2 * ceBeta * (1 - Real.cos α) by rw [ceBeta_eq]; ring]
          have hprod := (mul_le_mul_of_nonneg_right
            (by linarith : 2 * (999 / 1000 : ℝ) ≤ 2 * ceBeta)
            (by positivity : (0 : ℝ) ≤ 2 * ((999 / 2000 : ℝ) * α) ^ 2)).trans
            (mul_le_mul_of_nonneg_left h1cos (by linarith [ceBeta_pos]))
          rw [hα_eq] at hprod; nlinarith [sq_nonneg ceTheta]
        have hA_le : |A| ≤ (1 + ceBeta ^ k) / ((529 / 500 : ℝ) * ceTheta) := by
          have hA2 : (|A| * ((529 / 500 : ℝ) * ceTheta)) ^ 2 ≤ (1 + ceBeta ^ k) ^ 2 := by
            rw [mul_pow, sq_abs, mul_comm]
            exact (mul_le_mul_of_nonneg_right hden (sq_nonneg A)).trans
              ((cos_geom_sum_sq_le ceBeta t α k).trans_eq
                (by rw [abs_of_nonneg (pow_nonneg ceBeta_pos.le k)]))
          rw [le_div_iff₀ (by linarith [ceTheta_pos])]
          nlinarith [abs_nonneg A, ceTheta_pos, pow_nonneg ceBeta_pos.le k]
        have hgeom : ∑ u ∈ Finset.range k, ceBeta ^ u = (1 - ceBeta ^ k) / ceTheta := by
          rw [geom_sum_eq ceBeta_lt_one.ne, show ceBeta - 1 = -ceTheta by rw [ceBeta_eq]; ring]
          field_simp [ceTheta_pos.ne']; ring
        have hS_ref : S = (∑ u ∈ Finset.range k, ceBeta ^ u) +
            ceB * ∑ u ∈ Finset.range k, ceBeta ^ u * Real.cos (ceW * ceX (k - u) ω 0) := by
          dsimp [S]
          rw [show ∑ s ∈ Finset.range k, ceBeta ^ (k - 1 - s) * a s =
              ∑ u ∈ Finset.range k, ceBeta ^ u * a (k - 1 - u) by
            rw [← Finset.sum_range_reflect (fun u ↦ ceBeta ^ u * a (k - 1 - u)) k]
            exact Finset.sum_congr rfl fun s hs ↦ by
              have := Finset.mem_range.1 hs; rw [show k - 1 - (k - 1 - s) = s by omega],
            Finset.sum_congr rfl fun u hu ↦ show ceBeta ^ u * a (k - 1 - u) =
              ceBeta ^ u + ceB * (ceBeta ^ u * Real.cos (ceW * ceX (k - u) ω 0)) by
                have := Finset.mem_range.1 hu; dsimp [a]
                rw [show k - 1 - u + 1 = k - u by omega]; ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpert : |∑ u ∈ Finset.range k, ceBeta ^ u * Real.cos (ceW * ceX (k - u) ω 0) - A| ≤
            ceW * ceDelta / ceTheta := by
          rw [show ∑ u ∈ Finset.range k, ceBeta ^ u * Real.cos (ceW * ceX (k - u) ω 0) - A =
              ∑ u ∈ Finset.range k, ceBeta ^ u *
                (Real.cos (ceW * ceX (k - u) ω 0) - Real.cos (t - α * (u : ℝ))) by
            dsimp [A]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring]
          have hsum_le : |∑ u ∈ Finset.range k, ceBeta ^ u *
              (Real.cos (ceW * ceX (k - u) ω 0) - Real.cos (t - α * (u : ℝ)))| ≤
              (ceW * ceDelta) * ∑ u ∈ Finset.range k, ceBeta ^ u := by
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
            have huk := Finset.mem_range.1 hu
            rw [abs_mul, abs_of_nonneg (pow_nonneg ceBeta_pos.le u), mul_comm (ceW * ceDelta)]
            refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_)
              (pow_nonneg ceBeta_pos.le u)
            have hx := (hX (k - 1 - u) (by omega)).2.1
            have hnb := ceGoodEvent_noise_bound hω (s := k - 1 - u)
              (lt_trans (by omega) ceT0_lt_ceT)
            rw [show k - 1 - u + 1 = k - u by omega] at hx hnb
            rw [show ceW * ceX (k - u) ω 0 - (t - α * (u : ℝ)) =
                ceW * (ceD * (expMartingale (k - u) ω - expMartingale 1 ω)) by
              rw [hx]; dsimp [t, α]; rw [Nat.cast_sub (by omega)]; ring,
              abs_mul, abs_of_nonneg hW_pos.le]
            exact mul_le_mul_of_nonneg_left hnb hW_pos.le
          refine hsum_le.trans ?_; rw [hgeom]
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (by linarith [pow_nonneg ceBeta_pos.le k] : 1 - ceBeta ^ k ≤ 1) ceTheta_pos.le)
            (mul_nonneg hW_pos.le (by unfold ceDelta; positivity))).trans_eq (by ring)
        have hθS : 3 / 100 ≤ ceTheta * S := by
          have hS_ge : (1 - ceBeta ^ k) / ceTheta -
              ceB * ((1 + ceBeta ^ k) / ((529 / 500 : ℝ) * ceTheta)) -
              ceB * (ceW * ceDelta / ceTheta) ≤ S := by
            rw [hS_ref, hgeom]
            have hcos_ge := (abs_le.1 hpert).1; have hA_ge := (abs_le.1 hA_le).1
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hS_ge ceTheta_pos.le
          rw [show ceTheta * ((1 - ceBeta ^ k) / ceTheta -
              ceB * ((1 + ceBeta ^ k) / ((529 / 500 : ℝ) * ceTheta)) -
              ceB * (ceW * ceDelta / ceTheta)) =
              (1 - ceBeta ^ k) - (500 / 529 : ℝ) * ceB * (1 + ceBeta ^ k) -
                ceB * ceW * ceDelta by field_simp [ceTheta_pos.ne']] at hmul
          rw [ceB_eq, ceW_eq] at hmul; unfold ceDelta at hmul; linarith
        have hR_le : R ≤ 3 / Real.sqrt ceTheta := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [div_pow, Real.sq_sqrt ceTheta_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num]
          refine (show ∑ s ∈ Finset.range k, ceBeta ^ (2 * (k - 1 - s)) * (a s) ^ 2 ≤
              9 * ∑ u ∈ Finset.range k, ceBeta ^ u by
            rw [← Finset.sum_range_reflect (fun u ↦ ceBeta ^ u) k, Finset.mul_sum]
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have ha9 : (a s) ^ 2 ≤ 9 := by
              have h1 : |a s| ≤ 3 := (abs_add_le _ _).trans (by
                rw [abs_one, abs_mul, abs_of_nonneg hB_pos]
                have hB2 : ceB ≤ 2 := by rw [ceB_eq]; norm_num
                nlinarith [Real.abs_cos_le_one (ceW * ceX (s + 1) ω 0)])
              nlinarith [sq_abs (a s), abs_nonneg (a s)]
            have hpow : ceBeta ^ (2 * (k - 1 - s)) ≤ ceBeta ^ (k - 1 - s) := by
              rw [pow_mul']; nlinarith [pow_nonneg ceBeta_pos.le (k - 1 - s),
                pow_le_one₀ ceBeta_pos.le ceBeta_lt_one.le (n := k - 1 - s)]
            nlinarith [sq_nonneg (a s), pow_nonneg ceBeta_pos.le (k - 1 - s)]).trans ?_
          rw [hgeom, mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ceBeta_pos.le k]) ceTheta_pos.le
        have hcomp : 3 / Real.sqrt ceTheta ≤ (3 / 100 : ℝ) / ceTheta := by
          have hsqrt : Real.sqrt ceTheta ≤ 1 / 100 :=
            Real.sqrt_le_iff.2 ⟨by norm_num, by rw [ceTheta_eq]; norm_num⟩
          rw [div_le_div_iff₀ (Real.sqrt_pos.2 ceTheta_pos) ceTheta_pos]
          nlinarith [Real.sqrt_nonneg ceTheta, Real.sq_sqrt ceTheta_pos.le]
        exact hR_le.trans (hcomp.trans ((div_le_iff₀ ceTheta_pos).2 (by linarith)))
    have hZ_eq : ceZ k ω = Optimization.clipBall ceD ((ceD * S / R) • ceE0) := by
      dsimp only [ceZ]
      rw [o2ncZ_scaleFreeFTRLAlg_eq_discountedFTRL,
        Optimization.discountedFTRL_eq_neg_clipBall ceD ceBeta_pos]
      have hsum_v : ∑ s ∈ Finset.range k, ceBeta ^ (k - 1 - s) • ceGSeq s ω = (-S) • ceE0 := by
        rw [Finset.sum_congr rfl fun s hs ↦ by
            rw [hG_eq s (Finset.mem_range.1 hs), smul_smul, mul_neg],
          ← Finset.sum_smul, Finset.sum_neg_distrib]
      have hsum_n : ∑ s ∈ Finset.range k, ceBeta ^ (2 * (k - 1 - s)) * ‖ceGSeq s ω‖ ^ 2 =
          ∑ s ∈ Finset.range k, ceBeta ^ (2 * (k - 1 - s)) * (a s) ^ 2 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [hG_eq s (Finset.mem_range.1 hs), norm_smul, Real.norm_eq_abs, abs_neg, hne0,
            mul_one, sq_abs]
      change -Optimization.clipBall ceD ((ceD / Real.sqrt (∑ s ∈ Finset.range k,
        ceBeta ^ (2 * (k - 1 - s)) * ‖ceGSeq s ω‖ ^ 2)) •
        ∑ s ∈ Finset.range k, ceBeta ^ (k - 1 - s) • ceGSeq s ω) = _
      rw [hsum_v, hsum_n]; change -Optimization.clipBall ceD ((ceD / R) • ((-S) • ceE0)) = _
      rw [smul_smul, show ceD / R * -S = -(ceD * S / R) by ring, neg_smul,
        Optimization.clipBall_neg, neg_neg]
    rw [hZ_eq]
    exact clipBall_pos_smul_ceE0
      ((le_div_iff₀ hR_pos).2 (mul_le_mul_of_nonneg_left hR_le_S ceD_pos.le))

/-- On `ceGoodEvent`, for every `s < ceT0`, the coordinate `ceX (s + 1) ω 0` lies in `[0, ceM]`
and stays within `ceDelta` of `ceD * s`. -/
theorem ceX_coord_good {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) {s : ℕ} (hs : s < ceT0) :
    0 ≤ ceX (s + 1) ω 0 ∧ ceX (s + 1) ω 0 ≤ ceM ∧
    |ceX (s + 1) ω 0 - ceD * (s : ℝ)| ≤ ceDelta := by
  have ⟨_, hdrift, h0, hM⟩ := ceX_of_ceZ hω hs fun j hj1 hjs ↦ ceZ_eq_single_ceD hω j hj1 (by omega)
  refine ⟨h0, hM, ?_⟩
  rw [show ceX (s + 1) ω 0 - ceD * (s : ℝ) =
    ceD * (expMartingale (s + 1) ω - expMartingale 1 ω) by linarith]
  exact ceGoodEvent_noise_bound hω (lt_trans hs ceT0_lt_ceT)

end SignLocking

end Papers.arxiv_2405_18199

end
