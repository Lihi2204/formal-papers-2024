module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.ErrorDecomp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Statistical Noise Bound on $A_{1,t}$

Formalizes Lemma 4 (`\label{lemma:noise}`) from Section 5 (`\label{sec:proof}`) of Maity and
Mitra (`arXiv:2409.03237v1`): high-probability simultaneous control over the cumulative discounted
transition sampling noise $A_{1,t}$ across all time steps.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_03237

/-! ### Section 4: Noise Bound on $A_{1,t}$ (`Lemma 4`, `\label{lemma:noise}`) -/

section NoiseBound

private lemma measurable_sortSample {Ω : Type*} {m : MeasurableSpace Ω}
    {k : ℕ} {X : Fin k → Ω → ℝ} (hX : ∀ i, Measurable[m] (X i)) (j : Fin k) :
    Measurable[m] (fun ω ↦ sortSample (fun i ↦ X i ω) j) := by
  refine measurable_of_Iic fun a ↦ ?_
  have heq : {ω | sortSample (fun i ↦ X i ω) j ≤ a} =
      ⋃ (S : Finset (Fin k)) (_ : j.1 < S.card), ⋂ i ∈ S, {ω | X i ω ≤ a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin k ↦ sortSample (fun i ↦ X i ω) i ≤ a)).card =
        (Finset.univ.filter (fun i : Fin k ↦ X i ω ≤ a)).card := by
      refine Finset.card_bij (fun i _ ↦ Tuple.sort (fun i ↦ X i ω) i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [sortSample_def] using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (Tuple.sort (fun i ↦ X i ω)).injective h)
        (fun i hi ↦ ⟨(Tuple.sort (fun i ↦ X i ω)).symm i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [sortSample_def, Function.comp_apply, Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortSample (fun i ↦ X i ω)),
      hcard_eq]
    exact ⟨fun hlt ↦ ⟨Finset.univ.filter (fun i : Fin k ↦ X i ω ≤ a), hlt,
        fun i hi ↦ (Finset.mem_filter.mp hi).2⟩,
      fun ⟨S, hlt, hS⟩ ↦ hlt.trans_le (Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS i hi)⟩
  change MeasurableSet {ω | sortSample (fun i ↦ X i ω) j ≤ a}
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hX i measurableSet_Iic

private lemma measurable_trimMeanHistory {Ω : Type*} {m : MeasurableSpace Ω}
    (ε δ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k, Measurable[m] (y k)) (t : ℕ) :
    Measurable[m] (fun ω ↦ trimMeanHistory ε δ (fun k ↦ y k ω) t) := by
  simp only [trimMeanHistory_def]
  split_ifs with h
  · simp only [trimMeanSplit_def, trimQuantiles_def]
    let mHalf := (t + 1) / 2
    let idx1 : Fin mHalf :=
      ⟨min ⌊trimZeta ε δ (2 * mHalf) * (mHalf : ℝ)⌋₊ (mHalf - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt h Nat.one_pos)⟩
    let idx2 : Fin mHalf :=
      ⟨max idx1.1 (mHalf - 1 - idx1.1),
        Nat.max_lt.mpr
          ⟨idx1.2, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt h Nat.one_pos)⟩⟩
    have hq1 : Measurable[m] (fun ω ↦ sortSample (fun i : Fin mHalf ↦ y i.1 ω) idx1) :=
      measurable_sortSample (fun i : Fin mHalf ↦ hy i.1) idx1
    have hq2 : Measurable[m] (fun ω ↦ sortSample (fun i : Fin mHalf ↦ y i.1 ω) idx2) :=
      measurable_sortSample (fun i : Fin mHalf ↦ hy i.1) idx2
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
    change Measurable[m] (fun ω ↦ clampInterval
      (sortSample (fun i : Fin mHalf ↦ y i.1 ω) idx1)
      (sortSample (fun i : Fin mHalf ↦ y i.1 ω) idx2)
      (y (mHalf + i.1) ω))
    simp only [clampInterval_def, gt_iff_lt]
    exact Measurable.ite (measurableSet_lt hq2 (hy _)) hq2
      (Measurable.ite (measurableSet_lt (hy _) hq1) hq1 (hy _))
  · exact hy 0

private lemma measurable_robustRewardEst {Ω : Type*} {m : MeasurableSpace Ω}
    (C rBar ε δ₁ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k, Measurable[m] (y k)) (t : ℕ) :
    Measurable[m] (fun ω ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ y k ω) t) := by
  have ht := measurable_trimMeanHistory ε δ₁ hy t
  simp only [robustRewardEst_def, thresholdReward_def, gt_iff_lt]
  exact Measurable.ite (measurableSet_lt measurable_const ht.norm)
    (Measurable.ite (measurableSet_lt measurable_const ht) measurable_const
      (Measurable.ite (measurableSet_lt ht measurable_const) measurable_const measurable_const)) ht

private lemma measurable_sup_action {A Ω : Type*} [Fintype A] [Nonempty A]
    {m : MeasurableSpace Ω} {f : A → Ω → ℝ} (hf : ∀ a, Measurable[m] (f a)) :
    Measurable[m] (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a ω)) := by
  refine measurable_of_Iic fun c ↦ ?_
  have heq : {ω | Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a ω) ≤ c} =
      ⋂ a : A, {ω | f a ω ≤ c} := by ext ω; simp [Finset.sup'_le_iff]
  change MeasurableSet {ω | Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f a ω) ≤ c}
  rw [heq]; exact MeasurableSet.iInter fun a ↦ hf a measurableSet_Iic

private lemma measurable_robustQIter {S A Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (γ α C rBar ε δ₁ : ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (t : ℕ) (s : S) (a : A) :
    Measurable[ℱ t] (fun ω ↦ robustQIter γ α C rBar ε δ₁ (sNext · ω) (yObs · ω) 0 t (s, a)) := by
  classical
  cases nonempty_fintype S
  induction t generalizing s a with
  | zero => simp [measurable_const]
  | succ t ih =>
    simp only [robustQIter_succ, robustQStep_apply, empQBellmanOp_apply]
    refine ((ih s a).mono (ℱ.mono (Nat.le_succ t)) le_rfl |>.const_mul _).add
      (Measurable.const_mul ?_ _)
    have hy_all : Measurable[ℱ (t + 1)]
        (fun ω ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k ω s a) t) := by
      let y' : ℕ → Ω → ℝ := fun k ω ↦ if hk : k ≤ t then yObs k ω s a else 0
      have hy'_meas : ∀ k, Measurable[ℱ (t + 1)] (y' k) := fun k ↦ by
        dsimp only [y']; split_ifs with hk
        · exact (hy_meas k s a).mono (ℱ.mono (Nat.succ_le_succ hk)) le_rfl
        · exact measurable_const
      have heq : (fun ω ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ yObs k ω s a) t) =
          (fun ω ↦ robustRewardEst C rBar ε δ₁ (fun k ↦ y' k ω) t) := by
        ext ω; simp only [robustRewardEst_def, trimMeanHistory_def]
        split_ifs with h
        · simp only [trimMeanSplit_def, trimQuantiles_def]
          have hm : (t + 1) / 2 ≤ t := by omega
          have h1 : (fun i : Fin ((t + 1) / 2) ↦ yObs i.1 ω s a) =
              (fun i : Fin ((t + 1) / 2) ↦ y' i.1 ω) := by
            ext i; simp [y', i.2.le.trans hm]
          have h2 : (fun i : Fin ((t + 1) / 2) ↦ yObs ((t + 1) / 2 + i.1) ω s a) =
              (fun i : Fin ((t + 1) / 2) ↦ y' ((t + 1) / 2 + i.1) ω) := by
            ext i
            have hi : (t + 1) / 2 + i.1 ≤ t := by omega
            simp [y', hi]
          rw [h1]
          simp_rw [congr_fun h2]
        · simp [y']
      rw [heq]; exact measurable_robustRewardEst C rBar ε δ₁ hy'_meas t
    refine hy_all.add (Measurable.const_mul ?_ _)
    have hsup_s' : ∀ s' : S, Measurable[ℱ (t + 1)]
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ robustQIter γ α C rBar ε δ₁ (sNext · ω) (yObs · ω) 0 t (s', a'))) := fun s' ↦
      measurable_sup_action fun a' ↦ (ih s' a').mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hsup_eq : ∀ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ robustQIter γ α C rBar ε δ₁ (sNext · ω) (yObs · ω) 0 t
            (sNext t ω s a, a')) =
        ∑ s' : S, if sNext t ω s a = s' then
          Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ robustQIter γ α C rBar ε δ₁ (sNext · ω) (yObs · ω) 0 t (s', a'))
          else 0 := fun ω ↦ by simp
    simp_rw [hsup_eq]
    exact Finset.measurable_sum _ fun s' _ ↦ Measurable.ite
      (hs_meas t s a (measurableSet_singleton s')) (hsup_s' s') measurable_const

/-- Truncated geometric series bound $\sum_{j=0}^{m-1} (1 - \alpha)^j \le 1 / \alpha$
for $0 < \alpha \le 1$. -/
lemma geom_sum_le_inv {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 - α) ^ j ≤ 1 / α := by
  have h1α₀ : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  rw [geom_sum_eq (by linarith) m]
  have hsub : 1 - α - 1 = -α := by ring
  rw [hsub, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h1α₀ m]) hα₀.le

private lemma geom_sq_sum_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (2 * (t - k)) ≤ 1 / α := by
  have h1α₀ : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  calc
    ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (2 * (t - k))
      ≤ ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (t - k) :=
        Finset.sum_le_sum fun _ _ ↦ pow_le_pow_of_le_one h1α₀ (by linarith) (by omega)
    _ = ∑ m ∈ Finset.range (t + 1), (1 - α) ^ m := by
        rw [← Finset.sum_range_reflect (fun m ↦ (1 - α) ^ m) (t + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : t + 1 - 1 - k = t - k := by omega
        rw [hsub]
    _ ≤ 1 / α := geom_sum_le_inv hα₀ hα₁ (t + 1)

private lemma abs_sup_action_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) :
    |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s, a'))| ≤ ‖Q‖ := by
  rw [abs_le]
  refine ⟨?_, Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
    (le_abs_self _).trans (norm_le_pi_norm Q _)⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (neg_le_of_abs_le (norm_le_pi_norm Q (s, a₀))).trans
    (Finset.le_sup' (fun a' ↦ Q (s, a')) (Finset.mem_univ a₀))

/-- Simultaneous high-probability bound on $A_{1,t}$ across all $t \in \{0, \dots, T\}$. -/
lemma lemma_noise_Icc_zero {S A Ω : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (P : S → A → PMF S) {γ α C rBar δ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) (hC : 1 ≤ C) (hr : 0 ≤ rBar)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {T : ℕ} (hT : 1 ≤ T)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_law : ∀ t s a s',
      μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal) :
    let deltaOneVal := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let Q := fun k ω ↦ robustQIter γ α C rBar ε deltaOneVal (sNext · ω) (yObs · ω) 0 k
    let bound := (6 * C * rBar * γ / (1 - γ)) *
      Real.sqrt (2 * α *
        Real.log (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ))
    μ.real {ω | ∃ t ∈ Finset.Icc 0 T,
      bound < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t} ≤ δ / 2 := by
  intro deltaOneVal Q bound
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁.le
  have hC0 : 0 ≤ C := by linarith
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hS_ge : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hA_ge : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hSAT : (1 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS_ge hA_ge) hT_ge
  have hd1_pos : 0 < deltaOneVal := by dsimp only [deltaOneVal]; rw [deltaOne_def]; positivity
  have hd1_le : deltaOneVal ≤ 4 := by
    dsimp only [deltaOneVal]; rw [deltaOne_def, div_le_iff₀ (by positivity)]
    linarith
  set Δ : ℝ := 6 * C * rBar * γ / (1 - γ)
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hQ_bnd : ∀ k ω, ‖Q k ω‖ ≤ 3 * C * rBar / (1 - γ) := fun k ω ↦
    lemma_uniformbnd hγ₀.le hγ₁ hα₀.le hα₁.le hC hr hd1_pos hd1_le hε₀ hε₁ _ _ k
  have hD_bnd : ∀ k ω sa, |noiseErrVec P γ (sNext k ω) (Q k ω) sa| ≤ Δ := by
    intro k ω sa
    rw [noiseErrVec_apply]
    have hsup1 :
        |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a'))| ≤
        3 * C * rBar / (1 - γ) := (abs_sup_action_le (Q k ω) _).trans (hQ_bnd k ω)
    have hsum : |∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))| ≤
        3 * C * rBar / (1 - γ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ s' : S, |(P sa.1 sa.2 s').toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))|
          ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * (3 * C * rBar / (1 - γ)) := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left
              ((abs_sup_action_le (Q k ω) s').trans (hQ_bnd k ω)) ENNReal.toReal_nonneg
        _ = 3 * C * rBar / (1 - γ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc
      |γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a')) -
          γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))|
        ≤ γ * |Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a'))| +
          γ * |∑ s' : S, (P sa.1 sa.2 s').toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))| :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hγ₀.le, abs_mul, abs_of_nonneg hγ₀.le])
      _ ≤ γ * (3 * C * rBar / (1 - γ)) + γ * (3 * C * rBar / (1 - γ)) := by gcongr
      _ = Δ := by dsimp only [Δ]; ring
  set L : ℝ := Real.log (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)
  have harg_ge4 : 4 ≤ 4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ₀]; linarith
  have hL_gt1 : 1 < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact Real.exp_one_lt_three.trans (by linarith)
  by_cases hr0 : rBar = 0
  · have hΔ0 : Δ = 0 := by simp [Δ, hr0]
    have hb0 : bound = 0 := by simp [bound, hr0]
    have hemp : {ω | ∃ t ∈ Finset.Icc 0 T,
        bound < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_lt, hb0, noiseTermA1_def]
      intro t _
      rw [pi_norm_le_iff_of_nonneg le_rfl]
      intro sa
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_nonpos fun k _ ↦ ?_)
      have h0 : noiseErrVec P γ (sNext k ω) (Q k ω) sa = 0 :=
        abs_nonpos_iff.mp ((hD_bnd k ω sa).trans_eq hΔ0)
      rw [h0]; simp
    rw [hemp, measureReal_empty]; positivity
  · have hr_pos : 0 < rBar := lt_of_le_of_ne hr (Ne.symm hr0)
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
    have hb_pos : 0 < bound := mul_pos hΔ_pos (Real.sqrt_pos.mpr (by positivity))
    have ht0_det : ∀ ω,
        noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) 0 ≤ bound := by
      intro ω
      rw [noiseTermA1_def]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
        mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα₀.le]
      have hn : ‖noiseErrVec P γ (sNext 0 ω) (Q 0 ω)‖ ≤ Δ :=
        (pi_norm_le_iff_of_nonneg hΔ_nn).mpr (hD_bnd 0 ω)
      calc
        α * ‖noiseErrVec P γ (sNext 0 ω) (Q 0 ω)‖ ≤ α * Δ :=
          mul_le_mul_of_nonneg_left hn hα₀.le
        _ = Δ * Real.sqrt (α ^ 2) := by rw [Real.sqrt_sq hα₀.le, mul_comm]
        _ ≤ Δ * Real.sqrt (2 * α * L) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hα₀, hα₁, hL_gt1])) hΔ_nn
        _ = bound := rfl
    have hsub_union :
        {ω | ∃ t ∈ Finset.Icc 0 T,
          bound < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t} ⊆
        ⋃ t ∈ Finset.Icc 1 T, ⋃ sa ∈ (Finset.univ : Finset (S × A)),
          {ω | bound ≤ |∑ k ∈ Finset.range (t + 1),
            α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa|} := by
      intro ω ⟨t, ht, hgt⟩
      simp only [Finset.mem_Icc] at ht
      have ht_ne0 : t ≠ 0 := fun h0 ↦ by subst h0; linarith [ht0_det ω]
      have ht1 : t ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ht_ne0, ht.2⟩
      have hex_sa : ∃ sa : S × A, bound ≤ |∑ k ∈ Finset.range (t + 1),
          α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa| := by
        by_contra! hall
        have hle : noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t ≤ bound := by
          rw [noiseTermA1_def, pi_norm_le_iff_of_nonneg hb_pos.le]
          intro sa
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hall sa).le
        linarith
      obtain ⟨sa, hsa⟩ := hex_sa
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨t, ht1, sa, hsa⟩
    have hD_meas : ∀ k sa,
        Measurable[ℱ (k + 1)] (fun ω ↦ noiseErrVec P γ (sNext k ω) (Q k ω) sa) := by
      intro k sa; simp only [noiseErrVec_apply]
      have hV_meas : ∀ s' : S, Measurable[ℱ k]
          (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))) :=
        fun s' ↦ measurable_sup_action fun a' ↦ measurable_robustQIter ℱ γ α C rBar ε
          deltaOneVal hs_meas hy_meas k s' a'
      have hcomp : Measurable[ℱ (k + 1)]
          (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a'))) := by
        have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
              (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a'))) =
            (fun ω ↦ ∑ s' : S, if sNext k ω sa.1 sa.2 = s' then
              Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a')) else 0) := by
          ext ω; simp
        rw [heq]
        exact Finset.measurable_sum _ fun s' _ ↦ Measurable.ite
          (hs_meas k sa.1 sa.2 (measurableSet_singleton s'))
          ((hV_meas s').mono (ℱ.mono (Nat.le_succ k)) le_rfl) measurable_const
      exact (hcomp.const_mul _).sub (Measurable.const_mul
        (Finset.measurable_sum _ fun s' _ ↦
          ((hV_meas s').mono (ℱ.mono (Nat.le_succ k)) le_rfl).const_mul _) _)
    have hD_cond : ∀ k sa,
        μ[fun ω ↦ noiseErrVec P γ (sNext k ω) (Q k ω) sa | ℱ k] =ᵐ[μ] 0 := by
      intro k sa
      let V : S → Ω → ℝ := fun s' ω ↦
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a'))
      let ind : S → Ω → ℝ := fun s' ω ↦
        (if sNext k ω sa.1 sa.2 = s' then (1 : ℝ) else 0) - (P sa.1 sa.2 s').toReal
      have hV_meas : ∀ s', StronglyMeasurable[ℱ k] (V s') := fun s' ↦
        (measurable_sup_action fun a' ↦ measurable_robustQIter ℱ γ α C rBar ε deltaOneVal
          hs_meas hy_meas k s' a').stronglyMeasurable
      have hV_bnd : ∀ s' ω, ‖V s' ω‖ ≤ 3 * C * rBar / (1 - γ) := fun s' ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_sup_action_le (Q k ω) s').trans (hQ_bnd k ω)
      have hind_meas : ∀ s', Measurable (ind s') := fun s' ↦
        (Measurable.ite (ℱ.le (k + 1) _ (hs_meas k sa.1 sa.2 (measurableSet_singleton s')))
          measurable_const measurable_const).sub measurable_const
      have hind_int : ∀ s', Integrable (ind s') μ := fun s' ↦ by
        refine Integrable.of_bound (hind_meas s').aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ ?_)
        dsimp only [ind]; rw [Real.norm_eq_abs]
        have hp : 0 ≤ (P sa.1 sa.2 s').toReal ∧ (P sa.1 sa.2 s').toReal ≤ 1 :=
          ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have hind_cond : ∀ s', μ[ind s' | ℱ k] =ᵐ[μ] 0 := fun s' ↦ by
        have hi1 : Integrable (fun ω ↦ if sNext k ω sa.1 sa.2 = s' then (1 : ℝ) else 0) μ :=
          Integrable.of_bound
            ((Measurable.ite (ℱ.le (k + 1) _ (hs_meas k sa.1 sa.2 (measurableSet_singleton s')))
              measurable_const measurable_const).aestronglyMeasurable) 1
            (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
        filter_upwards [condExp_sub hi1 (integrable_const ((P sa.1 sa.2 s').toReal)) (ℱ k),
          hs_law k sa.1 sa.2 s'] with ω h1 h2
        have h1' : μ[fun ω' ↦ (if sNext k ω' sa.1 sa.2 = s' then (1 : ℝ) else 0) -
            (P sa.1 sa.2 s').toReal | ℱ k] ω =
            μ[fun ω' ↦ if sNext k ω' sa.1 sa.2 = s' then (1 : ℝ) else 0 | ℱ k] ω -
            μ[fun _ ↦ (P sa.1 sa.2 s').toReal | ℱ k] ω := h1
        rw [h1', h2, condExp_const (ℱ.le k), sub_self, Pi.zero_apply]
      have heq : (fun ω ↦ noiseErrVec P γ (sNext k ω) (Q k ω) sa) =
          γ • ∑ s' : S, V s' * ind s' := by
        ext ω
        simp only [noiseErrVec_apply, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul,
          V, ind, mul_sub]
        rw [Finset.sum_sub_distrib, ← mul_sub]; congr 1
        have hsingle : ∑ s' : S, Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (s', a')) *
            (if sNext k ω sa.1 sa.2 = s' then (1 : ℝ) else 0) =
            Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q k ω (sNext k ω sa.1 sa.2, a')) := by
          rw [Finset.sum_eq_single (sNext k ω sa.1 sa.2)]
          · simp
          · intro s' _ hs'; simp [Ne.symm hs']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsingle]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hint_term : ∀ s', Integrable (V s' * ind s') μ := fun s' ↦
        (hind_int s').bdd_mul ((hV_meas s').mono (ℱ.le k)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ hV_bnd s' ω)
      rw [heq]
      have hsmul := condExp_smul (m₀ := mΩ) (μ := μ) γ (∑ s' : S, V s' * ind s') (ℱ k)
      have hint_sum : ∀ S' : Finset S, Integrable (∑ s' ∈ S', V s' * ind s') μ := by
        intro S'
        induction S' using Finset.induction_on with
        | empty => simp
        | @insert s₂ S₂ hs₂ ih₂ =>
          simp only [Finset.sum_insert hs₂]
          exact (hint_term s₂).add ih₂
      have hsum : μ[∑ s' : S, V s' * ind s' | ℱ k] =ᵐ[μ]
          ∑ s' : S, μ[V s' * ind s' | ℱ k] := by
        classical
        induction (Finset.univ : Finset S) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Filter.EventuallyEq.of_eq (condExp_const (ℱ.le k) (0 : ℝ))
        | @insert s₁ S₁ hs₁ ih =>
          simp only [Finset.sum_insert hs₁]
          have hadd := condExp_add (m := ℱ k) (hint_term s₁) (hint_sum S₁)
          filter_upwards [hadd, ih] with ω ha hb
          simp only [Finset.sum_apply, Pi.add_apply] at ha hb ⊢
          exact ha.trans (congrArg _ hb)
      have hae_all : ∀ᵐ ω ∂μ, ∀ s' : S, μ[V s' * ind s' | ℱ k] ω = 0 := by
        rw [ae_all_iff]; intro s'
        filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) (hV_meas s')
          (hind_int s') (3 * C * rBar / (1 - γ)) (ae_of_all _ fun ω ↦ hV_bnd s' ω),
          hind_cond s'] with ω ha hb
        simp [ha, hb]
      filter_upwards [hsmul, hsum, hae_all] with ω h1 h2 h3
      simp only [Pi.smul_apply, Finset.sum_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, Finset.sum_eq_zero fun s' _ ↦ h3 s']; simp
    let δ₂ : ℝ := δ / (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ))
    have h_single : ∀ t ∈ Finset.Icc 1 T, ∀ sa : S × A,
        μ.real {ω | bound ≤ |∑ k ∈ Finset.range (t + 1),
          α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa|} ≤ δ₂ := by
      intro t _ sa
      let Z : ℕ → Ω → ℝ := fun k ω ↦
        α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa
      have hZ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) := fun k ↦
        ((hD_meas k sa).const_mul _).stronglyMeasurable
      have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦ by
        refine Integrable.of_bound ((hZ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
          (α * (1 - α) ^ (t - k) * Δ) (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Z]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hα₀.le (pow_nonneg h1α _))]
        exact mul_le_mul_of_nonneg_left (hD_bnd k ω sa)
          (mul_nonneg hα₀.le (pow_nonneg h1α _))
      have hZ_cond : ∀ k, μ[Z k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
        filter_upwards [condExp_smul (α * (1 - α) ^ (t - k))
          (fun ω ↦ noiseErrVec P γ (sNext k ω) (Q k ω) sa) (ℱ k), hD_cond k sa] with ω h1 h2
        have h1' : μ[fun ω' ↦ α * (1 - α) ^ (t - k) *
            noiseErrVec P γ (sNext k ω') (Q k ω') sa | ℱ k] ω =
            α * (1 - α) ^ (t - k) *
              μ[fun ω' ↦ noiseErrVec P γ (sNext k ω') (Q k ω') sa | ℱ k] ω := h1
        have h2' : μ[fun ω' ↦ noiseErrVec P γ (sNext k ω') (Q k ω') sa | ℱ k] ω = 0 := h2
        rw [h1', h2', mul_zero, Pi.zero_apply]
      let c : ℕ → ℝ≥0 := fun k ↦ ⟨α * (1 - α) ^ (t - k) * Δ, by positivity⟩
      have hZ_bnd : ∀ k < t + 1, ∀ᵐ ω ∂μ, |Z k ω| ≤ (c k : ℝ) := fun k _ ↦
        ae_of_all _ fun ω ↦ by
          dsimp only [Z, c, NNReal.coe_mk]
          rw [abs_mul, abs_of_nonneg (mul_nonneg hα₀.le (pow_nonneg h1α _))]
          exact mul_le_mul_of_nonneg_left (hD_bnd k ω sa)
            (mul_nonneg hα₀.le (pow_nonneg h1α _))
      have hah := lemma_AHinequality hZ_meas hZ_int hZ_cond (t + 1) hZ_bnd hb_pos.le
      set V : ℝ := ∑ k ∈ Finset.range (t + 1), (c k : ℝ) ^ 2
      have hV_pos : 0 < V := by
        have hterm_pos : 0 < (c t : ℝ) ^ 2 := by
          change 0 < (α * (1 - α) ^ (t - t) * Δ) ^ 2
          rw [Nat.sub_self, pow_zero, mul_one]; positivity
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k : ℝ)) (Finset.self_mem_range_succ t))
      have hV_le : V ≤ Δ ^ 2 * α := by
        have hrew : V = Δ ^ 2 * α ^ 2 *
            ∑ k ∈ Finset.range (t + 1), (1 - α) ^ (2 * (t - k)) := by
          have hc_sq : ∀ k, (c k : ℝ) ^ 2 = Δ ^ 2 * α ^ 2 * (1 - α) ^ (2 * (t - k)) := fun k ↦ by
            change (α * (1 - α) ^ (t - k) * Δ) ^ 2 = Δ ^ 2 * α ^ 2 * (1 - α) ^ (2 * (t - k))
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2]; ring
          simp only [V, hc_sq, ← Finset.mul_sum]
        rw [hrew]
        exact (mul_le_mul_of_nonneg_left (geom_sq_sum_le hα₀ hα₁.le t) (by positivity)).trans_eq
          (by field_simp [hα₀.ne'])
      have hb_sq : bound ^ 2 = 2 * (Δ ^ 2 * α) * L := by
        dsimp only [bound]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hexp_le : -bound ^ 2 / (2 * V) ≤ -L := by
        rw [hb_sq, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        nlinarith [show 0 < L by linarith]
      calc
        μ.real {ω | bound ≤ |∑ k ∈ Finset.range (t + 1), Z k ω|}
          ≤ 2 * Real.exp (-bound ^ 2 / (2 * V)) := hah
        _ ≤ 2 * Real.exp (-L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
        _ = 2 * (Real.exp L)⁻¹ := by rw [Real.exp_neg]
        _ = 2 * (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ)⁻¹ := by
            dsimp only [L]; rw [Real.exp_log (by linarith)]
        _ = δ₂ := by
            dsimp only [δ₂]; field_simp [hδ₀.ne', hS_pos.ne', hA_pos.ne', hT_pos.ne']; ring
    calc
      μ.real {ω | ∃ t ∈ Finset.Icc 0 T,
          bound < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t}
        ≤ μ.real (⋃ t ∈ Finset.Icc 1 T, ⋃ sa ∈ (Finset.univ : Finset (S × A)),
            {ω | bound ≤ |∑ k ∈ Finset.range (t + 1),
              α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa|}) :=
          measureReal_mono hsub_union (measure_ne_top μ _)
      _ ≤ ∑ t ∈ Finset.Icc 1 T, μ.real (⋃ sa ∈ (Finset.univ : Finset (S × A)),
            {ω | bound ≤ |∑ k ∈ Finset.range (t + 1),
              α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa|}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ sa ∈ (Finset.univ : Finset (S × A)),
            μ.real {ω | bound ≤ |∑ k ∈ Finset.range (t + 1),
              α * (1 - α) ^ (t - k) * noiseErrVec P γ (sNext k ω) (Q k ω) sa|} :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc 1 T, ∑ _sa ∈ (Finset.univ : Finset (S × A)), δ₂ := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun sa _ ↦ h_single t ht sa
      _ = ((Finset.Icc 1 T).card : ℝ) * (((Fintype.card S * Fintype.card A : ℕ) : ℝ) * δ₂) := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
      _ = δ / 2 := by
          have hcard : (Finset.Icc 1 T).card = T := by simp
          rw [hcard, Nat.cast_mul]; dsimp only [δ₂]
          field_simp [hS_pos.ne', hA_pos.ne', hT_pos.ne']

/-- **Lemma 4** (`\label{lemma:noise}` of `arXiv:2409.03237v1`): with probability at least
$1 - \delta / 2$, simultaneously for all $t \in \{1, \dots, T\}$,
$A_{1,t} \le \frac{6 C \bar{r} \gamma}{1 - \gamma}
\sqrt{2 \alpha \log\left(\frac{4 |\mathcal{S}| |\mathcal{A}| T}{\delta}\right)}$. -/
theorem lemma_noise {S A Ω : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (P : S → A → PMF S)
    {γ α C rBar δ ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 1 ≤ C) (hr : 0 ≤ rBar) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {T : ℕ} (hT : 1 ≤ T)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_law : ∀ t s a s',
      μ[fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0 | ℱ t] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal) :
    let deltaOneVal := deltaOne δ (Fintype.card S) (Fintype.card A) T
    let Q := fun k ω ↦
      robustQIter γ α C rBar ε deltaOneVal (sNext · ω) (yObs · ω) 0 k
    let bound := (6 * C * rBar * γ / (1 - γ)) *
      Real.sqrt (2 * α *
        Real.log (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (T : ℝ) / δ))
    μ.real {ω | ∃ t ∈ Finset.Icc 1 T,
      bound < noiseTermA1 α (fun k ↦ noiseErrVec P γ (sNext k ω) (Q k ω)) t} ≤ δ / 2 := by
  intro deltaOneVal Q bound
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (lemma_noise_Icc_zero ℱ P hγ₀ hγ₁ hα₀ hα₁ hC hr hδ₀ hδ₁ hε₀ hε₁ hT hs_meas hy_meas hs_law)
  intro ω ⟨t, ht, hgt⟩
  simp only [Finset.mem_Icc] at ht
  exact ⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht.2⟩, hgt⟩

end NoiseBound

end Papers.arxiv_2409_03237
