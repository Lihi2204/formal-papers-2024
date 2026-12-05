module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19071.Framework
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Algorithm Behavioral Mixtures, Matching Pennies, and Online Bin Stretching

This module builds on `Papers.arxiv_2405_19071.Framework` under standard Lean axioms
(`arXiv:2405.19071v1`) to formalize:
1. Kuhn-type behavioral realization `DetOnlineAlg.mixBehavioral` of two-algorithm mixtures
   `(p, A₁, A₂) ∈ ℳ_2` and its exact convex combination payoff identity.
2. The matching pennies benchmark (`detGameValue = 1`, `randGameValue = 1/2`).
3. The online bin stretching carrier `FitsInUnitBins`, `binLoad`, `stretchingPayoff`,
   `onlineBinStretchingGame`, finite `x / g` discretized instance families
   `DiscretizedInstances`, and the exact `4/3` deterministic competitive threshold for `m = 2` bins.

## Main declarations

* `Papers.arxiv_2405_19071.DetOnlineAlg.mixBehavioral`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.expectedPayoff_mixBehavioral`: behavioral
  realization of two-algorithm convex mixtures `(p, A₁, A₂) ∈ ℳ_2`.
* `Papers.arxiv_2405_19071.matchingPenniesGame`,
  `Papers.arxiv_2405_19071.matchingPennies_detGameValue_eq_one`,
  `Papers.arxiv_2405_19071.matchingPennies_randGameValue_eq_half`: matching pennies values.
* `Papers.arxiv_2405_19071.FitsInUnitBins`, `Papers.arxiv_2405_19071.binLoad`,
  `Papers.arxiv_2405_19071.stretchingPayoff`,
  `Papers.arxiv_2405_19071.onlineBinStretchingGame`,
  `Papers.arxiv_2405_19071.DiscretizedInstances`,
  `Papers.arxiv_2405_19071.detGameValue_onlineBinStretching_two_eq_four_thirds`: online bin
  stretching game, discretized instances, and exact `4/3` deterministic threshold for two bins.

## Source correspondence

* Section 1 & Figure 2 (`source_2.tex`, lines 72–178), Section 4.2 (`source_2.tex`, line 680):
  online bin stretching problem formulation and `4/3` deterministic minimax value for `m = 2`.
* Section 2.1 (`source_2.tex`, lines 191–197): matching pennies benchmark.
* Section 2.2 (`source_2.tex`, lines 225–236): two-algorithm mixture class `ℳ_2`.
* Section 4.1 (`source_2.tex`, lines 658–665): finite `x / g` discretized instances.

## Formalization Notes

None; routine item nonnegativity (`0 ≤ x`) is made explicit in `FitsInUnitBins`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19071

open MeasureTheory

/-! ### Kuhn Behavioral Realization of Two-Algorithm Mixtures (`ℳ_2`) -/

/-- Conditional behavioral realization of the two-algorithm mixture choosing deterministic
algorithm `A₁` with probability `p ∈ [0, 1]` and `A₂` with probability `1 - p`:
at step `i` with history `h = (I_{0..i}, D_{0..i-1})`, `A₁` and `A₂` are weighted according to
their compatibility with the observed decision prefix `D_{0..i-1}`. -/
noncomputable def DetOnlineAlg.mixBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [DecidableEq Dec]
    (A₁ A₂ : DetOnlineAlg Req Dec) (p : ℝ)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₂.run h.prevReqs}) :
    BehavioralOnlineAlg Req Dec where
  step _ q :=
    let h := q.1
    let ω := q.2
    let w₁ : ℝ := if h.prevDecs = A₁.run h.prevReqs then p else 0
    let w₂ : ℝ := if h.prevDecs = A₂.run h.prevReqs then 1 - p else 0
    let q₁ : ℝ := if w₁ + w₂ = 0 then 1 else w₁ / (w₁ + w₂)
    if (ω : ℝ) ≤ q₁ then A₁.step h.prevReqs h.prevDecs h.currReq
    else A₂.step h.prevReqs h.prevDecs h.currReq
  measurable_step i := by
    classical
    let w₁ : StepHistory Req Dec i → ℝ :=
      fun h ↦ if h.prevDecs = A₁.run h.prevReqs then p else 0
    let w₂ : StepHistory Req Dec i → ℝ :=
      fun h ↦ if h.prevDecs = A₂.run h.prevReqs then 1 - p else 0
    have hw₁ : Measurable w₁ := Measurable.ite (hcompat₁ i) measurable_const measurable_const
    have hw₂ : Measurable w₂ := Measurable.ite (hcompat₂ i) measurable_const measurable_const
    let q₁ : StepHistory Req Dec i → ℝ :=
      fun h ↦ if w₁ h + w₂ h = 0 then 1 else w₁ h / (w₁ h + w₂ h)
    have hq₁ : Measurable q₁ :=
      Measurable.ite ((hw₁.add hw₂) (measurableSet_singleton 0))
        measurable_const (hw₁.div (hw₁.add hw₂))
    have hcond : MeasurableSet {q : StepHistory Req Dec i × SamplePoint | (q.2 : ℝ) ≤ q₁ q.1} :=
      measurableSet_le (measurable_subtype_coe.comp measurable_snd) (hq₁.comp measurable_fst)
    exact Measurable.ite hcond ((hmeas₁ i).comp measurable_fst) ((hmeas₂ i).comp measurable_fst)

private theorem prod_stepProb_mixBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [DecidableEq Dec]
    (A₁ A₂ : DetOnlineAlg Req Dec) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₂.run h.prevReqs})
    (I : List Req) (D : Fin I.length → Dec) :
    (∏ k : Fin I.length,
        (DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂).stepProb k.1
          (stepHistoryOfFn I D k) (D k)) =
      (if List.ofFn D = A₁.run I then p else 0) +
        (if List.ofFn D = A₂.run I then 1 - p else 0) := by
  classical
  let B := DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂
  let Z : ℕ → ℝ := fun n ↦
    (if (List.ofFn D).take n = (A₁.run I).take n then p else 0) +
      (if (List.ofFn D).take n = (A₂.run I).take n then 1 - p else 0)
  have hZ0 : Z 0 = 1 := by simp [Z]
  have hstep_eq : ∀ k : Fin I.length,
      Z k.1 * B.stepProb k.1 (stepHistoryOfFn I D k) (D k) = Z (k.1 + 1) := by
    intro k
    let h := stepHistoryOfFn I D k
    have hprevR : h.prevReqs = I.take k.1 := by
      apply List.ext_getElem
      · simp [StepHistory.prevReqs_length, List.length_take_of_le k.2.le]
      · intro j _ _
        simp [h, StepHistory.prevReqs_def, stepHistoryOfFn_def]
    have hprevD : h.prevDecs = (List.ofFn D).take k.1 := by
      apply List.ext_getElem
      · simp [StepHistory.prevDecs_length]
      · intro j _ _
        simp [h, StepHistory.prevDecs_def, stepHistoryOfFn_def]
    have hcurr : h.currReq = I[k.1]'k.2 := by
      simp [h, StepHistory.currReq_def, stepHistoryOfFn_def]
    have hrun₁_k : A₁.run (I.take k.1) = (A₁.run I).take k.1 := (A₁.run_take I k.1).symm
    have hrun₂_k : A₂.run (I.take k.1) = (A₂.run I).take k.1 := (A₂.run_take I k.1).symm
    have hstep₁ :
        (h.prevDecs = A₁.run h.prevReqs ∧ A₁.step h.prevReqs h.prevDecs h.currReq = D k) ↔
          (List.ofFn D).take (k.1 + 1) = (A₁.run I).take (k.1 + 1) := by
      rw [hprevR, hprevD, hcurr, hrun₁_k]
      constructor
      · rintro ⟨hpre, hs⟩
        have hlenL : k.1 < (List.ofFn D).length := by simp
        have hlenR : k.1 < (A₁.run I).length := by rw [A₁.run_length]; exact k.2
        rw [List.take_succ_eq_append_getElem hlenL, List.take_succ_eq_append_getElem hlenR,
          hpre, List.getElem_ofFn, DetOnlineAlg.getElem_run A₁ I k.1 k.2]
        have hs' : A₁.step (I.take k.1) ((A₁.run I).take k.1) I[k.1] = D k := by
          rw [← hpre]
          exact hs
        rw [hs']
      · intro htake
        have htake_pre : (List.ofFn D).take k.1 = (A₁.run I).take k.1 := by
          have hsub := congrArg (List.take k.1) htake
          simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k.1)] using hsub
        refine ⟨htake_pre, ?_⟩
        have hidx : ((List.ofFn D).take (k.1 + 1))[k.1]'(by
            simp [Nat.succ_le_of_lt k.2]) =
            ((A₁.run I).take (k.1 + 1))[k.1]'(by
            simp [A₁.run_length, Nat.succ_le_of_lt k.2]) := by
          simp only [htake]
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn,
          DetOnlineAlg.getElem_run A₁ I k.1 k.2, ← htake_pre] at hidx
        exact hidx.symm
    have hstep₂ :
        (h.prevDecs = A₂.run h.prevReqs ∧ A₂.step h.prevReqs h.prevDecs h.currReq = D k) ↔
          (List.ofFn D).take (k.1 + 1) = (A₂.run I).take (k.1 + 1) := by
      rw [hprevR, hprevD, hcurr, hrun₂_k]
      constructor
      · rintro ⟨hpre, hs⟩
        have hlenL : k.1 < (List.ofFn D).length := by simp
        have hlenR : k.1 < (A₂.run I).length := by rw [A₂.run_length]; exact k.2
        rw [List.take_succ_eq_append_getElem hlenL, List.take_succ_eq_append_getElem hlenR,
          hpre, List.getElem_ofFn, DetOnlineAlg.getElem_run A₂ I k.1 k.2]
        have hs' : A₂.step (I.take k.1) ((A₂.run I).take k.1) I[k.1] = D k := by
          rw [← hpre]
          exact hs
        rw [hs']
      · intro htake
        have htake_pre : (List.ofFn D).take k.1 = (A₂.run I).take k.1 := by
          have hsub := congrArg (List.take k.1) htake
          simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k.1)] using hsub
        refine ⟨htake_pre, ?_⟩
        have hidx : ((List.ofFn D).take (k.1 + 1))[k.1]'(by
            simp [Nat.succ_le_of_lt k.2]) =
            ((A₂.run I).take (k.1 + 1))[k.1]'(by
            simp [A₂.run_length, Nat.succ_le_of_lt k.2]) := by
          simp only [htake]
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn,
          DetOnlineAlg.getElem_run A₂ I k.1 k.2, ← htake_pre] at hidx
        exact hidx.symm
    let w₁ : ℝ := if h.prevDecs = A₁.run h.prevReqs then p else 0
    let w₂ : ℝ := if h.prevDecs = A₂.run h.prevReqs then 1 - p else 0
    let q₁ : ℝ := if w₁ + w₂ = 0 then 1 else w₁ / (w₁ + w₂)
    have hZ_k : Z k.1 = w₁ + w₂ := by
      dsimp [Z, w₁, w₂]
      rw [hprevR, hprevD, hrun₁_k, hrun₂_k]
    have hw₁_0 : 0 ≤ w₁ := by dsimp [w₁]; split_ifs <;> linarith
    have hw₂_0 : 0 ≤ w₂ := by dsimp [w₂]; split_ifs <;> linarith
    have hq₁_0 : 0 ≤ q₁ := by
      dsimp [q₁]
      split_ifs
      · exact zero_le_one
      · exact div_nonneg hw₁_0 (add_nonneg hw₁_0 hw₂_0)
    have hq₁_1 : q₁ ≤ 1 := by
      dsimp [q₁]
      split_ifs with hz
      · exact le_rfl
      · rw [div_le_one (lt_of_le_of_ne (add_nonneg hw₁_0 hw₂_0) (Ne.symm hz))]
        linarith
    let a₁ := A₁.step h.prevReqs h.prevDecs h.currReq
    let a₂ := A₂.step h.prevReqs h.prevDecs h.currReq
    have hprob : B.stepProb k.1 h (D k) =
        (if a₁ = D k then q₁ else 0) + (if a₂ = D k then 1 - q₁ else 0) := by
      rw [BehavioralOnlineAlg.stepProb_def]
      by_cases ha₁ : a₁ = D k <;> by_cases ha₂ : a₂ = D k
      · have hset : {ω : SamplePoint | B.step k.1 (h, ω) = D k} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, B, DetOnlineAlg.mixBehavioral]
          change (if (ω : ℝ) ≤ q₁ then a₁ else a₂) = D k
          split_ifs
          · exact ha₁
          · exact ha₂
        rw [hset, samplePointMeasure_real_univ,
          ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₁),
          ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₂)]
        ring
      · have hset : {ω : SamplePoint | B.step k.1 (h, ω) = D k} =
            {ω : SamplePoint | (ω : ℝ) ≤ q₁} := by
          ext ω
          simp only [Set.mem_ofPred_eq, B, DetOnlineAlg.mixBehavioral]
          change (if (ω : ℝ) ≤ q₁ then a₁ else a₂) = D k ↔ (ω : ℝ) ≤ q₁
          constructor
          · intro hEq
            by_contra hlt
            rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hlt hle)] at hEq
            exact ha₂ hEq
          · intro hle
            rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle)]
            exact ha₁
        rw [hset, samplePointMeasure_real_le hq₁_0 hq₁_1,
          ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₁),
          ite_eq_right_iff.mpr fun hbad ↦ False.elim (ha₂ hbad), add_zero]
      · have hset : {ω : SamplePoint | B.step k.1 (h, ω) = D k} =
            {ω : SamplePoint | q₁ < (ω : ℝ)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, B, DetOnlineAlg.mixBehavioral]
          change (if (ω : ℝ) ≤ q₁ then a₁ else a₂) = D k ↔ q₁ < (ω : ℝ)
          constructor
          · intro hEq
            by_contra hle
            have hle' : (ω : ℝ) ≤ q₁ := not_lt.mp hle
            rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle')] at hEq
            exact ha₁ hEq
          · intro hlt
            rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hlt.not_ge hle)]
            exact ha₂
        rw [hset, samplePointMeasure_real_gt hq₁_0 hq₁_1,
          ite_eq_right_iff.mpr fun hbad ↦ False.elim (ha₁ hbad),
          ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₂), zero_add]
      · have hset : {ω : SamplePoint | B.step k.1 (h, ω) = D k} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, B,
            DetOnlineAlg.mixBehavioral]
          change ¬ (if (ω : ℝ) ≤ q₁ then a₁ else a₂) = D k
          split_ifs
          · exact ha₁
          · exact ha₂
        rw [hset, measureReal_empty,
          ite_eq_right_iff.mpr fun hbad ↦ False.elim (ha₁ hbad),
          ite_eq_right_iff.mpr fun hbad ↦ False.elim (ha₂ hbad)]
        ring
    rw [hZ_k, hprob]
    have hZ_next : Z (k.1 + 1) =
        (if h.prevDecs = A₁.run h.prevReqs ∧ a₁ = D k then p else 0) +
          (if h.prevDecs = A₂.run h.prevReqs ∧ a₂ = D k then 1 - p else 0) := by
      dsimp [Z, a₁, a₂]
      simp only [hstep₁, hstep₂]
    rw [hZ_next]
    by_cases hz : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hterm₁ : (if h.prevDecs = A₁.run h.prevReqs ∧ a₁ = D k then p else 0) = 0 := by
        by_cases hc : h.prevDecs = A₁.run h.prevReqs
        · dsimp [w₁] at hw₁0
          rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hc)] at hw₁0
          split_ifs
          · exact hw₁0
          · rfl
        · exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hc h'.1)
      have hterm₂ : (if h.prevDecs = A₂.run h.prevReqs ∧ a₂ = D k then 1 - p else 0) = 0 := by
        by_cases hc : h.prevDecs = A₂.run h.prevReqs
        · dsimp [w₂] at hw₂0
          rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hc)] at hw₂0
          split_ifs
          · exact hw₂0
          · rfl
        · exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hc h'.1)
      rw [hz, zero_mul, hterm₁, hterm₂, zero_add]
    · have hq₁_eq : q₁ = w₁ / (w₁ + w₂) := by simp [q₁, hz]
      have hq₂_eq : 1 - q₁ = w₂ / (w₁ + w₂) := by
        rw [hq₁_eq, one_sub_div hz]
        ring
      rw [hq₁_eq]
      have hq₂_rw : (w₁ + w₂) * ((if a₁ = D k then w₁ / (w₁ + w₂) else 0) +
          if a₂ = D k then 1 - w₁ / (w₁ + w₂) else 0) =
          (w₁ + w₂) * (if a₁ = D k then w₁ / (w₁ + w₂) else 0) +
            (w₁ + w₂) * (if a₂ = D k then w₂ / (w₁ + w₂) else 0) := by
        rw [← hq₁_eq, hq₂_eq, mul_add]
      rw [hq₂_rw]
      have hmul₁ : (w₁ + w₂) * (if a₁ = D k then w₁ / (w₁ + w₂) else 0) =
          if h.prevDecs = A₁.run h.prevReqs ∧ a₁ = D k then p else 0 := by
        by_cases ha₁ : a₁ = D k
        · rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₁), mul_div_cancel₀ _ hz]
          dsimp [w₁]
          by_cases hc₁ : h.prevDecs = A₁.run h.prevReqs
          · simp [hc₁, ha₁]
          · simp [hc₁]
        · simp [ha₁]
      have hmul₂ : (w₁ + w₂) * (if a₂ = D k then w₂ / (w₁ + w₂) else 0) =
          if h.prevDecs = A₂.run h.prevReqs ∧ a₂ = D k then 1 - p else 0 := by
        by_cases ha₂ : a₂ = D k
        · rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad ha₂), mul_div_cancel₀ _ hz]
          dsimp [w₂]
          by_cases hc₂ : h.prevDecs = A₂.run h.prevReqs
          · simp [hc₂, ha₂]
          · simp [hc₂]
        · simp [ha₂]
      rw [hmul₁, hmul₂]
  have hprod_eq : ∀ n (hn : n ≤ I.length),
      (∏ k : Fin n,
        B.stepProb k.1 (stepHistoryOfFn I D ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩)
          (D ⟨k.1, Nat.lt_of_lt_of_le k.2 hn⟩)) = Z n := by
    intro n hn
    induction n with
    | zero => simp [hZ0]
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      have ih' : (∏ k : Fin n,
          B.stepProb (k.castSucc).1
            (stepHistoryOfFn I D ⟨(k.castSucc).1, Nat.lt_of_lt_of_le k.castSucc.2 hn⟩)
            (D ⟨(k.castSucc).1, Nat.lt_of_lt_of_le k.castSucc.2 hn⟩)) = Z n := by
        simpa using ih (Nat.le_of_succ_le hn)
      rw [ih']
      exact hstep_eq ⟨n, hn⟩
  have hfinal := hprod_eq I.length le_rfl
  have hZ_len : Z I.length =
      (if List.ofFn D = A₁.run I then p else 0) +
        (if List.ofFn D = A₂.run I then 1 - p else 0) := by
    dsimp [Z]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [A₁.run_length]),
      List.take_of_length_le (by rw [A₂.run_length])]
  rw [← hZ_len]
  exact hfinal

/-- Expected payoff identity for `DetOnlineAlg.mixBehavioral`: for every `p ∈ [0, 1]` and
instance `I`, `𝔼[f(I, mixBehavioral A₁ A₂ p (I))] = p * f(I, A₁(I)) + (1 - p) * f(I, A₂(I))`. -/
theorem RequestAnswerGame.expectedPayoff_mixBehavioral {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec] [Finite Dec] [DecidableEq Dec]
    [MeasurableSingletonClass Dec]
    (G : RequestAnswerGame Req Dec) (A₁ A₂ : DetOnlineAlg Req Dec)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hmeas₁ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₁.step h.prevReqs h.prevDecs h.currReq))
    (hmeas₂ : ∀ i : ℕ, Measurable (fun h : StepHistory Req Dec i ↦
      A₂.step h.prevReqs h.prevDecs h.currReq))
    (hcompat₁ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₁.run h.prevReqs})
    (hcompat₂ : ∀ i : ℕ, MeasurableSet {h : StepHistory Req Dec i |
      h.prevDecs = A₂.run h.prevReqs})
    (I : List Req) :
    G.expectedPayoff (DetOnlineAlg.mixBehavioral A₁ A₂ p hmeas₁ hmeas₂ hcompat₁ hcompat₂) I =
      p * G.payoff I (A₁.run I) + (1 - p) * G.payoff I (A₂.run I) := by
  classical
  cases nonempty_fintype Dec
  rw [G.expectedPayoff_eq_sum_prod]
  simp_rw [prod_stepProb_mixBehavioral A₁ A₂ hp₀ hp₁ hmeas₁ hmeas₂ hcompat₁ hcompat₂ I]
  simp_rw [add_mul, Finset.sum_add_distrib]
  let d₁ : Fin I.length → Dec := fun k ↦ (A₁.run I)[k.1]'(by rw [A₁.run_length]; exact k.2)
  let d₂ : Fin I.length → Dec := fun k ↦ (A₂.run I)[k.1]'(by rw [A₂.run_length]; exact k.2)
  have hd₁ : List.ofFn d₁ = A₁.run I := by
    apply List.ext_getElem
    · simp [A₁.run_length]
    · intro k _ _
      simp [d₁]
  have hd₂ : List.ofFn d₂ = A₂.run I := by
    apply List.ext_getElem
    · simp [A₂.run_length]
    · intro k _ _
      simp [d₂]
  have hsum₁ : (∑ D : Fin I.length → Dec,
      (if List.ofFn D = A₁.run I then p else 0) * G.payoff I (List.ofFn D)) =
      p * G.payoff I (A₁.run I) := by
    rw [Finset.sum_eq_single d₁]
    · simp [hd₁]
    · intro D _ hne
      have hne' : List.ofFn D ≠ A₁.run I := by
        intro hEq
        apply hne
        funext k
        have h := congrArg (fun l ↦ l[k.1]?) hEq
        rw [List.getElem?_ofFn, dite_eq_left k.2] at h
        have hlen : k.1 < (A₁.run I).length := by rw [A₁.run_length]; exact k.2
        rw [List.getElem?_eq_getElem hlen] at h
        exact Option.some.inj h
      simp [hne']
    · intro h
      exact False.elim (h (Finset.mem_univ d₁))
  have hsum₂ : (∑ D : Fin I.length → Dec,
      (if List.ofFn D = A₂.run I then 1 - p else 0) * G.payoff I (List.ofFn D)) =
      (1 - p) * G.payoff I (A₂.run I) := by
    rw [Finset.sum_eq_single d₂]
    · simp [hd₂]
    · intro D _ hne
      have hne' : List.ofFn D ≠ A₂.run I := by
        intro hEq
        apply hne
        funext k
        have h := congrArg (fun l ↦ l[k.1]?) hEq
        rw [List.getElem?_ofFn, dite_eq_left k.2] at h
        have hlen : k.1 < (A₂.run I).length := by rw [A₂.run_length]; exact k.2
        rw [List.getElem?_eq_getElem hlen] at h
        exact Option.some.inj h
      simp [hne']
    · intro h
      exact False.elim (h (Finset.mem_univ d₂))
  rw [hsum₁, hsum₂]

/-! ### Section 2.1 Matching Pennies Benchmark -/

/-- Discrete measurable space on `Option (Fin 2)` for the matching pennies commit-before-reveal
game. -/
local instance instMeasurableSpaceOptionFin2 : MeasurableSpace (Option (Fin 2)) := ⊤

/-- Matching pennies encoded as a causal commit-before-reveal request-answer game:
at step `0`, request `none : Option (Fin 2)` prompts player A to commit to coin side `d₀ : Fin 2`
before player B reveals `some r` at step `1`. Payoff is `1` when `d₀ ≠ r` (adversary wins) and
`0` when `d₀ = r` (algorithm wins). -/
def matchingPenniesGame : RequestAnswerGame (Option (Fin 2)) (Fin 2) where
  instances := {[none, some 0], [none, some 1]}
  payoff I D := match I, D with
    | [none, some r], d₀ :: _ => if d₀ = r then 0 else 1
    | _, _ => 0

theorem matchingPenniesGame_def :
    matchingPenniesGame =
      { instances := {[none, some 0], [none, some 1]},
        payoff := fun I D ↦ match I, D with
          | [none, some r], d₀ :: _ => if d₀ = r then 0 else 1
          | _, _ => 0 } :=
  rfl

/-- Every deterministic matching-pennies algorithm has worst-case loss `1`. -/
theorem matchingPennies_detWorstCase_eq_one (A : DetOnlineAlg (Option (Fin 2)) (Fin 2)) :
    matchingPenniesGame.detWorstCase A = 1 := by
  apply le_antisymm
  · refine matchingPenniesGame.detWorstCase_le A ⟨[none, some 0], by simp [matchingPenniesGame]⟩ ?_
    intro I hI
    rcases hI with rfl | rfl <;>
    · simp only [matchingPenniesGame, DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons]
      split_ifs <;> norm_num
  · let d₀ := A.step [] [] none
    let rAdv : Fin 2 := if d₀ = 0 then 1 else 0
    have hrAdv_mem : [none, some rAdv] ∈ matchingPenniesGame.instances := by
      have hd₀ : d₀ = 0 ∨ d₀ = 1 := by omega
      rcases hd₀ with h | h <;> simp [matchingPenniesGame, rAdv, h]
    have hrAdv_ne : d₀ ≠ rAdv := by
      have hd₀ : d₀ = 0 ∨ d₀ = 1 := by omega
      rcases hd₀ with h | h <;> simp [rAdv, h]
    have hloss : matchingPenniesGame.payoff [none, some rAdv] (A.run [none, some rAdv]) = 1 := by
      simp only [matchingPenniesGame, DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons]
      exact ite_eq_right_iff.mpr fun hbad ↦ False.elim (hrAdv_ne hbad)
    exact hloss ▸ le_csSup (by
      refine ⟨1, ?_⟩
      rintro _ ⟨I, (rfl | rfl), rfl⟩ <;>
      · simp only [matchingPenniesGame, DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons]
        split_ifs <;> norm_num) ⟨[none, some rAdv], hrAdv_mem, rfl⟩

/-- Deterministic game value of matching pennies is `1`. -/
theorem matchingPennies_detGameValue_eq_one : matchingPenniesGame.detGameValue = 1 := by
  have hrange : Set.range matchingPenniesGame.detWorstCase = {1} := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact matchingPennies_detWorstCase_eq_one A
    · rintro rfl
      refine ⟨⟨fun _ _ _ ↦ 0⟩, matchingPennies_detWorstCase_eq_one _⟩
  rw [RequestAnswerGame.detGameValue_def, hrange, csInf_singleton]

/-- Uniform behavioral strategy for matching pennies picking `0` (heads) and `1` (tails) each with
probability `1/2` at step `0`. -/
noncomputable def matchingPenniesUniformAlg : BehavioralOnlineAlg (Option (Fin 2)) (Fin 2) where
  step _ q := if (q.2 : ℝ) ≤ 1 / 2 then 0 else 1
  measurable_step i := by
    have hcond : MeasurableSet
        {q : StepHistory (Option (Fin 2)) (Fin 2) i × SamplePoint | (q.2 : ℝ) ≤ 1 / 2} :=
      measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const
    exact Measurable.ite hcond measurable_const measurable_const

private theorem matchingPenniesUniformAlg_step0 (r : Option (Fin 2)) (ω : SampleStream) :
    (matchingPenniesUniformAlg.run [none, r] ω).head? =
      some (if (ω 0 : ℝ) ≤ 1 / 2 then 0 else 1) := by
  rw [BehavioralOnlineAlg.run_def, BehavioralOnlineAlg.runFrom_cons]
  rfl

private theorem matchingPennies_payoff_bound (A : BehavioralOnlineAlg (Option (Fin 2)) (Fin 2))
    (r : Fin 2) (ω : SampleStream) :
    0 ≤ matchingPenniesGame.payoff [none, some r] (A.run [none, some r] ω) ∧
      matchingPenniesGame.payoff [none, some r] (A.run [none, some r] ω) ≤ 1 := by
  cases h : A.run [none, some r] ω with
  | nil => simp [matchingPenniesGame]
  | cons d₀ _ =>
    simp only [matchingPenniesGame]
    split_ifs <;> norm_num

private theorem matchingPenniesUniformAlg_expectedPayoff (r : Fin 2) :
    matchingPenniesGame.expectedPayoff matchingPenniesUniformAlg [none, some r] = 1 / 2 := by
  let I : List (Option (Fin 2)) := [none, some r]
  have hrun_len : ∀ ω : SampleStream, (matchingPenniesUniformAlg.run I ω).length = 2 := by
    intro ω
    rw [BehavioralOnlineAlg.run_length]
    rfl
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · have hfun :
        (fun ω : SampleStream ↦
            matchingPenniesGame.payoff I (matchingPenniesUniformAlg.run I ω)) =
          fun ω : SampleStream ↦ if 1 / 2 < (ω 0 : ℝ) then (1 : ℝ) else 0 := by
      funext ω
      have hhead := matchingPenniesUniformAlg_step0 (some 0) ω
      cases hD : matchingPenniesUniformAlg.run I ω with
      | nil =>
        have := hrun_len ω
        simp [hD] at this
      | cons d₀ ds =>
        simp only [I, hD, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [I, matchingPenniesGame]
        by_cases hle : (ω 0 : ℝ) ≤ 1 / 2
        · have hnot : ¬ 1 / 2 < (ω 0 : ℝ) := not_lt.mpr hle
          rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle),
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hnot hbad)]
          simp
        · have hlt : 1 / 2 < (ω 0 : ℝ) := lt_of_not_ge hle
          rw [ite_eq_right_iff.mpr fun hbad ↦ False.elim (hle hbad),
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hlt)]
          simp
    rw [RequestAnswerGame.expectedPayoff_def, hfun]
    let S : Set SamplePoint := {u : SamplePoint | 1 / 2 < (u : ℝ)}
    have hm : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
    have hset : (fun ω : SampleStream ↦ if 1 / 2 < (ω 0 : ℝ) then (1 : ℝ) else 0) =
        ((fun ω : SampleStream ↦ ω 0) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      simp [Set.indicator, S]
    rw [hset, integral_indicator ((measurable_pi_apply 0) hm), setIntegral_const, smul_eq_mul,
      mul_one]
    change sampleStreamMeasure.real {ω : SampleStream | ω 0 ∈ S} = 1 / 2
    rw [sampleStreamMeasure_real_coord 0 hm]
    simp only [S]
    rw [samplePointMeasure_real_gt (by norm_num) (by norm_num)]
    norm_num
  · have hfun :
        (fun ω : SampleStream ↦
            matchingPenniesGame.payoff I (matchingPenniesUniformAlg.run I ω)) =
          fun ω : SampleStream ↦ if (ω 0 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0 := by
      funext ω
      have hhead := matchingPenniesUniformAlg_step0 (some 1) ω
      cases hD : matchingPenniesUniformAlg.run I ω with
      | nil =>
        have := hrun_len ω
        simp [hD] at this
      | cons d₀ ds =>
        simp only [I, hD, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [I, matchingPenniesGame]
        by_cases hle : (ω 0 : ℝ) ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle),
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle)]
          simp
        · rw [ite_eq_right_iff.mpr fun hbad ↦ False.elim (hle hbad),
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hle hbad)]
          simp
    rw [RequestAnswerGame.expectedPayoff_def, hfun]
    let S : Set SamplePoint := {u : SamplePoint | (u : ℝ) ≤ 1 / 2}
    have hm : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
    have hset : (fun ω : SampleStream ↦ if (ω 0 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) =
        ((fun ω : SampleStream ↦ ω 0) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      simp [Set.indicator, S]
    rw [hset, integral_indicator ((measurable_pi_apply 0) hm), setIntegral_const, smul_eq_mul,
      mul_one]
    change sampleStreamMeasure.real {ω : SampleStream | ω 0 ∈ S} = 1 / 2
    rw [sampleStreamMeasure_real_coord 0 hm]
    simp only [S]
    rw [samplePointMeasure_real_le (by norm_num) (by norm_num)]

/-- Randomized game value of matching pennies is `1/2`, strictly below the deterministic value
`1`. -/
theorem matchingPennies_randGameValue_eq_half : matchingPenniesGame.randGameValue = 1 / 2 := by
  have hbdd : ∀ A : BehavioralOnlineAlg (Option (Fin 2)) (Fin 2),
      BddAbove
        ((fun I ↦ matchingPenniesGame.expectedPayoff A I) '' matchingPenniesGame.instances) := by
    intro A
    refine ⟨1, ?_⟩
    rintro _ ⟨I, (rfl | rfl), rfl⟩
    · have hle : ∀ ω,
          matchingPenniesGame.payoff [none, some 0] (A.run [none, some 0] ω) ≤ 1 :=
        fun ω ↦ (matchingPennies_payoff_bound A 0 ω).2
      have hint := integral_mono (matchingPenniesGame.integrable_payoff_run A [none, some 0])
        (integrable_const (1 : ℝ)) hle
      simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint
    · have hle : ∀ ω,
          matchingPenniesGame.payoff [none, some 1] (A.run [none, some 1] ω) ≤ 1 :=
        fun ω ↦ (matchingPennies_payoff_bound A 1 ω).2
      have hint := integral_mono (matchingPenniesGame.integrable_payoff_run A [none, some 1])
        (integrable_const (1 : ℝ)) hle
      simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint
  apply le_antisymm
  · refine (matchingPenniesGame.randGameValue_le_randWorstCase matchingPenniesUniformAlg ?_).trans
      ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨A, rfl⟩
      refine le_trans ?_ (le_csSup (hbdd A) ⟨[none, some 0], by simp [matchingPenniesGame], rfl⟩)
      have hnonneg : ∀ ω,
          0 ≤ matchingPenniesGame.payoff [none, some 0] (A.run [none, some 0] ω) :=
        fun ω ↦ (matchingPennies_payoff_bound A 0 ω).1
      have hint := integral_mono (integrable_const (0 : ℝ))
        (matchingPenniesGame.integrable_payoff_run A [none, some 0]) hnonneg
      simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint
    · refine matchingPenniesGame.randWorstCase_le matchingPenniesUniformAlg
        ⟨[none, some 0], by simp [matchingPenniesGame]⟩ ?_
      intro I hI
      rcases hI with rfl | rfl
      · exact (matchingPenniesUniformAlg_expectedPayoff 0).le
      · exact (matchingPenniesUniformAlg_expectedPayoff 1).le
  · let S : Finset (List (Option (Fin 2))) := {[none, some 0], [none, some 1]}
    let w : List (Option (Fin 2)) → ℝ := fun _ ↦ 1 / 2
    refine matchingPenniesGame.le_randGameValue_of_distributional S w ?_ ?_ ?_ (1 / 2) ?_ hbdd
    · intro I hI
      simp only [S, matchingPenniesGame, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hI ⊢
      exact hI
    · intro _ _
      norm_num [w]
    · have hne : ([none, some 0] : List (Option (Fin 2))) ≠ [none, some 1] := by simp
      simp [S, w, Finset.sum_pair hne]
      norm_num
    · intro A_det
      have hne : ([none, some 0] : List (Option (Fin 2))) ≠ [none, some 1] := by simp
      rw [Finset.sum_pair hne]
      dsimp [w]
      have hstep : (A_det.step [] [] none = 0) ∨ (A_det.step [] [] none = 1) := by omega
      rcases hstep with h0 | h1
      · simp [matchingPenniesGame, DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons, h0]
      · simp [matchingPenniesGame, DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons, h1]

/-! ### Section 1 & Section 4.1–4.2 Online Bin Stretching Carriers and `4/3` Benchmark -/

/-- Valid instance predicate for online bin stretching with `m` bins: every item size in `I` is
nonnegative and there exists an offline packing assignment `assign : Fin I.length → Fin m` fitting
all items into `m` unit-capacity bins (`∑_{k : assign k = b} I[k] ≤ 1` for every bin `b : Fin m`).
The paper uses `I ∈ [0, 1]^*` with unit offline packing capacity; item nonnegativity ensures bin
loads are monotone and bounded in `[0, ∑ I]`. -/
def FitsInUnitBins (m : ℕ) (I : List ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ x) ∧
    ∃ assign : Fin I.length → Fin m,
      ∀ b : Fin m, (∑ k : Fin I.length, if assign k = b then I[k.1] else 0) ≤ 1

theorem fitsInUnitBins_def (m : ℕ) (I : List ℝ) :
    FitsInUnitBins m I ↔
      (∀ x ∈ I, 0 ≤ x) ∧
        ∃ assign : Fin I.length → Fin m,
          ∀ b : Fin m, (∑ k : Fin I.length, if assign k = b then I[k.1] else 0) ≤ 1 :=
  Iff.rfl

/-- Every item in a valid `FitsInUnitBins` instance lies in `[0, 1]`. -/
theorem FitsInUnitBins.mem_Icc {m : ℕ} {I : List ℝ} (hI : FitsInUnitBins m I)
    {x : ℝ} (hx : x ∈ I) : x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hI.1 x hx, ?_⟩
  obtain ⟨assign, hbin⟩ := hI.2
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hsingle : I[k] ≤ ∑ j : Fin I.length, if assign j = assign ⟨k, hk⟩ then I[j.1] else 0 := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin I.length)),
        0 ≤ if assign j = assign ⟨k, hk⟩ then I[j.1] else 0 := by
      intro j _
      split_ifs
      · exact hI.1 _ (List.getElem_mem _)
      · exact le_rfl
    simpa using Finset.single_le_sum hnonneg (Finset.mem_univ (⟨k, hk⟩ : Fin I.length))
  exact hkx ▸ hsingle.trans (hbin (assign ⟨k, hk⟩))

/-- Total load of bin `b : Fin m` under request sequence `I` and assignment sequence `D`. -/
def binLoad {m : ℕ} (I : List ℝ) (D : List (Fin m)) (b : Fin m) : ℝ :=
  ∑ k : Fin (min I.length D.length),
    if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
      I[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
    else 0

theorem binLoad_def {m : ℕ} (I : List ℝ) (D : List (Fin m)) (b : Fin m) :
    binLoad I D b =
      ∑ k : Fin (min I.length D.length),
        if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
          I[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
        else 0 :=
  rfl

@[simp, grind =]
theorem binLoad_nil {m : ℕ} (b : Fin m) : binLoad ([] : List ℝ) ([] : List (Fin m)) b = 0 := by
  simp [binLoad_def]

/-- Stretching payoff (makespan / stretching factor) of decision sequence `D` on instance `I` for
`m` bins: `max_{b : Fin m} binLoad I D b` when `m ≥ 1`, and `0` when `m = 0`. -/
def stretchingPayoff : (m : ℕ) → List ℝ → List (Fin m) → ℝ
  | 0, _, _ => 0
  | k + 1, I, D =>
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun b : Fin (k + 1) ↦ binLoad I D b)

theorem stretchingPayoff_of_pos {m : ℕ} [NeZero m] (I : List ℝ) (D : List (Fin m)) :
    stretchingPayoff m I D =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun b : Fin m ↦ binLoad I D b) := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

theorem binLoad_le_stretchingPayoff {m : ℕ} [NeZero m] (I : List ℝ) (D : List (Fin m))
    (b : Fin m) :
    binLoad I D b ≤ stretchingPayoff m I D := by
  rw [stretchingPayoff_of_pos]
  exact Finset.le_sup' (fun b ↦ binLoad I D b) (Finset.mem_univ b)

theorem stretchingPayoff_le {m : ℕ} [NeZero m] {I : List ℝ} {D : List (Fin m)} {c : ℝ}
    (h : ∀ b : Fin m, binLoad I D b ≤ c) :
    stretchingPayoff m I D ≤ c := by
  rw [stretchingPayoff_of_pos]
  exact Finset.sup'_le _ _ fun b _ ↦ h b

/-- Online bin stretching game on `m` bins over `ℝ` requests and `Fin m` bin choices. -/
def onlineBinStretchingGame (m : ℕ) : RequestAnswerGame ℝ (Fin m) where
  instances := {I | FitsInUnitBins m I}
  payoff := stretchingPayoff m

@[simp, grind =]
theorem onlineBinStretchingGame_instances (m : ℕ) :
    (onlineBinStretchingGame m).instances = {I | FitsInUnitBins m I} :=
  rfl

@[simp, grind =]
theorem onlineBinStretchingGame_payoff (m : ℕ) :
    (onlineBinStretchingGame m).payoff = stretchingPayoff m :=
  rfl

/-- Discretized bin stretching instances with granularity `g > 0`: every item has size `k / g`
for some `k ∈ ℕ` (`0 ≤ k ≤ g`) and the sequence fits into `m` unit bins. -/
def DiscretizedInstances (m g : ℕ) : Set (List ℝ) :=
  {I | FitsInUnitBins m I ∧ ∀ x ∈ I, ∃ k : ℕ, x = (k : ℝ) / (g : ℝ)}

theorem discretizedInstances_subset (m g : ℕ) :
    DiscretizedInstances m g ⊆ (onlineBinStretchingGame m).instances :=
  fun _ hI ↦ hI.1

/-- Every bin load of a valid `FitsInUnitBins` instance is nonnegative. -/
theorem binLoad_nonneg {m : ℕ} {I : List ℝ} (hI : FitsInUnitBins m I)
    (D : List (Fin m)) (b : Fin m) : 0 ≤ binLoad I D b := by
  rw [binLoad_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact hI.1 _ (List.getElem_mem _)
  · exact le_rfl

/-- Total size of a valid `FitsInUnitBins` instance is at most `m`. -/
theorem FitsInUnitBins.sum_le {m : ℕ} {I : List ℝ} (hI : FitsInUnitBins m I) :
    (∑ k : Fin I.length, I[k.1]) ≤ (m : ℝ) := by
  obtain ⟨assign, hbin⟩ := hI.2
  calc
    (∑ k : Fin I.length, I[k.1])
      = ∑ k : Fin I.length, ∑ b : Fin m, (if assign k = b then I[k.1] else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp
    _ = ∑ b : Fin m, ∑ k : Fin I.length, (if assign k = b then I[k.1] else 0) :=
          Finset.sum_comm
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ hbin b
    _ = (m : ℝ) := by simp

/-- Every online bin stretching instance on `m ≥ 1` bins has stretching payoff in `[0, m]`. -/
theorem stretchingPayoff_nonneg {m : ℕ} [NeZero m] {I : List ℝ} (hI : FitsInUnitBins m I)
    (D : List (Fin m)) : 0 ≤ stretchingPayoff m I D :=
  (binLoad_nonneg hI D 0).trans (binLoad_le_stretchingPayoff I D 0)

/-- Every online bin stretching instance on `m ≥ 1` bins has stretching payoff at most `m`. -/
theorem stretchingPayoff_le_bins {m : ℕ} [NeZero m] {I : List ℝ} (hI : FitsInUnitBins m I)
    (D : List (Fin m)) :
    stretchingPayoff m I D ≤ (m : ℝ) := by
  refine stretchingPayoff_le fun b ↦ ?_
  rw [binLoad_def]
  have hstep₁ :
      (∑ k : Fin (min I.length D.length),
        if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
          I[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _))
        else 0) ≤
        ∑ k : Fin (min I.length D.length), I[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hI.1 _ (List.getElem_mem _)
  let n := min I.length D.length
  let g : Fin I.length → ℝ := fun k ↦ if k.1 < n then I[k.1] else 0
  have hn : n ≤ I.length := min_le_left _ _
  have hstep₂ :
      (∑ k : Fin n, I[k.1]'(lt_of_lt_of_le k.2 hn)) = ∑ k : Fin I.length, g k := by
    let e : Fin n → Fin I.length := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hn⟩
    have he_inj : Function.Injective e := fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
    have himg : (∑ k : Fin n, g (e k)) = ∑ k ∈ Finset.univ.image e, g k :=
      (Finset.sum_image (fun x _ y _ h ↦ he_inj h)).symm
    have hcongr :
        (∑ k : Fin n, I[k.1]'(lt_of_lt_of_le k.2 hn)) = ∑ k : Fin n, g (e k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g, e, k.2]
    rw [hcongr, himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
    have hnot : ¬ k.1 < n := by
      intro hkn
      exact hk_not (Finset.mem_image.mpr ⟨⟨k.1, hkn⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [g, hnot]
  have hstep₃ : (∑ k : Fin I.length, g k) ≤ ∑ k : Fin I.length, I[k.1] := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact hI.1 _ (List.getElem_mem _)
  exact hstep₁.trans (hstep₂.le.trans (hstep₃.trans hI.sum_le))

/-- Upper bound `BddAbove` on expected payoffs for any behavioral algorithm on
`onlineBinStretchingGame m` when `m ≥ 1`. -/
theorem onlineBinStretchingGame_rand_bddAbove {m : ℕ} [NeZero m]
    (A : BehavioralOnlineAlg ℝ (Fin m)) :
    BddAbove
      ((fun I ↦ (onlineBinStretchingGame m).expectedPayoff A I) ''
        (onlineBinStretchingGame m).instances) := by
  refine ⟨(m : ℝ), ?_⟩
  rintro _ ⟨I, hI, rfl⟩
  have hle : ∀ ω, (onlineBinStretchingGame m).payoff I (A.run I ω) ≤ (m : ℝ) :=
    fun ω ↦ stretchingPayoff_le_bins hI (A.run I ω)
  have hint := integral_mono ((onlineBinStretchingGame m).integrable_payoff_run A I)
    (integrable_const (m : ℝ)) hle
  simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint

/-- Lower bound `BddBelow` on `Set.range (onlineBinStretchingGame m).detWorstCase` when
`m ≥ 1`. -/
theorem onlineBinStretchingGame_det_bddBelow {m : ℕ} [NeZero m] :
    BddBelow (Set.range (onlineBinStretchingGame m).detWorstCase) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, rfl⟩
  have hnil : ([] : List ℝ) ∈ (onlineBinStretchingGame m).instances :=
    ⟨fun _ h ↦ absurd h (List.not_mem_nil), ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by norm_num⟩⟩
  have hbddA : BddAbove
      ((fun I ↦ (onlineBinStretchingGame m).payoff I (A.run I)) ''
        (onlineBinStretchingGame m).instances) := by
    refine ⟨(m : ℝ), ?_⟩
    rintro _ ⟨I, hI, rfl⟩
    exact stretchingPayoff_le_bins hI (A.run I)
  have h0 : 0 ≤ (onlineBinStretchingGame m).payoff [] (A.run []) :=
    stretchingPayoff_nonneg hnil (A.run [])
  exact h0.trans (le_csSup hbddA ⟨[], hnil, rfl⟩)

/-- Helper lemma: `[1/3, 1/3, 2/3, 2/3]` fits into 2 unit bins (`1/3 + 2/3 = 1`). -/
private theorem fits_third_third_two_thirds_two_thirds :
    FitsInUnitBins 2 [1 / 3, 1 / 3, 2 / 3, 2 / 3] := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · norm_num
    · rcases List.mem_cons.mp hx with rfl | hx
      · norm_num
      · rcases List.mem_cons.mp hx with rfl | hx
        · norm_num
        · rcases List.mem_cons.mp hx with rfl | hx
          · norm_num
          · exact False.elim (List.not_mem_nil hx)
  · refine ⟨fun k ↦ if k.1 = 0 ∨ k.1 = 2 then 0 else 1, fun b ↦ ?_⟩
    fin_cases b
    · simp [Fin.sum_univ_four]
      norm_num
    · simp [Fin.sum_univ_four]
      norm_num

/-- Helper lemma: `[1/3, 1/3, 1/3, 1]` fits into 2 unit bins (`1/3 + 1/3 + 1/3 = 1` and `1`). -/
private theorem fits_thirds_one :
    FitsInUnitBins 2 [1 / 3, 1 / 3, 1 / 3, 1] := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · norm_num
    · rcases List.mem_cons.mp hx with rfl | hx
      · norm_num
      · rcases List.mem_cons.mp hx with rfl | hx
        · norm_num
        · rcases List.mem_cons.mp hx with rfl | hx
          · norm_num
          · exact False.elim (List.not_mem_nil hx)
  · refine ⟨fun k ↦ if k.1 = 3 then 1 else 0, fun b ↦ ?_⟩
    fin_cases b
    · simp [Fin.sum_univ_four]
      norm_num
    · simp [Fin.sum_univ_four]

/-- Adversarial tree lower bound: every deterministic online algorithm for `m = 2` bin stretching
suffers worst-case stretching factor at least `4 / 3`, even on the granularity-`3` family
`DiscretizedInstances 2 3`. -/
theorem onlineBinStretching_two_lower_bound (A : DetOnlineAlg ℝ (Fin 2)) :
    ∃ I ∈ DiscretizedInstances 2 3,
      4 / 3 ≤ (onlineBinStretchingGame 2).payoff I (A.run I) := by
  have hdisc₃ : ∀ I : List ℝ, FitsInUnitBins 2 I →
      (∀ x ∈ I, x = 1 / 3 ∨ x = 2 / 3 ∨ x = 1) → I ∈ DiscretizedInstances 2 3 := by
    intro I hI hvals
    refine ⟨hI, fun x hx ↦ ?_⟩
    rcases hvals x hx with rfl | rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  let b₀ := A.step [] [] (1 / 3)
  let b₁ := A.step [1 / 3] [b₀] (1 / 3)
  by_cases hsame : b₀ = b₁
  · have hrun_two : A.run [1 / 3, 1 / 3] = [b₀, b₀] := by
      rw [DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons]
      change [b₀, b₁] = [b₀, b₀]
      rw [hsame]
    let b₂ := A.step [1 / 3, 1 / 3] [b₀, b₀] (2 / 3)
    by_cases h2 : b₂ = b₀
    · refine ⟨[1 / 3, 1 / 3, 2 / 3, 2 / 3],
        hdisc₃ _ fits_third_third_two_thirds_two_thirds (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl rfl
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inl rfl)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Or.inr (Or.inl rfl)
                · exact False.elim (List.not_mem_nil hx)), ?_⟩
      have hrun₃ : A.run [1 / 3, 1 / 3, 2 / 3] = [b₀, b₀, b₀] := by
        have h := A.run_concat [1 / 3, 1 / 3] (2 / 3)
        rw [hrun_two] at h
        change A.run [1 / 3, 1 / 3, 2 / 3] = [b₀, b₀, b₂] at h
        rw [h, h2]
      have hrun₄ : A.run [1 / 3, 1 / 3, 2 / 3, 2 / 3] =
          [b₀, b₀, b₀, A.step [1 / 3, 1 / 3, 2 / 3] [b₀, b₀, b₀] (2 / 3)] := by
        have h := A.run_concat [1 / 3, 1 / 3, 2 / 3] (2 / 3)
        rw [hrun₃] at h
        exact h
      have hle : 4 / 3 ≤ binLoad [1 / 3, 1 / 3, 2 / 3, 2 / 3]
          (A.run [1 / 3, 1 / 3, 2 / 3, 2 / 3]) b₀ := by
        rw [hrun₄, binLoad_def]
        change 4 / 3 ≤ ∑ k : Fin 4,
          if [b₀, b₀, b₀, A.step [1 / 3, 1 / 3, 2 / 3] [b₀, b₀, b₀] (2 / 3)][k.1] = b₀ then
            ([1 / 3, 1 / 3, 2 / 3, 2 / 3] : List ℝ)[k.1]
          else 0
        rw [Fin.sum_univ_four]
        dsimp
        simp only [↓reduceIte]
        have h0 : 0 ≤
            (if A.step [1 / 3, 1 / 3, 2 / 3] [b₀, b₀, b₀] (2 / 3) = b₀ then (2 / 3 : ℝ) else 0) :=
          by split_ifs <;> norm_num
        linarith
      exact hle.trans (binLoad_le_stretchingPayoff (m := 2) _ _ b₀)
    · refine ⟨[1 / 3, 1 / 3, 2 / 3, 2 / 3],
        hdisc₃ _ fits_third_third_two_thirds_two_thirds (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl rfl
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr (Or.inl rfl)
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact Or.inr (Or.inl rfl)
                · exact False.elim (List.not_mem_nil hx)), ?_⟩
      have hb₂ : b₂ ≠ b₀ := h2
      have hrun₃ : A.run [1 / 3, 1 / 3, 2 / 3] = [b₀, b₀, b₂] := by
        have h := A.run_concat [1 / 3, 1 / 3] (2 / 3)
        rw [hrun_two] at h
        exact h
      let b₃ := A.step [1 / 3, 1 / 3, 2 / 3] [b₀, b₀, b₂] (2 / 3)
      have hrun₄ : A.run [1 / 3, 1 / 3, 2 / 3, 2 / 3] = [b₀, b₀, b₂, b₃] := by
        have h := A.run_concat [1 / 3, 1 / 3, 2 / 3] (2 / 3)
        rw [hrun₃] at h
        exact h
      have hor : b₃ = b₀ ∨ b₃ = b₂ := by omega
      rcases hor with h30 | h32
      · have hle : 4 / 3 ≤ binLoad [1 / 3, 1 / 3, 2 / 3, 2 / 3]
            (A.run [1 / 3, 1 / 3, 2 / 3, 2 / 3]) b₀ := by
          rw [hrun₄, binLoad_def]
          change 4 / 3 ≤ ∑ k : Fin 4,
            if ([b₀, b₀, b₂, b₃] : List (Fin 2))[k.1] = b₀ then
              ([1 / 3, 1 / 3, 2 / 3, 2 / 3] : List ℝ)[k.1]
            else 0
          rw [Fin.sum_univ_four]
          dsimp
          rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad rfl),
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad h30),
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hb₂ hbad)]
          norm_num
        exact hle.trans (binLoad_le_stretchingPayoff (m := 2) _ _ b₀)
      · have hle : 4 / 3 ≤ binLoad [1 / 3, 1 / 3, 2 / 3, 2 / 3]
            (A.run [1 / 3, 1 / 3, 2 / 3, 2 / 3]) b₂ := by
          rw [hrun₄, binLoad_def]
          change 4 / 3 ≤ ∑ k : Fin 4,
            if ([b₀, b₀, b₂, b₃] : List (Fin 2))[k.1] = b₂ then
              ([1 / 3, 1 / 3, 2 / 3, 2 / 3] : List ℝ)[k.1]
            else 0
          rw [Fin.sum_univ_four]
          dsimp
          rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad rfl),
            ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad h32),
            ite_eq_right_iff.mpr fun hbad ↦ False.elim (hb₂.symm hbad)]
          norm_num
        exact hle.trans (binLoad_le_stretchingPayoff (m := 2) _ _ b₂)
  · have hrun_two : A.run [1 / 3, 1 / 3] = [b₀, b₁] := by
      rw [DetOnlineAlg.run_def, DetOnlineAlg.runFrom_cons]
      rfl
    let b₂ := A.step [1 / 3, 1 / 3] [b₀, b₁] (1 / 3)
    have hrun₃ : A.run [1 / 3, 1 / 3, 1 / 3] = [b₀, b₁, b₂] := by
      have h := A.run_concat [1 / 3, 1 / 3] (1 / 3)
      rw [hrun_two] at h
      exact h
    let b₃ := A.step [1 / 3, 1 / 3, 1 / 3] [b₀, b₁, b₂] 1
    have hrun₄ : A.run [1 / 3, 1 / 3, 1 / 3, 1] = [b₀, b₁, b₂, b₃] := by
      have h := A.run_concat [1 / 3, 1 / 3, 1 / 3] 1
      rw [hrun₃] at h
      exact h
    -- Since `b₀ ≠ b₁`, every bin already holds load `≥ 1/3`, so placing `1` yields load `≥ 4/3`.
    refine ⟨[1 / 3, 1 / 3, 1 / 3, 1], hdisc₃ _ fits_thirds_one (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inr rfl)
            · exact False.elim (List.not_mem_nil hx)), ?_⟩
    have hle : 4 / 3 ≤ binLoad [1 / 3, 1 / 3, 1 / 3, 1] (A.run [1 / 3, 1 / 3, 1 / 3, 1]) b₃ := by
      rw [hrun₄, binLoad_def]
      change 4 / 3 ≤ ∑ k : Fin 4,
        if ([b₀, b₁, b₂, b₃] : List (Fin 2))[k.1] = b₃ then
          ([1 / 3, 1 / 3, 1 / 3, 1] : List ℝ)[k.1]
        else 0
      rw [Fin.sum_univ_four]
      dsimp
      rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad rfl)]
      have hcases : (b₃ = b₀) ∨ (b₃ = b₁) := by omega
      rcases hcases with h03 | h13
      · have h1 : 0 ≤ (if b₁ = b₃ then (1 / 3 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : 0 ≤ (if b₂ = b₃ then (1 / 3 : ℝ) else 0) := by split_ifs <;> norm_num
        rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad h03.symm)]
        linarith
      · have h0 : 0 ≤ (if b₀ = b₃ then (1 / 3 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : 0 ≤ (if b₂ = b₃ then (1 / 3 : ℝ) else 0) := by split_ifs <;> norm_num
        rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad h13.symm)]
        linarith
    exact hle.trans (binLoad_le_stretchingPayoff (m := 2) _ _ b₃)

/-- Classic `4/3`-competitive deterministic online algorithm for `m = 2` bins:
places each arriving item `x` in bin `0` whenever `binLoad I_prev D_prev 0 + x ≤ 4/3`, and
otherwise places `x` in bin `1`. -/
noncomputable def twoBinFourThirdsAlg : DetOnlineAlg ℝ (Fin 2) where
  step I_prev D_prev x :=
    if binLoad I_prev D_prev 0 + x ≤ 4 / 3 then 0 else 1

/-- Every item placed by `twoBinFourThirdsAlg` keeps both bin loads at most `4/3` on every
`FitsInUnitBins 2 I` instance. -/
theorem twoBinFourThirdsAlg_competitive :
    (onlineBinStretchingGame 2).IsCompetitiveDet twoBinFourThirdsAlg (4 / 3) := by
  intro I hI
  refine stretchingPayoff_le (m := 2) fun b ↦ ?_
  let D := twoBinFourThirdsAlg.run I
  have hlenD : D.length = I.length := twoBinFourThirdsAlg.run_length I
  have hprefix_load0 : ∀ k : ℕ, (hk : k ≤ I.length) →
      binLoad (I.take k) (D.take k) 0 =
        ∑ j : Fin k,
          if D[j.1]'(lt_of_lt_of_le j.2 (by omega)) = 0 then
            I[j.1]'(lt_of_lt_of_le j.2 hk)
          else 0 := by
    intro k hk
    rw [binLoad_def]
    have hl₁ : (I.take k).length = k := List.length_take_of_le hk
    have hl₂ : (D.take k).length = k := List.length_take_of_le (by omega)
    have hmin : min (I.take k).length (D.take k).length = k := by rw [hl₁, hl₂, min_self]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hmin j) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨Fin.cast hmin.symm j, Finset.mem_univ _, by simp⟩)
      (fun j _ ↦ ?_)
    simp [List.getElem_take]
  have hload0_le : ∀ k : ℕ, k ≤ I.length → binLoad (I.take k) (D.take k) 0 ≤ 4 / 3 := by
    intro k hk
    induction k with
    | zero =>
      simp [binLoad_def]
      norm_num
    | succ k ih =>
      have hk_le : k ≤ I.length := Nat.le_of_succ_le hk
      have hDk : D[k]'(by omega) =
          if binLoad (I.take k) (D.take k) 0 + I[k]'(by omega) ≤ 4 / 3 then 0 else 1 := by
        have hstep := DetOnlineAlg.getElem_run twoBinFourThirdsAlg I k hk
        simpa [D, twoBinFourThirdsAlg] using hstep
      rw [hprefix_load0 (k + 1) hk, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← hprefix_load0 k hk_le]
      by_cases hcond : binLoad (I.take k) (D.take k) 0 + I[k]'(by omega) ≤ 4 / 3
      · rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hcond)] at hDk
        simpa [hDk] using hcond
      · rw [ite_eq_right_iff.mpr fun hbad ↦ False.elim (hcond hbad)] at hDk
        simpa [hDk] using ih hk_le
  have hload0_full : binLoad I D 0 ≤ 4 / 3 := by
    simpa [List.take_of_length_le le_rfl, List.take_of_length_le hlenD.le] using
      hload0_le I.length le_rfl
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · exact hload0_full
  · have hmono0 : ∀ k : Fin I.length,
        binLoad (I.take k.1) (D.take k.1) 0 ≤ binLoad I D 0 := by
      intro k
      rw [hprefix_load0 k.1 k.2.le, binLoad_def]
      have hmin : min I.length D.length = I.length := by omega
      let e : Fin k.1 → Fin (min I.length D.length) :=
        fun j ↦ Fin.cast hmin.symm ⟨j.1, lt_trans j.2 k.2⟩
      have he_inj : Function.Injective e :=
        fun _ _ h ↦ Fin.ext (by simpa [e] using congrArg Fin.val h)
      have hle_img :
          (∑ j : Fin k.1, if D[j.1]'(by omega) = 0 then I[j.1]'(by omega) else 0) =
            ∑ j ∈ Finset.univ.image e,
              (if D[j.1]'(lt_of_lt_of_le j.2 (min_le_right _ _)) = 0 then
                I[j.1]'(lt_of_lt_of_le j.2 (min_le_left _ _)) else 0) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ he_inj h)]
        refine Finset.sum_congr rfl fun j _ ↦ rfl
      rw [hle_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ ?_
      split_ifs
      · exact hI.1 _ (List.getElem_mem _)
      · exact le_rfl
    have hbin1_eq : binLoad I D 1 =
        ∑ k : Fin I.length, if D[k.1]'(by omega) = 1 then I[k.1] else 0 := by
      rw [binLoad_def]
      have hmin : min I.length D.length = I.length := by omega
      refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin k) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨Fin.cast hmin.symm k, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    have hbin0_eq : binLoad I D 0 =
        ∑ k : Fin I.length, if D[k.1]'(by omega) = 0 then I[k.1] else 0 := by
      rw [binLoad_def]
      have hmin : min I.length D.length = I.length := by omega
      refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin k) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨Fin.cast hmin.symm k, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    have hsum01 : binLoad I D 0 + binLoad I D 1 ≤ 2 := by
      rw [hbin0_eq, hbin1_eq, ← Finset.sum_add_distrib]
      have hpt : ∀ k : Fin I.length,
          (if D[k.1]'(by omega) = 0 then I[k.1] else 0) +
            (if D[k.1]'(by omega) = 1 then I[k.1] else 0) = I[k.1] := by
        intro k
        have hval : D[k.1]'(by omega) = 0 ∨ D[k.1]'(by omega) = 1 := by omega
        rcases hval with h | h <;> simp [h]
      simp_rw [hpt]
      simpa using hI.sum_le
    let S₁ : Finset (Fin I.length) := Finset.univ.filter fun k ↦ D[k.1]'(by omega) = 1
    have hS₁_sum : binLoad I D 1 = ∑ k ∈ S₁, I[k.1] := by
      rw [hbin1_eq, Finset.sum_filter]
    have hgt_S₁ : ∀ k ∈ S₁, 4 / 3 < binLoad I D 0 + I[k.1] := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hk1 : D[k.1]'(by omega) = 1 := hk.2
      have hstep := DetOnlineAlg.getElem_run twoBinFourThirdsAlg I k.1 k.2
      change D[k.1]'(by omega) =
          if binLoad (I.take k.1) (D.take k.1) 0 + I[k.1] ≤ 4 / 3 then 0 else 1 at hstep
      by_contra hle
      push Not at hle
      have hcond : binLoad (I.take k.1) (D.take k.1) 0 + I[k.1] ≤ 4 / 3 :=
        (add_le_add_left (hmono0 k) _).trans hle
      rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hcond)] at hstep
      have h01 : (1 : Fin 2) = 0 := hk1.symm.trans hstep
      exact Fin.zero_ne_one h01.symm
    rcases le_or_gt S₁.card 1 with hcard | hcard
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
      · rw [Finset.card_eq_zero] at hc0
        rw [hS₁_sum, hc0, Finset.sum_empty]
        norm_num
      · obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hc1
        rw [hS₁_sum, hk_eq, Finset.sum_singleton]
        have hx : I[k.1] ∈ Set.Icc (0 : ℝ) 1 := hI.mem_Icc (List.getElem_mem _)
        linarith [hx.2]
    · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hcard
      have h2sum : I[k₁.1] + I[k₂.1] ≤ binLoad I D 1 := by
        rw [hS₁_sum]
        have hpair : I[k₁.1] + I[k₂.1] = ∑ k ∈ ({k₁, k₂} : Finset (Fin I.length)), I[k.1] :=
          (Finset.sum_pair hne).symm
        rw [hpair]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hI.1 _ (List.getElem_mem _)
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hg₁ := hgt_S₁ k₁ hk₁
      have hg₂ := hgt_S₁ k₂ hk₂
      linarith

/-- Exact deterministic game value of two-bin online bin stretching is `4 / 3`. -/
theorem detGameValue_onlineBinStretching_two_eq_four_thirds :
    (onlineBinStretchingGame 2).detGameValue = 4 / 3 := by
  apply le_antisymm
  · refine ((onlineBinStretchingGame 2).detGameValue_le_detWorstCase twoBinFourThirdsAlg
      onlineBinStretchingGame_det_bddBelow).trans ?_
    refine (onlineBinStretchingGame 2).detWorstCase_le twoBinFourThirdsAlg
      ⟨[], ⟨fun _ h ↦ absurd h (List.not_mem_nil), ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by norm_num⟩⟩⟩
      twoBinFourThirdsAlg_competitive
  · refine (onlineBinStretchingGame 2).le_detGameValue ?_ fun A ↦ ?_
    · intro A
      refine ⟨2, ?_⟩
      rintro _ ⟨I, hI, rfl⟩
      simpa using stretchingPayoff_le_bins hI (A.run I)
    · obtain ⟨I, hI, hle⟩ := onlineBinStretching_two_lower_bound A
      exact ⟨I, hI.1, hle⟩

end Papers.arxiv_2405_19071

