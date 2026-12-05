module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Explicit Jump Decomposition of the σ-MultiQueue Transition Step

This helper module expresses the one-step transition PMF `multiQueueStepFrom n d i` explicitly
as the sum of `jumpWeight d i k m` over all valid landing pairs `(k, m)` (interval `k ≥ i` and
offset `m` inside interval `k`) producing `jumpState d i k m`. This closed form matches the
cylinder-measure ratios of the concrete `σ`-MultiQueue in `ConcreteModel.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-- The gap state reached from `d` when active ball `i` skips all dots in intervals
`i, …, k - 1`, overtakes to ball `k` (`i ≤ k`), skips `m` dots in interval `k`, and consumes the
`(m + 1)`-th dot. -/
def jumpState {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) : State n :=
  fun j =>
    if j.1 + 1 < i.1 then d j
    else if j.1 + 1 = i.1 then
      if i = k then d j + m
      else if hi : i.1 < n - 1 then d j + d ⟨i.1, hi⟩
      else d j
    else if hjk : j.1 + 1 < k.1 then d ⟨j.1 + 1, by omega⟩
    else if j.1 + 1 = k.1 then m
    else if j.1 = k.1 then d j - (m + 1)
    else d j

/-- Probability weight of jumping from active ball `i` across intervals `i, …, k - 1` and
stopping after skipping `m` dots in interval `k`. -/
def jumpWeight {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) : ℝ≥0∞ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1),
      (((j.1 : ℕ) : ℝ≥0∞) / ((j.1 + 1 : ℕ) : ℝ≥0∞)) ^ (d j)) *
    ((((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)) ^ m * (((k.1 + 1 : ℕ) : ℝ≥0∞))⁻¹)

/-- Validity predicate for a landing pair `(k, m)` from state `d` and active ball `i`:
`i ≤ k`, and if `k < n - 1` then `m < d k`. -/
def ValidJump {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) : Prop :=
  i.1 ≤ k.1 ∧ ∀ h : k.1 < n - 1, m < d ⟨k.1, h⟩

/-- Coordinate formula for `jumpState`. -/
theorem jumpState_apply {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) (j : Fin (n - 1)) :
    jumpState d i k m j =
      if j.1 + 1 < i.1 then d j
      else if j.1 + 1 = i.1 then
        if i = k then d j + m
        else if hi : i.1 < n - 1 then d j + d ⟨i.1, hi⟩
        else d j
      else if hjk : j.1 + 1 < k.1 then d ⟨j.1 + 1, by omega⟩
      else if j.1 + 1 = k.1 then m
      else if j.1 = k.1 then d j - (m + 1)
      else d j := by rfl

/-- Explicit product formula for `jumpWeight`. -/
theorem jumpWeight_eq {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) :
    jumpWeight d i k m =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1),
          (((j.1 : ℕ) : ℝ≥0∞) / ((j.1 + 1 : ℕ) : ℝ≥0∞)) ^ (d j)) *
        ((((k.1 : ℕ) : ℝ≥0∞) / ((k.1 + 1 : ℕ) : ℝ≥0∞)) ^ m * (((k.1 + 1 : ℕ) : ℝ≥0∞))⁻¹) := by
  rfl

/-- Characterization of `ValidJump`. -/
theorem validJump_iff {n : ℕ} (d : State n) (i k : Fin n) (m : ℕ) :
    ValidJump d i k m ↔ i.1 ≤ k.1 ∧ ∀ h : k.1 < n - 1, m < d ⟨k.1, h⟩ := by rfl

/-- Structural induction on `(d, i)` matching Rules 2.1 and 2.2. -/
private theorem jump_state_ball_ind {n : ℕ} (P : State n → Fin n → Prop)
    (hlast : ∀ d (i : Fin n), i.1 + 1 = n → P d i)
    (hzero : ∀ d (i : Fin n) (hi : i.1 + 1 < n), d ⟨i.1, by omega⟩ = 0 →
      P d ⟨i.1 + 1, hi⟩ → P d i)
    (hpos : ∀ d (i : Fin n) (hi : i.1 + 1 < n), 0 < d ⟨i.1, by omega⟩ →
      P (d - unitVec n i + prevUnitVec n i) i → P d i)
    (d : State n) (i : Fin n) : P d i := by
  have haux : ∀ rem (i : Fin n), n - 1 - i.1 = rem → ∀ d, P d i := by
    intro rem
    induction rem with
    | zero => intro i hi d; exact hlast d i (by omega)
    | succ rem ih =>
      intro i hi d
      have hilt : i.1 + 1 < n := by omega
      have hcoord : ∀ m (d : State n), d ⟨i.1, by omega⟩ = m → P d i := by
        intro m
        induction m with
        | zero =>
          intro d hd
          exact hzero d i hilt hd (ih ⟨i.1 + 1, hilt⟩ (by dsimp only; omega) d)
        | succ m ihm =>
          intro d hd
          refine hpos d i hilt (by omega) (ihm _ ?_)
          change d ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ +
            prevUnitVec n i ⟨i.1, by omega⟩ = m
          rw [hd, unitVec_self, prevUnitVec_apply_eq]
          omega
      exact hcoord (d ⟨i.1, by omega⟩) d rfl
  exact haux (n - 1 - i.1) i rfl d

/-- `multiQueueStepFrom n d i d'` equals the sum of `jumpWeight d i k m` over all valid
landing pairs `(k, m)` with `jumpState d i k m = d'`. -/
theorem multiQueueStepFrom_eq_sum_jumpWeight (n : ℕ) (d : State n) (i : Fin n)
    (d' : State n) :
    multiQueueStepFrom n d i d' =
      ∑ k : Fin n, ∑' m : ℕ,
        have := Classical.dec (ValidJump d i k m)
        if ValidJump d i k m ∧ jumpState d i k m = d' then
          jumpWeight d i k m
        else 0 := by
  classical
  induction d, i using jump_state_ball_ind with
  | hlast d i hi =>
    rw [multiQueueStepFrom_eq_map, transitionTraceFrom_last_eq_map n d i hi, PMF.map_comp,
      PMF.map_apply]
    rw [Finset.sum_eq_single i]
    · refine tsum_congr fun m => ?_
      have hval : ValidJump d i i m := ⟨le_rfl, fun h => by omega⟩
      have hjst : jumpState d i i m = d + m • prevUnitVec n i := by
        funext j
        unfold jumpState
        change _ = d j + m * prevUnitVec n i j
        by_cases hj1 : j.1 + 1 < i.1
        · have hne : j.1 + 1 ≠ i.1 := by omega
          simp [hj1, prevUnitVec_apply_ne n i j hne]
        · have hj2 : j.1 + 1 = i.1 := by omega
          have hi_pos : 0 < i.1 := by omega
          have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp only [hj2, lt_irrefl, ↓reduceIte]
          rw [hj_eq, prevUnitVec_apply_self n i hi_pos, mul_one]
      have hwt : jumpWeight d i i m = (geometricMeasure (lastBallParam n (by omega))).toPMF m := by
        unfold jumpWeight
        have hemp : Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < i.1) = ∅ := by
          ext j; simp
        rw [hemp, Finset.prod_empty, one_mul, Measure.toPMF_apply,
          geometricMeasure_singleton (lastBallParam_ne_zero n (by omega)) m]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (1 - (lastBallParam n (by omega) : ℝ)) = (i.1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
          rw [lastBallParam_coe]
          have hi_cast : ((i.1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hi
          rw [hi_cast]
          push_cast at hi_cast ⊢
          field_simp [hn_pos.ne']
          linarith
        have h2 : (lastBallParam n (by omega) : ℝ) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by
          rw [lastBallParam_coe, hi, one_div]
        rw [h1, h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp only [Function.comp_apply, hval, true_and, hjst, hwt]
      by_cases heq : d' = d + m • prevUnitVec n i
      · simp only [heq, ↓reduceIte]
      · simp only [heq, Ne.symm heq, ↓reduceIte]
    · intro k _ hk
      exact tsum_eq_zero_iff.mpr fun m => by
        have hnot : ¬ ValidJump d i k m := fun h =>
          hk (Fin.ext (by have := h.1; have := k.2; omega))
        simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | hzero d i hi hd ih =>
    have hstep : multiQueueStepFrom n d i d' = multiQueueStepFrom n d ⟨i.1 + 1, hi⟩ d' := by
      rw [multiQueueStepFrom_eq_map, multiQueueStepFrom_eq_map,
        transitionTraceFrom_zero n d i hi hd, PMF.map_comp]
      rfl
    rw [hstep, ih]
    refine Finset.sum_congr rfl fun k _ => tsum_congr fun m => ?_
    by_cases hvalid : ValidJump d ⟨i.1 + 1, hi⟩ k m
    · have hkgt : i.1 < k.1 := by have := hvalid.1; dsimp only at this; omega
      have hvalid' : ValidJump d i k m := ⟨by omega, hvalid.2⟩
      have hjst : jumpState d ⟨i.1 + 1, hi⟩ k m = jumpState d i k m := by
        funext j
        unfold jumpState
        have hi_lt : i.1 < n - 1 := by omega
        by_cases hj1 : j.1 + 1 < i.1
        · have : j.1 + 1 < i.1 + 1 := by omega
          simp [hj1, this]
        · by_cases hj2 : j.1 + 1 = i.1
          · have hne : i ≠ k := fun h => by subst h; exact lt_irrefl _ hkgt
            simp only [hj2, lt_irrefl, Nat.lt_succ_self, hne, hi_lt, ↓reduceIte, ↓reduceDIte, hd,
              add_zero]
          · by_cases hj3 : j.1 = i.1
            · have hj_eq : j = ⟨i.1, hi_lt⟩ := Fin.ext hj3
              rw [hj_eq]
              dsimp only
              by_cases hk1 : i.1 + 1 = k.1
              · have hkeq : (⟨i.1 + 1, hi⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
                have hjk1 : ¬ i.1 + 1 < k.1 := by omega
                have hni1 : ¬ i.1 + 1 < i.1 := by omega
                have hni2 : i.1 + 1 ≠ i.1 := by omega
                simp only [lt_irrefl, hkeq, hni1, hni2, hjk1, ↓reduceIte, ↓reduceDIte, hd,
                  zero_add]
                simp only [hk1, ↓reduceIte]
              · have hkne : (⟨i.1 + 1, hi⟩ : Fin n) ≠ k := fun h =>
                  hk1 (congrArg Fin.val h)
                have hjk1 : i.1 + 1 < k.1 := by omega
                have hi1_lt : i.1 + 1 < n - 1 := by omega
                have hni1 : ¬ i.1 + 1 < i.1 := by omega
                have hni2 : i.1 + 1 ≠ i.1 := by omega
                simp only [lt_irrefl, hkne, hi1_lt, hni1, hni2, hjk1, ↓reduceIte, ↓reduceDIte, hd,
                  zero_add]
            · have hlt1 : ¬ j.1 + 1 < i.1 + 1 := by omega
              have heq1 : j.1 + 1 ≠ i.1 + 1 := by omega
              simp only [hj1, hj2, hlt1, heq1, ↓reduceIte]
      have hwt : jumpWeight d ⟨i.1 + 1, hi⟩ k m = jumpWeight d i k m := by
        unfold jumpWeight
        congr 1
        let idx : Fin (n - 1) := ⟨i.1, by omega⟩
        have hfilt :
            Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1) =
              insert idx
                (Finset.univ.filter (fun j : Fin (n - 1) => i.1 + 1 ≤ j.1 ∧ j.1 < k.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnotmem : idx ∉ Finset.univ.filter
            (fun j : Fin (n - 1) => i.1 + 1 ≤ j.1 ∧ j.1 < k.1) := by
          simp [idx]
        rw [hfilt, Finset.prod_insert hnotmem, show d idx = 0 from hd, pow_zero, one_mul]
      simp [hvalid, hvalid', hjst, hwt]
    · have hvalid' : ¬ ValidJump d i k m := by
        intro hv
        apply hvalid
        refine ⟨?_, hv.2⟩
        have hki : i.1 ≤ k.1 := hv.1
        by_cases heq : k.1 = i.1
        · have hlt : m < d ⟨k.1, by omega⟩ := hv.2 (by omega)
          have : d ⟨k.1, by omega⟩ = 0 := by convert hd using 2; exact Fin.ext heq
          omega
        · dsimp only; omega
      simp [hvalid, hvalid']
  | hpos d i hi hd ih =>
    let d1 : State n := d - unitVec n i + prevUnitVec n i
    have hstep :
        multiQueueStepFrom n d i d' =
          (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ * (if d' = d - unitVec n i then 1 else 0) +
            (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) * multiQueueStepFrom n d1 i d' := by
      rw [multiQueueStepFrom_eq_map, transitionTraceFrom_pos n d i hi hd, PMF.map_bind,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        bernoulli_stopProb_true, bernoulli_stopProb_false]
      simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_map, PMF.pure_apply, PMF.map_comp]
      congr 1
      · by_cases hdeq : d' = d - unitVec n i <;> simp [hdeq]
      · rw [multiQueueStepFrom_eq_map]; rfl
    rw [hstep, ih, Finset.mul_sum]
    have hterm_i :
        (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ * (if d' = d - unitVec n i then 1 else 0) +
          (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) *
            ∑' m : ℕ, (if ValidJump d1 i i m ∧ jumpState d1 i i m = d' then
              jumpWeight d1 i i m else 0) =
          ∑' m : ℕ,
            if ValidJump d i i m ∧ jumpState d i i m = d' then jumpWeight d i i m else 0 := by
      rw [← ENNReal.tsum_mul_left]
      have hsplit0 : ∀ g : ℕ → ℝ≥0∞, ∑' m : ℕ, g m = g 0 + ∑' m : ℕ, g (m + 1) := fun g => by
        rw [tsum_eq_add_tsum_ite (0 : ℕ)]
        congr 1
        let e : ℕ ≃ ({x : ℕ | x ≠ 0} : Set ℕ) :=
          { toFun := fun m => ⟨m + 1, Nat.succ_ne_zero m⟩
            invFun := fun x => x.1 - 1
            left_inv := fun m => Nat.add_sub_cancel m 1
            right_inv := fun x => Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero x.2)) }
        rw [← tsum_subtype_eq_of_support_subset (s := {x : ℕ | x ≠ 0}) (fun m hm => by
            intro h0; exact hm (by simp [h0])), ← e.tsum_eq]
        exact tsum_congr fun m => by simp [e]
      conv_rhs => rw [hsplit0]
      congr 1
      · have hv0 : ValidJump d i i 0 := ⟨le_rfl, fun _ => hd⟩
        have hj0 : jumpState d i i 0 = d - unitVec n i := by
          funext j
          unfold jumpState
          change _ = d j - unitVec n i j
          by_cases hj1 : j.1 + 1 < i.1
          · simp [hj1, unitVec_ne n i j (by omega)]
          · by_cases hj2 : j.1 + 1 = i.1
            · simp [hj2, unitVec_ne n i j (by omega)]
            · by_cases hj3 : j.1 = i.1
              · have hj_eq : j = ⟨i.1, by omega⟩ := Fin.ext hj3
                simp [hj_eq, unitVec_self]
              · simp [hj1, hj2, hj3, unitVec_ne n i j hj3]
        have hw0 : jumpWeight d i i 0 = (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
          unfold jumpWeight
          have hemp : Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < i.1) = ∅ := by
            ext j; simp
          simp [hemp]
        simp only [hv0, true_and, hj0, hw0]
        by_cases hdeq : d' = d - unitVec n i
        · simp [hdeq]
        · simp [hdeq, Ne.symm hdeq]
      · refine tsum_congr fun m => ?_
        have hd1_i : d1 ⟨i.1, by omega⟩ = d ⟨i.1, by omega⟩ - 1 := by
          change d ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ +
            prevUnitVec n i ⟨i.1, by omega⟩ = _
          rw [unitVec_self, prevUnitVec_apply_eq, add_zero]
        have hv_iff : ValidJump d1 i i m ↔ ValidJump d i i (m + 1) := by
          unfold ValidJump
          simp only [le_refl, true_and]
          constructor <;> intro h hlt
          · have := h hlt; rw [hd1_i] at this; omega
          · have := h hlt; rw [hd1_i]; omega
        have hj_eq : jumpState d1 i i m = jumpState d i i (m + 1) := by
          funext j
          unfold jumpState
          by_cases hj1 : j.1 + 1 < i.1
          · have hne1 : j.1 ≠ i.1 := by omega
            have hne2 : j.1 + 1 ≠ i.1 := by omega
            have hd1_j : d1 j = d j := by
              change d j - unitVec n i j + prevUnitVec n i j = d j
              rw [unitVec_ne n i j hne1, prevUnitVec_apply_ne n i j hne2]; simp
            simp [hj1, hd1_j]
          · by_cases hj2 : j.1 + 1 = i.1
            · have hi_pos : 0 < i.1 := by omega
              have hj_fin : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hd1_j : d1 j = d j + 1 := by
                change d j - unitVec n i j + prevUnitVec n i j = d j + 1
                rw [unitVec_ne n i j (by omega), hj_fin, prevUnitVec_apply_self n i hi_pos,
                  Nat.sub_zero]
              simp only [hj2, lt_irrefl, ↓reduceIte, hd1_j]
              omega
            · by_cases hj3 : j.1 = i.1
              · have hj_fin : j = ⟨i.1, by omega⟩ := Fin.ext hj3
                rw [hj_fin]
                dsimp only
                have ha : ¬ i.1 + 1 < i.1 := by omega
                have hb : i.1 + 1 ≠ i.1 := by omega
                simp only [ha, hb, ↓reduceDIte, ↓reduceIte, hd1_i]
                omega
              · have hd1_j : d1 j = d j := by
                  change d j - unitVec n i j + prevUnitVec n i j = d j
                  rw [unitVec_ne n i j hj3, prevUnitVec_apply_ne n i j hj2]; simp
                simp [hj1, hj2, hj3, hd1_j]
        have hw_eq :
            (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) * jumpWeight d1 i i m =
              jumpWeight d i i (m + 1) := by
          unfold jumpWeight
          have hemp : Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < i.1) = ∅ := by
            ext j; simp
          simp only [hemp, Finset.prod_empty, one_mul, pow_succ', mul_assoc]
        by_cases hv : ValidJump d1 i i m
        · have hv' : ValidJump d i i (m + 1) := hv_iff.mp hv
          by_cases hjeq : jumpState d1 i i m = d'
          · simp only [hv, hv', hjeq, hj_eq.symm.trans hjeq, and_self, ↓reduceIte, hw_eq]
          · have hjeq' : jumpState d i i (m + 1) ≠ d' := by rwa [← hj_eq]
            simp [hv, hv', hjeq, hjeq']
        · have hv' : ¬ ValidJump d i i (m + 1) := fun h => hv (hv_iff.mpr h)
          simp [hv, hv']
    have hterm_other : ∀ k : Fin n, k ≠ i →
        (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) *
          (∑' m : ℕ, if ValidJump d1 i k m ∧ jumpState d1 i k m = d' then
            jumpWeight d1 i k m else 0) =
          ∑' m : ℕ,
            if ValidJump d i k m ∧ jumpState d i k m = d' then jumpWeight d i k m else 0 := by
      intro k hk
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hki : i.1 < k.1
      · have hd1_i : d1 ⟨i.1, by omega⟩ = d ⟨i.1, by omega⟩ - 1 := by
          change d ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ +
            prevUnitVec n i ⟨i.1, by omega⟩ = _
          rw [unitVec_self, prevUnitVec_apply_eq, add_zero]
        have hd1_k : ∀ h : k.1 < n - 1, d1 ⟨k.1, h⟩ = d ⟨k.1, h⟩ := by
          intro h
          change d ⟨k.1, h⟩ - unitVec n i ⟨k.1, h⟩ + prevUnitVec n i ⟨k.1, h⟩ = d ⟨k.1, h⟩
          rw [unitVec_ne n i ⟨k.1, h⟩ (by dsimp only; omega),
            prevUnitVec_apply_ne n i ⟨k.1, h⟩ (by dsimp only; omega)]
          simp
        have hv_iff : ValidJump d1 i k m ↔ ValidJump d i k m := by
          unfold ValidJump
          simp [hd1_k]
        have hj_eq : jumpState d1 i k m = jumpState d i k m := by
          funext j
          unfold jumpState
          have hne_ik : i ≠ k := hk.symm
          have hi_lt : i.1 < n - 1 := by omega
          by_cases hj1 : j.1 + 1 < i.1
          · have hd1_j : d1 j = d j := by
              change d j - unitVec n i j + prevUnitVec n i j = d j
              rw [unitVec_ne n i j (by omega), prevUnitVec_apply_ne n i j (by omega)]; simp
            simp [hj1, hd1_j]
          · by_cases hj2 : j.1 + 1 = i.1
            · have hi_pos : 0 < i.1 := by omega
              have hj_fin : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hd1_j : d1 j = d j + 1 := by
                change d j - unitVec n i j + prevUnitVec n i j = d j + 1
                rw [unitVec_ne n i j (by omega), hj_fin, prevUnitVec_apply_self n i hi_pos,
                  Nat.sub_zero]
              simp only [hj2, lt_irrefl, hne_ik, hi_lt, ↓reduceDIte, ↓reduceIte, hd1_j, hd1_i]
              omega
            · by_cases hj3 : j.1 + 1 < k.1
              · have hd1_succ : d1 ⟨j.1 + 1, by omega⟩ = d ⟨j.1 + 1, by omega⟩ := by
                  change d ⟨j.1 + 1, by omega⟩ - unitVec n i ⟨j.1 + 1, by omega⟩ +
                    prevUnitVec n i ⟨j.1 + 1, by omega⟩ = _
                  rw [unitVec_ne n i ⟨j.1 + 1, by omega⟩ (by dsimp only; omega),
                    prevUnitVec_apply_ne n i ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)]
                  simp
                simp [hj1, hj2, hj3, hd1_succ]
              · by_cases hj4 : j.1 + 1 = k.1
                · simp only [hj1, hj2, hj3, ↓reduceDIte, ↓reduceIte]
                  simp only [hj4, ↓reduceIte]
                · have hd1_j : d1 j = d j := by
                    change d j - unitVec n i j + prevUnitVec n i j = d j
                    rw [unitVec_ne n i j (by omega), prevUnitVec_apply_ne n i j (by omega)]; simp
                  simp [hj1, hj2, hj3, hj4, hd1_j]
        have hw_eq :
            (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) * jumpWeight d1 i k m =
              jumpWeight d i k m := by
          unfold jumpWeight
          rw [← mul_assoc]
          congr 1
          let idx : Fin (n - 1) := ⟨i.1, by omega⟩
          have hmem : idx ∈ Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1) := by
            simp [idx, hki]
          rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
          have hrest :
              ∏ x ∈ (Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1)).erase idx,
                  (((x.1 : ℕ) : ℝ≥0∞) / ((x.1 + 1 : ℕ) : ℝ≥0∞)) ^ (d1 x) =
                ∏ x ∈ (Finset.univ.filter (fun j : Fin (n - 1) => i.1 ≤ j.1 ∧ j.1 < k.1)).erase idx,
                  (((x.1 : ℕ) : ℝ≥0∞) / ((x.1 + 1 : ℕ) : ℝ≥0∞)) ^ (d x) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hx_ne : x.1 ≠ i.1 := fun h =>
              (Finset.mem_erase.mp hx).1 (Fin.ext h)
            have hx_ge : i.1 ≤ x.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2.1
            have hd1_x : d1 x = d x := by
              change d x - unitVec n i x + prevUnitVec n i x = d x
              rw [unitVec_ne n i x hx_ne, prevUnitVec_apply_ne n i x (by omega)]; simp
            rw [hd1_x]
          rw [hrest, ← mul_assoc, hd1_i, ← pow_succ', Nat.sub_add_cancel hd]
        by_cases hv : ValidJump d1 i k m
        · have hv' : ValidJump d i k m := hv_iff.mp hv
          by_cases hjeq : jumpState d1 i k m = d'
          · simp only [hv, hv', hjeq, hj_eq.symm.trans hjeq, and_self, ↓reduceIte, hw_eq]
          · have hjeq' : jumpState d i k m ≠ d' := by rwa [← hj_eq]
            simp [hv, hv', hjeq, hjeq']
        · have hv' : ¬ ValidJump d i k m := fun h => hv (hv_iff.mpr h)
          simp [hv, hv']
      · have hnot1 : ¬ ValidJump d1 i k m := fun h => by
          have := h.1
          have hne : k.1 ≠ i.1 := fun heq => hk (Fin.ext heq)
          omega
        have hnot2 : ¬ ValidJump d i k m := fun h => by
          have := h.1
          have hne : k.1 ≠ i.1 := fun heq => hk (Fin.ext heq)
          omega
        simp [hnot1, hnot2]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← add_assoc, hterm_i]
    congr 1
    refine Finset.sum_congr rfl fun k hk => hterm_other k (Finset.mem_erase.mp hk).1

end Papers.arxiv_2410_08714
