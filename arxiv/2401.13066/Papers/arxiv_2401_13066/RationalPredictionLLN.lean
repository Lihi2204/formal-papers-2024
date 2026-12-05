module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Predictors

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic
import Papers.arxiv_2401_13066.SchnorrRandomness

/-!
# Section 4 (Part II): Law of Large Numbers for Rational-Computable Predictors

Formalizes **Theorem 11** (`weaklyOptimal_condProb_frequency_bounds`,
`weaklyOptimal_condProb_frequency_bounds_from_one`) and its joint-hypothesis non-vacuity witness
(`weaklyOptimal_condProb_frequency_bounds_nonvacuity`) of Lenhart K. Schubert,
*Predictability and Randomness* (`arXiv:2401.13066v1`), Section 4:

For any rational-computable sequential distribution `p` weakly optimal for `z : ℕ → Bool`, any
rational interval `[r, s] ⊆ (1 / 2, 1)`, and any growth function `g` witnessing
`0 < liminf (condProbIntervalCount p z r s (n + 1) / g n)`, the proportion of confirmed
predictions in `[r, s]` satisfies `r ≤ liminf ...` and `limsup ... ≤ s`.

## Source correspondence

- `main.tex`: Theorem 11 (`main.tex:1499-1565`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

private lemma log_div_gt_of_lt {a b : ℝ} (ha : 0 < a) (hb : a + b > 0) (hbne : b ≠ 0) :
    Real.log (a + b) - Real.log a > b / (a + b) := by
  have h1 : Real.log (a / (a + b)) < a / (a + b) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos ha hb) (by
      intro h; have h2 : a = a + b := (div_eq_one_iff_eq hb.ne').mp h; exact hbne (by linarith))
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : a / (a + b) - 1 = -(b / (a + b)) := by field_simp; ring
  linarith

private lemma logb2_sub_eq_log_div_log_two {x y : ℝ} :
    Real.logb 2 x - Real.logb 2 y = (Real.log x - Real.log y) / Real.log 2 := by
  simp only [Real.logb, sub_div]

private lemma wordRedundancyEReal_eq_coe_of_pos_lln {p : List Bool → ℝ} {x : List Bool}
    (hx : 0 < p x) :
    wordRedundancyEReal p x = (((x.length : ℝ) + Real.logb 2 (p x)) : EReal) := by
  rw [wordRedundancyEReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]

private lemma condProb1_complement_add {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    (x : List Bool) (w : Bool) (hpx : p x ≠ 0) :
    condProb1 p x [w] + condProb1 p x [!w] = 1 := by
  simp only [condProb1_apply]
  rw [← add_div, div_eq_one_iff_eq hpx]
  cases w
  · simpa using hp.children_sum_eq x
  · simp only [Bool.not_true]; linarith [hp.children_sum_eq x]

private lemma condProb1_nonneg {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) (w : Bool) :
    0 ≤ condProb1 p x [w] := by
  rw [condProb1_apply]
  exact div_nonneg (hp.nonneg _) (hp.nonneg _)

private lemma condProb1_le_one {p : List Bool → ℝ} (hp : IsPredictor p) (x : List Bool) (w : Bool) :
    condProb1 p x [w] ≤ 1 := by
  rw [condProb1_apply]
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hpos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    exact (div_le_one hpos).mpr (hp.append_singleton_le x w)

/-- Rational one-step multiplier for Theorem 11 (`main.tex:1527-1531`):
adjusts conditional probability `q(xu)/q(x)` by `+δ` when `q(xu)/q(x) ∈ [r, s]`,
by `-δ` when `q(xu⁻)/q(x) ∈ [r, s]`, and leaves it unchanged otherwise (with `0 / 0 = 0`). -/
private def perturbedStepRat (q : List Bool → ℚ) (r s δ : ℚ) (x : List Bool) (w : Bool) : ℚ :=
  if q x = 0 then (if w then 1 else 0)
  else
    let c := q (x ++ [w]) / q x
    let c' := q (x ++ [!w]) / q x
    if r ≤ c ∧ c ≤ s then c + δ
    else if r ≤ c' ∧ c' ≤ s then c' + (1 - 2 * c') - δ
    else c

private def perturbedDistRat (q : List Bool → ℚ) (r s δ : ℚ) (x : List Bool) : ℚ :=
  if h : x = [] then 1
  else
    have : x.dropLast.length < x.length := by
      rw [List.length_dropLast]
      exact Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos
    perturbedDistRat q r s δ x.dropLast *
      perturbedStepRat q r s δ x.dropLast (x.getLast h)
termination_by x.length

private lemma perturbedDistRat_nil (q : List Bool → ℚ) (r s δ : ℚ) :
    perturbedDistRat q r s δ [] = 1 := by
  rw [perturbedDistRat]; simp

private lemma perturbedDistRat_append (q : List Bool → ℚ) (r s δ : ℚ) (x : List Bool) (w : Bool) :
    perturbedDistRat q r s δ (x ++ [w]) =
      perturbedDistRat q r s δ x * perturbedStepRat q r s δ x w := by
  conv_lhs => rw [perturbedDistRat]
  simp

private def perturbedDistStepAux (q : List Bool → ℚ) (r s δ : ℚ) (x : List Bool)
    (k : ℕ) (acc : ℚ) : ℚ :=
  acc * perturbedStepRat q r s δ (x.take k) (x.getD k false)

private lemma perturbedDistRat_eq_rec (q : List Bool → ℚ) (r s δ : ℚ) (x : List Bool) :
    perturbedDistRat q r s δ x =
      @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun k acc ↦ perturbedDistStepAux q r s δ x k acc) x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [perturbedDistRat_nil]
  | append_singleton x b ih =>
    have hrec : ∀ k ≤ x.length,
        @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ perturbedDistStepAux q r s δ (x ++ [b]) j acc) k =
          @Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ perturbedDistStepAux q r s δ x j acc) k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hk
        have hj : j < x.length := hk
        have htake : (x ++ [b]).take j = x.take j := List.take_append_of_le_length hj.le
        have hget : (x ++ [b]).getD j false = x.getD j false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        change perturbedDistStepAux q r s δ (x ++ [b]) j
            (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ)
              (fun j acc ↦ perturbedDistStepAux q r s δ (x ++ [b]) j acc) j) =
          perturbedDistStepAux q r s δ x j
            (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ) (fun j acc ↦ perturbedDistStepAux q r s δ x j acc) j)
        rw [ihj hj.le]
        simp only [perturbedDistStepAux, htake, hget]
    rw [List.length_append, List.length_singleton]
    change perturbedDistRat q r s δ (x ++ [b]) =
      perturbedDistStepAux q r s δ (x ++ [b]) x.length
        (@Nat.rec (fun _ ↦ ℚ) (1 : ℚ)
          (fun j acc ↦ perturbedDistStepAux q r s δ (x ++ [b]) j acc) x.length)
    rw [hrec x.length le_rfl, ← ih]
    simp only [perturbedDistStepAux, List.take_append_of_le_length le_rfl, List.take_length]
    have hget : (x ++ [b]).getD x.length false = b := by simp [List.getD_eq_getElem?_getD]
    rw [hget, perturbedDistRat_append]

private def ratInIcc (r s c : ℚ) : Bool := decide (r ≤ c) && decide (c ≤ s)

private lemma computable_ratInIcc (r s : ℚ) : Computable (ratInIcc r s) := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  have hf1 : Computable (fun c : ℚ ↦ f (r, c)) :=
    hf.comp ((Computable.const r).pair Computable.id)
  have hf2 : Computable (fun c : ℚ ↦ f (c, s)) :=
    hf.comp (Computable.id.pair (Computable.const s))
  refine (Primrec.and.to_comp.comp hf1 hf2).of_eq fun c ↦ ?_
  have h1 : f (r, c) = decide (r ≤ c) :=
    Bool.eq_iff_iff.mpr (by simpa using (congr_fun hfeq (r, c)).symm)
  have h2 : f (c, s) = decide (c ≤ s) :=
    Bool.eq_iff_iff.mpr (by simpa using (congr_fun hfeq (c, s)).symm)
  simp [ratInIcc, h1, h2]

private def ratFlipShift (δ c' : ℚ) : ℚ := c' + (1 - 2 * c') - δ

private lemma computable_ratFlipShift (δ : ℚ) : Computable (ratFlipShift δ) :=
  Computability.computable_rat_sub.comp
    (Computability.computable_rat_add.comp Computable.id
      (Computability.computable_rat_sub.comp (Computable.const 1)
        (Computability.computable_rat_mul.comp (Computable.const 2) Computable.id)))
    (Computable.const δ)

private def perturbedRatBody (r s δ c c' : ℚ) : ℚ :=
  if ratInIcc r s c then c + δ
  else if ratInIcc r s c' then ratFlipShift δ c'
  else c

private lemma computable_perturbedRatBody (r s δ : ℚ) :
    Computable₂ (perturbedRatBody r s δ) :=
  Computable₂.mk <| (Computable.cond ((computable_ratInIcc r s).comp Computable.fst)
    (Computability.computable_rat_add.comp Computable.fst (Computable.const δ))
    (Computable.cond ((computable_ratInIcc r s).comp Computable.snd)
      ((computable_ratFlipShift δ).comp Computable.snd) Computable.fst)).of_eq fun p ↦ by
    simp only [perturbedRatBody, Bool.cond_eq_ite]

private def perturbedRatCombine (r s δ : ℚ) (w : Bool) (qx c c' : ℚ) : ℚ :=
  if qx = 0 then (if w then 1 else 0)
  else perturbedRatBody r s δ c c'

private lemma computable_perturbedRatCombine (r s δ : ℚ) :
    Computable (fun arg : (Bool × ℚ) × (ℚ × ℚ) ↦
      perturbedRatCombine r s δ arg.1.1 arg.1.2 arg.2.1 arg.2.2) := by
  have hqx0 : Computable (fun arg : (Bool × ℚ) × (ℚ × ℚ) ↦ decide (arg.1.2 = 0)) :=
    Primrec.eq.decide.to_comp.to₂.comp (Computable.snd.comp Computable.fst)
      (Computable.const (0 : ℚ))
  have hzero : Computable (fun arg : (Bool × ℚ) × (ℚ × ℚ) ↦ if arg.1.1 then (1 : ℚ) else 0) :=
    (Computable.cond (Computable.fst.comp Computable.fst) (Computable.const (1 : ℚ))
      (Computable.const (0 : ℚ))).of_eq fun _ ↦ by simp only [Bool.cond_eq_ite]
  have hbody : Computable (fun arg : (Bool × ℚ) × (ℚ × ℚ) ↦
      perturbedRatBody r s δ arg.2.1 arg.2.2) :=
    (computable_perturbedRatBody r s δ).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  exact (Computable.cond hqx0 hzero hbody).of_eq fun _ ↦ by
    simp only [perturbedRatCombine, Bool.cond_decide]

private lemma computable_perturbedStepRat {q : List Bool → ℚ} (hq : Computable q) (r s δ : ℚ) :
    Computable₂ (perturbedStepRat q r s δ) := by
  let Q := List Bool × Bool
  have hqx : Computable (fun p : Q ↦ q p.1) := hq.comp Computable.fst
  have hqw : Computable (fun p : Q ↦ q (p.1 ++ [p.2])) :=
    hq.comp (Primrec.list_append.to_comp.comp Computable.fst
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const ([] : List Bool))))
  have hqnw : Computable (fun p : Q ↦ q (p.1 ++ [!p.2])) :=
    hq.comp (Primrec.list_append.to_comp.comp Computable.fst
      (Primrec.list_cons.to_comp.comp (Primrec.not.to_comp.comp Computable.snd)
        (Computable.const ([] : List Bool))))
  have hc : Computable (fun p : Q ↦ q (p.1 ++ [p.2]) / q p.1) :=
    Computability.computable_rat_div.comp hqw hqx
  have hc' : Computable (fun p : Q ↦ q (p.1 ++ [!p.2]) / q p.1) :=
    Computability.computable_rat_div.comp hqnw hqx
  exact Computable₂.mk <|
    ((computable_perturbedRatCombine r s δ).comp
      ((Computable.snd.pair hqx).pair (hc.pair hc'))).of_eq fun p ↦ by
      simp only [perturbedRatCombine, perturbedRatBody, ratInIcc, ratFlipShift, perturbedStepRat,
        Bool.and_eq_true, decide_eq_true_eq]

private lemma computable_perturbedDistRat {q : List Bool → ℚ} (hq : Computable q) (r s δ : ℚ) :
    Computable (perturbedDistRat q r s δ) := by
  have hstep : Computable (fun arg : List Bool × (ℕ × ℚ) ↦
      perturbedDistStepAux q r s δ arg.1 arg.2.1 arg.2.2) := by
    have hpre : Computable (fun arg : List Bool × (ℕ × ℚ) ↦ arg.1.take arg.2.1) :=
      Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd) Computable.fst
    have hget : Computable (fun arg : List Bool × (ℕ × ℚ) ↦ arg.1.getD arg.2.1 false) :=
      (Primrec.option_getD.to_comp.comp
        (Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.const false)).of_eq fun arg ↦ by simp [List.getD_eq_getElem?_getD]
    exact (Computability.computable_rat_mul.comp (Computable.snd.comp Computable.snd)
      ((computable_perturbedStepRat hq r s δ).comp hpre hget)).of_eq fun _ ↦ rfl
  exact (Computable.nat_rec (Primrec.list_length.to_comp.comp Computable.id)
    (Computable.const (1 : ℚ)) hstep.to₂).of_eq fun x ↦
    (perturbedDistRat_eq_rec q r s δ x).symm

private lemma perturbedStepRat_sum_eq_one {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {q : List Bool → ℚ} (hq : ∀ x, p x = (q x : ℝ))
    {r s δ : ℚ} (hr : (1 / 2 : ℚ) < r) (_hrs : r ≤ s) (hs : s < 1)
    (hδ_upper : δ ≤ 1 - s) (hδ_lower : -(r - 1 / 2) ≤ δ)
    (x : List Bool) :
    perturbedStepRat q r s δ x false + perturbedStepRat q r s δ x true = 1 ∧
      0 ≤ perturbedStepRat q r s δ x false ∧
      0 ≤ perturbedStepRat q r s δ x true := by
  have hqnn : ∀ y, 0 ≤ q y := fun y ↦ Rat.cast_nonneg (K := ℝ).mp (hq y ▸ hp.isPredictor.nonneg y)
  have hqsum : q (x ++ [false]) + q (x ++ [true]) = q x := by
    refine (Rat.cast_injective (α := ℝ)) ?_
    push_cast; simp only [← hq]; exact hp.children_sum_eq x
  by_cases hqx : q x = 0
  · simp [perturbedStepRat, hqx]
  · set c₀ := q (x ++ [false]) / q x
    set c₁ := q (x ++ [true]) / q x
    have hqxpos : 0 < q x := lt_of_le_of_ne (hqnn x) (Ne.symm hqx)
    have hc_sum : c₀ + c₁ = 1 := by
      dsimp only [c₀, c₁]; rw [← add_div, hqsum, div_self hqx]
    have hc₀_nn : 0 ≤ c₀ := div_nonneg (hqnn _) hqxpos.le
    have hc₁_nn : 0 ≤ c₁ := div_nonneg (hqnn _) hqxpos.le
    have hnot_both : ¬ ((r ≤ c₀ ∧ c₀ ≤ s) ∧ (r ≤ c₁ ∧ c₁ ≤ s)) := fun ⟨⟨h0, _⟩, ⟨h1, _⟩⟩ ↦ by
      linarith
    have hstep0 : perturbedStepRat q r s δ x false =
        if r ≤ c₀ ∧ c₀ ≤ s then c₀ + δ
        else if r ≤ c₁ ∧ c₁ ≤ s then c₀ - δ
        else c₀ := by
      simp only [perturbedStepRat, ite_eq_right_iff.mpr (fun h ↦ absurd h hqx), Bool.not_false]
      have hsub : c₁ + (1 - 2 * c₁) - δ = c₀ - δ := by linarith
      rw [hsub]
    have hstep1 : perturbedStepRat q r s δ x true =
        if r ≤ c₁ ∧ c₁ ≤ s then c₁ + δ
        else if r ≤ c₀ ∧ c₀ ≤ s then c₁ - δ
        else c₁ := by
      simp only [perturbedStepRat, ite_eq_right_iff.mpr (fun h ↦ absurd h hqx), Bool.not_true]
      have hsub : c₀ + (1 - 2 * c₀) - δ = c₁ - δ := by linarith
      rw [hsub]
    rw [hstep0, hstep1]
    by_cases hc₀ : r ≤ c₀ ∧ c₀ ≤ s
    · have hc₁ : ¬ (r ≤ c₁ ∧ c₁ ≤ s) := fun h1 ↦ hnot_both ⟨hc₀, h1⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc₀ h), ite_eq_right_iff.mpr (fun h ↦ absurd h hc₁),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc₀ h)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · by_cases hc₁ : r ≤ c₁ ∧ c₁ ≤ s
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc₁ h)]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc₁),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc₁),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc₀)]
        exact ⟨hc_sum, hc₀_nn, hc₁_nn⟩

private lemma isRecursiveSeqDist_perturbed {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {q : List Bool → ℚ} (hq_comp : Computable q) (hq : ∀ x, p x = (q x : ℝ))
    {r s δ : ℚ} (hr : (1 / 2 : ℚ) < r) (hrs : r ≤ s) (hs : s < 1)
    (hδ_upper : δ ≤ 1 - s) (hδ_lower : -(r - 1 / 2) ≤ δ) :
    IsRecursiveSeqDist (fun x ↦ (perturbedDistRat q r s δ x : ℝ)) := by
  have hstep_ok := fun x ↦ perturbedStepRat_sum_eq_one hp hq hr hrs hs hδ_upper hδ_lower x
  have hnonneg : ∀ x : List Bool, 0 ≤ perturbedDistRat q r s δ x := fun x ↦ by
    induction x using List.reverseRecOn with
    | nil => simp [perturbedDistRat_nil]
    | append_singleton x w ih =>
      rw [perturbedDistRat_append]
      cases w
      · exact mul_nonneg ih (hstep_ok x).2.1
      · exact mul_nonneg ih (hstep_ok x).2.2
  have hadd : ∀ x : List Bool,
      perturbedDistRat q r s δ (x ++ [false]) + perturbedDistRat q r s δ (x ++ [true]) =
        perturbedDistRat q r s δ x := fun x ↦ by
    rw [perturbedDistRat_append, perturbedDistRat_append, ← mul_add, (hstep_ok x).1, mul_one]
  have hle1 : ∀ x : List Bool, perturbedDistRat q r s δ x ≤ 1 := fun x ↦ by
    induction x using List.reverseRecOn with
    | nil => simp [perturbedDistRat_nil]
    | append_singleton x w ih =>
      have hw : perturbedStepRat q r s δ x w ≤ 1 := by
        have h1 := (hstep_ok x).1
        have h0 := (hstep_ok x).2.1
        have h2 := (hstep_ok x).2.2
        cases w <;> linarith
      have hwnn : 0 ≤ perturbedStepRat q r s δ x w := by
        cases w
        · exact (hstep_ok x).2.1
        · exact (hstep_ok x).2.2
      rw [perturbedDistRat_append]
      exact (mul_le_of_le_one_right (hnonneg x) hw).trans ih
  refine isRecursiveSeqDist_iff.mpr ⟨isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
    ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨Rat.cast_nonneg.mpr (hnonneg x), by
      exact_mod_cast hle1 x⟩, fun x ↦ by exact_mod_cast (hadd x).le⟩,
      fun x ↦ by exact_mod_cast hadd x⟩, by simp [perturbedDistRat_nil]⟩,
    isRecursiveRealFn_iff.mpr ⟨fun x _ ↦ perturbedDistRat q r s δ x,
      ((computable_perturbedDistRat hq_comp r s δ).comp Computable.fst).to₂,
      fun x ℓ ↦ by simp⟩⟩

private lemma weaklyOptimal_prefix_pos {p : List Bool → ℝ} {z : ℕ → Bool}
    (hopt : IsWeaklyOptimalFor p z) (n : ℕ) :
    0 < p (Computability.prefixWord z n) := by
  by_contra hnp
  have hp0 : p (Computability.prefixWord z n) ≤ 0 := not_lt.mp hnp
  have hg_id : IsGrowthFunction (fun k : ℕ ↦ k) :=
    isGrowthFunction_iff.mpr ⟨Computable.id, monotone_id, fun B ↦ ⟨B, le_rfl⟩⟩
  have hunif : IsRecursiveSeqDist uniformDistribution := by
    refine isRecursiveSeqDist_iff.mpr ⟨isSeqDistribution_uniformDistribution,
      isRecursiveRealFn_iff.mpr ⟨fun x _ ↦ (2 : ℚ)⁻¹ ^ x.length,
        Computable₂.mk (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
          (Primrec.list_length.to_comp.comp Computable.fst)),
        fun x ℓ ↦ ?_⟩⟩
    simp [uniformDistribution_apply]
  have hle := (isWeaklyOptimalFor_iff.mp hopt).2 uniformDistribution (fun k : ℕ ↦ k) hunif hg_id
  have hfreq : ∃ᶠ m in atTop, (1 : EReal) ≤
      (wordRedundancyEReal uniformDistribution (Computability.prefixWord z m) -
        wordRedundancyEReal p (Computability.prefixWord z m)) / ((m : ℝ) : EReal) := by
    refine frequently_atTop.mpr fun N ↦ ⟨max N (n + 1), le_max_left _ _, ?_⟩
    set m := max N (n + 1)
    have hpm0 : p (Computability.prefixWord z m) ≤ 0 := by
      have hpre : Computability.prefixWord z n <+: Computability.prefixWord z m := by
        rw [← Computability.take_prefixWord z (by omega : n ≤ m)]
        exact List.take_prefix n _
      exact (isRecursiveSeqDist_iff.mp
        (isWeaklyOptimalFor_iff.mp hopt).1).1.isPredictor.mono_prefix hpre |>.trans hp0
    have hred_p : wordRedundancyEReal p (Computability.prefixWord z m) = ⊥ := by
      rw [wordRedundancyEReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpm0 h)]
    have hred_u : wordRedundancyEReal uniformDistribution (Computability.prefixWord z m) = 0 := by
      rw [wordRedundancyEReal_def]
      have hpos : ¬ uniformDistribution (Computability.prefixWord z m) ≤ 0 := by
        simp [uniformDistribution_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), uniformDistribution_apply, inv_pow,
        Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    rw [hred_u, hred_p, zero_sub, EReal.neg_bot,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr (by positivity : (0 : ℝ) < m))
        (EReal.coe_ne_top _)]
    exact le_top
  have h1 : (1 : EReal) ≤ limsup (fun m : ℕ ↦
      (wordRedundancyEReal uniformDistribution (Computability.prefixWord z m) -
        wordRedundancyEReal p (Computability.prefixWord z m)) / ((m : ℝ) : EReal)) atTop :=
    le_limsup_of_frequently_le hfreq
  have h01 : (1 : EReal) ≤ 0 := h1.trans hle
  rw [← EReal.coe_one, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h01
  linarith

private lemma condProbIntervalCount_succ_eq {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {z : ℕ → Bool} (hp_pos : ∀ n, 0 < p (Computability.prefixWord z n))
    {r s : ℚ} (_hr : (1 / 2 : ℚ) < r) (_hrs : r ≤ s) (_hs : s < 1) (n : ℕ) :
    condProbIntervalCount p z r s (n + 1) =
      confirmedCondProbCount p z r s (n + 1) +
        ∑ i ∈ Finset.range (n + 1),
          if (1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ)) then 1 else 0 := by
  rw [condProbIntervalCount_def, confirmedCondProbCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hip : p (Computability.prefixWord z i) ≠ 0 := (hp_pos i).ne'
  have hcomp := condProb1_complement_add hp (Computability.prefixWord z i) (z i) hip
  have hsplit : (∑ w : Bool,
      if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [w] ∧
          condProb1 p (Computability.prefixWord z i) [w] ≤ (s : ℝ) then 1 else 0) =
      (if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
          condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then 1 else 0) +
      (if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [!z i] ∧
          condProb1 p (Computability.prefixWord z i) [!z i] ≤ (s : ℝ) then 1 else 0) := by
    rw [Fintype.sum_bool]
    cases z i <;> simp [add_comm]
  rw [hsplit]
  congr 1
  have hc_iff :
      ((r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [!z i] ∧
        condProb1 p (Computability.prefixWord z i) [!z i] ≤ (s : ℝ)) ↔
      (1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
        condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ)) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [hc_iff]

private lemma condProb1_prefixWord_eq_rat {p : List Bool → ℝ} {q : List Bool → ℚ}
    (hq : ∀ x, p x = (q x : ℝ)) (z : ℕ → Bool) (i : ℕ) :
    condProb1 p (Computability.prefixWord z i) [z i] =
      ((q (Computability.prefixWord z i ++ [z i]) / q (Computability.prefixWord z i) : ℚ) : ℝ) := by
  rw [condProb1_apply, hq, hq, Rat.cast_div]

private lemma perturbedDistRat_prefixWord_log_diff {p : List Bool → ℝ} (hp : IsSeqDistribution p)
    {q : List Bool → ℚ} (hq : ∀ x, p x = (q x : ℝ)) {z : ℕ → Bool}
    (hp_pos : ∀ n, 0 < p (Computability.prefixWord z n))
    {r s δ : ℚ} (_hr : (1 / 2 : ℚ) < r) (_hrs : r ≤ s) (_hs : s < 1)
    (_hδ_pos : -(1 - (s : ℝ)) < (δ : ℝ)) (_hδ_hi : (δ : ℝ) < (r : ℝ) - 1 / 2)
    (hδ_lt_1s : (δ : ℝ) < 1 - (s : ℝ)) (_hδ_lower : -((r : ℝ) - 1 / 2) ≤ (δ : ℝ))
    (_hδ_lo_s : -(r : ℝ) < (δ : ℝ)) (_hδ_hi_s : (δ : ℝ) < 1 - (r : ℝ)) :
    ∀ n : ℕ, 0 < perturbedDistRat q r s δ (Computability.prefixWord z n) ∧
      Real.log (perturbedDistRat q r s δ (Computability.prefixWord z n) : ℝ) -
        Real.log (p (Computability.prefixWord z n)) =
        ∑ i ∈ Finset.range n,
          let c := condProb1 p (Computability.prefixWord z i) [z i]
          if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then Real.log (c + (δ : ℝ)) - Real.log c
          else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then Real.log (c - (δ : ℝ)) - Real.log c
          else 0 := by
  intro n; induction n with
  | zero => simp [perturbedDistRat_nil, hp.nil_eq_one]
  | succ n ih =>
    obtain ⟨ih_pos, ih_log⟩ := ih
    set x := Computability.prefixWord z n
    have hpx_pos : 0 < p x := hp_pos n
    have hpx_succ_pos : 0 < p (x ++ [z n]) := by
      simpa [Computability.prefixWord_succ] using hp_pos (n + 1)
    have hqx_ne : q x ≠ 0 := by
      intro h0; rw [hq x, h0, Rat.cast_zero] at hpx_pos; exact lt_irrefl _ hpx_pos
    have hc_pos : 0 < condProb1 p x [z n] := by
      rw [condProb1_apply]; exact div_pos hpx_succ_pos hpx_pos
    have hstep_val : (perturbedStepRat q r s δ x (z n) : ℝ) =
        let c := condProb1 p x [z n]
        if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then c + (δ : ℝ)
        else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then c - (δ : ℝ)
        else c := by
      have hcomp := condProb1_complement_add hp x (z n) hpx_pos.ne'
      have hcr : condProb1 p x [z n] =
          ((q (x ++ [z n]) / q x : ℚ) : ℝ) := condProb1_prefixWord_eq_rat hq z n
      have hcr' : condProb1 p x [!z n] =
          ((q (x ++ [!z n]) / q x : ℚ) : ℝ) := by
        rw [condProb1_apply, hq, hq, Rat.cast_div]
      have hiff1 : (r ≤ q (x ++ [z n]) / q x ∧ q (x ++ [z n]) / q x ≤ s) ↔
          ((r : ℝ) ≤ condProb1 p x [z n] ∧ condProb1 p x [z n] ≤ (s : ℝ)) := by
        rw [hcr]
        constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      have hiff2 : (r ≤ q (x ++ [!z n]) / q x ∧ q (x ++ [!z n]) / q x ≤ s) ↔
          (1 - (s : ℝ) ≤ condProb1 p x [z n] ∧ condProb1 p x [z n] ≤ 1 - (r : ℝ)) := by
        have h1' : (r ≤ q (x ++ [!z n]) / q x ∧ q (x ++ [!z n]) / q x ≤ s) ↔
            ((r : ℝ) ≤ 1 - condProb1 p x [z n] ∧ 1 - condProb1 p x [z n] ≤ (s : ℝ)) := by
          have hsub1 : ((q (x ++ [!z n]) / q x : ℚ) : ℝ) = 1 - condProb1 p x [z n] := by linarith
          constructor <;> rintro ⟨h1, h2⟩
          · have h1R : (r : ℝ) ≤ ((q (x ++ [!z n]) / q x : ℚ) : ℝ) := by exact_mod_cast h1
            have h2R : ((q (x ++ [!z n]) / q x : ℚ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2
            exact ⟨by linarith, by linarith⟩
          · have h1R : (r : ℝ) ≤ ((q (x ++ [!z n]) / q x : ℚ) : ℝ) := by linarith
            have h2R : ((q (x ++ [!z n]) / q x : ℚ) : ℝ) ≤ (s : ℝ) := by linarith
            exact ⟨(Rat.cast_le (K := ℝ)).mp h1R, (Rat.cast_le (K := ℝ)).mp h2R⟩
        rw [h1']; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      simp only [perturbedStepRat, ite_eq_right_iff.mpr (fun h ↦ absurd h hqx_ne)]
      by_cases h1 : r ≤ q (x ++ [z n]) / q x ∧ q (x ++ [z n]) / q x ≤ s
      · have h1R := hiff1.mp h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h1R h)]
        rw [hcr]; push_cast; rfl
      · have h1R : ¬ ((r : ℝ) ≤ condProb1 p x [z n] ∧ condProb1 p x [z n] ≤ (s : ℝ)) :=
          fun h ↦ h1 (hiff1.mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1R)]
        by_cases h2 : r ≤ q (x ++ [!z n]) / q x ∧ q (x ++ [!z n]) / q x ≤ s
        · have h2R := hiff2.mp h2
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2R h)]
          rw [Rat.cast_sub, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_mul,
            Rat.cast_ofNat]
          rw [← hcr']
          linarith
        · have h2R : ¬ (1 - (s : ℝ) ≤ condProb1 p x [z n] ∧
              condProb1 p x [z n] ≤ 1 - (r : ℝ)) := fun h ↦ h2 (hiff2.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2R)]
          rw [hcr, Rat.cast_div]
    have hstep_pos : 0 < (perturbedStepRat q r s δ x (z n) : ℝ) := by
      rw [hstep_val]; dsimp only
      split_ifs with h1 h2
      · linarith
      · have h21 : 1 - (s : ℝ) ≤ condProb1 p x [z n] := h2.1
        linarith
      · exact hc_pos
    have hstep_rat_pos : 0 < perturbedStepRat q r s δ x (z n) :=
      (Rat.cast_pos (K := ℝ)).mp hstep_pos
    have hnext_eq : Computability.prefixWord z (n + 1) = x ++ [z n] :=
      Computability.prefixWord_succ z n
    rw [hnext_eq, perturbedDistRat_append]
    refine ⟨mul_pos ih_pos hstep_rat_pos, ?_⟩
    have ih_posR : (0 : ℝ) < (perturbedDistRat q r s δ x : ℝ) := by exact_mod_cast ih_pos
    have hpx_eq : p (x ++ [z n]) = p x * condProb1 p x [z n] := by
      rw [condProb1_apply, mul_div_cancel₀ _ hpx_pos.ne']
    rw [Rat.cast_mul, Real.log_mul ih_posR.ne' hstep_pos.ne', hpx_eq,
      Real.log_mul hpx_pos.ne' hc_pos.ne', Finset.sum_range_succ]
    have hlog_step : Real.log (perturbedStepRat q r s δ x (z n) : ℝ) -
        Real.log (condProb1 p x [z n]) =
        if (r : ℝ) ≤ condProb1 p x [z n] ∧ condProb1 p x [z n] ≤ (s : ℝ) then
          Real.log (condProb1 p x [z n] + (δ : ℝ)) - Real.log (condProb1 p x [z n])
        else if 1 - (s : ℝ) ≤ condProb1 p x [z n] ∧ condProb1 p x [z n] ≤ 1 - (r : ℝ) then
          Real.log (condProb1 p x [z n] - (δ : ℝ)) - Real.log (condProb1 p x [z n])
        else 0 := by
      rw [hstep_val]; dsimp only
      split_ifs <;> simp
    linarith [ih_log, hlog_step]

/-- **Theorem 11** (`main.tex:1499-1565`): Let `p` be a rational-computable sequential
distribution weakly optimal for `z : ℕ → Bool`, and let `1 / 2 < r ≤ s < 1` be rationals such
that `liminf_{n → ∞} condProbIntervalCount p z r s (n + 1) / g n > 0` for some growth function
`g`. Then the proportion of confirmed predictions with conditional probability in `[r, s]`
satisfies `r ≤ liminf ...` and `limsup ... ≤ s`. -/
theorem weaklyOptimal_condProb_frequency_bounds {p : List Bool → ℝ}
    (hp : IsRationalComputableDist p) {z : ℕ → Bool} (hopt : IsWeaklyOptimalFor p z)
    {r s : ℚ} (hr : (1 / 2 : ℚ) < r) (hrs : r ≤ s) (hs : s < 1)
    {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hfreq : (0 : EReal) < liminf (fun n : ℕ ↦
      (((condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ)) : EReal)) atTop) :
    ((r : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦
      (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop ∧
    limsup (fun n : ℕ ↦
      (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop ≤ ((s : ℝ) : EReal) := by
  obtain ⟨hp_dist, q, hq_comp, hq_eq⟩ := isRationalComputableDist_iff.mp hp
  have hp_pos : ∀ n, 0 < p (Computability.prefixWord z n) := weaklyOptimal_prefix_pos hopt
  have hrR : (1 / 2 : ℝ) < (r : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hr; push_cast at h; exact h
  have hrsR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  have hsR : (s : ℝ) < 1 := by exact_mod_cast hs
  obtain ⟨c₀, hc₀_posE, hc₀_lt⟩ := EReal.exists_between_coe_real hfreq
  have hc₀_pos : 0 < c₀ := EReal.coe_lt_coe_iff.mp hc₀_posE
  have hfreq_ev : ∀ᶠ n in atTop, c₀ < (condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ) := by
    have h1 := eventually_lt_of_lt_liminf hc₀_lt
    refine h1.mono fun n hn ↦ ?_
    exact EReal.coe_lt_coe_iff.mp hn
  have hg_pos : ∀ᶠ n in atTop, 1 ≤ g n := by
    obtain ⟨_, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
    obtain ⟨N, hN⟩ := hg_unb 1
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans (hg_mono hn)⟩
  have hfreq_mul : ∀ᶠ n in atTop,
      c₀ * (g n : ℝ) < (condProbIntervalCount p z r s (n + 1) : ℝ) := by
    refine (hfreq_ev.and hg_pos).mono fun n ⟨hn, hgn⟩ ↦ ?_
    have hgnR : (0 : ℝ) < (g n : ℝ) := by positivity
    rwa [lt_div_iff₀ hgnR] at hn
  have hcontra : ∀ (δ : ℚ)
      (hδ_pos : -(1 - (s : ℝ)) < (δ : ℝ)) (hδ_hi : (δ : ℝ) < (r : ℝ) - 1 / 2)
      (hδ_lt_1s : (δ : ℝ) < 1 - (s : ℝ))
      (hδ_upper : δ ≤ 1 - s) (hδ_lower : -(r - 1 / 2) ≤ δ)
      (hδ_lo_s : -(r : ℝ) < (δ : ℝ)) (hδ_hi_s : (δ : ℝ) < 1 - (r : ℝ))
      (M : ℝ) (hM : 0 < M)
      (hstep : ∃ᶠ n in atTop, M * (condProbIntervalCount p z r s (n + 1) : ℝ) <
        Real.log (perturbedDistRat q r s δ (Computability.prefixWord z (n + 1)) : ℝ) -
          Real.log (p (Computability.prefixWord z (n + 1)))),
      False := by
    intro δ hδ_pos hδ_hi hδ_lt_1s hδ_upper hδ_lower hδ_lo_s hδ_hi_s M hM hstep
    have hp'_rec : IsRecursiveSeqDist (fun x ↦ (perturbedDistRat q r s δ x : ℝ)) :=
      isRecursiveSeqDist_perturbed hp_dist hq_comp hq_eq hr hrs hs hδ_upper hδ_lower
    let g' : ℕ → ℕ := fun n ↦ g (n - 1)
    have hg' : IsGrowthFunction g' := by
      obtain ⟨hg_comp, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
      refine isGrowthFunction_iff.mpr ⟨hg_comp.comp Primrec.pred.to_comp,
        fun a b hab ↦ hg_mono (Nat.sub_le_sub_right hab 1), fun B ↦ ?_⟩
      obtain ⟨N, hN⟩ := hg_unb B
      exact ⟨N + 1, by simpa [g'] using hN⟩
    have hopt_le := (isWeaklyOptimalFor_iff.mp hopt).2 _ g' hp'_rec hg'
    have hδ_loR : -((r : ℝ) - 1 / 2) ≤ (δ : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hδ_lower; push_cast at h; exact h
    have hlog_props := perturbedDistRat_prefixWord_log_diff hp_dist hq_eq hp_pos hr hrs hs
      hδ_pos hδ_hi hδ_lt_1s hδ_loR hδ_lo_s hδ_hi_s
    have hconst_pos : 0 < M * c₀ / Real.log 2 := by positivity [Real.log_pos one_lt_two]
    have hfreq_red : ∃ᶠ m in atTop, ((M * c₀ / Real.log 2 : ℝ) : EReal) ≤
        (wordRedundancyEReal (fun x ↦ (perturbedDistRat q r s δ x : ℝ))
            (Computability.prefixWord z m) -
          wordRedundancyEReal p (Computability.prefixWord z m)) / ((g' m : ℝ) : EReal) := by
      rw [frequently_atTop] at hstep ⊢
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfreq_mul.and hg_pos)
      intro N
      obtain ⟨n, hn_ge, hstep_n⟩ := hstep (max N N₀)
      obtain ⟨hfreq_n, hgn_pos⟩ := hN₀ n (le_trans (le_max_right _ _) hn_ge)
      refine ⟨n + 1, by omega, ?_⟩
      have hp'pos : 0 < (perturbedDistRat q r s δ (Computability.prefixWord z (n + 1)) : ℝ) := by
        exact_mod_cast (hlog_props (n + 1)).1
      rw [wordRedundancyEReal_eq_coe_of_pos_lln hp'pos,
        wordRedundancyEReal_eq_coe_of_pos_lln (hp_pos (n + 1))]
      simp only [← EReal.coe_add]
      rw [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
      have hdiff : ((Computability.prefixWord z (n + 1)).length : ℝ) +
            Real.logb 2 (perturbedDistRat q r s δ (Computability.prefixWord z (n + 1)) : ℝ) -
            (((Computability.prefixWord z (n + 1)).length : ℝ) +
              Real.logb 2 (p (Computability.prefixWord z (n + 1)))) =
          (Real.log (perturbedDistRat q r s δ (Computability.prefixWord z (n + 1)) : ℝ) -
            Real.log (p (Computability.prefixWord z (n + 1)))) / Real.log 2 := by
        rw [add_sub_add_left_eq_sub, logb2_sub_eq_log_div_log_two]
      have hgnR : (0 : ℝ) < (g n : ℝ) := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hmul_lt : M * c₀ * (g n : ℝ) <
          Real.log (perturbedDistRat q r s δ (Computability.prefixWord z (n + 1)) : ℝ) -
            Real.log (p (Computability.prefixWord z (n + 1))) := by
        have h1 : M * c₀ * (g n : ℝ) = M * (c₀ * (g n : ℝ)) := by ring
        rw [h1]
        exact lt_trans (mul_lt_mul_of_pos_left hfreq_n hM) hstep_n
      have hg'eq : (g' (n + 1) : ℝ) = (g n : ℝ) := by simp [g']
      rw [hdiff, hg'eq, div_div, le_div_iff₀ (mul_pos hlog2 hgnR)]
      have h2 : M * c₀ / Real.log 2 * (Real.log 2 * (g n : ℝ)) = M * c₀ * (g n : ℝ) := by
        field_simp [hlog2.ne']
      rw [h2]; exact hmul_lt.le
    have hlim := le_limsup_of_frequently_le hfreq_red
    have hcontra_E := hlim.trans hopt_le
    exact absurd hcontra_E (not_le.mpr (EReal.coe_pos.mpr hconst_pos))
  constructor
  · by_contra hnot
    rw [not_le] at hnot
    obtain ⟨r', hr'_lt, hlim_lt⟩ := EReal.exists_between_coe_real hnot
    have ha_pos : 0 < (r : ℝ) - r' := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlim_lt)
    have hr12 : (0 : ℝ) < (r : ℝ) - 1 / 2 := by linarith
    have hs1 : (0 : ℝ) < 1 - (s : ℝ) := by linarith
    obtain ⟨b, hb_posR, hb_lt⟩ := exists_rat_btwn (lt_min ha_pos (lt_min hs1 hr12))
    have hb_pos : (0 : ℚ) < b := (Rat.cast_pos (K := ℝ)).mp (by exact_mod_cast hb_posR)
    have hb_lt_a : (b : ℝ) < (r : ℝ) - r' := hb_lt.trans_le (min_le_left _ _)
    have hb_lt_1s : (b : ℝ) < 1 - (s : ℝ) :=
      hb_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hb_lt_r12 : (b : ℝ) < (r : ℝ) - 1 / 2 :=
      hb_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_pos : -(1 - (s : ℝ)) < ((-b : ℚ) : ℝ) := by push_cast; linarith
    have hδ_hi : ((-b : ℚ) : ℝ) < (r : ℝ) - 1 / 2 := by push_cast; linarith
    have hδ_lt_1s : ((-b : ℚ) : ℝ) < 1 - (s : ℝ) := by push_cast; linarith
    have hδ_upper : -b ≤ 1 - s := Rat.cast_le (K := ℝ).mp (by push_cast; linarith)
    have hδ_lower : -(r - 1 / 2) ≤ -b := Rat.cast_le (K := ℝ).mp (by push_cast; linarith)
    have hδ_lo_s : -(r : ℝ) < ((-b : ℚ) : ℝ) := by push_cast; linarith
    have hδ_hi_s : ((-b : ℚ) : ℝ) < 1 - (r : ℝ) := by push_cast; linarith
    have hfreq_lt : ∃ᶠ n in atTop,
        (confirmedCondProbRatio p z r s (n + 1) : EReal) < (r' : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hr'_lt
    have hfreq_step : ∃ᶠ n in atTop,
        ((b : ℝ) * (((r : ℝ) - r') - (b : ℝ)) / (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ)))) *
            (condProbIntervalCount p z r s (n + 1) : ℝ) <
          Real.log (perturbedDistRat q r s (-b) (Computability.prefixWord z (n + 1)) : ℝ) -
            Real.log (p (Computability.prefixWord z (n + 1))) := by
      refine (hfreq_lt.and_eventually (hfreq_mul.and hg_pos)).mono fun n ⟨hn_lt, hcn, _⟩ ↦ ?_
      have hcnt_pos : 0 < (condProbIntervalCount p z r s (n + 1) : ℝ) := by
        have hgnR : (0 : ℝ) < (g n : ℝ) := by positivity
        exact lt_trans (by positivity) hcn
      have hratioR : confirmedCondProbRatio p z r s (n + 1) < r' :=
        EReal.coe_lt_coe_iff.mp hn_lt
      set k := confirmedCondProbCount p z r s (n + 1)
      set l := ∑ i ∈ Finset.range (n + 1),
        if (1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
            condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ)) then 1 else 0
      have hkl : k + l = condProbIntervalCount p z r s (n + 1) :=
        (condProbIntervalCount_succ_eq hp_dist hp_pos hr hrs hs n).symm
      have hklR : (0 : ℝ) < (k : ℝ) + (l : ℝ) := by
        have : ((k + l : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) := Nat.cast_add k l
        rw [← this, hkl]; exact hcnt_pos
      have hk_lt : (k : ℝ) < r' * ((k : ℝ) + (l : ℝ)) := by
        rw [confirmedCondProbRatio_def, ← hkl, Nat.cast_add, div_lt_iff₀ hklR] at hratioR
        exact hratioR
      have hδ_loR : -((r : ℝ) - 1 / 2) ≤ ((-b : ℚ) : ℝ) := by push_cast; linarith
      have hlog_eq := (perturbedDistRat_prefixWord_log_diff hp_dist hq_eq hp_pos hr hrs hs
        hδ_pos hδ_hi hδ_lt_1s hδ_loR hδ_lo_s hδ_hi_s (n + 1)).2
      rw [hlog_eq]
      have hdisj : ∀ c : ℝ, ¬ (((r : ℝ) ≤ c ∧ c ≤ (s : ℝ)) ∧
          (1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ))) := fun c ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ by linarith
      have hrb_pos : 0 < (r : ℝ) - (b : ℝ) := by linarith
      have h1rb_pos : 0 < 1 - (r : ℝ) + (b : ℝ) := by linarith
      have hterm_ge : ∀ i ∈ Finset.range (n + 1),
          (if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
            -((b : ℝ) / ((r : ℝ) - (b : ℝ))) else 0) +
          (if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
            (b : ℝ) / (1 - (r : ℝ) + (b : ℝ)) else 0) ≤
          (let c := condProb1 p (Computability.prefixWord z i) [z i]
          if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then Real.log (c + ((-b : ℚ) : ℝ)) - Real.log c
          else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then Real.log (c - ((-b : ℚ) : ℝ)) - Real.log c
          else 0) := by
        intro i _
        set c := condProb1 p (Computability.prefixWord z i) [z i]
        by_cases h1 : (r : ℝ) ≤ c ∧ c ≤ (s : ℝ)
        · have h2 : ¬ (1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ)) := fun h ↦ hdisj c ⟨h1, h⟩
          simp only [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
          have hcpos : 0 < c := by linarith
          have hcb_pos : 0 < c + ((-b : ℚ) : ℝ) := by push_cast; linarith
          have hlog_gt := log_div_gt_of_lt hcpos hcb_pos
            (by exact_mod_cast (neg_ne_zero.mpr hb_pos.ne'))
          have hdiv_ge :
              -((b : ℝ) / ((r : ℝ) - (b : ℝ))) ≤ ((-b : ℚ) : ℝ) / (c + ((-b : ℚ) : ℝ)) := by
            push_cast; rw [neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by positivity) hrb_pos (by linarith)
          linarith
        · by_cases h2 : 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ)
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), zero_add]
            have hcpos : 0 < c := by linarith
            have hcb_pos : 0 < c - ((-b : ℚ) : ℝ) := by push_cast; linarith
            have hlog_gt := log_div_gt_of_lt hcpos (by simpa [sub_eq_add_neg] using hcb_pos)
              (by exact_mod_cast hb_pos.ne')
            have hdiv_ge : (b : ℝ) / (1 - (r : ℝ) + (b : ℝ)) ≤
                (b : ℝ) / (c - ((-b : ℚ) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hcb_pos (by push_cast; linarith)
            have hsub_add : c - ((-b : ℚ) : ℝ) = c + (b : ℝ) := by push_cast; ring
            rw [hsub_add] at hdiv_ge ⊢
            linarith
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, le_refl]
      have hsum_ge : -(k : ℝ) * ((b : ℝ) / ((r : ℝ) - (b : ℝ))) +
            (l : ℝ) * ((b : ℝ) / (1 - (r : ℝ) + (b : ℝ))) ≤
          ∑ i ∈ Finset.range (n + 1),
            (let c := condProb1 p (Computability.prefixWord z i) [z i]
            if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then Real.log (c + ((-b : ℚ) : ℝ)) - Real.log c
            else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then
              Real.log (c - ((-b : ℚ) : ℝ)) - Real.log c
            else 0) := by
        calc -(k : ℝ) * ((b : ℝ) / ((r : ℝ) - (b : ℝ))) +
              (l : ℝ) * ((b : ℝ) / (1 - (r : ℝ) + (b : ℝ)))
            = (∑ i ∈ Finset.range (n + 1),
                if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
                  -((b : ℝ) / ((r : ℝ) - (b : ℝ))) else 0) +
              (∑ i ∈ Finset.range (n + 1),
                if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
                  (b : ℝ) / (1 - (r : ℝ) + (b : ℝ)) else 0) := by
                congr 1
                · dsimp only [k]
                  rw [confirmedCondProbCount_def, Nat.cast_sum, neg_mul, Finset.sum_mul,
                    ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  split_ifs <;> simp
                · dsimp only [l]
                  rw [Nat.cast_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  split_ifs <;> simp
          _ = ∑ i ∈ Finset.range (n + 1),
                ((if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
                  -((b : ℝ) / ((r : ℝ) - (b : ℝ))) else 0) +
                (if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
                  (b : ℝ) / (1 - (r : ℝ) + (b : ℝ)) else 0)) :=
                (Finset.sum_add_distrib).symm
          _ ≤ _ := Finset.sum_le_sum hterm_ge
      have halg : -(k : ℝ) * ((b : ℝ) / ((r : ℝ) - (b : ℝ))) +
            (l : ℝ) * ((b : ℝ) / (1 - (r : ℝ) + (b : ℝ))) =
          (b : ℝ) * (((k : ℝ) + (l : ℝ)) * ((r : ℝ) - (b : ℝ)) - (k : ℝ)) /
            (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ))) := by
        field_simp [hrb_pos.ne', h1rb_pos.ne']; ring
      have hnum : (((k : ℝ) + (l : ℝ)) * (((r : ℝ) - r') - (b : ℝ))) <
          ((k : ℝ) + (l : ℝ)) * ((r : ℝ) - (b : ℝ)) - (k : ℝ) := by
        linarith
      have hfinal : ((b : ℝ) * (((r : ℝ) - r') - (b : ℝ)) /
            (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ)))) *
            (condProbIntervalCount p z r s (n + 1) : ℝ) <
          -(k : ℝ) * ((b : ℝ) / ((r : ℝ) - (b : ℝ))) +
            (l : ℝ) * ((b : ℝ) / (1 - (r : ℝ) + (b : ℝ))) := by
        rw [halg, ← hkl, Nat.cast_add]
        have heq : ((b : ℝ) * (((r : ℝ) - r') - (b : ℝ)) /
              (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ)))) * ((k : ℝ) + (l : ℝ)) =
            (b : ℝ) * (((k : ℝ) + (l : ℝ)) * (((r : ℝ) - r') - (b : ℝ))) /
              (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ))) := by ring
        rw [heq]
        refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum (by exact_mod_cast hb_pos))
          (mul_pos hrb_pos h1rb_pos)
      exact hfinal.trans_le hsum_ge
    have hM_pos : 0 < (b : ℝ) * (((r : ℝ) - r') - (b : ℝ)) /
        (((r : ℝ) - (b : ℝ)) * (1 - (r : ℝ) + (b : ℝ))) :=
      div_pos (mul_pos (by exact_mod_cast hb_pos) (sub_pos.mpr hb_lt_a))
        (mul_pos (by linarith) (by linarith))
    exact hcontra (-b) hδ_pos hδ_hi hδ_lt_1s hδ_upper hδ_lower hδ_lo_s hδ_hi_s _ hM_pos hfreq_step
  · by_contra hnot
    rw [not_le] at hnot
    obtain ⟨s', hs'_lt, hlim_gt⟩ := EReal.exists_between_coe_real hnot
    have ha_pos : 0 < s' - (s : ℝ) := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs'_lt)
    have hs1 : (0 : ℝ) < 1 - (s : ℝ) := by linarith
    have hr12 : (0 : ℝ) < (r : ℝ) - 1 / 2 := by linarith
    obtain ⟨b, hb_posR, hb_lt⟩ := exists_rat_btwn (lt_min ha_pos (lt_min hs1 hr12))
    have hb_pos : (0 : ℚ) < b := (Rat.cast_pos (K := ℝ)).mp (by exact_mod_cast hb_posR)
    have hb_lt_a : (b : ℝ) < s' - (s : ℝ) := hb_lt.trans_le (min_le_left _ _)
    have hb_lt_1s : (b : ℝ) < 1 - (s : ℝ) :=
      hb_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hb_lt_r12 : (b : ℝ) < (r : ℝ) - 1 / 2 :=
      hb_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_pos : -(1 - (s : ℝ)) < (b : ℝ) := by linarith
    have hδ_hi : (b : ℝ) < (r : ℝ) - 1 / 2 := hb_lt_r12
    have hδ_upper : b ≤ 1 - s := Rat.cast_le (K := ℝ).mp (by push_cast; linarith)
    have hδ_lower : -(r - 1 / 2) ≤ b := Rat.cast_le (K := ℝ).mp (by push_cast; linarith)
    have hδ_lo_s : -(r : ℝ) < (b : ℝ) := by linarith
    have hδ_hi_s : (b : ℝ) < 1 - (r : ℝ) := by linarith
    have hfreq_gt : ∃ᶠ n in atTop,
        (s' : EReal) < (confirmedCondProbRatio p z r s (n + 1) : EReal) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) hlim_gt
    have hfreq_step : ∃ᶠ n in atTop,
        ((b : ℝ) * ((s' - (s : ℝ)) - (b : ℝ)) / (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ)))) *
            (condProbIntervalCount p z r s (n + 1) : ℝ) <
          Real.log (perturbedDistRat q r s b (Computability.prefixWord z (n + 1)) : ℝ) -
            Real.log (p (Computability.prefixWord z (n + 1))) := by
      refine (hfreq_gt.and_eventually (hfreq_mul.and hg_pos)).mono fun n ⟨hn_gt, hcn, _⟩ ↦ ?_
      have hcnt_pos : 0 < (condProbIntervalCount p z r s (n + 1) : ℝ) := by
        have hgnR : (0 : ℝ) < (g n : ℝ) := by positivity
        exact lt_trans (by positivity) hcn
      have hratioR : s' < confirmedCondProbRatio p z r s (n + 1) :=
        EReal.coe_lt_coe_iff.mp hn_gt
      set k := confirmedCondProbCount p z r s (n + 1)
      set l := ∑ i ∈ Finset.range (n + 1),
        if (1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
            condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ)) then 1 else 0
      have hkl : k + l = condProbIntervalCount p z r s (n + 1) :=
        (condProbIntervalCount_succ_eq hp_dist hp_pos hr hrs hs n).symm
      have hklR : (0 : ℝ) < (k : ℝ) + (l : ℝ) := by
        have : ((k + l : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) := Nat.cast_add k l
        rw [← this, hkl]; exact hcnt_pos
      have hk_gt : s' * ((k : ℝ) + (l : ℝ)) < (k : ℝ) := by
        rw [confirmedCondProbRatio_def, ← hkl, Nat.cast_add, lt_div_iff₀ hklR] at hratioR
        exact hratioR
      have hδ_loR : -((r : ℝ) - 1 / 2) ≤ (b : ℝ) := by linarith
      have hlog_eq := (perturbedDistRat_prefixWord_log_diff hp_dist hq_eq hp_pos hr hrs hs
        hδ_pos hδ_hi hb_lt_1s hδ_loR hδ_lo_s hδ_hi_s (n + 1)).2
      rw [hlog_eq]
      have hdisj : ∀ c : ℝ, ¬ (((r : ℝ) ≤ c ∧ c ≤ (s : ℝ)) ∧
          (1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ))) := fun c ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ ↦ by linarith
      have hsb_pos : 0 < (s : ℝ) + (b : ℝ) := by linarith
      have h1sb_pos : 0 < 1 - (s : ℝ) - (b : ℝ) := by linarith
      have hterm_ge : ∀ i ∈ Finset.range (n + 1),
          (if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
            (b : ℝ) / ((s : ℝ) + (b : ℝ)) else 0) +
          (if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
            -((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) else 0) ≤
          (let c := condProb1 p (Computability.prefixWord z i) [z i]
          if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then Real.log (c + (b : ℝ)) - Real.log c
          else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then Real.log (c - (b : ℝ)) - Real.log c
          else 0) := by
        intro i _
        set c := condProb1 p (Computability.prefixWord z i) [z i]
        by_cases h1 : (r : ℝ) ≤ c ∧ c ≤ (s : ℝ)
        · have h2 : ¬ (1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ)) := fun h ↦ hdisj c ⟨h1, h⟩
          simp only [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
          have hcpos : 0 < c := by linarith
          have hcb_pos : 0 < c + (b : ℝ) := by linarith
          have hlog_gt := log_div_gt_of_lt hcpos hcb_pos (by exact_mod_cast hb_pos.ne')
          have hdiv_ge : (b : ℝ) / ((s : ℝ) + (b : ℝ)) ≤ (b : ℝ) / (c + (b : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hcb_pos (by linarith)
          linarith
        · by_cases h2 : 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ)
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), zero_add]
            have hcpos : 0 < c := by linarith
            have hcb_pos : 0 < c - (b : ℝ) := by linarith
            have hlog_gt := log_div_gt_of_lt hcpos (by simpa [sub_eq_add_neg] using hcb_pos)
              (neg_ne_zero.mpr (by exact_mod_cast hb_pos.ne'))
            have hdiv_ge : -((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) ≤ -(b : ℝ) / (c - (b : ℝ)) := by
              rw [neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (by positivity) h1sb_pos (by linarith)
            have hsub_add : c - (b : ℝ) = c + -(b : ℝ) := sub_eq_add_neg c (b : ℝ)
            rw [← hsub_add] at hlog_gt
            linarith
          · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, le_refl]
      have hsum_ge : (k : ℝ) * ((b : ℝ) / ((s : ℝ) + (b : ℝ))) -
            (l : ℝ) * ((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) ≤
          ∑ i ∈ Finset.range (n + 1),
            (let c := condProb1 p (Computability.prefixWord z i) [z i]
            if (r : ℝ) ≤ c ∧ c ≤ (s : ℝ) then Real.log (c + (b : ℝ)) - Real.log c
            else if 1 - (s : ℝ) ≤ c ∧ c ≤ 1 - (r : ℝ) then Real.log (c - (b : ℝ)) - Real.log c
            else 0) := by
        calc (k : ℝ) * ((b : ℝ) / ((s : ℝ) + (b : ℝ))) -
              (l : ℝ) * ((b : ℝ) / (1 - (s : ℝ) - (b : ℝ)))
            = (∑ i ∈ Finset.range (n + 1),
                if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
                  (b : ℝ) / ((s : ℝ) + (b : ℝ)) else 0) +
              (∑ i ∈ Finset.range (n + 1),
                if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
                  -((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) else 0) := by
                rw [sub_eq_add_neg]; congr 1
                · dsimp only [k]
                  rw [confirmedCondProbCount_def, Nat.cast_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  split_ifs <;> simp
                · dsimp only [l]
                  rw [Nat.cast_sum, ← mul_neg, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  split_ifs <;> simp
          _ = ∑ i ∈ Finset.range (n + 1),
                ((if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ) then
                  (b : ℝ) / ((s : ℝ) + (b : ℝ)) else 0) +
                (if 1 - (s : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
                    condProb1 p (Computability.prefixWord z i) [z i] ≤ 1 - (r : ℝ) then
                  -((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) else 0)) :=
                (Finset.sum_add_distrib).symm
          _ ≤ _ := Finset.sum_le_sum hterm_ge
      have halg : (k : ℝ) * ((b : ℝ) / ((s : ℝ) + (b : ℝ))) -
            (l : ℝ) * ((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) =
          (b : ℝ) * ((k : ℝ) - ((k : ℝ) + (l : ℝ)) * ((s : ℝ) + (b : ℝ))) /
            (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ))) := by
        field_simp [hsb_pos.ne', h1sb_pos.ne']; ring
      have hnum : (((k : ℝ) + (l : ℝ)) * ((s' - (s : ℝ)) - (b : ℝ))) <
          (k : ℝ) - ((k : ℝ) + (l : ℝ)) * ((s : ℝ) + (b : ℝ)) := by linarith
      have hfinal : ((b : ℝ) * ((s' - (s : ℝ)) - (b : ℝ)) /
            (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ)))) *
            (condProbIntervalCount p z r s (n + 1) : ℝ) <
          (k : ℝ) * ((b : ℝ) / ((s : ℝ) + (b : ℝ))) -
            (l : ℝ) * ((b : ℝ) / (1 - (s : ℝ) - (b : ℝ))) := by
        rw [halg, ← hkl, Nat.cast_add]
        have heq : ((b : ℝ) * ((s' - (s : ℝ)) - (b : ℝ)) /
              (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ)))) * ((k : ℝ) + (l : ℝ)) =
            (b : ℝ) * (((k : ℝ) + (l : ℝ)) * ((s' - (s : ℝ)) - (b : ℝ))) /
              (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ))) := by ring
        rw [heq]
        refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum (by exact_mod_cast hb_pos))
          (mul_pos hsb_pos h1sb_pos)
      exact hfinal.trans_le hsum_ge
    have hM_pos : 0 < (b : ℝ) * ((s' - (s : ℝ)) - (b : ℝ)) /
        (((s : ℝ) + (b : ℝ)) * (1 - (s : ℝ) - (b : ℝ))) :=
      div_pos (mul_pos (by exact_mod_cast hb_pos) (sub_pos.mpr hb_lt_a))
        (mul_pos (by linarith) (by linarith))
    exact hcontra b hδ_pos hδ_hi hb_lt_1s hδ_upper hδ_lower hδ_lo_s hδ_hi_s _ hM_pos hfreq_step

/-! ### Literal `i = 1 .. n` Indexing Form and Joint-Hypothesis Non-Vacuity Witness -/

private lemma sum_Icc_one_add_zero {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, f i) + f 0 = ∑ i ∈ Finset.range (n + 1), f i := by
  have hdisj : Disjoint (Finset.Icc 1 n) ({0} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hunion : Finset.Icc 1 n ∪ ({0} : Finset ℕ) = Finset.range (n + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_range]
    omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma tendsto_condProbIntervalCount_atTop {p : List Bool → ℝ} {z : ℕ → Bool}
    {r s : ℚ} {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hfreq : (0 : EReal) < liminf (fun n : ℕ ↦
      (((condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ)) : EReal)) atTop) :
    Tendsto (fun n : ℕ ↦ (condProbIntervalCount p z r s (n + 1) : ℝ)) atTop atTop := by
  obtain ⟨c₀, hc₀_posE, hc₀_lt⟩ := EReal.exists_between_coe_real hfreq
  have hc₀_pos : 0 < c₀ := EReal.coe_lt_coe_iff.mp hc₀_posE
  have hfreq_ev : ∀ᶠ n in atTop,
      c₀ < (condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ) :=
    (eventually_lt_of_lt_liminf hc₀_lt).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  obtain ⟨_, hg_mono, hg_unb⟩ := isGrowthFunction_iff.mp hg
  obtain ⟨N₁, hN₁⟩ := hg_unb 1
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N₂, hN₂⟩ := hg_unb (Nat.ceil (B / c₀) + 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfreq_ev
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hgn_pos : (0 : ℝ) < (g n : ℝ) := by
    have h1 : 1 ≤ g n := hN₁.trans (hg_mono ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    positivity
  have hgn_big : B / c₀ ≤ (g n : ℝ) := by
    have h2 : Nat.ceil (B / c₀) + 1 ≤ g n :=
      hN₂.trans (hg_mono ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have hle : B / c₀ ≤ (Nat.ceil (B / c₀) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (B / c₀) : ℝ) ≤ (g n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (B / c₀) ≤ g n)
    linarith
  have hdiv := hN₀ n ((le_max_left _ _).trans hn)
  rw [lt_div_iff₀ hgn_pos] at hdiv
  have hmul : B ≤ c₀ * (g n : ℝ) := by
    calc B = c₀ * (B / c₀) := (mul_div_cancel₀ B hc₀_pos.ne').symm
      _ ≤ c₀ * (g n : ℝ) := mul_le_mul_of_nonneg_left hgn_big hc₀_pos.le
  linarith

/-- **Theorem 11 (literal `i = 1 .. n` numerator form)** (`main.tex:1511-1514`): Under the
hypotheses of `weaklyOptimal_condProb_frequency_bounds`, starting the confirmed-prediction sum at
`i = 1` leaves the `liminf` and `limsup` bounds `[r, s]` unchanged. -/
theorem weaklyOptimal_condProb_frequency_bounds_from_one {p : List Bool → ℝ}
    (hp : IsRationalComputableDist p) {z : ℕ → Bool} (hopt : IsWeaklyOptimalFor p z)
    {r s : ℚ} (hr : (1 / 2 : ℚ) < r) (hrs : r ≤ s) (hs : s < 1)
    {g : ℕ → ℕ} (hg : IsGrowthFunction g)
    (hfreq : (0 : EReal) < liminf (fun n : ℕ ↦
      (((condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ)) : EReal)) atTop) :
    ((r : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦
      ((((∑ i ∈ Finset.Icc 1 n,
          if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ)
          then (1 : ℕ) else 0 : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range (n + 1), ∑ y : Bool,
          if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [y] ∧
              condProb1 p (Computability.prefixWord z i) [y] ≤ (s : ℝ)
          then (1 : ℕ) else 0 : ℕ) : ℝ)) : EReal)) atTop ∧
    limsup (fun n : ℕ ↦
      ((((∑ i ∈ Finset.Icc 1 n,
          if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
              condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ)
          then (1 : ℕ) else 0 : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range (n + 1), ∑ y : Bool,
          if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [y] ∧
              condProb1 p (Computability.prefixWord z i) [y] ≤ (s : ℝ)
          then (1 : ℕ) else 0 : ℕ) : ℝ)) : EReal)) atTop ≤ ((s : ℝ) : EReal) := by
  obtain ⟨hr_liminf, hs_limsup⟩ :=
    weaklyOptimal_condProb_frequency_bounds hp hopt hr hrs hs hg hfreq
  let ind : ℕ → ℕ := fun i ↦
    if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
        condProb1 p (Computability.prefixWord z i) [z i] ≤ (s : ℝ)
    then 1 else 0
  let num : ℕ → ℝ := fun n ↦ ((∑ i ∈ Finset.Icc 1 n, ind i : ℕ) : ℝ)
  let den : ℕ → ℝ := fun n ↦ (condProbIntervalCount p z r s (n + 1) : ℝ)
  let err : ℕ → ℝ := fun n ↦ (ind 0 : ℝ) / den n
  have hden_tend : Tendsto den atTop atTop := tendsto_condProbIntervalCount_atTop hg hfreq
  have herr_tend : Tendsto err atTop (𝓝 0) := hden_tend.const_div_atTop (ind 0 : ℝ)
  have hden_pos : ∀ᶠ n in atTop, 0 < den n := hden_tend.eventually_gt_atTop 0
  have hsplit : ∀ᶠ n in atTop,
      (confirmedCondProbRatio p z r s (n + 1) : EReal) =
        ((num n / den n : ℝ) : EReal) + (err n : EReal) := by
    refine hden_pos.mono fun n _ ↦ ?_
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hsum : confirmedCondProbCount p z r s (n + 1) =
        (∑ i ∈ Finset.Icc 1 n, ind i) + ind 0 := by
      rw [confirmedCondProbCount_def]
      exact (sum_Icc_one_add_zero ind n).symm
    rw [confirmedCondProbRatio_def, hsum, Nat.cast_add]
    dsimp only [num, den, err]
    rw [add_div]
  have hliminf_eq :
      liminf (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop =
        liminf (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop := by
    have hle1 : liminf (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop ≤
        liminf (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop := by
      refine le_of_forall_lt fun a ha ↦ ?_
      obtain ⟨aR, ha_aR, haR_lim⟩ := EReal.exists_between_coe_real ha
      have h1 : ∀ᶠ n in atTop, (aR : EReal) < ((num n / den n : ℝ) : EReal) :=
        eventually_lt_of_lt_liminf haR_lim
      have hnn2 : ∀ n : ℕ, (0 : EReal) ≤ (err n : EReal) := fun n ↦
        EReal.coe_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hle_ev : ∀ᶠ n in atTop,
          (aR : EReal) ≤ (confirmedCondProbRatio p z r s (n + 1) : EReal) := by
        refine (h1.and hsplit).mono fun n ⟨hn1, hn2⟩ ↦ ?_
        rw [hn2]
        exact le_trans hn1.le (le_add_of_nonneg_right (hnn2 n))
      exact ha_aR.trans_le (le_liminf_of_le (by isBoundedDefault) hle_ev)
    have hle2 : liminf (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop ≤
        liminf (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop := by
      refine le_of_forall_lt fun a ha ↦ ?_
      obtain ⟨aR, ha_aR, haR_lim⟩ := EReal.exists_between_coe_real ha
      obtain ⟨bR, haR_bR, hbR_lim⟩ := EReal.exists_between_coe_real haR_lim
      have h1 : ∀ᶠ n in atTop, (bR : EReal) < (confirmedCondProbRatio p z r s (n + 1) : EReal) :=
        eventually_lt_of_lt_liminf hbR_lim
      have hε : 0 < bR - aR := sub_pos.mpr (EReal.coe_lt_coe_iff.mp haR_bR)
      have h2 : ∀ᶠ n in atTop, err n < bR - aR :=
        (tendsto_order.mp herr_tend).2 (bR - aR) hε
      have hle_ev : ∀ᶠ n in atTop, (aR : EReal) ≤ ((num n / den n : ℝ) : EReal) := by
        refine (h1.and (h2.and hsplit)).mono fun n ⟨hn1, hn2, hns⟩ ↦ ?_
        rw [hns, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hn1
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact ha_aR.trans_le (le_liminf_of_le (by isBoundedDefault) hle_ev)
    exact le_antisymm hle2 hle1
  have hlimsup_eq :
      limsup (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop =
        limsup (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop := by
    have hle1 : limsup (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop ≤
        limsup (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop := by
      refine limsup_le_limsup ?_
      refine hsplit.mono fun n hn ↦ ?_
      rw [hn]
      exact le_add_of_nonneg_right
        (EReal.coe_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hle2 : limsup (fun n : ℕ ↦ (confirmedCondProbRatio p z r s (n + 1) : EReal)) atTop ≤
        limsup (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop := by
      refine le_of_forall_gt fun b hb ↦ ?_
      obtain ⟨bR, hlim_bR, hbR_b⟩ := EReal.exists_between_coe_real hb
      obtain ⟨aR, hlim_aR, haR_bR⟩ := EReal.exists_between_coe_real hlim_bR
      have h1 : ∀ᶠ n in atTop, ((num n / den n : ℝ) : EReal) < (aR : EReal) :=
        eventually_lt_of_limsup_lt hlim_aR
      have hε : 0 < bR - aR := sub_pos.mpr (EReal.coe_lt_coe_iff.mp haR_bR)
      have h2 : ∀ᶠ n in atTop, err n < bR - aR :=
        (tendsto_order.mp herr_tend).2 (bR - aR) hε
      have hle_ev : ∀ᶠ n in atTop,
          (confirmedCondProbRatio p z r s (n + 1) : EReal) ≤ (bR : EReal) := by
        refine (h1.and (h2.and hsplit)).mono fun n ⟨hn1, hn2, hns⟩ ↦ ?_
        rw [hns, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hn1R : num n / den n < aR := EReal.coe_lt_coe_iff.mp hn1
        linarith
      exact (limsup_le_of_le (by isBoundedDefault) hle_ev).trans_lt hbR_b
    exact le_antisymm hle2 hle1
  simp_rw [← condProbIntervalCount_def]
  change ((r : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop ∧
    limsup (fun n : ℕ ↦ ((num n / den n : ℝ) : EReal)) atTop ≤ ((s : ℝ) : EReal)
  rw [← hliminf_eq, ← hlimsup_eq]
  exact ⟨hr_liminf, hs_limsup⟩

private def bernoulli34Rat (x : List Bool) : ℚ :=
  ((3 ^ x.count true : ℕ) : ℚ) / ((4 ^ x.length : ℕ) : ℚ)

private lemma bernoulli34Rat_nil : bernoulli34Rat [] = 1 := by
  norm_num [bernoulli34Rat]

private lemma bernoulli34Rat_append_singleton (x : List Bool) (b : Bool) :
    bernoulli34Rat (x ++ [b]) = bernoulli34Rat x * (if b then (3 / 4 : ℚ) else (1 / 4 : ℚ)) := by
  simp only [bernoulli34Rat, List.count_append, List.length_append, List.length_singleton]
  cases b
  · simp [pow_succ]; ring
  · simp [pow_succ]; ring

private lemma bernoulli34Rat_pos (x : List Bool) : 0 < bernoulli34Rat x := by
  rw [bernoulli34Rat]
  positivity

private lemma bernoulli34Rat_le_one (x : List Bool) : bernoulli34Rat x ≤ 1 := by
  rw [bernoulli34Rat, div_le_one (by positivity)]
  have hcnt : x.count true ≤ x.length := List.count_le_length
  have hpow1 : 3 ^ x.count true ≤ 3 ^ x.length := Nat.pow_le_pow_right (by omega) hcnt
  have hpow2 : 3 ^ x.length ≤ 4 ^ x.length := Nat.pow_le_pow_left (by omega) x.length
  exact_mod_cast hpow1.trans hpow2

private lemma computable_count_true : Computable (fun x : List Bool ↦ x.count true) := by
  have hfold : Computable (fun x : List Bool ↦
      x.foldl (fun acc b ↦ if b then acc + 1 else acc) 0) :=
    (Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.cond (Primrec.snd.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).to₂).to_comp.of_eq fun x ↦ by
      simp [Bool.cond_eq_ite]
  refine hfold.of_eq fun x ↦ ?_
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.count_append]
    cases b <;> simp [ih]

private lemma computable_bernoulli34Rat : Computable bernoulli34Rat := by
  have hnum : Computable (fun x : List Bool ↦ (3 : ℚ) ^ x.count true) :=
    Computability.computable_rat_pow.comp (Computable.const (3 : ℚ)) computable_count_true
  have hden : Computable (fun x : List Bool ↦ (4 : ℚ) ^ x.length) :=
    Computability.computable_rat_pow.comp (Computable.const (4 : ℚ))
      Primrec.list_length.to_comp
  refine (Computability.computable_rat_div.comp hnum hden).of_eq fun x ↦ ?_
  simp [bernoulli34Rat]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 11**
(`weaklyOptimal_condProb_frequency_bounds` and `weaklyOptimal_condProb_frequency_bounds_from_one`):
using the biased `(3/4, 1/4)` Bernoulli distribution `p`, a sequence `z` relatively random (hence
weakly optimal) for `p`, `[r, s] = [3/4, 3/4] ⊆ (1/2, 1)`, and `g n = n + 1`, all hypotheses hold
simultaneously with `condProbIntervalCount p z r s (n + 1) = n + 1`. -/
theorem weaklyOptimal_condProb_frequency_bounds_nonvacuity :
    ∃ (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℚ) (g : ℕ → ℕ),
      IsRationalComputableDist p ∧
      IsWeaklyOptimalFor p z ∧
      (1 / 2 : ℚ) < r ∧ r ≤ s ∧ s < 1 ∧
      IsGrowthFunction g ∧
      (0 : EReal) < liminf (fun n : ℕ ↦
        (((condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ)) : EReal)) atTop := by
  let p : List Bool → ℝ := fun x ↦ (bernoulli34Rat x : ℝ)
  have hp_pos : ∀ x : List Bool, 0 < p x := fun x ↦ Rat.cast_pos.mpr (bernoulli34Rat_pos x)
  have hp_dist : IsSeqDistribution p := by
    refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr
      ⟨isPredictor_iff.mpr ⟨fun x ↦ ⟨(hp_pos x).le, ?_⟩, fun x ↦ ?_⟩, fun x ↦ ?_⟩,
      by simp [p, bernoulli34Rat_nil]⟩
    · have hle : (bernoulli34Rat x : ℝ) ≤ ((1 : ℚ) : ℝ) :=
        Rat.cast_le (K := ℝ).mpr (bernoulli34Rat_le_one x)
      simpa [p] using hle
    · simp only [p, bernoulli34Rat_append_singleton, Rat.cast_mul]
      have hnn : 0 ≤ (bernoulli34Rat x : ℝ) := (hp_pos x).le
      norm_num; linarith
    · simp only [p, bernoulli34Rat_append_singleton, Rat.cast_mul]
      norm_num; ring
  have hp_rat : IsRationalComputableDist p :=
    isRationalComputableDist_iff.mpr ⟨hp_dist, bernoulli34Rat, computable_bernoulli34Rat,
      fun _ ↦ rfl⟩
  have hp_rec : IsRecursiveSeqDist p :=
    isRecursiveSeqDist_iff.mpr ⟨hp_dist, isRecursiveRealFn_iff.mpr
      ⟨fun x _ ↦ bernoulli34Rat x, (computable_bernoulli34Rat.comp Computable.fst).to₂,
        fun x _ ↦ by simp [p]⟩⟩
  obtain ⟨z, _, _, hopt⟩ := exists_isMLRandomRel_of_pos hp_rec hp_pos
  let r : ℚ := 3 / 4
  let s : ℚ := 3 / 4
  let g : ℕ → ℕ := fun n ↦ n + 1
  have hg : IsGrowthFunction g := isGrowthFunction_iff.mpr
    ⟨Computable.succ, fun _ _ h ↦ Nat.succ_le_succ h, fun B ↦ ⟨B, by simp [g]⟩⟩
  refine ⟨p, z, r, s, g, hp_rat, hopt, by norm_num [r], le_rfl, by norm_num [s], hg, ?_⟩
  have hcond_t : ∀ x : List Bool, condProb1 p x [true] = (3 / 4 : ℝ) := fun x ↦ by
    have hpx : (bernoulli34Rat x : ℝ) ≠ 0 := (hp_pos x).ne'
    simp only [condProb1_apply, p, bernoulli34Rat_append_singleton, Rat.cast_mul, ↓reduceIte]
    rw [mul_div_cancel_left₀ _ hpx]
    norm_num
  have hcond_f : ∀ x : List Bool, condProb1 p x [false] = (1 / 4 : ℝ) := fun x ↦ by
    have hpx : (bernoulli34Rat x : ℝ) ≠ 0 := (hp_pos x).ne'
    simp only [condProb1_apply, p, bernoulli34Rat_append_singleton, Rat.cast_mul,
      Bool.false_eq_true, ↓reduceIte]
    rw [mul_div_cancel_left₀ _ hpx]
    norm_num
  have hcnt : ∀ n : ℕ, condProbIntervalCount p z r s (n + 1) = n + 1 := fun n ↦ by
    rw [condProbIntervalCount_def]
    have hstep : ∀ i : ℕ, (∑ w : Bool,
        if (r : ℝ) ≤ condProb1 p (Computability.prefixWord z i) [w] ∧
            condProb1 p (Computability.prefixWord z i) [w] ≤ (s : ℝ) then 1 else 0) = 1 := by
      intro i
      rw [Fintype.sum_bool, hcond_t, hcond_f]
      norm_num [r, s]
    simp_rw [hstep]
    simp
  have hratio : ∀ n : ℕ,
      (((condProbIntervalCount p z r s (n + 1) : ℝ) / (g n : ℝ)) : EReal) = 1 := fun n ↦ by
    rw [hcnt n]
    have hgn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiv : ((n + 1 : ℕ) : ℝ) / (g n : ℝ) = 1 := by
      simpa [g] using div_self hgn
    exact EReal.coe_eq_coe_iff.mpr hdiv
  simp_rw [hratio, liminf_const]
  exact EReal.coe_pos.mpr zero_lt_one

end Papers.arxiv_2401_13066
