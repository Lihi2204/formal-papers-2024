module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khalid Imam Rahmani, "Rahmani
   Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity",
   arXiv:2402.19107, https://arxiv.org/abs/2402.19107. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
public import Papers.arxiv_2402_19107.AverageCase
import Mathlib.Data.Nat.Log

/-!
# Comparison-Query Complexity and Joint Non-Vacuity Witnesses for `arXiv:2402.19107`

This module formalizes `RAHMANI-SORT` as a comparison-query decision tree
`rahmaniSortQ : List α → FreeM (LEQuery α) (List α)` in Cslib's `Cslib.Query` framework,
linking Section 1 / Section 2.3 (`paper.md:20, 67`) to the information-theoretic
`⌈log₂(n!)⌉` lower bound for comparison-based sorting and to Cslib's `insertionSort` and
`mergeSort`. It also records concrete unconditional non-degenerate witnesses establishing
non-vacuity of all local predicates and weight structures.

## Main results

* `rahmaniSortQ`: `FreeM (LEQuery α)` comparison-query model of `RAHMANI-SORT`.
* `rahmaniSortQ_isSort`: `rahmaniSortQ` satisfies `Cslib.Query.IsSort`.
* `rahmaniSortQ_upperBound`: `RAHMANI-SORT` has comparison-query upper bound
  `2 * n * (Nat.log 2 n + 2)` (`O(n log n)`).
* `rahmaniSortQ_lowerBound`: over any `[Infinite α]`, `RAHMANI-SORT` satisfies Cslib's
  information-theoretic lower bound `Nat.clog 2 (Nat.factorial n)` (`Ω(n log n)`).
* `rahmaniSortQ_eval_eq_rahmaniSort`, `rahmaniSortQ_eval_eq_insertionSort`, and
  `rahmaniSortQ_eval_eq_mergeSort`: extensional agreement under any linear order.
* `nonvacuous_paper_predicates`: concrete non-degenerate witnesses for `IsPartialOrderRel`,
  `IsValidSortResult`, `IsStableSortOn`, `RahmaniWeights.Positive`, and
  `InsertionWeights.Positive`.
-/

public section

namespace Papers.arxiv_2402_19107

open Cslib Cslib.Query

/-! ### Comparison-Query Decision Tree for `RAHMANI-SORT` -/

/-- Comparison-query model of `ISEARCH(a, lower, upper, key)` in `FreeM (LEQuery α) ℕ`
(1-based bounds `1 ≤ lower`, `upper ≤ a.length`). -/
def iSearchQ {α : Type} (a : List α) (x : α) (lower upper : ℕ)
    (hlo : 1 ≤ lower) (hup : upper ≤ a.length) : FreeM (LEQuery α) ℕ :=
  if hle : lower ≤ upper then
    let mid := (lower + upper) / 2
    have hmid_idx : mid - 1 < a.length := by omega
    do
      let c1 ← LEQuery.ask x a[mid - 1]
      if c1 then
        let c2 ← LEQuery.ask a[mid - 1] x
        if c2 then
          pure (mid + 1)
        else
          iSearchQ a x lower (mid - 1) hlo (by omega)
      else
        iSearchQ a x (mid + 1) upper (by omega) hup
  else
    pure lower
termination_by upper + 1 - lower
decreasing_by all_goals omega

/-- Unfolding equation for `iSearchQ` when `lower > upper`. -/
theorem iSearchQ_of_gt {α : Type} (a : List α) (x : α) {lower upper : ℕ}
    (hlo : 1 ≤ lower) (hup : upper ≤ a.length) (hgt : ¬ lower ≤ upper) :
    iSearchQ a x lower upper hlo hup = pure lower := by
  rw [iSearchQ, dite_eq_right_of_eq_false (eq_false hgt)]

/-- Unfolding equation for `iSearchQ` when `lower ≤ upper`. -/
theorem iSearchQ_of_le {α : Type} (a : List α) (x : α) {lower upper : ℕ}
    (hlo : 1 ≤ lower) (hup : upper ≤ a.length) (hle : lower ≤ upper) :
    iSearchQ a x lower upper hlo hup =
      (let mid := (lower + upper) / 2
      have hmid_idx : mid - 1 < a.length := by omega
      do
        let c1 ← LEQuery.ask x a[mid - 1]
        if c1 then
          let c2 ← LEQuery.ask a[mid - 1] x
          if c2 then
            pure (mid + 1)
          else
            iSearchQ a x lower (mid - 1) hlo (by omega)
        else
          iSearchQ a x (mid + 1) upper (by omega) hup) := by
  rw [iSearchQ, dite_eq_left_of_eq_true (eq_true hle)]

/-- One outer iteration of `RAHMANI-SORT` in the comparison-query monad `FreeM (LEQuery α)`. -/
def rahmaniStepQ {α : Type} (a : List α) (i₀ : ℕ) (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    FreeM (LEQuery α) (List α) := do
  let cEnd ← LEQuery.ask (a[i₀ - 1]'(by omega)) a[i₀]
  if cEnd then
    pure a
  else
    let cFirst ← LEQuery.ask a[i₀] (a[0]'(by omega))
    if cFirst then
      pure (((shiftLoop a 0 i₀ hi).ret).set 0 a[i₀])
    else
      let j ← iSearchQ a a[i₀] 1 i₀ (le_refl 1) (le_of_lt hi)
      let j₀ := min (j - 1) i₀
      pure (((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀])

/-- Outer loop of `RAHMANI-SORT` in `FreeM (LEQuery α)`, parameterized by remaining step count. -/
def rahmaniLoopQ {α : Type} : List α → ℕ → ℕ → FreeM (LEQuery α) (List α)
  | a, _, 0 => pure a
  | a, i₀, steps + 1 =>
    if h : 1 ≤ i₀ ∧ i₀ < a.length then do
      let a' ← rahmaniStepQ a i₀ h.1 h.2
      rahmaniLoopQ a' (i₀ + 1) steps
    else
      pure a

/-- Full `RAHMANI-SORT` comparison-query program in `FreeM (LEQuery α)`. -/
def rahmaniSortQ {α : Type} (a : List α) : FreeM (LEQuery α) (List α) :=
  rahmaniLoopQ a 1 (a.length - 1)

/-! ### Bounds, Correctness (`Cslib.Query.IsSort`), and Query Complexity -/

private theorem iSearchQ_countQueries_le {α : Type} (a : List α) (x : α)
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (lower upper : ℕ) (hlo : 1 ≤ lower) (hup : upper ≤ a.length),
      (iSearchQ a x lower upper hlo hup).countQueries oracle ≤
        2 * (Nat.log 2 (upper + 1 - lower) + 1) := by
  intro lower upper hlo hup
  suffices h : ∀ d lower upper (hlo : 1 ≤ lower) (hup : upper ≤ a.length),
      upper + 1 - lower = d →
      (iSearchQ a x lower upper hlo hup).countQueries oracle ≤ 2 * (Nat.log 2 d + 1) from
    h _ lower upper hlo hup rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lower upper hlo hup hd
    by_cases hle : lower ≤ upper
    · rw [iSearchQ_of_le a x hlo hup hle]
      have hmid_eq : (lower + upper) / 2 = lower + (upper - lower) / 2 := by omega
      have hlog_step : ∀ d', d' ≤ d / 2 → 1 ≤ d →
          Nat.log 2 d' + 1 ≤ Nat.log 2 d ∨ d' = 0 := by
        intro d' hd' hd1
        by_cases h0 : d' = 0
        · exact Or.inr h0
        · left
          have h1 : 2 ≤ d := by omega
          have h2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
            rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h1]
          have h3 : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hd'
          omega
      simp only [FreeM.countQueries_bind, LEQuery.eval_ask, FreeM.countQueries_lift]
      by_cases hc1 : oracle (.le x a[(lower + upper) / 2 - 1]) = true
      · simp only [hc1, ↓reduceIte, FreeM.countQueries_bind, LEQuery.eval_ask,
          FreeM.countQueries_lift]
        by_cases hc2 : oracle (.le a[(lower + upper) / 2 - 1] x) = true
        · simp only [hc2, ↓reduceIte, FreeM.countQueries_pure]
          omega
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          set d' := (lower + upper) / 2 - 1 + 1 - lower
          have hd'_le : d' ≤ d / 2 := by omega
          have hrec := ih d' (by omega) lower ((lower + upper) / 2 - 1) hlo (by omega) rfl
          rcases hlog_step d' hd'_le (by omega) with hlg | h0
          · omega
          · have hgt : ¬ lower ≤ (lower + upper) / 2 - 1 := by omega
            rw [iSearchQ_of_gt a x hlo (by omega) hgt, FreeM.countQueries_pure]
            omega
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        set d' := upper + 1 - ((lower + upper) / 2 + 1)
        have hd'_le : d' ≤ d / 2 := by omega
        have hrec := ih d' (by omega) ((lower + upper) / 2 + 1) upper (by omega) hup rfl
        rcases hlog_step d' hd'_le (by omega) with hlg | h0
        · omega
        · have hgt : ¬ (lower + upper) / 2 + 1 ≤ upper := by omega
          rw [iSearchQ_of_gt a x (by omega) hup hgt, FreeM.countQueries_pure]
          omega
    · rw [iSearchQ_of_gt a x hlo hup hle, FreeM.countQueries_pure]
      omega

private theorem pairwise_take_rel_mono {α : Type} {r : α → α → Prop}
    [Std.Total r] {a : List α} {i₀ : ℕ} (hi₀ : i₀ ≤ a.length)
    (hsort : (a.take i₀).Pairwise r) {p q : ℕ} (hp : p < i₀) (hq : q < i₀) (hpq : p ≤ q) :
    r (a[p]'(by omega)) (a[q]'(by omega)) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact (Std.Total.total (r := r) (a[p]'(by omega)) (a[p]'(by omega))).elim id id
  · have hpw := List.pairwise_iff_getElem.mp hsort p q (by simp; omega) (by simp; omega) hlt
    simpa only [List.getElem_take] using hpw

private theorem iSearchQ_sorted_spec {α : Type} (a : List α) (x : α)
    (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (horacle : ∀ u v, oracle (.le u v) = decide (r u v))
    {i₀ : ℕ} (hi₀ : i₀ ≤ a.length) (hsort : (a.take i₀).Pairwise r) :
    ∀ (lower upper : ℕ) (hlo : 1 ≤ lower) (_hlo_le : lower ≤ i₀ + 1) (_hup : upper ≤ i₀)
      (_hL : ∀ (m : ℕ) (_hm : m < lower - 1) (_hmi : m < i₀), r (a[m]'(by omega)) x)
      (_hR : ∀ (m : ℕ), upper ≤ m → (hm : m < i₀) → r x (a[m]'(by omega))),
      let j := (iSearchQ a x lower upper hlo (by omega)).eval oracle
      1 ≤ j ∧ j ≤ i₀ + 1 ∧
        (∀ (m : ℕ) (_hm : m < j - 1) (_hmi : m < i₀), r (a[m]'(by omega)) x) ∧
        (∀ (m : ℕ), j - 1 ≤ m → (hm : m < i₀) → r x (a[m]'(by omega))) := by
  intro lower upper hlo hlo_le hup hL hR
  suffices h : ∀ d lower upper (hlo : 1 ≤ lower) (_hlo_le : lower ≤ i₀ + 1) (hup : upper ≤ i₀)
      (_hL : ∀ (m : ℕ) (_hm : m < lower - 1) (_hmi : m < i₀), r (a[m]'(by omega)) x)
      (_hR : ∀ (m : ℕ), upper ≤ m → (hm : m < i₀) → r x (a[m]'(by omega))),
      upper + 1 - lower = d →
      let j := (iSearchQ a x lower upper hlo (by omega)).eval oracle
      1 ≤ j ∧ j ≤ i₀ + 1 ∧
        (∀ (m : ℕ) (_hm : m < j - 1) (_hmi : m < i₀), r (a[m]'(by omega)) x) ∧
        (∀ (m : ℕ), j - 1 ≤ m → (hm : m < i₀) → r x (a[m]'(by omega))) from
    h _ lower upper hlo hlo_le hup hL hR rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lower upper hlo hlo_le hup hL hR hd
    by_cases hle : lower ≤ upper
    · rw [iSearchQ_of_le a x hlo (by omega) hle]
      simp only [FreeM.eval_bind, LEQuery.eval_ask, horacle]
      by_cases hr1 : r x (a[(lower + upper) / 2 - 1]'(by omega))
      · simp only [decide_eq_true hr1, ↓reduceIte, FreeM.eval_bind, LEQuery.eval_ask, horacle]
        by_cases hr2 : r (a[(lower + upper) / 2 - 1]'(by omega)) x
        · simp only [decide_eq_true hr2, ↓reduceIte, FreeM.eval_pure]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro m hm hmi
            exact IsTrans.trans _ _ _
              (pairwise_take_rel_mono hi₀ hsort hmi (by omega) (by omega)) hr2
          · intro m hm hmi
            exact IsTrans.trans _ _ _ hr1
              (pairwise_take_rel_mono hi₀ hsort (by omega) hmi (by omega))
        · simp only [decide_eq_false hr2, Bool.false_eq_true, ↓reduceIte]
          refine ih ((lower + upper) / 2 - 1 + 1 - lower) (by omega) lower
            ((lower + upper) / 2 - 1) hlo hlo_le (by omega) hL ?_ rfl
          intro m hm hmi
          exact IsTrans.trans _ _ _ hr1
            (pairwise_take_rel_mono hi₀ hsort (by omega) hmi (by omega))
      · simp only [decide_eq_false hr1, Bool.false_eq_true, ↓reduceIte]
        have hr_rev : r (a[(lower + upper) / 2 - 1]'(by omega)) x :=
          (Std.Total.total (r := r) x (a[(lower + upper) / 2 - 1]'(by omega))).resolve_left hr1
        refine ih (upper + 1 - ((lower + upper) / 2 + 1)) (by omega) ((lower + upper) / 2 + 1)
          upper (by omega) (by omega) hup ?_ hR rfl
        intro m hm hmi
        exact IsTrans.trans _ _ _
          (pairwise_take_rel_mono hi₀ hsort hmi (by omega) (by omega)) hr_rev
    · rw [iSearchQ_of_gt a x hlo (by omega) hle]
      simp only [FreeM.eval_pure]
      exact ⟨hlo, hlo_le, hL, fun m hm hmi ↦ hR m (by omega) hmi⟩

private theorem rahmaniStepQ_perm {α : Type} (a : List α) {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hi : i₀ < a.length) (oracle : {ι : Type} → LEQuery α ι → ι) :
    ((rahmaniStepQ a i₀ h1 hi).eval oracle).Perm a := by
  unfold rahmaniStepQ
  simp only [FreeM.eval_bind, LEQuery.eval_ask]
  by_cases hcEnd : oracle (.le a[i₀ - 1] a[i₀]) = true
  · simp only [hcEnd, ↓reduceIte, FreeM.eval_pure]
    exact List.Perm.refl a
  · simp only [hcEnd, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, LEQuery.eval_ask]
    by_cases hcFirst : oracle (.le a[i₀] a[0]) = true
    · simp only [hcFirst, ↓reduceIte, FreeM.eval_pure]
      exact shiftInsert_perm a (Nat.zero_le i₀) hi
    · simp only [hcFirst, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
      exact shiftInsert_perm a (Nat.min_le_right _ i₀) hi

private theorem rahmaniStepQ_sorted {α : Type} (a : List α) {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hi : i₀ < a.length) (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (horacle : ∀ u v, oracle (.le u v) = decide (r u v))
    (hpref : (a.take i₀).Pairwise r) :
    (((rahmaniStepQ a i₀ h1 hi).eval oracle).take (i₀ + 1)).Pairwise r := by
  unfold rahmaniStepQ
  simp only [FreeM.eval_bind, LEQuery.eval_ask, horacle]
  by_cases hEnd : r (a[i₀ - 1]'(by omega)) a[i₀]
  · simp only [decide_eq_true hEnd, ↓reduceIte, FreeM.eval_pure]
    have htake : a.take (i₀ + 1) = a.take i₀ ++ [a[i₀]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    rw [htake, List.pairwise_append]
    refine ⟨hpref, List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv
    rw [List.mem_singleton] at hv; subst hv
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨m, hm, rfl⟩
    simp only [List.length_take] at hm
    rw [List.getElem_take]
    exact IsTrans.trans _ _ _
      (pairwise_take_rel_mono (le_of_lt hi) hpref (by omega) (by omega) (by omega)) hEnd
  · simp only [decide_eq_false hEnd, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind,
      LEQuery.eval_ask, horacle]
    by_cases hFirst : r a[i₀] (a[0]'(by omega))
    · simp only [decide_eq_true hFirst, ↓reduceIte, FreeM.eval_pure]
      exact shiftInsert_pairwise_take a (Nat.zero_le i₀) hi hpref
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
        (fun m _ hmi ↦ IsTrans.trans _ _ _ hFirst
          (pairwise_take_rel_mono (le_of_lt hi) hpref (by omega) hmi (Nat.zero_le m)))
    · simp only [decide_eq_false hFirst, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind,
        FreeM.eval_pure]
      have hsr := iSearchQ_sorted_spec a a[i₀] oracle r horacle (le_of_lt hi) hpref 1 i₀
        (le_refl 1) (by omega) (le_refl i₀) (fun _ hm _ ↦ absurd hm (Nat.not_lt_zero _))
        (fun _ hm hmi ↦ absurd hm (by omega))
      rcases hsr with ⟨hj1, hji, hL, hR⟩
      set j := (iSearchQ a a[i₀] 1 i₀ (le_refl 1) (le_of_lt hi)).eval oracle
      have hmin : min (j - 1) i₀ = j - 1 := Nat.min_eq_left (by omega)
      rw [hmin]
      exact shiftInsert_pairwise_take a (by omega) hi hpref (fun m hm ↦ hL m hm (by omega)) hR

private theorem rahmaniStepQ_countQueries_le {α : Type} (a : List α) {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hi : i₀ < a.length) (oracle : {ι : Type} → LEQuery α ι → ι) :
    (rahmaniStepQ a i₀ h1 hi).countQueries oracle ≤ 2 * (Nat.log 2 a.length + 2) := by
  unfold rahmaniStepQ
  simp only [FreeM.countQueries_bind, LEQuery.eval_ask, FreeM.countQueries_lift]
  by_cases hcEnd : oracle (.le a[i₀ - 1] a[i₀]) = true
  · simp only [hcEnd, ↓reduceIte, FreeM.countQueries_pure]
    omega
  · simp only [hcEnd, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind, LEQuery.eval_ask,
      FreeM.countQueries_lift]
    by_cases hcFirst : oracle (.le a[i₀] a[0]) = true
    · simp only [hcFirst, ↓reduceIte, FreeM.countQueries_pure]
      omega
    · simp only [hcFirst, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind,
        FreeM.countQueries_pure]
      have hq := iSearchQ_countQueries_le a a[i₀] oracle 1 i₀ (le_refl 1) (le_of_lt hi)
      have hlg : Nat.log 2 (i₀ + 1 - 1) ≤ Nat.log 2 a.length :=
        Nat.log_mono_right (by omega)
      omega

private theorem rahmaniLoopQ_perm {α : Type} :
    ∀ (steps : ℕ) (a : List α) (i₀ : ℕ) (oracle : {ι : Type} → LEQuery α ι → ι),
      ((rahmaniLoopQ a i₀ steps).eval oracle).Perm a
  | 0, a, _, _ => by simp [rahmaniLoopQ]
  | steps + 1, a, i₀, oracle => by
    unfold rahmaniLoopQ
    by_cases h : 1 ≤ i₀ ∧ i₀ < a.length
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      simp only [FreeM.eval_bind]
      exact (rahmaniLoopQ_perm steps _ (i₀ + 1) oracle).trans (rahmaniStepQ_perm a h.1 h.2 oracle)
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp

private theorem rahmaniLoopQ_sorted {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (horacle : ∀ u v, oracle (.le u v) = decide (r u v)) :
    ∀ (steps : ℕ) (a : List α) (i₀ : ℕ),
      1 ≤ i₀ → i₀ + steps = a.length → (a.take i₀).Pairwise r →
      ((rahmaniLoopQ a i₀ steps).eval oracle).Pairwise r
  | 0, a, i₀, _, hsum, hpref => by
    simp only [rahmaniLoopQ, FreeM.eval_pure]
    have htake : a.take i₀ = a := List.take_of_length_le (by omega)
    rwa [htake] at hpref
  | steps + 1, a, i₀, h1, hsum, hpref => by
    have hi : i₀ < a.length := by omega
    have hcond : 1 ≤ i₀ ∧ i₀ < a.length := ⟨h1, hi⟩
    unfold rahmaniLoopQ
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    simp only [FreeM.eval_bind]
    have hlen' : ((rahmaniStepQ a i₀ h1 hi).eval oracle).length = a.length :=
      (rahmaniStepQ_perm a h1 hi oracle).length_eq
    exact rahmaniLoopQ_sorted oracle r horacle steps _ (i₀ + 1) (by omega) (by omega)
      (rahmaniStepQ_sorted a h1 hi oracle r horacle hpref)

private theorem rahmaniLoopQ_countQueries_le {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (steps : ℕ) (a : List α) (i₀ : ℕ),
      (rahmaniLoopQ a i₀ steps).countQueries oracle ≤ steps * (2 * (Nat.log 2 a.length + 2))
  | 0, a, _ => by simp [rahmaniLoopQ]
  | steps + 1, a, i₀ => by
    unfold rahmaniLoopQ
    by_cases h : 1 ≤ i₀ ∧ i₀ < a.length
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      simp only [FreeM.countQueries_bind]
      have hst := rahmaniStepQ_countQueries_le a h.1 h.2 oracle
      have hlen' : ((rahmaniStepQ a i₀ h.1 h.2).eval oracle).length = a.length :=
        (rahmaniStepQ_perm a h.1 h.2 oracle).length_eq
      have hrec := rahmaniLoopQ_countQueries_le oracle steps
        ((rahmaniStepQ a i₀ h.1 h.2).eval oracle) (i₀ + 1)
      rw [hlen'] at hrec
      have hmul : (steps + 1) * (2 * (Nat.log 2 a.length + 2)) =
          2 * (Nat.log 2 a.length + 2) + steps * (2 * (Nat.log 2 a.length + 2)) := by
        rw [Nat.succ_mul, Nat.add_comm]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false h), FreeM.countQueries_pure]
      exact Nat.zero_le _

/-- `rahmaniSortQ` is a valid comparison sort in Cslib's `Cslib.Query.IsSort` framework. -/
theorem rahmaniSortQ_isSort {α : Type} : IsSort (rahmaniSortQ (α := α)) where
  perm xs oracle := rahmaniLoopQ_perm (xs.length - 1) xs 1 oracle
  sorted xs oracle r _ _ _ horacle := by
    unfold rahmaniSortQ
    cases xs with
    | nil => simp [rahmaniLoopQ]
    | cons x xs' =>
      refine rahmaniLoopQ_sorted oracle r horacle xs'.length (x :: xs') 1 (le_refl 1)
        (by simp; omega) (by simp)

/-- Pointwise comparison-query upper bound for `rahmaniSortQ` under any oracle. -/
theorem rahmaniSortQ_countQueries_le {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (a : List α) :
    (rahmaniSortQ a).countQueries oracle ≤ 2 * a.length * (Nat.log 2 a.length + 2) := by
  unfold rahmaniSortQ
  have h1 := rahmaniLoopQ_countQueries_le oracle (a.length - 1) a 1
  have h2 : (a.length - 1) * (2 * (Nat.log 2 a.length + 2)) ≤
      a.length * (2 * (Nat.log 2 a.length + 2)) :=
    Nat.mul_le_mul_right _ (Nat.sub_le a.length 1)
  have h3 : a.length * (2 * (Nat.log 2 a.length + 2)) =
      2 * a.length * (Nat.log 2 a.length + 2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a.length 2]
  omega

/-- `RAHMANI-SORT` achieves an `O(n log n)` comparison-query `Cslib.Query.UpperBound`. -/
theorem rahmaniSortQ_upperBound {α : Type} :
    UpperBound (rahmaniSortQ (α := α)) List.length (fun n ↦ 2 * n * (Nat.log 2 n + 2)) := by
  refine UpperBound.of_pointwise ?_ (fun oracle xs ↦ rahmaniSortQ_countQueries_le oracle xs)
  intro m n hmn
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmn)
    (Nat.add_le_add_right (Nat.log_mono_right hmn) 2)

/-- Information-theoretic comparison-sorting lower bound (`paper.md:20, 67`): over any
`[Infinite α]`, `RAHMANI-SORT` satisfies `LowerBound _ List.length (fun n ↦ ⌈log₂(n!)⌉)`
directly via `Cslib.Query.IsSort.lowerBound_infinite`. -/
theorem rahmaniSortQ_lowerBound {α : Type} [Infinite α] :
    LowerBound (rahmaniSortQ (α := α)) List.length (fun n ↦ Nat.clog 2 (Nat.factorial n)) :=
  rahmaniSortQ_isSort.lowerBound_infinite

/-- Extensional agreement of `rahmaniSortQ` with `rahmaniSort` on any `[LinearOrder α]`. -/
theorem rahmaniSortQ_eval_eq_rahmaniSort {α : Type} [LinearOrder α] (a : List α) :
    (rahmaniSortQ a).eval (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) = rahmaniSort a := by
  have hp1 := rahmaniSortQ_isSort.perm a (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y)))
  have hs1 := rahmaniSortQ_isSort.sorted a (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y)))
    (· ≤ ·) (fun _ _ ↦ rfl)
  have hv := rahmaniSort_isValidSortResult a
  rw [isValidSortResult_iff] at hv
  exact (hp1.trans hv.1.symm).eq_of_pairwise' hs1 hv.2

/-- Extensional agreement of `rahmaniSortQ` with Cslib's `Cslib.Query.insertionSort`. -/
theorem rahmaniSortQ_eval_eq_insertionSort {α : Type} [LinearOrder α] (a : List α) :
    (rahmaniSortQ a).eval (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) =
      (Cslib.Query.insertionSort a).eval (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) :=
  rahmaniSortQ_isSort.eval_eq Cslib.Query.insertionSort_isSort (· ≤ ·)
    (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) (fun _ _ ↦ rfl) a

/-- Extensional agreement of `rahmaniSortQ` with Cslib's `Cslib.Query.mergeSort`. -/
theorem rahmaniSortQ_eval_eq_mergeSort {α : Type} [LinearOrder α] (a : List α) :
    (rahmaniSortQ a).eval (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) =
      (Cslib.Query.mergeSort a).eval (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) :=
  rahmaniSortQ_isSort.eval_eq Cslib.Query.mergeSort_isSort (· ≤ ·)
    (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y))) (fun _ _ ↦ rfl) a

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-degenerate non-vacuity witness for the core predicates and weight structures of
this formalization: `IsPartialOrderRel`, `IsValidSortResult` (on the 9-element Definition 2
example), `IsStableSortOn` (on `stableRahmaniSortBy` and `insertionSortBy`), distinct non-unit
`RahmaniWeights.Positive`, and distinct non-unit `InsertionWeights.Positive`. -/
theorem nonvacuous_paper_predicates :
    IsPartialOrderRel (α := ℕ) (· ≤ ·) ∧
      IsValidSortResult (· ≤ ·) ([13, 4, 1, 45, 30, 8, 10, 7, 5] : List ℕ)
        [1, 4, 5, 7, 8, 10, 13, 30, 45] ∧
      IsStableSortOn (α := ℕ × ℕ) Prod.fst (stableRahmaniSortBy Prod.fst) ∧
      IsStableSortOn (α := ℕ × ℕ) Prod.fst (insertionSortBy Prod.fst) ∧
      (⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12⟩ : RahmaniWeights).Positive ∧
      (⟨1, 2, 3, 4, 5, 6, 7⟩ : InsertionWeights).Positive := by
  refine ⟨isPartialOrderRel_le, ?_, stableRahmaniSortBy_stable Prod.fst,
    insertionSortBy_stable Prod.fst, ?_, ?_⟩
  · rw [← rahmaniSort_paper_example]
    exact rahmaniSort_isValidSortResult _
  · rw [RahmaniWeights.positive_iff]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [InsertionWeights.positive_iff]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2402_19107

end
