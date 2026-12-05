module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.AlgorithmLR

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Budget-Guided Online Execution of Algorithm LR

Online execution of Algorithm `LR` driven by a per-value left-direction budget `e : ℝ → ℕ`.
Used as the marked-request subroutine of Algorithm `DIVIDE_k` in Section 3 (`main.tex:217-251`)
of Csaba and Nagy-György, *On the Advice Complexity of Online Matching on the Line*
(`arXiv:2408.11161`), handling arbitrary coincident servers and requests without optimality loss.

## Main definitions

- `Papers.arxiv_2408_11161.lrLeftCount`, `lrEqCount`, `lrRightCount`: counts of requests at
  value `x` matched strictly left, equal, or strictly right in the monotone optimal matching.
- `Papers.arxiv_2408_11161.ValidLeftBudget`: invariant for a per-value left-direction budget.
- `Papers.arxiv_2408_11161.lrStepWithBudget` and `lrRunWithBudget`: online budget-guided
  execution of Algorithm `LR`.

## Main results

- `Papers.arxiv_2408_11161.lrRunWithBudget_optimal`: whenever `s` is monotone and `e` satisfies
  `ValidLeftBudget s r e`, `lrRunWithBudget s r e` produces a valid permutation matching, yields a
  valid `algorithmLR.HasRun`, and achieves exact `optimalCost s r`.
-/

public section

namespace Papers.arxiv_2408_11161

/-- Count of requests at value `x` matched strictly to their left in the monotone optimal matching
for monotone servers `s`. -/
noncomputable def lrLeftCount {m : ℕ} (s r : Fin m → ℝ) (x : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun k : Fin m ↦ r (Tuple.sort r k) = x ∧ s k < x).card

/-- Count of requests at value `x` matched to an equal server in the monotone optimal matching. -/
noncomputable def lrEqCount {m : ℕ} (s r : Fin m → ℝ) (x : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun k : Fin m ↦ r (Tuple.sort r k) = x ∧ s k = x).card

/-- Count of requests at value `x` matched strictly to their right in the monotone optimal matching.
-/
noncomputable def lrRightCount {m : ℕ} (s r : Fin m → ℝ) (x : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun k : Fin m ↦ r (Tuple.sort r k) = x ∧ x < s k).card

/-- `lrLeftCount + lrEqCount ≤ m`. -/
theorem lrLeftCount_add_lrEqCount_le {m : ℕ} (s r : Fin m → ℝ) (x : ℝ) :
    lrLeftCount s r x + lrEqCount s r x ≤ m := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun k : Fin m ↦ r (Tuple.sort r k) = x ∧ s k < x)
      (Finset.univ.filter fun k : Fin m ↦ r (Tuple.sort r k) = x ∧ s k = x) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  unfold lrLeftCount lrEqCount
  rw [← Finset.card_union_of_disjoint hdisj]
  calc (Finset.univ.filter _ ∪ Finset.univ.filter _).card ≤ Finset.univ.card :=
        Finset.card_le_univ _
    _ = m := Fintype.card_fin m

/-- `lrLeftCount s r x = 0` when no sorted rank at `x` has `s k < x`. -/
theorem lrLeftCount_eq_zero_of {m : ℕ} {s r : Fin m → ℝ} {x : ℝ}
    (h : ∀ k : Fin m, r (Tuple.sort r k) = x → ¬ (s k < x)) :
    lrLeftCount s r x = 0 := by
  classical
  rw [lrLeftCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hr, hs⟩
  exact h k hr hs

/-- `lrEqCount s r x = 0` when no sorted rank at `x` has `s k = x`. -/
theorem lrEqCount_eq_zero_of {m : ℕ} {s r : Fin m → ℝ} {x : ℝ}
    (h : ∀ k : Fin m, r (Tuple.sort r k) = x → s k ≠ x) :
    lrEqCount s r x = 0 := by
  classical
  rw [lrEqCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hr, hs⟩
  exact h k hr hs

/-- `lrRightCount s r x = 0` when no sorted rank at `x` has `x < s k`. -/
theorem lrRightCount_eq_zero_of {m : ℕ} {s r : Fin m → ℝ} {x : ℝ}
    (h : ∀ k : Fin m, r (Tuple.sort r k) = x → ¬ (x < s k)) :
    lrRightCount s r x = 0 := by
  classical
  rw [lrRightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hr, hs⟩
  exact h k hr hs

/-- `0 < lrRightCount s r x` whenever some sorted rank at `x` satisfies `x < s k`. -/
theorem lrRightCount_pos_of {m : ℕ} {s r : Fin m → ℝ} {x : ℝ} {k : Fin m}
    (hr : r (Tuple.sort r k) = x) (hs : x < s k) :
    0 < lrRightCount s r x := by
  classical
  exact Finset.card_pos.mpr ⟨k, by simp [hr, hs]⟩

/-- `lrLeftCount s r x ≤ m`. -/
theorem lrLeftCount_le_card {m : ℕ} (s r : Fin m → ℝ) (x : ℝ) : lrLeftCount s r x ≤ m :=
  le_trans (Nat.le_add_right _ _) (lrLeftCount_add_lrEqCount_le s r x)

/-- Invariant for a per-value left-direction budget `e : ℝ → ℕ` guiding `LR` online on an
instance `(s, r)` with monotone servers `s`. -/
def ValidLeftBudget {m : ℕ} (s r : Fin m → ℝ) (e : ℝ → ℕ) : Prop :=
  ∀ x : ℝ,
    (0 < lrRightCount s r x → 0 < lrLeftCount s r x → e x = lrLeftCount s r x) ∧
    (lrRightCount s r x = 0 → lrLeftCount s r x + lrEqCount s r x ≤ e x) ∧
    (lrLeftCount s r x = 0 → 0 < lrRightCount s r x → e x = 0)

/-- Characterization of `ValidLeftBudget`. -/
theorem validLeftBudget_iff {m : ℕ} {s r : Fin m → ℝ} {e : ℝ → ℕ} :
    ValidLeftBudget s r e ↔ ∀ x : ℝ,
      (0 < lrRightCount s r x → 0 < lrLeftCount s r x → e x = lrLeftCount s r x) ∧
      (lrRightCount s r x = 0 → lrLeftCount s r x + lrEqCount s r x ≤ e x) ∧
      (lrLeftCount s r x = 0 → 0 < lrRightCount s r x → e x = 0) :=
  Iff.rfl

/-- One online step of `LR` guided by a left-direction budget `e : ℝ → ℕ`, returning the chosen
server, the optional bit read by `LR`, and the updated budget. -/
noncomputable def lrStepWithBudget {m : ℕ} (s : Fin m → ℝ) (U : Finset (Fin m)) (x : ℝ)
    (hU : U.Nonempty) (e : ℝ → ℕ) : Fin m × Option Bool × (ℝ → ℕ) := by
  classical
  exact if hneed : lrNeedsBit s U x then
    if 0 < e x then
      (lrStepWithBit s U x hneed false, some false, Function.update e x (e x - 1))
    else
      (lrStepWithBit s U x hneed true, some true, e)
  else
    let j := lrStepNoBit s U x hU
    if s j < x then
      (j, none, Function.update e x (e x - 1))
    else
      (j, none, e)

/-- `lrStepWithBudget` always chooses an unmatched server in `U`. -/
theorem lrStepWithBudget_mem {m : ℕ} (s : Fin m → ℝ) (U : Finset (Fin m)) (x : ℝ)
    (hU : U.Nonempty) (e : ℝ → ℕ) :
    (lrStepWithBudget s U x hU e).1 ∈ U := by
  classical
  unfold lrStepWithBudget
  by_cases hneed : lrNeedsBit s U x
  · rw [dite_eq_left hneed]
    split_ifs
    · exact lrStepWithBit_mem s U x hneed false
    · exact lrStepWithBit_mem s U x hneed true
  · rw [dite_eq_right hneed]
    dsimp only
    split_ifs
    · exact lrStepNoBit_mem s U x hU
    · exact lrStepNoBit_mem s U x hU

/-- `lrStepWithBudget` commutes with strictly monotone server embeddings `f : Fin m → Fin n`. -/
private theorem lrStepWithBudget_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (hf : StrictMono f) (U : Finset (Fin m)) (x : ℝ) (hU : U.Nonempty) (e : ℝ → ℕ) :
    let res := lrStepWithBudget (s ∘ f) U x hU e
    lrStepWithBudget s (U.image f) x (hU.image f) e = (f res.1, res.2.1, res.2.2) := by
  classical
  dsimp only
  unfold lrStepWithBudget
  by_cases hneed : lrNeedsBit (s ∘ f) U x
  · rw [dite_eq_left ((lrNeedsBit_image_iff s f U x).mpr hneed), dite_eq_left hneed]
    split_ifs with hpos
    · simp only [Prod.mk.injEq, and_true]
      exact lrStepWithBit_image s f hf U x hneed false
    · simp only [Prod.mk.injEq, and_true]
      exact lrStepWithBit_image s f hf U x hneed true
  · rw [dite_eq_right ((lrNeedsBit_image_iff s f U x).not.mpr hneed), dite_eq_right hneed]
    dsimp only
    rw [lrStepNoBit_image s f hf U x hU]
    change (if (s ∘ f) (lrStepNoBit (s ∘ f) U x hU) < x then _ else _) = _
    split_ifs <;> rfl

/-- Online execution of `LR` on `k` requests given current unmatched server set `U` (of size `≥ k`)
and current left-budget `e`, returning the chosen server for each request. -/
noncomputable def lrRunFrom {m : ℕ} (s : Fin m → ℝ) :
    ∀ {k : ℕ} (U : Finset (Fin m)), k ≤ U.card → (ℝ → ℕ) → (Fin k → ℝ) → Fin k → Fin m
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, U, hcard, e, r =>
    let hU : U.Nonempty := Finset.card_pos.mp (by omega)
    let res := lrStepWithBudget s U (r 0) hU e
    let hcard' : k ≤ (U.erase res.1).card := by
      rw [Finset.card_erase_of_mem (lrStepWithBudget_mem s U (r 0) hU e)]
      omega
    Fin.cases res.1 (lrRunFrom s (U.erase res.1) hcard' res.2.2 (r ∘ Fin.succ))

/-- Full online execution of `LR` with left-budget `e` on `m` servers and `m` requests. -/
noncomputable def lrRunWithBudget {m : ℕ} (s r : Fin m → ℝ) (e : ℝ → ℕ) : Fin m → Fin m :=
  lrRunFrom s Finset.univ (by simp) e r

/-- `lrRunFrom` commutes with strictly monotone server embeddings `f : Fin m → Fin n`. -/
private theorem lrRunFrom_image {m n : ℕ} (s : Fin n → ℝ) (f : Fin m → Fin n)
    (hf : StrictMono f) :
    ∀ {k : ℕ} (U : Finset (Fin m)) (hcard : k ≤ U.card) (e : ℝ → ℕ) (r : Fin k → ℝ) (i : Fin k),
      lrRunFrom s (U.image f) (by rw [Finset.card_image_of_injective U hf.injective]; exact hcard)
        e r i = f (lrRunFrom (s ∘ f) U hcard e r i)
  | 0, _, _, _, _, i => Fin.elim0 i
  | k + 1, U, hcard, e, r, i => by
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    have hstep := lrStepWithBudget_image s f hf U (r 0) hU e
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (lrStepWithBudget s (U.image f) (r 0) _ e).1 =
        f (lrStepWithBudget (s ∘ f) U (r 0) hU e).1
      rw [hstep]
    · change lrRunFrom s ((U.image f).erase (lrStepWithBudget s (U.image f) (r 0) _ e).1) _
          (lrStepWithBudget s (U.image f) (r 0) _ e).2.2 (r ∘ Fin.succ) j =
        f (lrRunFrom (s ∘ f) (U.erase (lrStepWithBudget (s ∘ f) U (r 0) hU e).1) _
          (lrStepWithBudget (s ∘ f) U (r 0) hU e).2.2 (r ∘ Fin.succ) j)
      set res := lrStepWithBudget (s ∘ f) U (r 0) hU e
      have herase : (U.image f).erase (lrStepWithBudget s (U.image f) (r 0) (hU.image f) e).1 =
          (U.erase res.1).image f := by
        rw [hstep, Finset.image_erase hf.injective]
      have hcard' : k ≤ (U.erase res.1).card := by
        rw [Finset.card_erase_of_mem (lrStepWithBudget_mem (s ∘ f) U (r 0) hU e)]
        omega
      have hrec := lrRunFrom_image s f hf (U.erase res.1) hcard' res.2.2 (r ∘ Fin.succ) j
      have hbud : (lrStepWithBudget s (U.image f) (r 0) (hU.image f) e).2.2 = res.2.2 := by
        rw [hstep]
      simpa only [herase, hbud] using hrec

/-- Forward step-by-step online state of `LR` with left-budget starting from `(U₀, e₀)`. -/
noncomputable def lrBudgetReplayFrom {m : ℕ} (s : Fin m → ℝ) (U₀ : Finset (Fin m)) (e₀ : ℝ → ℕ) :
    (k : ℕ) → (Fin k → ℝ) → Finset (Fin m) × (ℝ → ℕ)
  | 0, _ => (U₀, e₀)
  | k + 1, rPref =>
    let prev := lrBudgetReplayFrom s U₀ e₀ k (fun j ↦ rPref j.castSucc)
    if hU : prev.1.Nonempty then
      let res := lrStepWithBudget s prev.1 (rPref (Fin.last k)) hU prev.2
      (prev.1.erase res.1, res.2.2)
    else
      prev

/-- Forward step-by-step online state of `LR` with left-budget `e₀` starting from all servers. -/
noncomputable def lrBudgetReplayState {m : ℕ} (s : Fin m → ℝ) (e₀ : ℝ → ℕ)
    (k : ℕ) (rPref : Fin k → ℝ) : Finset (Fin m) × (ℝ → ℕ) :=
  lrBudgetReplayFrom s Finset.univ e₀ k rPref

/-- Replaying `k` steps of `lrBudgetReplayFrom` decreases unmatched cardinality by `k`. -/
private theorem lrBudgetReplayFrom_card {m : ℕ} (s : Fin m → ℝ) (U₀ : Finset (Fin m)) (e₀ : ℝ → ℕ)
    (k : ℕ) (hk : k ≤ U₀.card) (rPref : Fin k → ℝ) :
    (lrBudgetReplayFrom s U₀ e₀ k rPref).1.card = U₀.card - k := by
  induction k with
  | zero => simp [lrBudgetReplayFrom]
  | succ k ih =>
    unfold lrBudgetReplayFrom
    set prev := lrBudgetReplayFrom s U₀ e₀ k (fun j ↦ rPref j.castSucc)
    have hcard : prev.1.card = U₀.card - k := ih (by omega) _
    have hU : prev.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [dite_eq_left hU]
    dsimp only
    rw [Finset.card_erase_of_mem (lrStepWithBudget_mem s prev.1 _ hU prev.2)]
    omega

/-- Replaying `k` steps of `lrBudgetReplayState` leaves `m - k` unmatched servers when `k ≤ m`. -/
theorem lrBudgetReplayState_card {m : ℕ} (s : Fin m → ℝ) (e₀ : ℝ → ℕ)
    (k : ℕ) (hk : k ≤ m) (rPref : Fin k → ℝ) :
    (lrBudgetReplayState s e₀ k rPref).1.card = m - k := by
  simpa [lrBudgetReplayState] using
    lrBudgetReplayFrom_card s Finset.univ e₀ k (by simpa using hk) rPref

/-- Shifting `lrBudgetReplayFrom` past its first request `rp 0`. -/
private theorem lrBudgetReplayFrom_succ_shift {m : ℕ} (s : Fin m → ℝ) (U₀ : Finset (Fin m))
    (hU₀ : U₀.Nonempty) (e₀ : ℝ → ℕ) (t : ℕ) (rp : Fin (t + 1) → ℝ) :
    let res0 := lrStepWithBudget s U₀ (rp 0) hU₀ e₀
    lrBudgetReplayFrom s U₀ e₀ (t + 1) rp =
      lrBudgetReplayFrom s (U₀.erase res0.1) res0.2.2 t (fun a ↦ rp a.succ) := by
  induction t with
  | zero =>
    unfold lrBudgetReplayFrom
    dsimp only [lrBudgetReplayFrom]
    rw [dite_eq_left hU₀]
    rfl
  | succ t ih =>
    dsimp only
    unfold lrBudgetReplayFrom
    have hprev := ih (fun a ↦ rp a.castSucc)
    dsimp only at hprev
    have hr0 : rp (Fin.castSucc 0) = rp 0 := rfl
    rw [hr0] at hprev
    have harg : (fun j : Fin t ↦ (fun a : Fin (t + 1) ↦ rp a.succ) j.castSucc) =
        (fun a : Fin t ↦ (fun a : Fin (t + 1) ↦ rp a.castSucc) a.succ) := rfl
    rw [harg, ← hprev]
    rfl

/-- Congruence for `(lrStepWithBudget ...).1` when the state pair `(U, e)` is replaced by an equal
state pair `(U', e')`. -/
private theorem lrStepWithBudget_fst_congr {m : ℕ} (s : Fin m → ℝ) (x : ℝ)
    {st₁ st₂ : Finset (Fin m) × (ℝ → ℕ)} (hst : st₁ = st₂)
    (h1 : st₁.1.Nonempty) (h2 : st₂.1.Nonempty) :
    (lrStepWithBudget s st₁.1 x h1 st₁.2).1 = (lrStepWithBudget s st₂.1 x h2 st₂.2).1 := by
  subst hst
  rfl

/-- Agreement between `lrRunFrom` and `lrBudgetReplayFrom` at any step `j`. -/
private theorem lrRunFrom_eq_replayFrom {m : ℕ} (s : Fin m → ℝ) :
    ∀ {k : ℕ} (U : Finset (Fin m)) (hcard : k ≤ U.card) (e : ℝ → ℕ)
      (rq : Fin k → ℝ) (j : Fin k),
      let st := lrBudgetReplayFrom s U e j.1 (fun a ↦ rq ⟨a.1, by omega⟩)
      have hU : st.1.Nonempty := Finset.card_pos.mp (by
        rw [lrBudgetReplayFrom_card s U e j.1 (by omega)]
        omega)
      lrRunFrom s U hcard e rq j = (lrStepWithBudget s st.1 (rq j) hU st.2).1
  | 0, _, _, _, _, j => Fin.elim0 j
  | k + 1, U, hcard, e, rq, j => by
    have hU₀ : U.Nonempty := Finset.card_pos.mp (by omega)
    set res0 := lrStepWithBudget s U (rq 0) hU₀ e
    have hcard' : k ≤ (U.erase res0.1).card := by
      rw [Finset.card_erase_of_mem (lrStepWithBudget_mem s U (rq 0) hU₀ e)]
      omega
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rfl
    · have hrec := lrRunFrom_eq_replayFrom s (U.erase res0.1) hcard' res0.2.2 (rq ∘ Fin.succ) j'
      have hsh := lrBudgetReplayFrom_succ_shift s U hU₀ e j'.1
        (fun a : Fin (j'.1 + 1) ↦ rq ⟨a.1, by omega⟩)
      dsimp only at hrec hsh ⊢
      change lrRunFrom s (U.erase res0.1) hcard' res0.2.2 (rq ∘ Fin.succ) j' = _
      have hr0_eq : rq ⟨(0 : Fin (j'.1 + 1)).1, by omega⟩ = rq 0 := rfl
      rw [hr0_eq] at hsh
      rw [hrec]
      exact lrStepWithBudget_fst_congr s (rq j'.succ) hsh.symm _ _

/-- The `i`-th server chosen by `lrRunWithBudget` agrees with applying `lrStepWithBudget` to the
online replayed state `lrBudgetReplayState` after the first `i` requests. -/
theorem lrRunWithBudget_eq_replay {m : ℕ} (s r : Fin m → ℝ) (e₀ : ℝ → ℕ) (i : Fin m) :
    let st := lrBudgetReplayState s e₀ i.1 (fun j ↦ r ⟨j.1, by omega⟩)
    have hU : st.1.Nonempty := Finset.card_pos.mp (by
      rw [lrBudgetReplayState_card s e₀ i.1 (Nat.le_of_lt i.2)]
      omega)
    lrRunWithBudget s r e₀ i = (lrStepWithBudget s st.1 (r i) hU st.2).1 :=
  lrRunFrom_eq_replayFrom s Finset.univ (by simp) e₀ r i

/-! ### Shifted count and cost lemmas -/

/-- Deleting rank `k` from `r ∘ Tuple.sort r` (where `r (Tuple.sort r k) = r 0`) yields the
sorted version of `r ∘ Fin.succ`. -/
private theorem comp_sort_succ_eq_succAbove {m : ℕ} (r : Fin (m + 1) → ℝ)
    {k : Fin (m + 1)} (hk : r (Tuple.sort r k) = r 0) :
    (r ∘ Fin.succ) ∘ Tuple.sort (r ∘ Fin.succ) = (r ∘ Tuple.sort r) ∘ k.succAbove := by
  let τ : Equiv.Perm (Fin (m + 1)) := Tuple.sort r * Equiv.swap k ((Tuple.sort r)⁻¹ 0)
  have hτ_comp : r ∘ τ = r ∘ Tuple.sort r := by
    ext i
    simp only [Function.comp_apply, τ, Equiv.Perm.mul_apply]
    by_cases hi1 : i = k
    · subst hi1
      simp [Equiv.swap_apply_left, hk]
    · by_cases hi2 : i = (Tuple.sort r)⁻¹ 0
      · subst hi2
        simp [Equiv.swap_apply_right, hk]
      · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have hτk : τ k = 0 := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hmem_succ : ∀ t : Fin m, τ (k.succAbove t) ≠ 0 := by
    intro t hzero
    have heq : k.succAbove t = k := τ.injective (hzero.trans hτk.symm)
    exact Fin.succAbove_ne k t heq
  let f : Fin m → Fin m := fun t ↦ (τ (k.succAbove t)).pred (hmem_succ t)
  have hf_succ : ∀ t : Fin m, (f t).succ = τ (k.succAbove t) := fun t ↦ Fin.succ_pred _ _
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : τ (k.succAbove a) = τ (k.succAbove b) := by
      rw [← hf_succ a, ← hf_succ b, hab]
    exact Fin.succAbove_right_injective (τ.injective h1)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_comp : (r ∘ Fin.succ) ∘ σ = (r ∘ Tuple.sort r) ∘ k.succAbove := by
    ext t
    simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, hf_succ]
    exact congrFun hτ_comp (k.succAbove t)
  have hmono : Monotone ((r ∘ Fin.succ) ∘ σ) := by
    rw [hσ_comp]
    exact (Tuple.monotone_sort r).comp (Fin.strictMono_succAbove k).monotone
  rw [Tuple.unique_monotone (Tuple.monotone_sort (r ∘ Fin.succ)) hmono, hσ_comp]

/-- When `s : Fin (m + 1) → ℝ` is monotone and `s a = s b`, deleting `a` or `b` yields the exact
same server array `Fin m → ℝ`. -/
private theorem comp_succAbove_eq_of_eq {m : ℕ} {s : Fin (m + 1) → ℝ} (hs : Monotone s)
    {a b : Fin (m + 1)} (hab : s a = s b) :
    s ∘ a.succAbove = s ∘ b.succAbove := by
  ext t
  simp only [Function.comp_apply]
  rcases le_total a b with hle | hle
  · by_cases ht1 : t.castSucc < a
    · have ht2 : t.castSucc < b := lt_of_lt_of_le ht1 hle
      rw [Fin.succAbove_of_castSucc_lt a t ht1, Fin.succAbove_of_castSucc_lt b t ht2]
    · push Not at ht1
      by_cases ht2 : t.castSucc < b
      · rw [Fin.succAbove_of_le_castSucc a t ht1, Fin.succAbove_of_castSucc_lt b t ht2]
        have h1 : s a ≤ s t.castSucc := hs ht1
        have h2 : s t.castSucc ≤ s t.succ := hs (Fin.castSucc_le_succ t)
        have h3 : s t.succ ≤ s b := hs (Fin.mk_le_mk.mpr (by have : t.1 < b.1 := ht2; omega))
        linarith
      · push Not at ht2
        rw [Fin.succAbove_of_le_castSucc a t ht1, Fin.succAbove_of_le_castSucc b t ht2]
  · by_cases ht1 : t.castSucc < b
    · have ht2 : t.castSucc < a := lt_of_lt_of_le ht1 hle
      rw [Fin.succAbove_of_castSucc_lt a t ht2, Fin.succAbove_of_castSucc_lt b t ht1]
    · push Not at ht1
      by_cases ht2 : t.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt a t ht2, Fin.succAbove_of_le_castSucc b t ht1]
        have h1 : s b ≤ s t.castSucc := hs ht1
        have h2 : s t.castSucc ≤ s t.succ := hs (Fin.castSucc_le_succ t)
        have h3 : s t.succ ≤ s a := hs (Fin.mk_le_mk.mpr (by have : t.1 < a.1 := ht2; omega))
        linarith
      · push Not at ht2
        rw [Fin.succAbove_of_le_castSucc a t ht2, Fin.succAbove_of_le_castSucc b t ht1]

private theorem counts_and_opt_delete_eq {m : ℕ} {s r : Fin (m + 1) → ℝ} (hs : Monotone s)
    {j₀ k : Fin (m + 1)} (hk : r (Tuple.sort r k) = r 0) (hsjk : s j₀ = s k) :
    let s' := s ∘ j₀.succAbove
    let r' := r ∘ Fin.succ
    optimalCost s r = |r 0 - s j₀| + optimalCost s' r' ∧
    ∀ x : ℝ,
      lrLeftCount s' r' x + (if r 0 = x ∧ s k < x then 1 else 0) = lrLeftCount s r x ∧
      lrEqCount s' r' x + (if r 0 = x ∧ s k = x then 1 else 0) = lrEqCount s r x ∧
      lrRightCount s' r' x + (if r 0 = x ∧ x < s k then 1 else 0) = lrRightCount s r x := by
  classical
  dsimp only
  have hs' : Monotone (s ∘ j₀.succAbove) := hs.comp (Fin.strictMono_succAbove j₀).monotone
  have hsort' := comp_sort_succ_eq_succAbove r hk
  have hs_eq := comp_succAbove_eq_of_eq hs hsjk
  constructor
  · rw [optimalCost_eq_sum_sort hs, optimalCost_eq_sum_sort hs']
    have hsum_eq : ∑ t : Fin m, |(r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t) -
        (s ∘ j₀.succAbove) t| =
        ∑ t : Fin m, |r (Tuple.sort r (k.succAbove t)) - s (k.succAbove t)| := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 := congrFun hsort' t
      have h2 := congrFun hs_eq t
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
    rw [hsum_eq, Fin.sum_univ_succAbove (fun i ↦ |r (Tuple.sort r i) - s i|) k, hk, hsjk]
  · intro x
    have hcard_pred : ∀ P : ℝ → ℝ → Prop, [DecidableRel P] →
        (Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)).card +
        (if P (r 0) (s k) then 1 else 0) =
        (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).card := by
      intro P _
      have himg : ((Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)).image
          k.succAbove) =
          (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).erase k := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hrt := congrFun hsort' t
          have hst := congrFun hs_eq t
          simp only [Function.comp_apply] at hrt hst ht
          rw [hrt, hst] at ht
          exact ⟨Fin.succAbove_ne k t, ht⟩
        · rintro ⟨hne, hi⟩
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
          refine ⟨t, ?_, rfl⟩
          have hrt := congrFun hsort' t
          have hst := congrFun hs_eq t
          simp only [Function.comp_apply] at hrt hst ⊢
          rw [hrt, hst]
          exact hi
      rw [← Finset.card_image_of_injective _ Fin.succAbove_right_injective, himg]
      by_cases hPk : P (r 0) (s k)
      · rw [ite_eq_left hPk]
        exact Finset.card_erase_add_one (by simp [hk, hPk])
      · rw [ite_eq_right hPk, add_zero, Finset.erase_eq_of_notMem (by simp [hk, hPk])]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [lrLeftCount] using hcard_pred (fun a b ↦ a = x ∧ b < x)
    · simpa only [lrEqCount] using hcard_pred (fun a b ↦ a = x ∧ b = x)
    · simpa only [lrRightCount] using hcard_pred (fun a b ↦ a = x ∧ x < b)

private theorem counts_and_opt_shift_right {m : ℕ} {s r : Fin (m + 1) → ℝ} (hs : Monotone s)
    {j₀ k : Fin (m + 1)} (hjk : j₀ < k) (hk : r (Tuple.sort r k) = r 0)
    (hr0_le : r 0 ≤ s j₀) (hr0_lt : r 0 < s k)
    (hstrict : ∀ t : Fin m, j₀.1 ≤ t.1 → t.1 < k.1 → r (Tuple.sort r t.castSucc) < s t.castSucc) :
    let s' := s ∘ j₀.succAbove
    let r' := r ∘ Fin.succ
    optimalCost s r = |r 0 - s j₀| + optimalCost s' r' ∧
    ∀ x : ℝ,
      lrLeftCount s' r' x = lrLeftCount s r x ∧
      lrEqCount s' r' x = lrEqCount s r x ∧
      lrRightCount s' r' x + (if r 0 = x then 1 else 0) = lrRightCount s r x := by
  classical
  dsimp only
  have hs' : Monotone (s ∘ j₀.succAbove) := hs.comp (Fin.strictMono_succAbove j₀).monotone
  have hsort' := comp_sort_succ_eq_succAbove r hk
  have hpair_lt : ∀ t : Fin m, t.1 < j₀.1 →
      k.succAbove t = t.castSucc ∧ j₀.succAbove t = t.castSucc := fun t ht ↦
    ⟨Fin.succAbove_of_castSucc_lt k t (Fin.mk_lt_mk.mpr (lt_trans ht hjk)),
     Fin.succAbove_of_castSucc_lt j₀ t (Fin.mk_lt_mk.mpr ht)⟩
  have hpair_mid : ∀ t : Fin m, j₀.1 ≤ t.1 → t.1 < k.1 →
      k.succAbove t = t.castSucc ∧ j₀.succAbove t = t.succ := fun t h1 h2 ↦
    ⟨Fin.succAbove_of_castSucc_lt k t (Fin.mk_lt_mk.mpr h2),
     Fin.succAbove_of_le_castSucc j₀ t (Fin.mk_le_mk.mpr h1)⟩
  have hpair_gt : ∀ t : Fin m, k.1 ≤ t.1 →
      k.succAbove t = t.succ ∧ j₀.succAbove t = t.succ := fun t ht ↦
    ⟨Fin.succAbove_of_le_castSucc k t (Fin.mk_le_mk.mpr ht),
     Fin.succAbove_of_le_castSucc j₀ t (Fin.mk_le_mk.mpr (le_trans (le_of_lt hjk) ht))⟩
  constructor
  · rw [optimalCost_eq_sum_sort hs, optimalCost_eq_sum_sort hs']
    have hsum_new : ∑ t : Fin m, |(r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t) -
        (s ∘ j₀.succAbove) t| =
        ∑ t : Fin m, |r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 := congrFun hsort' t
      simp only [Function.comp_apply] at h1 ⊢
      rw [h1]
    rw [hsum_new, Fin.sum_univ_succAbove (fun i ↦ |r (Tuple.sort r i) - s i|) k, hk]
    have hdiff_sum :
        (∑ t : Fin m, (|r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| -
          |r (Tuple.sort r (k.succAbove t)) - s (k.succAbove t)|)) =
        s k - s j₀ := by
      have hterm : ∀ t : Fin m,
          |r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| -
          |r (Tuple.sort r (k.succAbove t)) - s (k.succAbove t)| =
          if j₀.1 ≤ t.1 ∧ t.1 < k.1 then s t.succ - s t.castSucc else 0 := by
        intro t
        by_cases h1 : t.1 < j₀.1
        · rcases hpair_lt t h1 with ⟨ha, hb⟩
          rw [ha, hb, sub_self, ite_eq_right (by omega)]
        · by_cases h2 : t.1 < k.1
          · have h1' : j₀.1 ≤ t.1 := by omega
            rcases hpair_mid t h1' h2 with ⟨ha, hb⟩
            rw [ha, hb, ite_eq_left ⟨h1', h2⟩]
            have hlt1 : r (Tuple.sort r t.castSucc) < s t.castSucc := hstrict t h1' h2
            have hlt2 : r (Tuple.sort r t.castSucc) < s t.succ :=
              lt_of_lt_of_le hlt1 (hs (Fin.castSucc_le_succ t))
            rw [abs_of_neg (sub_neg.mpr hlt2), abs_of_neg (sub_neg.mpr hlt1)]
            ring
          · have h2' : k.1 ≤ t.1 := by omega
            rcases hpair_gt t h2' with ⟨ha, hb⟩
            rw [ha, hb, sub_self, ite_eq_right (by omega)]
      simp_rw [hterm]
      have htele : ∀ (d : ℕ) (hd : j₀.1 + d ≤ k.1),
          (∑ t : Fin m, if j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + d then s t.succ - s t.castSucc else 0) =
          s ⟨j₀.1 + d, by omega⟩ - s j₀ := by
        intro d
        induction d with
        | zero =>
          intro _
          have hz : ∀ t : Fin m,
              (if j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + 0 then s t.succ - s t.castSucc else 0) = 0 :=
            fun t ↦ ite_eq_right (by omega)
          simp_rw [hz, Finset.sum_const_zero]
          have hj0 : (⟨j₀.1 + 0, by omega⟩ : Fin (m + 1)) = j₀ := Fin.ext (by simp)
          rw [hj0, sub_self]
        | succ d ih =>
          intro hd
          have hsplit : ∀ t : Fin m,
              (if j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + (d + 1) then s t.succ - s t.castSucc else 0) =
              (if j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + d then s t.succ - s t.castSucc else 0) +
              (if t = ⟨j₀.1 + d, by omega⟩ then s t.succ - s t.castSucc else 0) := by
            intro t
            by_cases hteq : t = ⟨j₀.1 + d, by omega⟩
            · subst hteq; simp
            · have hne : t.1 ≠ j₀.1 + d := fun h ↦ hteq (Fin.ext h)
              have hiff : (j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + (d + 1)) ↔ (j₀.1 ≤ t.1 ∧ t.1 < j₀.1 + d) := by
                omega
              simp [hteq, hiff]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have h1 : (⟨j₀.1 + d, by omega⟩ : Fin m).succ = ⟨j₀.1 + (d + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 : (⟨j₀.1 + d, by omega⟩ : Fin m).castSucc = ⟨j₀.1 + d, by omega⟩ := rfl
          rw [h1, h2]
          ring
      have hk_eq : j₀.1 + (k.1 - j₀.1) = k.1 := by omega
      have hres := htele (k.1 - j₀.1) (by omega)
      simp only [hk_eq] at hres
      exact hres
    rw [Finset.sum_sub_distrib] at hdiff_sum
    have habs1 : |r 0 - s k| = s k - r 0 := by rw [abs_of_neg (sub_neg.mpr hr0_lt)]; ring
    have habs2 : |r 0 - s j₀| = s j₀ - r 0 := by rw [abs_of_nonpos (sub_nonpos.mpr hr0_le)]; ring
    linarith
  · intro x
    have hpred_eq : ∀ P : ℝ → ℝ → Prop, [DecidableRel P] →
        (∀ t : Fin m, j₀.1 ≤ t.1 → t.1 < k.1 →
          (P (r (Tuple.sort r t.castSucc)) (s t.succ) ↔
           P (r (Tuple.sort r t.castSucc)) (s t.castSucc))) →
        (Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)).card +
        (if P (r 0) (s k) then 1 else 0) =
        (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).card := by
      intro P _ hmid
      have hfilt_eq : (Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)) =
          (Finset.univ.filter fun t : Fin m ↦
            P (r (Tuple.sort r (k.succAbove t))) (s (k.succAbove t))) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := congrFun hsort' t
        simp only [Function.comp_apply] at h1 ⊢
        rw [h1]
        by_cases ha : t.1 < j₀.1
        · rcases hpair_lt t ha with ⟨hka, hja⟩; rw [hka, hja]
        · by_cases hb : t.1 < k.1
          · rcases hpair_mid t (by omega) hb with ⟨hka, hja⟩
            rw [hka, hja]
            exact hmid t (by omega) hb
          · rcases hpair_gt t (by omega) with ⟨hka, hja⟩; rw [hka, hja]
      rw [hfilt_eq]
      have himg : (Finset.univ.filter fun t : Fin m ↦
          P (r (Tuple.sort r (k.succAbove t))) (s (k.succAbove t))).image k.succAbove =
          (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).erase k := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨Fin.succAbove_ne k t, ht⟩
        · rintro ⟨hne, hi⟩
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨t, hi, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.succAbove_right_injective, himg]
      by_cases hPk : P (r 0) (s k)
      · rw [ite_eq_left hPk]
        exact Finset.card_erase_add_one (by simp [hk, hPk])
      · rw [ite_eq_right hPk, add_zero, Finset.erase_eq_of_notMem (by simp [hk, hPk])]
    refine ⟨?_, ?_, ?_⟩
    · have hL := hpred_eq (fun a b ↦ a = x ∧ b < x) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : r (Tuple.sort r t.castSucc) < s t.succ :=
          lt_of_lt_of_le hlt1 (hs (Fin.castSucc_le_succ t))
        constructor <;> (rintro ⟨rfl, h⟩; linarith))
      have hnotL : ¬ (r 0 = x ∧ s k < x) := fun ⟨hx, hlt⟩ ↦ by linarith
      rw [ite_eq_right hnotL, add_zero] at hL
      exact hL
    · have hE := hpred_eq (fun a b ↦ a = x ∧ b = x) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : r (Tuple.sort r t.castSucc) < s t.succ :=
          lt_of_lt_of_le hlt1 (hs (Fin.castSucc_le_succ t))
        constructor <;> (rintro ⟨rfl, h⟩; linarith))
      have hnotE : ¬ (r 0 = x ∧ s k = x) := fun ⟨hx, heq⟩ ↦ by linarith
      rw [ite_eq_right hnotE, add_zero] at hE
      exact hE
    · have hR := hpred_eq (fun a b ↦ a = x ∧ x < b) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : r (Tuple.sort r t.castSucc) < s t.succ :=
          lt_of_lt_of_le hlt1 (hs (Fin.castSucc_le_succ t))
        constructor <;> (rintro ⟨rfl, _⟩; exact ⟨rfl, by assumption⟩))
      have hiff : (r 0 = x ∧ x < s k) ↔ r 0 = x := ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by linarith⟩⟩
      simpa only [lrRightCount, hiff] using hR

private theorem counts_and_opt_shift_left {m : ℕ} {s r : Fin (m + 1) → ℝ} (hs : Monotone s)
    {j₀ k : Fin (m + 1)} (hkj : k < j₀) (hk : r (Tuple.sort r k) = r 0)
    (hsj_le : s j₀ ≤ r 0) (hsk_lt : s k < r 0)
    (hstrict : ∀ t : Fin m, k.1 ≤ t.1 → t.1 < j₀.1 → s t.succ < r (Tuple.sort r t.succ)) :
    let s' := s ∘ j₀.succAbove
    let r' := r ∘ Fin.succ
    optimalCost s r = |r 0 - s j₀| + optimalCost s' r' ∧
    ∀ x : ℝ,
      lrLeftCount s' r' x + (if r 0 = x then 1 else 0) = lrLeftCount s r x ∧
      lrEqCount s' r' x = lrEqCount s r x ∧
      lrRightCount s' r' x = lrRightCount s r x := by
  classical
  dsimp only
  have hs' : Monotone (s ∘ j₀.succAbove) := hs.comp (Fin.strictMono_succAbove j₀).monotone
  have hsort' := comp_sort_succ_eq_succAbove r hk
  have hpair_lt : ∀ t : Fin m, t.1 < k.1 →
      k.succAbove t = t.castSucc ∧ j₀.succAbove t = t.castSucc := fun t ht ↦
    ⟨Fin.succAbove_of_castSucc_lt k t (Fin.mk_lt_mk.mpr ht),
     Fin.succAbove_of_castSucc_lt j₀ t (Fin.mk_lt_mk.mpr (lt_trans ht hkj))⟩
  have hpair_mid : ∀ t : Fin m, k.1 ≤ t.1 → t.1 < j₀.1 →
      k.succAbove t = t.succ ∧ j₀.succAbove t = t.castSucc := fun t h1 h2 ↦
    ⟨Fin.succAbove_of_le_castSucc k t (Fin.mk_le_mk.mpr h1),
     Fin.succAbove_of_castSucc_lt j₀ t (Fin.mk_lt_mk.mpr h2)⟩
  have hpair_gt : ∀ t : Fin m, j₀.1 ≤ t.1 →
      k.succAbove t = t.succ ∧ j₀.succAbove t = t.succ := fun t ht ↦
    ⟨Fin.succAbove_of_le_castSucc k t (Fin.mk_le_mk.mpr (le_trans (le_of_lt hkj) ht)),
     Fin.succAbove_of_le_castSucc j₀ t (Fin.mk_le_mk.mpr ht)⟩
  constructor
  · rw [optimalCost_eq_sum_sort hs, optimalCost_eq_sum_sort hs']
    have hsum_new : ∑ t : Fin m, |(r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t) -
        (s ∘ j₀.succAbove) t| =
        ∑ t : Fin m, |r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 := congrFun hsort' t
      simp only [Function.comp_apply] at h1 ⊢
      rw [h1]
    rw [hsum_new, Fin.sum_univ_succAbove (fun i ↦ |r (Tuple.sort r i) - s i|) k, hk]
    have hdiff_sum :
        (∑ t : Fin m, (|r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| -
          |r (Tuple.sort r (k.succAbove t)) - s (k.succAbove t)|)) =
        s j₀ - s k := by
      have hterm : ∀ t : Fin m,
          |r (Tuple.sort r (k.succAbove t)) - s (j₀.succAbove t)| -
          |r (Tuple.sort r (k.succAbove t)) - s (k.succAbove t)| =
          if k.1 ≤ t.1 ∧ t.1 < j₀.1 then s t.succ - s t.castSucc else 0 := by
        intro t
        by_cases h1 : t.1 < k.1
        · rcases hpair_lt t h1 with ⟨ha, hb⟩
          rw [ha, hb, sub_self, ite_eq_right (by omega)]
        · by_cases h2 : t.1 < j₀.1
          · have h1' : k.1 ≤ t.1 := by omega
            rcases hpair_mid t h1' h2 with ⟨ha, hb⟩
            rw [ha, hb, ite_eq_left ⟨h1', h2⟩]
            have hlt1 : s t.succ < r (Tuple.sort r t.succ) := hstrict t h1' h2
            have hlt2 : s t.castSucc < r (Tuple.sort r t.succ) :=
              lt_of_le_of_lt (hs (Fin.castSucc_le_succ t)) hlt1
            rw [abs_of_pos (sub_pos.mpr hlt2), abs_of_pos (sub_pos.mpr hlt1)]
            ring
          · have h2' : j₀.1 ≤ t.1 := by omega
            rcases hpair_gt t h2' with ⟨ha, hb⟩
            rw [ha, hb, sub_self, ite_eq_right (by omega)]
      simp_rw [hterm]
      have htele : ∀ (d : ℕ) (hd : k.1 + d ≤ j₀.1),
          (∑ t : Fin m, if k.1 ≤ t.1 ∧ t.1 < k.1 + d then s t.succ - s t.castSucc else 0) =
          s ⟨k.1 + d, by omega⟩ - s k := by
        intro d
        induction d with
        | zero =>
          intro _
          have hz : ∀ t : Fin m,
              (if k.1 ≤ t.1 ∧ t.1 < k.1 + 0 then s t.succ - s t.castSucc else 0) = 0 :=
            fun t ↦ ite_eq_right (by omega)
          simp_rw [hz, Finset.sum_const_zero]
          have hk0 : (⟨k.1 + 0, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simp)
          rw [hk0, sub_self]
        | succ d ih =>
          intro hd
          have hsplit : ∀ t : Fin m,
              (if k.1 ≤ t.1 ∧ t.1 < k.1 + (d + 1) then s t.succ - s t.castSucc else 0) =
              (if k.1 ≤ t.1 ∧ t.1 < k.1 + d then s t.succ - s t.castSucc else 0) +
              (if t = ⟨k.1 + d, by omega⟩ then s t.succ - s t.castSucc else 0) := by
            intro t
            by_cases hteq : t = ⟨k.1 + d, by omega⟩
            · subst hteq; simp
            · have hne : t.1 ≠ k.1 + d := fun h ↦ hteq (Fin.ext h)
              have hiff : (k.1 ≤ t.1 ∧ t.1 < k.1 + (d + 1)) ↔ (k.1 ≤ t.1 ∧ t.1 < k.1 + d) := by
                omega
              simp [hteq, hiff]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have h1 : (⟨k.1 + d, by omega⟩ : Fin m).succ = ⟨k.1 + (d + 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 : (⟨k.1 + d, by omega⟩ : Fin m).castSucc = ⟨k.1 + d, by omega⟩ := rfl
          rw [h1, h2]
          ring
      have hj_eq : k.1 + (j₀.1 - k.1) = j₀.1 := by omega
      have hres := htele (j₀.1 - k.1) (by omega)
      simp only [hj_eq] at hres
      exact hres
    rw [Finset.sum_sub_distrib] at hdiff_sum
    have habs1 : |r 0 - s k| = r 0 - s k := abs_of_pos (sub_pos.mpr hsk_lt)
    have habs2 : |r 0 - s j₀| = r 0 - s j₀ := abs_of_nonneg (sub_nonneg.mpr hsj_le)
    linarith
  · intro x
    have hpred_eq : ∀ P : ℝ → ℝ → Prop, [DecidableRel P] →
        (∀ t : Fin m, k.1 ≤ t.1 → t.1 < j₀.1 →
          (P (r (Tuple.sort r t.succ)) (s t.castSucc) ↔
           P (r (Tuple.sort r t.succ)) (s t.succ))) →
        (Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)).card +
        (if P (r 0) (s k) then 1 else 0) =
        (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).card := by
      intro P _ hmid
      have hfilt_eq : (Finset.univ.filter fun t : Fin m ↦
          P ((r ∘ Fin.succ) (Tuple.sort (r ∘ Fin.succ) t)) ((s ∘ j₀.succAbove) t)) =
          (Finset.univ.filter fun t : Fin m ↦
            P (r (Tuple.sort r (k.succAbove t))) (s (k.succAbove t))) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := congrFun hsort' t
        simp only [Function.comp_apply] at h1 ⊢
        rw [h1]
        by_cases ha : t.1 < k.1
        · rcases hpair_lt t ha with ⟨hka, hja⟩; rw [hka, hja]
        · by_cases hb : t.1 < j₀.1
          · rcases hpair_mid t (by omega) hb with ⟨hka, hja⟩
            rw [hka, hja]
            exact hmid t (by omega) hb
          · rcases hpair_gt t (by omega) with ⟨hka, hja⟩; rw [hka, hja]
      rw [hfilt_eq]
      have himg : (Finset.univ.filter fun t : Fin m ↦
          P (r (Tuple.sort r (k.succAbove t))) (s (k.succAbove t))).image k.succAbove =
          (Finset.univ.filter fun i : Fin (m + 1) ↦ P (r (Tuple.sort r i)) (s i)).erase k := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨Fin.succAbove_ne k t, ht⟩
        · rintro ⟨hne, hi⟩
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨t, hi, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.succAbove_right_injective, himg]
      by_cases hPk : P (r 0) (s k)
      · rw [ite_eq_left hPk]
        exact Finset.card_erase_add_one (by simp [hk, hPk])
      · rw [ite_eq_right hPk, add_zero, Finset.erase_eq_of_notMem (by simp [hk, hPk])]
    refine ⟨?_, ?_, ?_⟩
    · have hL := hpred_eq (fun a b ↦ a = x ∧ b < x) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : s t.castSucc < r (Tuple.sort r t.succ) :=
          lt_of_le_of_lt (hs (Fin.castSucc_le_succ t)) hlt1
        constructor <;> (rintro ⟨rfl, _⟩; exact ⟨rfl, by assumption⟩))
      have hiff : (r 0 = x ∧ s k < x) ↔ r 0 = x := ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by linarith⟩⟩
      simpa only [lrLeftCount, hiff] using hL
    · have hE := hpred_eq (fun a b ↦ a = x ∧ b = x) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : s t.castSucc < r (Tuple.sort r t.succ) :=
          lt_of_le_of_lt (hs (Fin.castSucc_le_succ t)) hlt1
        constructor <;> (rintro ⟨rfl, h⟩; linarith))
      have hnotE : ¬ (r 0 = x ∧ s k = x) := fun ⟨hx, heq⟩ ↦ by linarith
      rw [ite_eq_right hnotE, add_zero] at hE
      exact hE
    · have hR := hpred_eq (fun a b ↦ a = x ∧ x < b) (fun t h1 h2 ↦ by
        have hlt1 := hstrict t h1 h2
        have hlt2 : s t.castSucc < r (Tuple.sort r t.succ) :=
          lt_of_le_of_lt (hs (Fin.castSucc_le_succ t)) hlt1
        constructor <;> (rintro ⟨rfl, h⟩; linarith))
      have hnotR : ¬ (r 0 = x ∧ x < s k) := fun ⟨hx, hlt⟩ ↦ by linarith
      rw [ite_eq_right hnotR, add_zero] at hR
      exact hR

/-! ### Step preservation and main budget-guided optimality theorem -/

/-- Single-step preservation of optimality and `ValidLeftBudget` under `lrStepWithBudget`. -/
private theorem lrStepWithBudget_step_optimal {m : ℕ} {s r : Fin (m + 1) → ℝ}
    (hs : Monotone s) {e : ℝ → ℕ} (he : ValidLeftBudget s r e) :
    let res := lrStepWithBudget s Finset.univ (r 0) Finset.univ_nonempty e
    let s' := s ∘ res.1.succAbove
    let r' := r ∘ Fin.succ
    optimalCost s r = |r 0 - s res.1| + optimalCost s' r' ∧
    ValidLeftBudget s' r' res.2.2 ∧
    ((∃ hneed : lrNeedsBit s Finset.univ (r 0), ∃ b, res.2.1 = some b ∧
        res.1 = lrStepWithBit s Finset.univ (r 0) hneed b) ∨
      (¬ lrNeedsBit s Finset.univ (r 0) ∧ res.2.1 = none ∧
        res.1 = lrStepNoBit s Finset.univ (r 0) Finset.univ_nonempty)) := by
  classical
  dsimp only
  have hsum_pos : 0 < lrLeftCount s r (r 0) + lrEqCount s r (r 0) + lrRightCount s r (r 0) := by
    let k0 : Fin (m + 1) := (Tuple.sort r)⁻¹ 0
    have hk0 : r (Tuple.sort r k0) = r 0 := by simp [k0]
    rcases lt_trichotomy (s k0) (r 0) with hlt | heq | hgt
    · have : 0 < lrLeftCount s r (r 0) :=
        Finset.card_pos.mpr ⟨k0, by simp [hk0, hlt]⟩
      omega
    · have : 0 < lrEqCount s r (r 0) :=
        Finset.card_pos.mpr ⟨k0, by simp [hk0, heq]⟩
      omega
    · have : 0 < lrRightCount s r (r 0) :=
        Finset.card_pos.mpr ⟨k0, by simp [hk0, hgt]⟩
      omega
  -- Helper for budget preservation when a `left` copy is removed and `e` is decremented at `r 0`
  have hvalid_dec_left : ∀ (j₀ : Fin (m + 1)),
      lrEqCount s r (r 0) = 0 →
      (∀ x, lrLeftCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x + (if r 0 = x then 1 else 0) =
          lrLeftCount s r x ∧
        lrEqCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x = lrEqCount s r x ∧
        lrRightCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x = lrRightCount s r x) →
      ValidLeftBudget (s ∘ j₀.succAbove) (r ∘ Fin.succ)
        (Function.update e (r 0) (e (r 0) - 1)) := by
    intro j₀ hE0 hcnt x
    rcases he x with ⟨h1, h2, h3⟩
    rcases hcnt x with ⟨hL, hE, hR⟩
    by_cases hx : r 0 = x
    · rw [← hx] at h1 h2 h3 hL hE hR ⊢
      rw [ite_eq_left rfl] at hL
      simp only [Function.update_self]
      refine ⟨fun hR' hL' ↦ ?_, fun hR' ↦ ?_, fun hL' hR' ↦ ?_⟩
      · have := h1 (by omega) (by omega)
        omega
      · have := h2 (by omega)
        omega
      · have := h1 (by omega) (by omega)
        omega
    · rw [ite_eq_right hx, add_zero] at hL
      rw [Function.update_of_ne (Ne.symm hx), hL, hE, hR]
      exact ⟨h1, h2, h3⟩
  -- Helper for budget preservation when a `right` copy is removed, `L = E = 0`, and `e` unchanged
  have hvalid_right : ∀ (j₀ : Fin (m + 1)),
      lrLeftCount s r (r 0) = 0 → lrEqCount s r (r 0) = 0 → e (r 0) = 0 →
      (∀ x, lrLeftCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x = lrLeftCount s r x ∧
        lrEqCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x = lrEqCount s r x ∧
        lrRightCount (s ∘ j₀.succAbove) (r ∘ Fin.succ) x + (if r 0 = x then 1 else 0) =
          lrRightCount s r x) →
      ValidLeftBudget (s ∘ j₀.succAbove) (r ∘ Fin.succ) e := by
    intro j₀ hL0 hE0 he0 hcnt x
    rcases he x with ⟨h1, h2, h3⟩
    rcases hcnt x with ⟨hL, hE, hR⟩
    by_cases hx : r 0 = x
    · rw [← hx] at hL hE hR ⊢
      rw [ite_eq_left rfl] at hR
      refine ⟨fun _ hL' ↦ by omega, fun _ ↦ by omega, fun _ _ ↦ he0⟩
    · rw [ite_eq_right hx, add_zero] at hR
      rw [hL, hE, hR]
      exact ⟨h1, h2, h3⟩
  -- Helper: `j₀` maximal among servers `< r 0`, with `lrLeftCount > 0` and `lrEqCount = 0`
  have hcase_left : ∀ (j₀ : Fin (m + 1)),
      s j₀ < r 0 → (∀ t : Fin (m + 1), s t < r 0 → s t ≤ s j₀) →
      0 < lrLeftCount s r (r 0) → lrEqCount s r (r 0) = 0 →
      optimalCost s r = |r 0 - s j₀| + optimalCost (s ∘ j₀.succAbove) (r ∘ Fin.succ) ∧
      ValidLeftBudget (s ∘ j₀.succAbove) (r ∘ Fin.succ)
        (Function.update e (r 0) (e (r 0) - 1)) := by
    intro j₀ hj₀_lt hj₀_max hL_pos hE0
    obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hL_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    rcases hk_mem with ⟨hk, hsk_lt⟩
    have hsk_le : s k ≤ s j₀ := hj₀_max k hsk_lt
    rcases eq_or_lt_of_le hsk_le with hsk_eq | hsk_lt_j
    · obtain ⟨hopt, hcnt⟩ := counts_and_opt_delete_eq hs hk hsk_eq.symm
      refine ⟨hopt, hvalid_dec_left j₀ hE0 fun x ↦ ?_⟩
      rcases hcnt x with ⟨hL, hE, hR⟩
      have hiffL : (r 0 = x ∧ s k < x) ↔ r 0 = x := ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by linarith⟩⟩
      have hnotE : ¬ (r 0 = x ∧ s k = x) := fun ⟨hx, h⟩ ↦ by linarith
      have hnotR : ¬ (r 0 = x ∧ x < s k) := fun ⟨hx, h⟩ ↦ by linarith
      rw [ite_eq_right hnotE, add_zero] at hE
      rw [ite_eq_right hnotR, add_zero] at hR
      exact ⟨by simpa only [hiffL] using hL, hE, hR⟩
    · have hkj : k < j₀ := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (hs hge) hsk_lt_j
      have hstrict : ∀ t : Fin m, k.1 ≤ t.1 → t.1 < j₀.1 → s t.succ < r (Tuple.sort r t.succ) := by
        intro t h1 h2
        have hst : s t.succ ≤ s j₀ := hs (Fin.mk_le_mk.mpr (by omega))
        have hrt : r 0 ≤ r (Tuple.sort r t.succ) := by
          rw [← hk]
          exact Tuple.monotone_sort r (Fin.mk_le_mk.mpr (by omega))
        linarith
      obtain ⟨hopt, hcnt⟩ := counts_and_opt_shift_left hs hkj hk (le_of_lt hj₀_lt) hsk_lt hstrict
      exact ⟨hopt, hvalid_dec_left j₀ hE0 hcnt⟩
  -- Helper: given j₀ with r 0 < s j₀ minimal among servers > r 0, and lrRightCount > 0, L = E = 0
  have hcase_right : ∀ (j₀ : Fin (m + 1)),
      r 0 < s j₀ → (∀ t : Fin (m + 1), r 0 < s t → s j₀ ≤ s t) →
      0 < lrRightCount s r (r 0) → lrLeftCount s r (r 0) = 0 → lrEqCount s r (r 0) = 0 →
      e (r 0) = 0 →
      optimalCost s r = |r 0 - s j₀| + optimalCost (s ∘ j₀.succAbove) (r ∘ Fin.succ) ∧
      ValidLeftBudget (s ∘ j₀.succAbove) (r ∘ Fin.succ) e := by
    intro j₀ hj₀_gt hj₀_min hR_pos hL0 hE0 he0
    obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hR_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    rcases hk_mem with ⟨hk, hr0_lt⟩
    have hj_le : s j₀ ≤ s k := hj₀_min k hr0_lt
    rcases eq_or_lt_of_le hj_le with hj_eq | hj_lt_k
    · obtain ⟨hopt, hcnt⟩ := counts_and_opt_delete_eq hs hk hj_eq
      refine ⟨hopt, hvalid_right j₀ hL0 hE0 he0 fun x ↦ ?_⟩
      rcases hcnt x with ⟨hL, hE, hR⟩
      have hnotL : ¬ (r 0 = x ∧ s k < x) := fun ⟨hx, h⟩ ↦ by linarith
      have hnotE : ¬ (r 0 = x ∧ s k = x) := fun ⟨hx, h⟩ ↦ by linarith
      have hiffR : (r 0 = x ∧ x < s k) ↔ r 0 = x := ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by linarith⟩⟩
      rw [ite_eq_right hnotL, add_zero] at hL
      rw [ite_eq_right hnotE, add_zero] at hE
      exact ⟨hL, hE, by simpa only [hiffR] using hR⟩
    · have hjk : j₀ < k := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (hs hge) hj_lt_k
      have hstrict : ∀ t : Fin m, j₀.1 ≤ t.1 → t.1 < k.1 →
          r (Tuple.sort r t.castSucc) < s t.castSucc := by
        intro t h1 h2
        have hst : s j₀ ≤ s t.castSucc := hs (Fin.mk_le_mk.mpr h1)
        have hrt : r (Tuple.sort r t.castSucc) ≤ r 0 := by
          rw [← hk]
          exact Tuple.monotone_sort r (Fin.mk_le_mk.mpr (le_of_lt h2))
        linarith
      obtain ⟨hopt, hcnt⟩ := counts_and_opt_shift_right hs hjk hk (le_of_lt hj₀_gt) hr0_lt hstrict
      exact ⟨hopt, hvalid_right j₀ hL0 hE0 he0 hcnt⟩
  unfold lrStepWithBudget
  by_cases hneed : lrNeedsBit s Finset.univ (r 0)
  · rw [dite_eq_left hneed]
    have hneed' := lrNeedsBit_iff.mp hneed
    have hE0 : lrEqCount s r (r 0) = 0 := by
      rw [lrEqCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ ⟨_, hsk⟩
      exact hneed'.1 ⟨k, mem_lrEqSet.mpr ⟨Finset.mem_univ _, hsk⟩⟩
    by_cases hpos : 0 < e (r 0)
    · rw [ite_eq_left hpos]
      dsimp only
      set j₀ := lrStepWithBit s Finset.univ (r 0) hneed false
      have hj₀_eq : j₀ = maxServer s (lrLtSet s Finset.univ (r 0)) hneed'.2.1 :=
        lrStepWithBit_false s Finset.univ (r 0) hneed
      have hj₀_lt : s j₀ < r 0 := by
        rw [hj₀_eq]
        exact (mem_lrLtSet.mp (maxServer_mem s _ hneed'.2.1)).2
      have hj₀_max : ∀ t : Fin (m + 1), s t < r 0 → s t ≤ s j₀ := fun t ht ↦ by
        rw [hj₀_eq]
        exact le_maxServer s _ hneed'.2.1 (mem_lrLtSet.mpr ⟨Finset.mem_univ _, ht⟩)
      have hL_pos : 0 < lrLeftCount s r (r 0) := by
        by_contra hL0
        have hL_eq : lrLeftCount s r (r 0) = 0 := by omega
        have hR_pos : 0 < lrRightCount s r (r 0) := by omega
        have := (he (r 0)).2.2 hL_eq hR_pos
        omega
      obtain ⟨hopt, hval⟩ := hcase_left j₀ hj₀_lt hj₀_max hL_pos hE0
      exact ⟨hopt, hval, Or.inl ⟨hneed, false, rfl, rfl⟩⟩
    · rw [ite_eq_right hpos]
      dsimp only
      have he0 : e (r 0) = 0 := by omega
      set j₀ := lrStepWithBit s Finset.univ (r 0) hneed true
      have hj₀_eq : j₀ = minServer s (lrGtSet s Finset.univ (r 0)) hneed'.2.2 :=
        lrStepWithBit_true s Finset.univ (r 0) hneed
      have hj₀_gt : r 0 < s j₀ := by
        rw [hj₀_eq]
        exact (mem_lrGtSet.mp (minServer_mem s _ hneed'.2.2)).2
      have hj₀_min : ∀ t : Fin (m + 1), r 0 < s t → s j₀ ≤ s t := fun t ht ↦ by
        rw [hj₀_eq]
        exact minServer_le s _ hneed'.2.2 (mem_lrGtSet.mpr ⟨Finset.mem_univ _, ht⟩)
      have hR_pos : 0 < lrRightCount s r (r 0) := by
        by_contra hR0
        have hR_eq : lrRightCount s r (r 0) = 0 := by omega
        have := (he (r 0)).2.1 hR_eq
        omega
      have hL0 : lrLeftCount s r (r 0) = 0 := by
        by_contra hLpos
        have := (he (r 0)).1 hR_pos (by omega)
        omega
      obtain ⟨hopt, hval⟩ := hcase_right j₀ hj₀_gt hj₀_min hR_pos hL0 hE0 he0
      exact ⟨hopt, hval, Or.inl ⟨hneed, true, rfl, rfl⟩⟩
  · rw [dite_eq_right hneed]
    dsimp only
    set j₀ := lrStepNoBit s Finset.univ (r 0) Finset.univ_nonempty
    by_cases heq_set : (lrEqSet s Finset.univ (r 0)).Nonempty
    · have hj₀_eq : s j₀ = r 0 := by
        have : j₀ = minServer s (lrEqSet s Finset.univ (r 0)) heq_set := by
          exact lrStepNoBit_of_eq s Finset.univ (r 0) Finset.univ_nonempty heq_set
        rw [this]
        exact (mem_lrEqSet.mp (minServer_mem s _ heq_set)).2
      have hnot_lt : ¬ (s j₀ < r 0) := by linarith
      rw [ite_eq_right hnot_lt]
      dsimp only
      by_cases hE_pos : 0 < lrEqCount s r (r 0)
      · obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hE_pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
        rcases hk_mem with ⟨hk, hsk⟩
        obtain ⟨hopt, hcnt⟩ := counts_and_opt_delete_eq hs hk (hj₀_eq.trans hsk.symm)
        refine ⟨hopt, ?_, Or.inr ⟨hneed, rfl, rfl⟩⟩
        intro x
        rcases he x with ⟨h1, h2, h3⟩
        rcases hcnt x with ⟨hL, hE, hR⟩
        have hnotL : ¬ (r 0 = x ∧ s k < x) := fun ⟨hx, h⟩ ↦ by linarith
        have hnotR : ¬ (r 0 = x ∧ x < s k) := fun ⟨hx, h⟩ ↦ by linarith
        rw [ite_eq_right hnotL, add_zero] at hL
        rw [ite_eq_right hnotR, add_zero] at hR
        rw [hL, hR]
        refine ⟨h1, fun hR0 ↦ ?_, h3⟩
        have := h2 hR0
        split_ifs at hE <;> omega
      · have hE0 : lrEqCount s r (r 0) = 0 := by omega
        -- Cannot have both lrLeftCount > 0 and lrRightCount > 0 when s j₀ = r 0 and lrEqCount = 0
        have hnot_both : ¬ (0 < lrLeftCount s r (r 0) ∧ 0 < lrRightCount s r (r 0)) := by
          rintro ⟨hLpos, hRpos⟩
          obtain ⟨k1, hk1⟩ := Finset.card_pos.mp hLpos
          obtain ⟨k2, hk2⟩ := Finset.card_pos.mp hRpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          have hlt1 : k1 < j₀ := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (hs hge) (by linarith [hk1.2, hj₀_eq])
          have hlt2 : j₀ < k2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (hs hge) (by linarith [hk2.2, hj₀_eq])
          have hr_ge : r 0 ≤ r (Tuple.sort r j₀) := by
            rw [← hk1.1]; exact Tuple.monotone_sort r (le_of_lt hlt1)
          have hr_le : r (Tuple.sort r j₀) ≤ r 0 := by
            rw [← hk2.1]; exact Tuple.monotone_sort r (le_of_lt hlt2)
          have hmem : j₀ ∈ Finset.univ.filter fun k : Fin (m + 1) ↦
              r (Tuple.sort r k) = r 0 ∧ s k = r 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨le_antisymm hr_le hr_ge, hj₀_eq⟩
          have : 0 < lrEqCount s r (r 0) := Finset.card_pos.mpr ⟨j₀, hmem⟩
          omega
        by_cases hL_pos : 0 < lrLeftCount s r (r 0)
        · have hR0 : lrRightCount s r (r 0) = 0 := by omega
          obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hL_pos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
          rcases hk_mem with ⟨hk, hsk_lt⟩
          have hkj : k < j₀ := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (hs hge) (by linarith)
          have hstrict : ∀ t : Fin m, k.1 ≤ t.1 → t.1 < j₀.1 →
              s t.succ < r (Tuple.sort r t.succ) := by
            intro t h1 h2
            have hst : s t.succ ≤ r 0 := by
              rw [← hj₀_eq]; exact hs (Fin.mk_le_mk.mpr (by omega))
            have hrt : r 0 ≤ r (Tuple.sort r t.succ) := by
              rw [← hk]; exact Tuple.monotone_sort r (Fin.mk_le_mk.mpr (by omega))
            rcases lt_or_eq_of_le (le_trans hst hrt) with hlt | heq_t
            · exact hlt
            · exfalso
              have hmem : t.succ ∈ Finset.univ.filter fun k : Fin (m + 1) ↦
                  r (Tuple.sort r k) = r 0 ∧ s k = r 0 := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by linarith, by linarith⟩
              have : 0 < lrEqCount s r (r 0) := Finset.card_pos.mpr ⟨t.succ, hmem⟩
              omega
          obtain ⟨hopt, hcnt⟩ := counts_and_opt_shift_left hs hkj hk (le_of_eq hj₀_eq) hsk_lt
            hstrict
          refine ⟨hopt, ?_, Or.inr ⟨hneed, rfl, rfl⟩⟩
          intro x
          rcases he x with ⟨h1, h2, h3⟩
          rcases hcnt x with ⟨hL, hE, hR⟩
          by_cases hx : r 0 = x
          · rw [← hx] at h2 hL hE hR ⊢
            rw [ite_eq_left rfl] at hL
            refine ⟨fun hR' _ ↦ by omega, fun _ ↦ ?_, fun _ hR' ↦ by omega⟩
            have := h2 hR0
            omega
          · rw [ite_eq_right hx, add_zero] at hL
            rw [hL, hE, hR]
            exact ⟨h1, h2, h3⟩
        · have hL0 : lrLeftCount s r (r 0) = 0 := by omega
          have hR_pos : 0 < lrRightCount s r (r 0) := by omega
          have he0 : e (r 0) = 0 := (he (r 0)).2.2 hL0 hR_pos
          obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp hR_pos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
          rcases hk_mem with ⟨hk, hr0_lt⟩
          have hjk : j₀ < k := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (hs hge) (by linarith)
          have hstrict : ∀ t : Fin m, j₀.1 ≤ t.1 → t.1 < k.1 →
              r (Tuple.sort r t.castSucc) < s t.castSucc := by
            intro t h1 h2
            have hst : r 0 ≤ s t.castSucc := by
              rw [← hj₀_eq]; exact hs (Fin.mk_le_mk.mpr h1)
            have hrt : r (Tuple.sort r t.castSucc) ≤ r 0 := by
              rw [← hk]; exact Tuple.monotone_sort r (Fin.mk_le_mk.mpr (le_of_lt h2))
            rcases lt_or_eq_of_le (le_trans hrt hst) with hlt | heq_t
            · exact hlt
            · exfalso
              have hmem : t.castSucc ∈ Finset.univ.filter fun k : Fin (m + 1) ↦
                  r (Tuple.sort r k) = r 0 ∧ s k = r 0 := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by linarith, by linarith⟩
              have : 0 < lrEqCount s r (r 0) := Finset.card_pos.mpr ⟨t.castSucc, hmem⟩
              omega
          obtain ⟨hopt, hcnt⟩ := counts_and_opt_shift_right hs hjk hk (le_of_eq hj₀_eq.symm)
            hr0_lt hstrict
          exact ⟨hopt, hvalid_right j₀ hL0 hE0 he0 hcnt, Or.inr ⟨hneed, rfl, rfl⟩⟩
    · have hE0 : lrEqCount s r (r 0) = 0 := by
        rw [lrEqCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨_, hsk⟩
        exact heq_set ⟨k, mem_lrEqSet.mpr ⟨Finset.mem_univ _, hsk⟩⟩
      by_cases hlt_set : (lrLtSet s Finset.univ (r 0)).Nonempty
      · have hnot_gt : ¬ (lrGtSet s Finset.univ (r 0)).Nonempty :=
          fun hgt ↦ hneed (lrNeedsBit_iff.mpr ⟨heq_set, hlt_set, hgt⟩)
        have hR0 : lrRightCount s r (r 0) = 0 := by
          rw [lrRightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨_, hsk⟩
          exact hnot_gt ⟨k, mem_lrGtSet.mpr ⟨Finset.mem_univ _, hsk⟩⟩
        have hL_pos : 0 < lrLeftCount s r (r 0) := by omega
        have hj₀_def : j₀ = maxServer s (lrLtSet s Finset.univ (r 0)) hlt_set := by
          exact lrStepNoBit_of_lt s Finset.univ (r 0) Finset.univ_nonempty heq_set hlt_set
        have hj₀_lt : s j₀ < r 0 := by
          rw [hj₀_def]
          exact (mem_lrLtSet.mp (maxServer_mem s _ hlt_set)).2
        have hj₀_max : ∀ t : Fin (m + 1), s t < r 0 → s t ≤ s j₀ := fun t ht ↦ by
          rw [hj₀_def]
          exact le_maxServer s _ hlt_set (mem_lrLtSet.mpr ⟨Finset.mem_univ _, ht⟩)
        rw [ite_eq_left hj₀_lt]
        dsimp only
        obtain ⟨hopt, hval⟩ := hcase_left j₀ hj₀_lt hj₀_max hL_pos hE0
        exact ⟨hopt, hval, Or.inr ⟨hneed, rfl, rfl⟩⟩
      · have hL0 : lrLeftCount s r (r 0) = 0 := by
          rw [lrLeftCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨_, hsk⟩
          exact hlt_set ⟨k, mem_lrLtSet.mpr ⟨Finset.mem_univ _, hsk⟩⟩
        have hR_pos : 0 < lrRightCount s r (r 0) := by omega
        have he0 : e (r 0) = 0 := (he (r 0)).2.2 hL0 hR_pos
        have hgt_set : (lrGtSet s Finset.univ (r 0)).Nonempty := by
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hR_pos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k, mem_lrGtSet.mpr ⟨Finset.mem_univ _, hk.2⟩⟩
        have hj₀_def : j₀ = minServer s (lrGtSet s Finset.univ (r 0)) hgt_set := by
          exact lrStepNoBit_of_gt s Finset.univ (r 0) Finset.univ_nonempty heq_set hlt_set hgt_set
        have hj₀_gt : r 0 < s j₀ := by
          rw [hj₀_def]
          exact (mem_lrGtSet.mp (minServer_mem s _ hgt_set)).2
        have hj₀_min : ∀ t : Fin (m + 1), r 0 < s t → s j₀ ≤ s t := fun t ht ↦ by
          rw [hj₀_def]
          exact minServer_le s _ hgt_set (mem_lrGtSet.mpr ⟨Finset.mem_univ _, ht⟩)
        have hnot_lt : ¬ (s j₀ < r 0) := by linarith
        rw [ite_eq_right hnot_lt]
        dsimp only
        obtain ⟨hopt, hval⟩ := hcase_right j₀ hj₀_gt hj₀_min hR_pos hL0 hE0 he0
        exact ⟨hopt, hval, Or.inr ⟨hneed, rfl, rfl⟩⟩

/-- Online budget-guided execution of Algorithm `LR`: on any monotone server array `s` and
requests `r` with a valid left-direction budget `e`, `lrRunWithBudget s r e` produces a matching
permutation `π` that is a valid execution of `algorithmLR` and achieves exact `optimalCost s r`. -/
theorem lrRunWithBudget_optimal {m : ℕ} {s r : Fin m → ℝ} (hs : Monotone s)
    {e : ℝ → ℕ} (he : ValidLeftBudget s r e) :
    ∃ (π : Equiv.Perm (Fin m)),
      (∀ i : Fin m, π i = lrRunWithBudget s r e i) ∧
      (∃ (φ : ℕ → Bool) (pos : Fin (m + 1) → ℕ), algorithmLR.HasRun s r φ pos π) ∧
      IsOptimalMatching s r π := by
  induction m generalizing e with
  | zero =>
    refine ⟨1, fun i ↦ Fin.elim0 i,
      ⟨fun _ ↦ false, fun _ ↦ 0,
        OnlineAdviceAlg.HasRun.mk rfl (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)⟩,
      isOptimalMatching_iff.mpr fun σ ↦ by simp⟩
  | succ m ih =>
    set res := lrStepWithBudget s Finset.univ (r 0) Finset.univ_nonempty e
    obtain ⟨hopt, hval', h0⟩ := lrStepWithBudget_step_optimal hs he
    have hs' : Monotone (s ∘ res.1.succAbove) := hs.comp (Fin.strictMono_succAbove res.1).monotone
    obtain ⟨π', hπ'_eq, ⟨φ', pos', hrun'⟩, hπ'_opt⟩ := ih hs' hval'
    obtain ⟨φ, pos, hrun⟩ := algorithmLR_hasRun_cons s r res.2.1 res.1 h0 hrun'
    refine ⟨consPerm res.1 π', ?_, ⟨φ, pos, hrun⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · rw [consPerm_zero]
        rfl
      · rw [consPerm_succ, hπ'_eq k]
        change res.1.succAbove (lrRunFrom (s ∘ res.1.succAbove) Finset.univ (by simp) res.2.2
            (r ∘ Fin.succ) k) =
          lrRunFrom s (Finset.univ.erase res.1) _ res.2.2 (r ∘ Fin.succ) k
        have himg := lrRunFrom_image s res.1.succAbove (Fin.strictMono_succAbove res.1)
          Finset.univ (by simp) res.2.2 (r ∘ Fin.succ) k
        simpa only [image_succAbove_univ] using himg.symm
    · rw [isOptimalMatching_iff_cost_eq, matchingCost_consPerm,
        isOptimalMatching_iff_cost_eq.mp hπ'_opt, ← hopt]

end Papers.arxiv_2408_11161
