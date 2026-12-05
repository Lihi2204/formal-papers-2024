module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghada Almashaqbeh, Sixia Chen, Alexander
   Russell, "Competitive Policies for Online Collateral Maintenance", arXiv:2406.17121,
   https://arxiv.org/abs/2406.17121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17121.Defs
public import Papers.arxiv_2406_17121.FlushAll

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds and Randomized 1-Wallet Simulation (`r = 1`)

Formalizes the deterministic 1-wallet impossibility result (Theorem 3) and the 4-competitive
randomized 1-wallet simulation (Remark 2, part 2) from Section 3.3 (`Remarks on the Case r = 1`)
of Ghada Almashaqbeh, Sixia Chen, and Alexander Russell,
*"Competitive Policies for Online Collateral Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `listToDiscSchedule`, `repeatList`: helpers for constructing explicit offline witness schedules
  and repeated transaction blocks.
- `faTwoEpochIdx`: epoch counter (number of flush events before slot `t`) of 2-wallet `FlushAll`.
- `randOneWalletSchedule`: the randomized 1-wallet online policy from Remark 2
  (`main.tex:762-784`), parameterized by an independent per-epoch coin sequence
  `coins : Fin tx.length → Bool` simulating a randomly chosen wallet of 2-wallet `FlushAll`.
- `randOneWalletExpectedValue`: exact uniform expectation of settled value over all
  `2 ^ tx.length` equiprobable coin tapes `coins : Fin tx.length → Bool`.

## Main results

- `no_competitive_det_one_wallet`: Theorem 3
  (`theorem: no deterministic algorithm is competitive when k is 1`, `main.tex:740-760`) — for
  `0 < C` and `0 < F`, no deterministic online 1-wallet algorithm is competitive when `r = 1`.
- `randOneWalletSchedule_valid`, `randOneWalletExpectedValue_eq_half`,
  `randOneWallet_four_competitive`: Remark 2 part 2 (`main.tex:762-784`) — the randomized
  1-wallet simulation of 2-wallet `FlushAll` is valid for every coin tape, achieves expected
  settled value `(1 / 2) * V(FA_{2C,2})`, and is `4`-competitive against 1-wallet `OPT`
  (with zero additive constant).
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Helper: Action-List Schedules and Periodic Concatenation -/

section ActionListHelpers

/-- Convert a list of discrete actions of length `n` into a `DiscSchedule k n`. -/
def listToDiscSchedule {k : ℕ} (acts : List (DiscAction k)) (n : ℕ)
    (hlen : acts.length = n) : DiscSchedule k n :=
  fun i => acts[i.val]'(by omega)

/-- Lookup lemma for `listToDiscSchedule`. -/
theorem listToDiscSchedule_apply {k : ℕ} (acts : List (DiscAction k)) (n : ℕ)
    (hlen : acts.length = n) (i : Fin n) :
    listToDiscSchedule acts n hlen i = acts[i.val]'(by omega) := by
  rfl

private theorem discStateAt_shift {C : ℝ} {k F : ℕ} {tx₁ tx₂ : List ℝ}
    {s : DiscSchedule k (tx₁ ++ tx₂).length} {s₂ : DiscSchedule k tx₂.length}
    (hinit : discStateAt C k F (tx₁ ++ tx₂) s tx₁.length = discInit C k)
    (hagree : ∀ i : Fin tx₂.length, s ⟨tx₁.length + i.val, by simp⟩ = s₂ i) :
    ∀ t : ℕ, t ≤ tx₂.length →
      discStateAt C k F (tx₁ ++ tx₂) s (tx₁.length + t) = discStateAt C k F tx₂ s₂ t := by
  intro t
  induction t with
  | zero => intro _; simpa [discStateAt_zero] using hinit
  | succ t ih =>
    intro ht
    have ht₂ : t < tx₂.length := by omega
    have ht₁₂ : tx₁.length + t < (tx₁ ++ tx₂).length := by simp; omega
    have hidx : tx₁.length + (t + 1) = (tx₁.length + t) + 1 := by omega
    rw [hidx, discStateAt_succ_of_lt C k F s ht₁₂, discStateAt_succ_of_lt C k F s₂ ht₂,
      ih (by omega), hagree ⟨t, ht₂⟩]
    congr 1
    simp [List.getElem_append_right]

/-- Appending two valid discrete action-list schedules when the first returns to `discInit`. -/
theorem validDiscSchedule_append {C : ℝ} {k F : ℕ} {tx₁ tx₂ : List ℝ}
    {a₁ a₂ : List (DiscAction k)} (h1 : a₁.length = tx₁.length) (h2 : a₂.length = tx₂.length)
    (hv1 : ValidDiscSchedule C k F tx₁ (listToDiscSchedule a₁ tx₁.length h1))
    (hv2 : ValidDiscSchedule C k F tx₂ (listToDiscSchedule a₂ tx₂.length h2))
    (hfresh : discStateAt C k F tx₁ (listToDiscSchedule a₁ tx₁.length h1) tx₁.length =
      discInit C k) :
    ValidDiscSchedule C k F (tx₁ ++ tx₂)
        (listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])) ∧
      discStateAt C k F (tx₁ ++ tx₂)
          (listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2]))
          (tx₁ ++ tx₂).length =
        discStateAt C k F tx₂ (listToDiscSchedule a₂ tx₂.length h2) tx₂.length ∧
      discValue (tx₁ ++ tx₂)
          (listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])) =
        discValue tx₁ (listToDiscSchedule a₁ tx₁.length h1) +
          discValue tx₂ (listToDiscSchedule a₂ tx₂.length h2) := by
  have hag1 : ∀ i : Fin tx₁.length,
      listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])
        ⟨i.val, by simp [List.length_append]; omega⟩ = listToDiscSchedule a₁ tx₁.length h1 i := by
    intro i; simp [listToDiscSchedule, List.getElem_append_left (by omega : i.val < a₁.length)]
  have hag2 : ∀ i : Fin tx₂.length,
      listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])
        ⟨tx₁.length + i.val, by simp⟩ = listToDiscSchedule a₂ tx₂.length h2 i := by
    intro i
    simp only [listToDiscSchedule]
    rw [List.getElem_append_right (by omega : a₁.length ≤ tx₁.length + i.val)]
    congr 1; omega
  have hst1 : ∀ t : ℕ, t ≤ tx₁.length →
      discStateAt C k F (tx₁ ++ tx₂)
          (listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])) t =
        discStateAt C k F tx₁ (listToDiscSchedule a₁ tx₁.length h1) t := by
    intro t
    induction t with
    | zero => intro _; simp [discStateAt_zero]
    | succ t ih =>
      intro ht
      rw [discStateAt_succ_of_lt C k F _ (by simp [List.length_append]; omega),
        discStateAt_succ_of_lt C k F _ (by omega), ih (by omega), hag1 ⟨t, by omega⟩]
      congr 1
      simp [List.getElem_append_left (by omega : t < tx₁.length)]
  have hmid : discStateAt C k F (tx₁ ++ tx₂)
      (listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2])) tx₁.length =
      discInit C k := by
    rw [hst1 tx₁.length le_rfl, hfresh]
  have hst2 := discStateAt_shift hmid hag2
  refine ⟨?_, ?_, ?_⟩
  · rw [validDiscSchedule_iff]
    intro t
    by_cases ht : t.val < tx₁.length
    · have hst := hst1 t.val ht.le
      have htx_eq : (tx₁ ++ tx₂)[t] = tx₁[t.val]'ht := by
        simp [List.getElem_append_left ht]
      have hact : listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2]) t =
          listToDiscSchedule a₁ tx₁.length h1 ⟨t.val, ht⟩ := by
        simp [listToDiscSchedule, List.getElem_append_left (by omega : t.val < a₁.length)]
      rw [hst, htx_eq, hact]
      exact (validDiscSchedule_iff.mp hv1) ⟨t.val, ht⟩
    · have hj : t.val - tx₁.length < tx₂.length := by
        have := t.isLt; simp at this; omega
      have hadd : tx₁.length + (t.val - tx₁.length) = t.val := by omega
      have hst := hst2 (t.val - tx₁.length) hj.le
      rw [hadd] at hst
      have hact : listToDiscSchedule (a₁ ++ a₂) (tx₁ ++ tx₂).length (by simp [h1, h2]) t =
          listToDiscSchedule a₂ tx₂.length h2 ⟨t.val - tx₁.length, hj⟩ := by
        simp only [listToDiscSchedule]
        rw [List.getElem_append_right (by omega : a₁.length ≤ t.val)]
        congr 1; omega
      have htx_eq : (tx₁ ++ tx₂)[t] = tx₂[t.val - tx₁.length]'hj := by
        simp [List.getElem_append_right (by omega : tx₁.length ≤ t.val)]
      rw [hst, htx_eq, hact]
      exact (validDiscSchedule_iff.mp hv2) ⟨t.val - tx₁.length, hj⟩
  · have hlen_eq : (tx₁ ++ tx₂).length = tx₁.length + tx₂.length := List.length_append
    simpa [hlen_eq] using hst2 tx₂.length le_rfl
  · rw [discValue_eq_sum, discValue_eq_sum, discValue_eq_sum]
    have hsplit : (Finset.univ : Finset (Fin (tx₁ ++ tx₂).length)) =
        (Finset.univ.filter fun i : Fin (tx₁ ++ tx₂).length => i.val < tx₁.length) ∪
        (Finset.univ.filter fun i : Fin (tx₁ ++ tx₂).length => tx₁.length ≤ i.val) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact lt_or_ge i.val tx₁.length
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (tx₁ ++ tx₂).length => i.val < tx₁.length)
        (Finset.univ.filter fun i : Fin (tx₁ ++ tx₂).length => tx₁.length ≤ i.val) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_nbij
        (fun i : Fin tx₁.length =>
          (⟨i.val, by simp [List.length_append]; omega⟩ : Fin (tx₁ ++ tx₂).length))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_) |>.symm
      rw [discStepVal_eq, discStepVal_eq, hag1 i]
      simp [List.getElem_append_left i.isLt]
    · refine Finset.sum_nbij
        (fun i : Fin tx₂.length => (⟨tx₁.length + i.val, by simp⟩ : Fin (tx₁ ++ tx₂).length))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j hj => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hlt := j.isLt; simp at hlt
          exact ⟨⟨j.val - tx₁.length, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
        (fun i _ => ?_) |>.symm
      rw [discStepVal_eq, discStepVal_eq, hag2 i]
      simp [List.getElem_append_right]

/-- Repeat a block list `blk` `n` times by concatenation. -/
def repeatList {α : Type*} (blk : List α) : ℕ → List α
  | 0 => []
  | n + 1 => repeatList blk n ++ blk

/-- Base equation for `repeatList`. -/
@[simp]
theorem repeatList_zero {α : Type*} (blk : List α) : repeatList blk 0 = [] := by
  rfl

/-- Step equation for `repeatList`. -/
@[simp]
theorem repeatList_succ {α : Type*} (blk : List α) (n : ℕ) :
    repeatList blk (n + 1) = repeatList blk n ++ blk := by
  rfl

/-- Length of `repeatList blk n`. -/
theorem repeatList_length {α : Type*} (blk : List α) (n : ℕ) :
    (repeatList blk n).length = n * blk.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul]

/-- Repeating a valid transaction block preserves validity. -/
theorem isValidTxSeq_repeatList {T : ℝ} {blk : List ℝ} (hblk : IsValidTxSeq T blk)
    (n : ℕ) : IsValidTxSeq T (repeatList blk n) := by
  induction n with
  | zero => exact isValidTxSeq_nil T
  | succ n ih => exact isValidTxSeq_append.mpr ⟨ih, hblk⟩

/-- Offline lower bound on `repeatList blk n` from a single fresh-returning block witness. -/
theorem discOpt_repeatList_ge {C : ℝ} {k F : ℕ} {blk : List ℝ}
    {acts : List (DiscAction k)} (hlen : acts.length = blk.length)
    (hv : ValidDiscSchedule C k F blk (listToDiscSchedule acts blk.length hlen))
    (hfresh : discStateAt C k F blk (listToDiscSchedule acts blk.length hlen) blk.length =
      discInit C k) (n : ℕ) :
    (n : ℝ) * discValue blk (listToDiscSchedule acts blk.length hlen) ≤
      discOpt C k F (repeatList blk n) := by
  have hmain : ∀ m : ℕ,
      ValidDiscSchedule C k F (repeatList blk m)
          (listToDiscSchedule (repeatList acts m) (repeatList blk m).length
            (by simp [repeatList_length, hlen])) ∧
        discStateAt C k F (repeatList blk m)
            (listToDiscSchedule (repeatList acts m) (repeatList blk m).length
              (by simp [repeatList_length, hlen]))
            (repeatList blk m).length = discInit C k ∧
        discValue (repeatList blk m)
            (listToDiscSchedule (repeatList acts m) (repeatList blk m).length
              (by simp [repeatList_length, hlen])) =
          (m : ℝ) * discValue blk (listToDiscSchedule acts blk.length hlen) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · rw [validDiscSchedule_iff]; intro i; exact Fin.elim0 i
      · simp [discStateAt_zero]
      · simp [discValue_eq_sum]
    | succ m ih =>
      rcases ih with ⟨ihv, ihf, ihval⟩
      have happ := validDiscSchedule_append (by simp [repeatList_length, hlen]) hlen ihv hv ihf
      refine ⟨happ.1, happ.2.1.trans hfresh,
        happ.2.2.trans (by rw [ihval, Nat.cast_succ]; ring)⟩
  rcases hmain n with ⟨hv_n, _, hval_n⟩
  rw [← hval_n]
  exact discValue_le_discOpt hv_n

end ActionListHelpers

/-! ### Theorem 3: No Deterministic Competitive 1-Wallet Algorithm when `r = 1` -/

section Theorem3

private noncomputable def microSearch {C : ℝ} {F : ℕ} (A : OnlineDiscAlg C 1 C F) (ε : ℝ) :
    List ℝ → ℕ → List ℝ × Bool
  | pref, 0 => (pref, false)
  | pref, rem + 1 =>
    let pref' := pref ++ [ε]
    if ((A.run pref' ⟨pref.length, by simp [pref']⟩).settle).isSome then
      (pref' ++ [C], true)
    else
      microSearch A ε pref' rem

private theorem run_congr {C : ℝ} {F : ℕ} (A : OnlineDiscAlg C 1 C F)
    {l₁ l₂ : List ℝ} (hl : l₁ = l₂) {i₁ : Fin l₁.length} {i₂ : Fin l₂.length}
    (hi : i₁.val = i₂.val) : A.run l₁ i₁ = A.run l₂ i₂ := by
  subst hl
  have : i₁ = i₂ := Fin.ext hi
  rw [this]

private theorem getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {k : ℕ}
    (hk1 : k < l₁.length) (hk2 : k < l₂.length) : l₁[k]'hk1 = l₂[k]'hk2 := by
  subst h; rfl

private theorem microSearch_spec {C : ℝ} {F : ℕ} (A : OnlineDiscAlg C 1 C F)
    {ε : ℝ} (hε0 : 0 < ε) (hεC : ε ≤ C) :
    ∀ (rem : ℕ) (pref : List ℝ), IsValidTxSeq C pref →
      let res := microSearch A ε pref rem
      (res.2 = false →
        res.1 = pref ++ List.replicate rem ε ∧
        ∀ j : ℕ, j < rem →
          (A.run (pref ++ List.replicate (j + 1) ε)
            ⟨pref.length + j, by simp⟩).settle = none) ∧
      (res.2 = true →
        ∃ j : ℕ, j < rem ∧
          res.1 = pref ++ List.replicate (j + 1) ε ++ [C] ∧
          (∀ i : ℕ, i < j →
            (A.run (pref ++ List.replicate (i + 1) ε)
              ⟨pref.length + i, by simp⟩).settle = none) ∧
          ((A.run (pref ++ List.replicate (j + 1) ε)
            ⟨pref.length + j, by simp⟩).settle).isSome = true) := by
  intro rem
  induction rem with
  | zero =>
    intro pref _
    simp [microSearch]
  | succ rem ih =>
    intro pref hpref
    dsimp only
    unfold microSearch
    dsimp only
    by_cases hset : ((A.run (pref ++ [ε]) ⟨pref.length, by simp⟩).settle).isSome = true
    · rw [ite_eq_left hset]
      refine ⟨fun h => (by cases h), fun _ => ⟨0, Nat.zero_lt_succ _, ?_, fun i hi => by omega, ?_⟩⟩
      · simp
      · simpa using hset
    · rw [ite_eq_right hset]
      have hnone : (A.run (pref ++ [ε]) ⟨pref.length, by simp⟩).settle = none := by
        cases hopt : (A.run (pref ++ [ε]) ⟨pref.length, by simp⟩).settle
        · rfl
        · rw [hopt] at hset; simp at hset
      have hpref' : IsValidTxSeq C (pref ++ [ε]) :=
        isValidTxSeq_append.mpr ⟨hpref, isValidTxSeq_cons.mpr ⟨⟨hε0.le, hεC⟩, isValidTxSeq_nil C⟩⟩
      have hrec := ih (pref ++ [ε]) hpref'
      dsimp only at hrec
      constructor
      · intro hf
        rcases hrec.1 hf with ⟨heq, hno⟩
        refine ⟨?_, ?_⟩
        · rw [heq, List.append_assoc, List.singleton_append, ← List.replicate_succ]
        · intro j hj
          cases j with
          | zero => simpa using hnone
          | succ j =>
            have h1 := hno j (by omega)
            have hrep : pref ++ List.replicate (j + 1 + 1) ε =
                pref ++ [ε] ++ List.replicate (j + 1) ε := by
              rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
            rw [run_congr A hrep
              (i₂ := ⟨(pref ++ [ε]).length + j, by simp; omega⟩) (by simp; omega)]
            exact h1
      · intro ht
        rcases hrec.2 ht with ⟨j, hj, heq, hno, hsome⟩
        refine ⟨j + 1, by omega, ?_, ?_, ?_⟩
        · rw [heq, List.append_assoc, List.append_assoc, List.singleton_append,
            ← List.cons_append, ← List.replicate_succ, List.append_assoc]
        · intro i hi
          cases i with
          | zero => simpa using hnone
          | succ i =>
            have h1 := hno i (by omega)
            have hrep : pref ++ List.replicate (i + 1 + 1) ε =
                pref ++ [ε] ++ List.replicate (i + 1) ε := by
              rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
            rw [run_congr A hrep
              (i₂ := ⟨(pref ++ [ε]).length + i, by simp; omega⟩) (by simp; omega)]
            exact h1
        · have hrep : pref ++ List.replicate (j + 1 + 1) ε =
              pref ++ [ε] ++ List.replicate (j + 1) ε := by
            rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
          rw [run_congr A hrep (i₂ := ⟨(pref ++ [ε]).length + j, by simp; omega⟩) (by simp; omega)]
          exact hsome

private theorem one_wallet_off_round_case1 {C : ℝ} {F m : ℕ} (hC : 0 < C) (hm : 0 < m) :
    let ε := C / (m : ℝ)
    let tx := List.replicate m ε ++ List.replicate F (0 : ℝ)
    ∃ acts : List (DiscAction 1), ∃ hlen : acts.length = tx.length,
      ValidDiscSchedule C 1 F tx (listToDiscSchedule acts tx.length hlen) ∧
      discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) tx.length = discInit C 1 ∧
      discValue tx (listToDiscSchedule acts tx.length hlen) = C := by
  intro ε tx
  let acts : List (DiscAction 1) :=
    List.replicate (m - 1) ⟨some 0, fun _ => false⟩ ++
      [⟨some 0, fun _ => true⟩] ++ List.replicate F (DiscAction.idle 1)
  have hlen : acts.length = tx.length := by simp [acts, tx]; omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_lt : ∀ t : ℕ, t < m →
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) t).rem 0 =
        C - (t : ℝ) * ε ∧
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) t).cooldown 0 = 0 := by
    intro t
    induction t with
    | zero => intro _; simp [discStateAt_zero]
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hr, hc⟩
      have htlen : t < tx.length := by simp [tx]; omega
      rw [discStateAt_succ_of_lt C 1 F _ htlen, discStep_rem, discStep_cooldown]
      have hact_t : listToDiscSchedule acts tx.length hlen ⟨t, htlen⟩ =
          ⟨some 0, fun _ => false⟩ := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have htx_t : tx[t]'htlen = ε := by
        simp only [tx]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hact_t, htx_t]
      simp only [Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq, hr, hc, Nat.cast_succ]
      exact ⟨by ring, trivial⟩
  have hst_m : (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) m).rem 0 = C ∧
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) m).cooldown 0 = F := by
    have hlen1 : m - 1 < tx.length := by simp [tx]; omega
    have hmeq : m = (m - 1) + 1 := by omega
    rw [hmeq, discStateAt_succ_of_lt C 1 F _ hlen1, discStep_rem, discStep_cooldown]
    have hact_m1 : listToDiscSchedule acts tx.length hlen ⟨m - 1, hlen1⟩ =
        ⟨some 0, fun _ => true⟩ := by
      simp only [listToDiscSchedule, acts]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    rw [hact_m1]; simp
  have hst_ge : ∀ d : ℕ, d ≤ F →
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (m + d)).rem 0 = C ∧
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (m + d)).cooldown 0 =
        F - d := by
    intro d
    induction d with
    | zero => intro _; simpa using hst_m
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨hr, hc⟩
      have hlen_d : m + d < tx.length := by simp [tx]; omega
      have heq : m + (d + 1) = (m + d) + 1 := by omega
      rw [heq, discStateAt_succ_of_lt C 1 F _ hlen_d, discStep_rem, discStep_cooldown]
      have hact_d : listToDiscSchedule acts tx.length hlen ⟨m + d, hlen_d⟩ =
          DiscAction.idle 1 := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [hact_d]
      simp only [DiscAction.idle_flush, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq,
        DiscAction.idle_settle, reduceCtorEq, hr, hc]
      exact ⟨trivial, by omega⟩
  refine ⟨acts, hlen, ?_, ?_, ?_⟩
  · rw [validDiscSchedule_iff]
    intro t
    rw [validDiscAction_iff]
    by_cases htm : t.val < m
    · rcases hst_lt t.val htm with ⟨hr, hc⟩
      have htx_t : tx[t] = ε := by
        simp only [tx, Fin.getElem_fin]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hrem_ge : ε ≤ C - (t.val : ℝ) * ε := by
        have ht1 : ((t.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast (by omega : t.val + 1 ≤ m)
        have hmε : (m : ℝ) * ε = C := by
          simp only [ε]; have : (m : ℝ) ≠ 0 := hmR.ne'; field_simp
        have hε0 : 0 < ε := div_pos hC hmR
        nlinarith
      by_cases htlast : t.val < m - 1
      · have hact_t : listToDiscSchedule acts tx.length hlen t = ⟨some 0, fun _ => false⟩ := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rw [hact_t, htx_t]
        refine ⟨fun w _ => ?_, fun _ hw => by simp at hw⟩
        have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0
        exact ⟨hc, by linarith⟩
      · have hact_t : listToDiscSchedule acts tx.length hlen t = ⟨some 0, fun _ => true⟩ := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          have : t.val - (m - 1) = 0 := by omega
          simp [this]
        rw [hact_t, htx_t]
        refine ⟨fun w _ => ?_, fun w _ => ?_⟩
        · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0
          exact ⟨hc, by linarith⟩
        · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0
          exact hc
    · have hact_t : listToDiscSchedule acts tx.length hlen t = DiscAction.idle 1 := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      rw [hact_t]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  · have hfin := hst_ge F le_rfl
    have htxlen : tx.length = m + F := by simp [tx]
    have hst_eq : discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) tx.length =
        discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (m + F) :=
      congrArg _ htxlen
    rw [hst_eq]
    ext w
    · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0; simpa using hfin.1
    · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0; simpa using hfin.2
  · rw [discValue_eq_sum]
    have htxlen : tx.length = m + F := by simp [tx]
    have hsum : (∑ i : Fin tx.length, discStepVal tx (listToDiscSchedule acts tx.length hlen) i) =
        ∑ i : Fin tx.length with i.val < m, ε := by
      have h1 : (∑ i : Fin tx.length, discStepVal tx (listToDiscSchedule acts tx.length hlen) i) =
          ∑ i : Fin tx.length with i.val < m,
            discStepVal tx (listToDiscSchedule acts tx.length hlen) i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hact_i : listToDiscSchedule acts tx.length hlen i = DiscAction.idle 1 := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact discStepVal_of_none (by rw [hact_i, DiscAction.idle_settle])
      rw [h1]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have htx_i : tx[i] = ε := by
        simp only [tx, Fin.getElem_fin]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      by_cases hlt : i.val < m - 1
      · have hact_i : listToDiscSchedule acts tx.length hlen i = ⟨some 0, fun _ => false⟩ := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rw [discStepVal_of_some (by rw [hact_i]), htx_i]
      · have hact_i : listToDiscSchedule acts tx.length hlen i = ⟨some 0, fun _ => true⟩ := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          have : i.val - (m - 1) = 0 := by omega
          simp [this]
        rw [discStepVal_of_some (by rw [hact_i]), htx_i]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin tx.length => i.val < m).card = m := by
      have hbij : (Finset.univ.filter fun i : Fin tx.length => i.val < m) =
          Finset.univ.image (fun r : Fin m => (⟨r.val, by omega⟩ : Fin tx.length)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact r.isLt⟩
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ hr; exact Fin.ext (by simpa using congrArg Fin.val hr)
    rw [hcard]
    have hmR' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [ε]
    field_simp

private theorem one_wallet_off_round_case2 {C ε : ℝ} {F j : ℕ} :
    let tx := List.replicate (j + 1) ε ++ [C] ++ List.replicate F (0 : ℝ)
    ∃ acts : List (DiscAction 1), ∃ hlen : acts.length = tx.length,
      ValidDiscSchedule C 1 F tx (listToDiscSchedule acts tx.length hlen) ∧
      discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) tx.length = discInit C 1 ∧
      discValue tx (listToDiscSchedule acts tx.length hlen) = C := by
  intro tx
  let acts : List (DiscAction 1) :=
    List.replicate (j + 1) (DiscAction.idle 1) ++ [⟨some 0, fun _ => true⟩] ++
      List.replicate F (DiscAction.idle 1)
  have hlen : acts.length = tx.length := by simp [acts, tx]
  have hst_le : ∀ t : ℕ, t ≤ j + 1 →
      discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) t = discInit C 1 := by
    intro t
    induction t with
    | zero => intro _; simp [discStateAt_zero]
    | succ t ih =>
      intro ht
      have htlen : t < tx.length := by simp [tx]; omega
      rw [discStateAt_succ_of_lt C 1 F _ htlen, ih (by omega)]
      have hact_t : listToDiscSchedule acts tx.length hlen ⟨t, htlen⟩ = DiscAction.idle 1 := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hact_t]
      ext w <;> simp [discStep_rem, discStep_cooldown, discRemAfterSettle_eq]
  have hst_j2 :
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (j + 2)).rem 0 = C ∧
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (j + 2)).cooldown 0 = F := by
    have hj1 : j + 1 < tx.length := by simp [tx]
    rw [show j + 2 = (j + 1) + 1 by omega, discStateAt_succ_of_lt C 1 F _ hj1,
      hst_le (j + 1) le_rfl, discStep_rem, discStep_cooldown]
    have hact_j1 : listToDiscSchedule acts tx.length hlen ⟨j + 1, hj1⟩ =
        ⟨some 0, fun _ => true⟩ := by
      simp only [listToDiscSchedule, acts]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    rw [hact_j1]; simp
  have hst_ge : ∀ d : ℕ, d ≤ F →
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (j + 2 + d)).rem 0 = C ∧
      (discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (j + 2 + d)).cooldown 0 =
        F - d := by
    intro d
    induction d with
    | zero => intro _; simpa using hst_j2
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨hr, hc⟩
      have hlen_d : j + 2 + d < tx.length := by simp [tx]; omega
      have heq : j + 2 + (d + 1) = (j + 2 + d) + 1 := by omega
      rw [heq, discStateAt_succ_of_lt C 1 F _ hlen_d, discStep_rem, discStep_cooldown]
      have hact_d : listToDiscSchedule acts tx.length hlen ⟨j + 2 + d, hlen_d⟩ =
          DiscAction.idle 1 := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_right (by simp), List.getElem_replicate]
      rw [hact_d]
      simp only [DiscAction.idle_flush, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq,
        DiscAction.idle_settle, reduceCtorEq, hr, hc]
      exact ⟨trivial, by omega⟩
  refine ⟨acts, hlen, ?_, ?_, ?_⟩
  · rw [validDiscSchedule_iff]
    intro t
    rw [validDiscAction_iff]
    by_cases hlt : t.val < j + 1
    · have hact_t : listToDiscSchedule acts tx.length hlen t = DiscAction.idle 1 := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hact_t]
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    · by_cases heq : t.val = j + 1
      · have hact_t : listToDiscSchedule acts tx.length hlen t = ⟨some 0, fun _ => true⟩ := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [heq]
        have htx_t : tx[t] = C := by
          simp only [tx, Fin.getElem_fin]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [heq]
        rw [heq, hst_le (j + 1) le_rfl, hact_t, htx_t]
        refine ⟨fun w _ => ?_, fun w _ => ?_⟩
        · simp [discInit_rem, discInit_cooldown]
        · simp [discInit_cooldown]
      · have hact_t : listToDiscSchedule acts tx.length hlen t = DiscAction.idle 1 := by
          simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        rw [hact_t]
        exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  · have htxlen : tx.length = j + 2 + F := by simp [tx]; omega
    have hfin := hst_ge F le_rfl
    have hst_eq : discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) tx.length =
        discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) (j + 2 + F) :=
      congrArg _ htxlen
    rw [hst_eq]
    ext w
    · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0; simpa using hfin.1
    · have hw0 : w = 0 := Subsingleton.elim w 0; subst hw0; simpa using hfin.2
  · rw [discValue_eq_sum]
    have hj1 : j + 1 < tx.length := by simp [tx]
    rw [Finset.sum_eq_single (⟨j + 1, hj1⟩ : Fin tx.length)]
    · have hact_j1 : listToDiscSchedule acts tx.length hlen ⟨j + 1, hj1⟩ =
          ⟨some 0, fun _ => true⟩ := by
        simp only [listToDiscSchedule, acts]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      have htx_j1 : tx[j + 1]'hj1 = C := by
        simp only [tx]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      rw [discStepVal_of_some (by rw [hact_j1])]
      exact htx_j1
    · intro i _ hne
      have hival : i.val ≠ j + 1 := fun h => hne (Fin.ext h)
      have hact_i : listToDiscSchedule acts tx.length hlen i = DiscAction.idle 1 := by
        by_cases hlt : i.val < j + 1
        · simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · simp only [listToDiscSchedule, acts]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      exact discStepVal_of_none (by rw [hact_i, DiscAction.idle_settle])
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem one_wallet_rem_le {C T : ℝ} {F : ℕ} {tx : List ℝ}
    (htx : IsValidTxSeq T tx) (s : DiscSchedule 1 tx.length)
    (t : ℕ) (ht : t ≤ tx.length) :
    (discStateAt C 1 F tx s t).rem 0 ≤ C := by
  induction t with
  | zero => simp [discStateAt_zero]
  | succ t ih =>
    have ht' : t < tx.length := by omega
    rw [discStateAt_succ_of_lt C 1 F s ht', discStep_rem]
    split_ifs with hfl
    · simp
    · rw [discRemAfterSettle_eq]
      have h0 : 0 ≤ tx[t]'ht' := htx.nonneg_get ⟨t, ht'⟩
      have hih := ih (by omega)
      split_ifs <;> linarith

/-- **Theorem 3** (`theorem: no deterministic algorithm is competitive when k is 1`,
`main.tex:740-760`): for `0 < C` and `0 < F`, no deterministic online 1-wallet algorithm is
`α`-competitive for any `α : ℝ` when `r = 1` (i.e., `T = C`). -/
theorem no_competitive_det_one_wallet {C : ℝ} {F : ℕ} (hC : 0 < C) (hF : 0 < F)
    (A : OnlineDiscAlg C 1 C F) (α : ℝ) : ¬ IsDiscCompetitive A α := by
  intro hcomp
  rw [isDiscCompetitive_iff] at hcomp
  rcases hcomp with ⟨B, hB⟩
  rcases exists_nat_gt (2 * max α 0 + 1) with ⟨m, hm_gt⟩
  have hm : 0 < m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith [le_max_right α 0]
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ε : ℝ := C / (m : ℝ)
  have hε0 : 0 < ε := div_pos hC hmR
  have hεC : ε ≤ C := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_self hC.le hm1
  have hbuild : ∀ N : ℕ, ∃ (tx : List ℝ) (acts : List (DiscAction 1))
      (hlen : acts.length = tx.length),
      IsValidTxSeq C tx ∧
      ValidDiscSchedule C 1 F tx (listToDiscSchedule acts tx.length hlen) ∧
      discStateAt C 1 F tx (listToDiscSchedule acts tx.length hlen) tx.length = discInit C 1 ∧
      discValue tx (listToDiscSchedule acts tx.length hlen) = (N : ℝ) * C ∧
      ∀ txFull : List ℝ, IsValidTxSeq C txFull → tx.length ≤ txFull.length →
        txFull.take tx.length = tx →
        (∑ i : Fin txFull.length with i.val < tx.length, discStepVal txFull (A.run txFull) i) ≤
          (N : ℝ) * ε := by
    intro N
    induction N with
    | zero =>
      refine ⟨[], [], rfl, isValidTxSeq_nil C, ?_, ?_, ?_, ?_⟩
      · rw [validDiscSchedule_iff]; intro i; exact Fin.elim0 i
      · simp [discStateAt_zero]
      · simp [discValue_eq_sum]
      · intro txFull _ _ _; simp
    | succ N ih =>
      rcases ih with ⟨pref, acts, hlen, hpref_v, hoff_v, hoff_fresh, hoff_val, hA_pref⟩
      have hms := microSearch_spec A hε0 hεC m pref hpref_v
      dsimp only at hms
      set res := microSearch A ε pref m
      cases hflag : res.2
      · rcases hms.1 hflag with ⟨hres1, hnone⟩
        let roundTx := List.replicate m ε ++ List.replicate F (0 : ℝ)
        let tx' := pref ++ roundTx
        have hround_v : IsValidTxSeq C roundTx :=
          isValidTxSeq_append.mpr ⟨isValidTxSeq_replicate m hε0.le hεC,
            isValidTxSeq_replicate F le_rfl hC.le⟩
        have htx'_v : IsValidTxSeq C tx' := isValidTxSeq_append.mpr ⟨hpref_v, hround_v⟩
        rcases one_wallet_off_round_case1 hC hm (F := F) with
          ⟨rActs, hrLen, hrValid, hrFresh, hrVal⟩
        have happ := validDiscSchedule_append hlen hrLen hoff_v hrValid hoff_fresh
        refine ⟨tx', acts ++ rActs, by simp [tx', roundTx, hlen, hrLen], htx'_v, happ.1,
          by rw [happ.2.1, hrFresh], by rw [happ.2.2, hoff_val, hrVal, Nat.cast_succ]; ring, ?_⟩
        intro txFull hFull hle htake
        have htx'_len : tx'.length = pref.length + m + F := by simp [tx', roundTx]; omega
        have htake_pref : txFull.take pref.length = pref := by
          have h1 := congrArg (List.take pref.length) htake
          rw [List.take_take, Nat.min_eq_left (by simp [tx'])] at h1
          simpa [tx', List.take_left] using h1
        have hpref_bound := hA_pref txFull hFull (by simp [tx'] at hle; omega) htake_pref
        have hsplit : (∑ i : Fin txFull.length with i.val < tx'.length,
              discStepVal txFull (A.run txFull) i) =
            (∑ i : Fin txFull.length with i.val < pref.length,
              discStepVal txFull (A.run txFull) i) +
            (∑ i : Fin txFull.length with pref.length ≤ i.val ∧ i.val < tx'.length,
              discStepVal txFull (A.run txFull) i) := by
          rw [← Finset.sum_union]
          · apply Finset.sum_congr _ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            omega
          · rw [Finset.disjoint_left]
            intro i h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [hsplit]
        have htail0 : (∑ i : Fin txFull.length with pref.length ≤ i.val ∧ i.val < tx'.length,
            discStepVal txFull (A.run txFull) i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hget_eq : txFull[i] = roundTx[i.val - pref.length]'(by
              simp only [tx', List.length_append] at hi; omega) := by
            have h1 : (txFull.take tx'.length)[i.val]'(by simp; omega) = txFull[i.val]'i.isLt := by
              simp
            have h2 := getElem_of_eq htake (by simp; omega) hi.2
            rw [Fin.getElem_fin, ← h1, h2]
            simp only [tx']
            rw [List.getElem_append_right hi.1]
          by_cases hj : i.val - pref.length < m
          · let j := i.val - pref.length
            let prefj := pref ++ List.replicate (j + 1) ε
            have hprefj_v : IsValidTxSeq C prefj :=
              isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_replicate (j + 1) hε0.le hεC⟩
            have hlen_j : prefj.length = i.val + 1 := by simp [prefj, j]; omega
            have htake_j : txFull.take (i.val + 1) = prefj.take (i.val + 1) := by
              rw [List.take_of_length_le hlen_j.le]
              have h1 := congrArg (List.take (i.val + 1)) htake
              rw [List.take_take, Nat.min_eq_left (by omega)] at h1
              rw [h1]
              have htx_split : tx' = prefj ++ (List.replicate (m - (j + 1)) ε ++
                  List.replicate F (0 : ℝ)) := by
                simp only [tx', roundTx, prefj, List.append_assoc]
                congr 1
                rw [← List.append_assoc, ← List.replicate_add]
                have hsum : j + 1 + (m - (j + 1)) = m := by dsimp only [j]; omega
                rw [hsum]
              rw [htx_split, ← hlen_j, List.take_left]
            have honl := A.online txFull prefj i.val i.isLt (by omega) hFull hprefj_v htake_j
            have hno_j := hnone j hj
            have hi_eq : (⟨i.val, by omega⟩ : Fin prefj.length) =
                ⟨pref.length + j, by simp [prefj]⟩ := Fin.ext (by dsimp only [j]; omega)
            rw [hi_eq] at honl
            exact discStepVal_of_none (by rw [honl, hno_j])
          · have hzero : txFull[i] = 0 := by
              rw [hget_eq]
              simp only [roundTx]
              rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [discStepVal_eq, hzero]
            split_ifs <;> rfl
        rw [htail0, add_zero, Nat.cast_succ]
        linarith
      · rcases hms.2 hflag with ⟨j, hj, hres1, hnone, hsome⟩
        let roundTx := List.replicate (j + 1) ε ++ [C] ++ List.replicate F (0 : ℝ)
        let tx' := pref ++ roundTx
        have hround_v : IsValidTxSeq C roundTx :=
          isValidTxSeq_append.mpr ⟨isValidTxSeq_append.mpr
            ⟨isValidTxSeq_replicate (j + 1) hε0.le hεC,
              isValidTxSeq_cons.mpr ⟨⟨hC.le, le_rfl⟩, isValidTxSeq_nil C⟩⟩,
            isValidTxSeq_replicate F le_rfl hC.le⟩
        have htx'_v : IsValidTxSeq C tx' := isValidTxSeq_append.mpr ⟨hpref_v, hround_v⟩
        rcases one_wallet_off_round_case2 (C := C) (ε := ε) (F := F) (j := j) with
          ⟨rActs, hrLen, hrValid, hrFresh, hrVal⟩
        have happ := validDiscSchedule_append hlen hrLen hoff_v hrValid hoff_fresh
        refine ⟨tx', acts ++ rActs, by simp [tx', roundTx, hlen, hrLen], htx'_v, happ.1,
          by rw [happ.2.1, hrFresh], by rw [happ.2.2, hoff_val, hrVal, Nat.cast_succ]; ring, ?_⟩
        intro txFull hFull hle htake
        have htx'_len : tx'.length = pref.length + j + 2 + F := by simp [tx', roundTx]; omega
        have htake_pref : txFull.take pref.length = pref := by
          have h1 := congrArg (List.take pref.length) htake
          rw [List.take_take, Nat.min_eq_left (by simp [tx'])] at h1
          simpa [tx', List.take_left] using h1
        have hpref_bound := hA_pref txFull hFull (by simp [tx'] at hle; omega) htake_pref
        have hsplit : (∑ i : Fin txFull.length with i.val < tx'.length,
              discStepVal txFull (A.run txFull) i) =
            (∑ i : Fin txFull.length with i.val < pref.length,
              discStepVal txFull (A.run txFull) i) +
            (∑ i : Fin txFull.length with pref.length ≤ i.val ∧ i.val < tx'.length,
              discStepVal txFull (A.run txFull) i) := by
          rw [← Finset.sum_union]
          · apply Finset.sum_congr _ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            omega
          · rw [Finset.disjoint_left]
            intro i h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [hsplit]
        let sIdx : Fin txFull.length := ⟨pref.length + j, by omega⟩
        let cIdx : Fin txFull.length := ⟨pref.length + j + 1, by omega⟩
        have hget_tail : ∀ i : Fin txFull.length, ∀ h1 : pref.length ≤ i.val,
            ∀ h2 : i.val < tx'.length, txFull[i] = roundTx[i.val - pref.length]'(by
              simp only [tx', List.length_append] at h2; omega) := by
          intro i h1 h2
          have hget1 : (txFull.take tx'.length)[i.val]'(by simp; omega) = txFull[i.val]'i.isLt := by
            simp
          have hget2 := getElem_of_eq htake (by simp; omega) h2
          rw [Fin.getElem_fin, ← hget1, hget2]
          simp only [tx']
          rw [List.getElem_append_right h1]
        have hsIdx_val : txFull[sIdx] = ε := by
          rw [hget_tail sIdx (by dsimp only [sIdx]; omega) (by dsimp only [sIdx]; omega)]
          simp only [roundTx, sIdx]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp), List.getElem_replicate]
        have hcIdx_val : txFull[cIdx] = C := by
          rw [hget_tail cIdx (by dsimp only [cIdx]; omega) (by dsimp only [cIdx]; omega)]
          simp only [roundTx, cIdx]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          have : pref.length + j + 1 - pref.length - (j + 1) = 0 := by omega
          simp [this]
        have hsIdx_settled : (A.run txFull sIdx).settle = some 0 := by
          let prefj := pref ++ List.replicate (j + 1) ε
          have hprefj_v : IsValidTxSeq C prefj :=
            isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_replicate (j + 1) hε0.le hεC⟩
          have hlen_j : prefj.length = sIdx.val + 1 := by simp [prefj, sIdx]; omega
          have htake_j : txFull.take (sIdx.val + 1) = prefj.take (sIdx.val + 1) := by
            rw [List.take_of_length_le hlen_j.le]
            have h1 := congrArg (List.take (sIdx.val + 1)) htake
            rw [List.take_take, Nat.min_eq_left (by dsimp only [sIdx]; omega)] at h1
            rw [h1]
            have htx_split : tx' = prefj ++ ([C] ++ List.replicate F (0 : ℝ)) := by
              simp [tx', roundTx, prefj, List.append_assoc]
            rw [htx_split, ← hlen_j, List.take_left]
          have honl := A.online txFull prefj sIdx.val sIdx.isLt (by omega) hFull hprefj_v htake_j
          have hfin_eq : (⟨sIdx.val, by omega⟩ : Fin prefj.length) =
              ⟨pref.length + j, by simp [prefj]⟩ := Fin.ext rfl
          rw [hfin_eq] at honl
          cases hopt : (A.run txFull sIdx).settle with
          | none => rw [honl] at hopt; rw [hopt] at hsome; simp at hsome
          | some w => exact congrArg some (Subsingleton.elim w 0)
        have hcIdx_none : (A.run txFull cIdx).settle = none := by
          cases hopt : (A.run txFull cIdx).settle with
          | none => rfl
          | some w =>
            exfalso
            have hw0 : w = 0 := Subsingleton.elim w 0
            subst hw0
            have hvFull := A.valid txFull hFull
            have hvc := validDiscAction_iff.mp ((validDiscSchedule_iff.mp hvFull) cIdx)
            have ⟨hcool_c, hrem_c⟩ := hvc.1 0 hopt
            have hstep : discStateAt C 1 F txFull (A.run txFull) cIdx.val =
                discStep C 1 F (discStateAt C 1 F txFull (A.run txFull) sIdx.val) txFull[sIdx]
                  (A.run txFull sIdx) :=
              discStateAt_succ_of_lt C 1 F (A.run txFull) sIdx.isLt
            rw [hstep] at hrem_c hcool_c
            rw [discStep_rem] at hrem_c
            rw [discStep_cooldown] at hcool_c
            cases hfl : (A.run txFull sIdx).flush 0
            · simp only [hfl, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq] at hrem_c
              rw [hsIdx_settled, hsIdx_val] at hrem_c
              simp only [↓reduceIte] at hrem_c
              have hrem_ub := one_wallet_rem_le (C := C) (F := F) hFull (A.run txFull) sIdx.val
                sIdx.isLt.le
              rw [hcIdx_val] at hrem_c
              linarith
            · simp only [hfl, ↓reduceIte] at hcool_c
              omega
        have htail_le : (∑ i : Fin txFull.length with pref.length ≤ i.val ∧ i.val < tx'.length,
            discStepVal txFull (A.run txFull) i) ≤ ε := by
          have hsingle : (∑ i : Fin txFull.length with pref.length ≤ i.val ∧ i.val < tx'.length,
              discStepVal txFull (A.run txFull) i) = discStepVal txFull (A.run txFull) sIdx := by
            rw [Finset.sum_eq_single sIdx]
            · intro i hi hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hival : i.val ≠ pref.length + j := fun h => hne (Fin.ext h)
              by_cases hlt : i.val < pref.length + j
              · let idx := i.val - pref.length
                let prefi := pref ++ List.replicate (idx + 1) ε
                have hprefi_v : IsValidTxSeq C prefi :=
                  isValidTxSeq_append.mpr ⟨hpref_v, isValidTxSeq_replicate (idx + 1) hε0.le hεC⟩
                have hlen_i : prefi.length = i.val + 1 := by simp [prefi, idx]; omega
                have htake_i : txFull.take (i.val + 1) = prefi.take (i.val + 1) := by
                  rw [List.take_of_length_le hlen_i.le]
                  have h1 := congrArg (List.take (i.val + 1)) htake
                  rw [List.take_take, Nat.min_eq_left (by omega)] at h1
                  rw [h1]
                  have htx_split : tx' = prefi ++
                      (List.replicate (j - idx) ε ++ [C] ++ List.replicate F (0 : ℝ)) := by
                    simp only [tx', roundTx, prefi, List.append_assoc]
                    congr 1
                    rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
                    have hsum : idx + 1 + (j - idx) = j + 1 := by dsimp only [idx]; omega
                    rw [hsum]
                    simp [List.append_assoc]
                  rw [htx_split, ← hlen_i, List.take_left]
                have honl := A.online txFull prefi i.val i.isLt (by omega) hFull hprefi_v htake_i
                have hno_i := hnone idx (by omega)
                have hi_eq : (⟨i.val, by omega⟩ : Fin prefi.length) =
                    ⟨pref.length + idx, by simp [prefi]⟩ := Fin.ext (by dsimp only [idx]; omega)
                rw [hi_eq] at honl
                exact discStepVal_of_none (by rw [honl, hno_i])
              · by_cases heqc : i.val = pref.length + j + 1
                · have hieq : i = cIdx := Fin.ext heqc
                  rw [hieq]
                  exact discStepVal_of_none hcIdx_none
                · have hzero : txFull[i] = 0 := by
                    rw [hget_tail i hi.1 hi.2]
                    simp only [roundTx]
                    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                  rw [discStepVal_eq, hzero]
                  split_ifs <;> rfl
            · intro hnot
              exfalso
              apply hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, sIdx]
              omega
          rw [hsingle, discStepVal_of_some hsIdx_settled, hsIdx_val]
        rw [Nat.cast_succ]
        linarith
  have hhalf : max α 0 * ε ≤ C / 2 := by
    have h1 : 2 * max α 0 < (m : ℝ) := by linarith
    have h2 : max α 0 * C < (m : ℝ) * (C / 2) := by nlinarith
    have heq : max α 0 * ε = max α 0 * C / (m : ℝ) := by simp only [ε]; ring
    rw [heq, div_le_iff₀ hmR]
    linarith
  rcases exists_nat_gt (B / (C / 2) + 1) with ⟨N, hN⟩
  rcases hbuild N with ⟨tx, acts, hlen, htx_v, hoff_v, _, hoff_val, hA_bound⟩
  have hopt_ge : (N : ℝ) * C ≤ discOpt C 1 F tx := by
    rw [← hoff_val]
    exact discValue_le_discOpt hoff_v
  have hA_le : discValue tx (A.run tx) ≤ (N : ℝ) * ε := by
    have h := hA_bound tx htx_v le_rfl (List.take_length)
    have hfilt : (Finset.univ.filter fun i : Fin tx.length => i.val < tx.length) = Finset.univ := by
      ext i; simp
    rw [hfilt, ← discValue_eq_sum] at h
    exact h
  have hA_nonneg : 0 ≤ discValue tx (A.run tx) := discValue_nonneg htx_v _
  have hcomp_N := hB tx htx_v
  have hα_mul : α * discValue tx (A.run tx) ≤ max α 0 * ((N : ℝ) * ε) := by
    have h1 : α * discValue tx (A.run tx) ≤ max α 0 * discValue tx (A.run tx) :=
      mul_le_mul_of_nonneg_right (le_max_left α 0) hA_nonneg
    have h2 : max α 0 * discValue tx (A.run tx) ≤ max α 0 * ((N : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hA_le (le_max_right α 0)
    linarith
  have hBN : B < (N : ℝ) * (C / 2) := by
    have hC2 : 0 < C / 2 := by linarith
    exact (div_lt_iff₀ hC2).mp (by linarith)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hhalf_N : max α 0 * ((N : ℝ) * ε) ≤ (N : ℝ) * (C / 2) := by
    have := mul_le_mul_of_nonneg_left hhalf hN_nonneg
    linarith
  linarith

end Theorem3

/-! ### Remark 2 (Part 2): 4-Competitive Randomized 1-Wallet Policy -/

section Remark2Randomized

/-- Epoch counter of 2-wallet `FlushAll`: number of flush slots strictly before slot `t`. -/
noncomputable def faTwoEpochIdx (C : ℝ) (F : ℕ) (tx : List ℝ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin tx.length =>
    i.val < t ∧ (flushAllSchedule (2 * C) 2 F (by omega) tx i).flush 0 = true).card

private theorem faTwoEpochIdx_le (C : ℝ) (F : ℕ) (tx : List ℝ) (t : ℕ) :
    faTwoEpochIdx C F tx t ≤ t := by
  unfold faTwoEpochIdx
  have hsub : (Finset.univ.filter fun i : Fin tx.length =>
        i.val < t ∧ (flushAllSchedule (2 * C) 2 F (by omega) tx i).flush 0 = true) ⊆
      (Finset.univ.filter fun i : Fin tx.length => i.val < t) :=
    fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
  calc
    (Finset.univ.filter fun i : Fin tx.length =>
        i.val < t ∧ (flushAllSchedule (2 * C) 2 F (by omega) tx i).flush 0 = true).card
      ≤ (Finset.univ.filter fun i : Fin tx.length => i.val < t).card := Finset.card_le_card hsub
    _ ≤ t := by
      have hinj : Function.Injective (fun i : Fin tx.length => i.val) := fun _ _ h => Fin.ext h
      have hcard := Finset.card_image_of_injective
        (Finset.univ.filter fun i : Fin tx.length => i.val < t) hinj
      rw [← hcard]
      have himg : (Finset.univ.filter fun i : Fin tx.length => i.val < t).image Fin.val ⊆
          Finset.range t := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr hi
      exact (Finset.card_le_card himg).trans (by simp)

private theorem faTwoEpochIdx_succ (C : ℝ) (F : ℕ) (tx : List ℝ) {t : ℕ} (ht : t < tx.length) :
    faTwoEpochIdx C F tx (t + 1) = faTwoEpochIdx C F tx t +
      if (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, ht⟩).flush 0 = true then 1 else 0 := by
  unfold faTwoEpochIdx
  by_cases hfl : (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, ht⟩).flush 0 = true
  · rw [ite_eq_left hfl]
    have hset : (Finset.univ.filter fun i : Fin tx.length =>
          i.val < t + 1 ∧ (flushAllSchedule (2 * C) 2 F (by omega) tx i).flush 0 = true) =
        insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin tx.length =>
          i.val < t ∧ (flushAllSchedule (2 * C) 2 F (by omega) tx i).flush 0 = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hf⟩
        by_cases h : i.val = t
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hf⟩
      · rintro (heq | ⟨hlt, hf⟩)
        · refine ⟨by omega, ?_⟩
          have hieq : i = ⟨t, ht⟩ := Fin.ext heq
          rwa [hieq]
        · exact ⟨by omega, hf⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right hfl, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hf⟩
      have hne : i.val ≠ t := by
        intro heq
        have hieq : i = ⟨t, ht⟩ := Fin.ext heq
        rw [hieq] at hf
        exact hfl hf
      exact ⟨by omega, hf⟩
    · rintro ⟨hlt, hf⟩
      exact ⟨by omega, hf⟩

/-- The randomized 1-wallet online schedule from Remark 2 (`main.tex:772-782`): given an
independent per-epoch coin sequence `coins : Fin tx.length → Bool`, in epoch `e` the single wallet
simulates wallet `0` (if `coins e = false`) or wallet `1` (if `coins e = true`) of 2-wallet
`FlushAll` with total collateral `2 * C`. -/
noncomputable def randOneWalletSchedule (C : ℝ) (F : ℕ) (tx : List ℝ)
    (coins : Fin tx.length → Bool) : DiscSchedule 1 tx.length :=
  fun t =>
    let e : Fin tx.length :=
      ⟨faTwoEpochIdx C F tx t.val, lt_of_le_of_lt (faTwoEpochIdx_le C F tx t.val) t.isLt⟩
    let w : Fin 2 := if coins e then 1 else 0
    let fa := flushAllSchedule (2 * C) 2 F (by omega) tx t
    ⟨if fa.settle = some w then some 0 else none, fun _ => fa.flush 0⟩

/-- Validity of `randOneWalletSchedule` in `Disc^{C,1}_F` for EVERY coin tape `coins`
(`main.tex:772-782`). -/
theorem randOneWalletSchedule_valid (C : ℝ) (F : ℕ) (tx : List ℝ)
    (coins : Fin tx.length → Bool) :
    ValidDiscSchedule C 1 F tx (randOneWalletSchedule C F tx coins) := by
  have hsync : ∀ t : ℕ, (ht : t < tx.length) →
      let e : Fin tx.length :=
        ⟨faTwoEpochIdx C F tx t, lt_of_le_of_lt (faTwoEpochIdx_le C F tx t) ht⟩
      let w : Fin 2 := if coins e then 1 else 0
      (discStateAt C 1 F tx (randOneWalletSchedule C F tx coins) t).rem 0 =
        (flushAllState (2 * C) 2 F (by omega) tx t).rem w ∧
      (discStateAt C 1 F tx (randOneWalletSchedule C F tx coins) t).cooldown 0 =
        (flushAllState (2 * C) 2 F (by omega) tx t).cooldown w := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp only [discStateAt_zero, flushAllState_zero, discInit_rem, discInit_cooldown]
      exact ⟨by ring, trivial⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hrem_t, hcool_t⟩
      dsimp only at hrem_t hcool_t ⊢
      let et : Fin tx.length :=
        ⟨faTwoEpochIdx C F tx t, lt_of_le_of_lt (faTwoEpochIdx_le C F tx t) (by omega)⟩
      let wt : Fin 2 := if coins et then 1 else 0
      let es : Fin tx.length :=
        ⟨faTwoEpochIdx C F tx (t + 1), lt_of_le_of_lt (faTwoEpochIdx_le C F tx (t + 1)) ht⟩
      let ws : Fin 2 := if coins es then 1 else 0
      rw [discStateAt_succ_of_lt C 1 F _ (by omega : t < tx.length),
        flushAllState_succ_of_lt (2 * C) 2 F (by omega) (by omega : t < tx.length),
        discStep_rem, discStep_cooldown, discStep_rem, discStep_cooldown]
      have hfl_same : (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).flush ws =
          (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).flush 0 :=
        flushAllSchedule_flush_uniform (2 * C) 2 F (by omega) tx ⟨t, by omega⟩ ws
      have hrand_t : randOneWalletSchedule C F tx coins ⟨t, by omega⟩ =
          ⟨if (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).settle = some wt then
              some 0 else none,
            fun _ => (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).flush 0⟩ := rfl
      have hfa_act : flushAllAction (by omega : 0 < 2)
            (flushAllState (2 * C) 2 F (by omega) tx t) tx[t] =
          flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩ :=
        (flushAllSchedule_apply (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).symm
      rw [hrand_t, hfa_act, hfl_same]
      by_cases hfl : (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).flush 0 = true
      · simp only [hfl, ↓reduceIte]
        exact ⟨by ring, trivial⟩
      · have hfl_f : (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).flush 0 = false :=
          Bool.eq_false_iff.mpr hfl
        have hidx_eq : faTwoEpochIdx C F tx (t + 1) = faTwoEpochIdx C F tx t := by
          rw [faTwoEpochIdx_succ C F tx (by omega : t < tx.length), ite_eq_right hfl, add_zero]
        simp only [hfl_f, Bool.false_eq_true, ↓reduceIte, discRemAfterSettle_eq, hrem_t, hcool_t,
          hidx_eq]
        by_cases hset :
            (flushAllSchedule (2 * C) 2 F (by omega) tx ⟨t, by omega⟩).settle = some wt
        · simp [wt, et, hset]
        · simp [wt, et, hset]
  rw [validDiscSchedule_iff]
  intro t
  have ⟨hrem_t, hcool_t⟩ := hsync t.val t.isLt
  let e : Fin tx.length :=
    ⟨faTwoEpochIdx C F tx t.val, lt_of_le_of_lt (faTwoEpochIdx_le C F tx t.val) t.isLt⟩
  let w : Fin 2 := if coins e then 1 else 0
  have hfa_valid := validDiscAction_iff.mp
    ((validDiscSchedule_iff.mp (flushAllSchedule_valid (2 * C) 2 F (by omega) tx)) t)
  rw [flushAllState_eq_discStateAt (2 * C) 2 F (by omega) tx t.isLt.le] at hfa_valid
  rw [validDiscAction_iff]
  have hrand_t : randOneWalletSchedule C F tx coins t =
      ⟨if (flushAllSchedule (2 * C) 2 F (by omega) tx t).settle = some w then some 0 else none,
        fun _ => (flushAllSchedule (2 * C) 2 F (by omega) tx t).flush 0⟩ := rfl
  rw [hrand_t]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    dsimp only at hu
    split_ifs at hu with hset
    have ⟨hc, hr⟩ := hfa_valid.1 w hset
    dsimp only [w, e] at hc hr
    exact ⟨by omega, by linarith⟩
  · have hu0 : u = 0 := Subsingleton.elim u 0
    subst hu0
    dsimp only at hu
    have hfw : (flushAllSchedule (2 * C) 2 F (by omega) tx t).flush w = true := by
      rw [flushAllSchedule_flush_uniform (2 * C) 2 F (by omega) tx t w]; exact hu
    have hc := hfa_valid.2 w hfw
    dsimp only [w, e] at hc
    omega

/-- Exact uniform expectation of the settled value of `randOneWalletSchedule` over all
`2 ^ tx.length` equiprobable coin tapes `coins : Fin tx.length → Bool` (`main.tex:778-781`). -/
noncomputable def randOneWalletExpectedValue (C : ℝ) (F : ℕ) (tx : List ℝ) : ℝ :=
  (∑ coins : Fin tx.length → Bool, discValue tx (randOneWalletSchedule C F tx coins)) /
    (2 : ℝ) ^ tx.length

/-- The expected settled value of the randomized 1-wallet simulation equals exactly half the
settled value of 2-wallet `FlushAll` (`main.tex:778-780`). -/
theorem randOneWalletExpectedValue_eq_half (C : ℝ) (F : ℕ) (tx : List ℝ) :
    randOneWalletExpectedValue C F tx =
      (1 / 2 : ℝ) * discValue tx ((flushAllAlg (2 * C) 2 (by omega) C F).run tx) := by
  unfold randOneWalletExpectedValue
  simp_rw [discValue_eq_sum]
  rw [Finset.sum_comm]
  have hper_slot : ∀ t : Fin tx.length,
      (∑ coins : Fin tx.length → Bool,
          discStepVal tx (randOneWalletSchedule C F tx coins) t) =
        ((2 : ℝ) ^ tx.length / 2) *
          discStepVal tx (flushAllSchedule (2 * C) 2 F (by omega) tx) t := by
    intro t
    let e : Fin tx.length :=
      ⟨faTwoEpochIdx C F tx t.val, lt_of_le_of_lt (faTwoEpochIdx_le C F tx t.val) t.isLt⟩
    let flip : (Fin tx.length → Bool) ≃ (Fin tx.length → Bool) :=
      { toFun := fun c => Function.update c e (!(c e))
        invFun := fun c => Function.update c e (!(c e))
        left_inv := fun c => by
          ext i
          by_cases h : i = e
          · subst h; simp
          · simp [h]
        right_inv := fun c => by
          ext i
          by_cases h : i = e
          · subst h; simp
          · simp [h] }
    have hflip_sum : (∑ coins : Fin tx.length → Bool,
          discStepVal tx (randOneWalletSchedule C F tx (flip coins)) t) =
        ∑ coins : Fin tx.length → Bool,
          discStepVal tx (randOneWalletSchedule C F tx coins) t :=
      Fintype.sum_equiv flip _ _ (fun _ => rfl)
    have hpair : ∀ coins : Fin tx.length → Bool,
        discStepVal tx (randOneWalletSchedule C F tx coins) t +
          discStepVal tx (randOneWalletSchedule C F tx (flip coins)) t =
        discStepVal tx (flushAllSchedule (2 * C) 2 F (by omega) tx) t := by
      intro coins
      have hce : flip coins e = !(coins e) := by simp [flip]
      rw [discStepVal_eq, discStepVal_eq, discStepVal_eq]
      unfold randOneWalletSchedule
      dsimp only
      change (if (if (flushAllSchedule (2 * C) 2 F (by omega) tx t).settle =
            some (if coins e then 1 else 0) then some (0 : Fin 1) else none).isSome
          then tx[t] else 0) +
        (if (if (flushAllSchedule (2 * C) 2 F (by omega) tx t).settle =
            some (if flip coins e then 1 else 0) then some (0 : Fin 1) else none).isSome
          then tx[t] else 0) =
        if ((flushAllSchedule (2 * C) 2 F (by omega) tx t).settle).isSome then tx[t] else 0
      rw [hce]
      cases hset : (flushAllSchedule (2 * C) 2 F (by omega) tx t).settle with
      | none => simp
      | some w =>
        fin_cases w <;> cases hc : coins e <;> simp
    have h2sum : 2 * (∑ coins : Fin tx.length → Bool,
          discStepVal tx (randOneWalletSchedule C F tx coins) t) =
        (2 : ℝ) ^ tx.length *
          discStepVal tx (flushAllSchedule (2 * C) 2 F (by omega) tx) t := by
      have h1 : 2 * (∑ coins : Fin tx.length → Bool,
            discStepVal tx (randOneWalletSchedule C F tx coins) t) =
          (∑ coins : Fin tx.length → Bool,
            discStepVal tx (randOneWalletSchedule C F tx coins) t) +
          (∑ coins : Fin tx.length → Bool,
            discStepVal tx (randOneWalletSchedule C F tx (flip coins)) t) := by
        rw [hflip_sum]; ring
      rw [h1, ← Finset.sum_add_distrib]
      simp_rw [hpair]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  simp_rw [hper_slot]
  rw [← Finset.mul_sum]
  have h2pow : ((2 : ℝ) ^ tx.length) ≠ 0 := by positivity
  rw [flushAllAlg_run]
  field_simp

/-- **Remark 2 (Part 2)** (`main.tex:762-784`): when `k = 1` and `r = 1` (`T = C`), the
randomized 1-wallet simulation of 2-wallet `FlushAll` is `4`-competitive in expectation against
1-wallet `OPT` (with zero additive constant). -/
theorem randOneWallet_four_competitive {C : ℝ} (hC : 0 < C) (F : ℕ)
    {tx : List ℝ} (htx : IsValidTxSeq C tx) :
    discOpt C 1 F tx ≤ 4 * randOneWalletExpectedValue C F tx := by
  have h2 := flushAll_two_wallet_two_competitive hC F htx
  rw [randOneWalletExpectedValue_eq_half]
  linarith

end Remark2Randomized

end Papers.arxiv_2406_17121

end
