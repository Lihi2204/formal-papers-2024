module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2403_02198.Defs
public import Papers.arxiv_2403_02198.PolyTimeFractional

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Papers.arxiv_2403_02198.OutTreeIntegrality
import Papers.arxiv_2403_02198.OutTreeIntegralityHelpers
public import Papers.arxiv_2403_02198.Verifier

/-!
# Polynomial-Time Exact-Deadline and Out-Tree Scheduling (Theorems 10 & 11)

Formalizes Theorems 10 and 11 of Section 5 of *Payment Scheduling in the Interval Debt Model*:

- **Theorem 10 (`thm:ptime-t1eqt2`)**: For every variant `AoN`, `PP`, `FP`, both
  `BailoutMinimization variant` and `PerfectScheduling variant` restricted to exact-deadline
  instances (`HasExactDeadlines`, i.e., `D_{t₁}(e) = D_{t₂}(e)`) belong to `P`.
- **Theorem 11 (`thm:ptime out-tree`)**: `BailoutMinimization .PP` and `PerfectScheduling .PP`
  restricted to rooted out-trees (`IsOutTree`) belong to `P`, combining Theorem 9
  (`PolyTimeFractional`) with out-tree integrality (`bailoutMinimization_pp_iff_fp_of_isOutTree`)
  and a polynomial-time out-tree recognizer (`isOutTreeBool`).
-/

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ## Shared Polynomial-Time Helper: List Maximum -/

/-- Maximum element of a list of natural numbers (0 for the empty list). -/
@[expose] public def listMax (l : List ℕ) : ℕ :=
  l.foldl max 0

private lemma foldl_max_eq_init_or_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      rcases max_choice init a with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by rw [hm]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma le_foldl_max_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init a).trans (ih (max init a))

private lemma le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right init x).trans (le_foldl_max_init as (max init x))
    · exact ih hmem (max init a)

private lemma foldl_max_le {l : List ℕ} {init M : ℕ} (hi : init ≤ M)
    (hl : ∀ x ∈ l, x ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hi (hl a List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

private lemma le_listMax_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMax l :=
  le_foldl_max_of_mem hx 0

private lemma listMax_le_iff {l : List ℕ} {M : ℕ} :
    listMax l ≤ M ↔ ∀ x ∈ l, x ≤ M :=
  ⟨fun h _ hx => (le_listMax_of_mem hx).trans h, fun h => foldl_max_le (Nat.zero_le _) h⟩

private lemma computableInPolyTime_listMax :
    ComputableInPolyTime listMax (encList encNat) encNat := by
  unfold listMax
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat :=
    binary_max' (fst encNat encNat) (snd encNat encNat)
  have hbound : PolyBounded (fun l : List ℕ => (encList encNat l).length)
      (fun l => (encList encNat l).length + (encNat 0).length) :=
    PolyBounded.of_forall_le ((encNat 0).length + 1) 1 fun l => by
      simp only [pow_one, Nat.add_mul, one_mul]
      have : (encNat 0).length ≤ (encNat 0).length * ((encList encNat l).length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
  refine ComputableInPolyTime.foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    id' (.const 0) hstep hbound fun l i _ => ?_
  rcases foldl_max_eq_init_or_mem (l.take i) 0 with h0 | hmem
  · rw [h0]; omega
  · have hmem' : (l.take i).foldl max 0 ∈ l := List.mem_of_mem_take hmem
    have hle := length_le_encList_of_mem encNat hmem'
    omega

/-! ## Theorem 10: Polynomial-Time Solvability for Exact Deadlines (`D_{t₁} = D_{t₂}`) -/

/-- Polynomial-time recognizer for exact-deadline instances (`∀ d ∈ I.debts, d.start = d.deadline`).
-/
@[expose] public def hasExactDeadlinesBool (I : IDMInstance) : Bool :=
  I.debts.all fun d => decide (d.start = d.deadline)

public lemma hasExactDeadlinesBool_eq_true_iff (I : IDMInstance) :
    hasExactDeadlinesBool I = true ↔ I.HasExactDeadlines := by
  change (I.debts.all fun d => decide (d.start = d.deadline)) = true ↔
    ∀ d ∈ I.debts, d.start = d.deadline
  simp only [List.all_eq_true, decide_eq_true_eq]

private lemma computableInPolyTime_hasExactDeadlinesBool :
    ComputableInPolyTime hasExactDeadlinesBool encIDM encBool := by
  unfold hasExactDeadlinesBool
  refine allWithInput (encIDM_debts_polyTime id') ?_
  have hd := snd encIDM encDebt
  exact decide_eq' (encDebt_start_polyTime hd) (encDebt_deadline_polyTime hd)

/-- Total outgoing debt amount of bank `v` with deadline at most `t`. -/
@[expose] public def exactOut (I : IDMInstance) (v t : ℕ) : ℕ :=
  ((I.debts.filter fun d => decide (d.debtor = v ∧ d.deadline ≤ t)).map (·.amount)).sum

/-- Total incoming debt amount of bank `v` with deadline at most `t`. -/
@[expose] public def exactIn (I : IDMInstance) (v t : ℕ) : ℕ :=
  ((I.debts.filter fun d => decide (d.creditor = v ∧ d.deadline ≤ t)).map (·.amount)).sum

/-- Bailout deficit of bank `v` at timestamp `t` under forced exact-deadline payments. -/
@[expose] public def exactDeficitAt (I : IDMInstance) (v t : ℕ) : ℕ :=
  exactOut I v t - (exactIn I v t + I.initAssets.getD v 0)

/-- Minimum bailout required at bank `v` on an exact-deadline instance. -/
@[expose] public def exactMinBailoutAt (I : IDMInstance) (v : ℕ) : ℕ :=
  listMax (I.debts.map fun d => exactDeficitAt I v d.deadline)

/-- Minimum total bailout across all banks on an exact-deadline instance. -/
@[expose] public def exactTotalMinBailout (I : IDMInstance) : ℕ :=
  ((List.range I.initAssets.length).map fun v => exactMinBailoutAt I v).sum

/-- Polynomial-time decider for exact-deadline `BailoutMinimization` (all variants). -/
@[expose] public def decideExactIDM (p : IDMInstance × ℕ) : Bool :=
  isWellFormedBool p.1 && hasExactDeadlinesBool p.1 &&
    decide (exactTotalMinBailout p.1 ≤ p.2)

private lemma list_filter_map_sum_eq_finset {α : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → ℕ) :
    (((l.filter fun a => decide (P a)).map f).sum : ℚ) =
      ∑ e : Fin l.length, if P l[e] then (f l[e] : ℚ) else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    change _ = ∑ e : Fin (as.length + 1), if P (a :: as)[e] then (f (a :: as)[e] : ℚ) else 0
    rw [Fin.sum_univ_succ]
    by_cases h : P a <;> simp [h, ih]

private lemma exactOut_cast (I : IDMInstance) (v t : ℕ) :
    (exactOut I v t : ℚ) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0 :=
  list_filter_map_sum_eq_finset I.debts (fun d => d.debtor = v ∧ d.deadline ≤ t) (·.amount)

private lemma exactIn_cast (I : IDMInstance) (v t : ℕ) :
    (exactIn I v t : ℚ) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0 :=
  list_filter_map_sum_eq_finset I.debts (fun d => d.creditor = v ∧ d.deadline ≤ t) (·.amount)

private lemma exactOut_mono {I : IDMInstance} {v t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    exactOut I v t₁ ≤ exactOut I v t₂ := by
  have hq : (exactOut I v t₁ : ℚ) ≤ (exactOut I v t₂ : ℚ) := by
    rw [exactOut_cast, exactOut_cast]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans h⟩ h2
    · exact Nat.cast_nonneg _
    · exact le_rfl
  exact_mod_cast hq

private lemma exactIn_mono {I : IDMInstance} {v t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    exactIn I v t₁ ≤ exactIn I v t₂ := by
  have hq : (exactIn I v t₁ : ℚ) ≤ (exactIn I v t₂ : ℚ) := by
    rw [exactIn_cast, exactIn_cast]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans h⟩ h2
    · exact Nat.cast_nonneg _
    · exact le_rfl
  exact_mod_cast hq

private lemma exactDeficitAt_le_exactMinBailoutAt (I : IDMInstance) (v t : ℕ) :
    exactDeficitAt I v t ≤ exactMinBailoutAt I v := by
  let S := I.debts.filter fun d => decide (d.debtor = v ∧ d.deadline ≤ t)
  by_cases hS : S = []
  · have hout0 : exactOut I v t = 0 := by
      unfold exactOut; change (S.map (·.amount)).sum = 0; simp [hS]
    unfold exactDeficitAt; rw [hout0, Nat.zero_sub]; exact Nat.zero_le _
  · set t_max := listMax (S.map (·.deadline))
    have hmem_t : t_max ∈ S.map (·.deadline) := by
      rcases foldl_max_eq_init_or_mem (S.map (·.deadline)) 0 with h0 | hm
      · cases hSc : S with
        | nil => exact absurd hSc hS
        | cons d ds =>
          have h1 : d.deadline ≤ t_max := le_listMax_of_mem (by simp [hSc])
          have h2 : t_max = 0 := h0
          have hd0 : d.deadline = 0 := by omega
          simp [h2, hd0]
      · exact hm
    rcases List.mem_map.mp hmem_t with ⟨d₀, hd₀S, hd₀_eq⟩
    have hd₀I : d₀ ∈ I.debts := (List.mem_filter.mp hd₀S).1
    have ht_le : t_max ≤ t := listMax_le_iff.mpr fun x hx => by
      rcases List.mem_map.mp hx with ⟨d, hdS, rfl⟩
      exact (decide_eq_true_eq.mp (List.mem_filter.mp hdS).2).2
    have hout_eq : exactOut I v t = exactOut I v t_max := by
      unfold exactOut
      congr 2
      refine List.filter_congr fun d hd => ?_
      simp only [decide_eq_decide]
      constructor
      · intro h
        refine ⟨h.1, le_listMax_of_mem ?_⟩
        exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, decide_eq_true h⟩, rfl⟩
      · intro h; exact ⟨h.1, h.2.trans ht_le⟩
    have hin_le : exactIn I v t_max ≤ exactIn I v t := exactIn_mono ht_le
    have hdef_le : exactDeficitAt I v t ≤ exactDeficitAt I v t_max := by
      unfold exactDeficitAt
      rw [hout_eq]
      exact Nat.sub_le_sub_left (Nat.add_le_add_right hin_le _) _
    exact hdef_le.trans (le_listMax_of_mem (List.mem_map.mpr ⟨d₀, hd₀I, by rw [hd₀_eq]⟩))

private lemma exactTotalMinBailout_le_iff (variant : PaymentVariant)
    {I : IDMInstance} (hI : I.IsWellFormed) (hex : I.HasExactDeadlines) (b : ℕ) :
    exactTotalMinBailout I ≤ b ↔ (I, b) ∈ BailoutMinimization variant := by
  rw [← hasCleanPerfect_iff_mem_bailoutMinimization hI variant b]
  constructor
  · intro hle
    let B : ℕ → ℚ := fun v => if v < I.numNodes then (exactMinBailoutAt I v : ℚ) else 0
    let σ : Schedule := fun e t =>
      if h : e < I.debts.length then
        if t = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0
      else 0
    have hB : I.IsValidBailout variant b B := by
      refine ⟨fun v hv => ?_, ?_⟩
      · dsimp only [B]; simp only [hv, ↓reduceIte]
        cases variant with
        | AoN => exact ⟨exactMinBailoutAt I v, rfl⟩
        | PP => exact ⟨exactMinBailoutAt I v, rfl⟩
        | FP => exact Nat.cast_nonneg _
      · have hsum : ∑ v ∈ Finset.range I.numNodes, B v = (exactTotalMinBailout I : ℚ) := by
          unfold exactTotalMinBailout
          rw [hI.1]
          have hrange : (((List.range I.numNodes).map fun v => exactMinBailoutAt I v).sum : ℚ) =
              ∑ v ∈ Finset.range I.numNodes, (exactMinBailoutAt I v : ℚ) := by
            clear hle B σ
            induction I.numNodes with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, Nat.cast_add, Finset.sum_range_succ, ih]
          rw [hrange]
          refine Finset.sum_congr rfl fun v hv => by
            dsimp only [B]; simp only [Finset.mem_range.mp hv, ↓reduceIte]
        rw [hsum]; exact_mod_cast hle
    have hpaid : ∀ (e : Fin I.debts.length) (t : ℕ),
        IDMInstance.paidBy σ e.1 t =
          if I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0 := by
      intro e t
      have hdl1 : 1 ≤ I.debts[e].deadline := by
        have hd := hI.2 I.debts[e] (List.getElem_mem e.2); omega
      dsimp only [IDMInstance.paidBy_eq]
      split_ifs with hle_t
      · rw [Finset.sum_eq_single I.debts[e].deadline]
        · dsimp only [σ]; simp [e.2]
        · intro τ _ hne
          simp only [Fin.getElem_fin] at hne
          dsimp only [σ]; simp [e.2, hne]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hdl1, hle_t⟩) hnot
      · refine Finset.sum_eq_zero fun τ hτ => ?_
        have hτ2 := (Finset.mem_Icc.mp hτ).2
        have hne : τ ≠ I.debts[e].deadline := by omega
        simp only [Fin.getElem_fin] at hne
        dsimp only [σ]; simp [e.2, hne]
    refine ⟨B, σ, hB, ?_, ?_, ?_, ?_⟩
    · intro e t
      dsimp only [σ]
      simp only [e.2, ↓reduceDIte]
      cases variant with
      | AoN => split_ifs <;> simp
      | PP => split_ifs <;> [exact ⟨I.debts[e].amount, rfl⟩; exact ⟨0, by simp⟩]
      | FP => split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · intro e t hout
      have hsd : I.debts[e].start = I.debts[e].deadline := hex I.debts[e] (List.getElem_mem e.2)
      have hne : t ≠ I.debts[e].deadline := by omega
      simp only [Fin.getElem_fin] at hne
      dsimp only [σ]; simp [e.2, hne]
    · intro e
      have hsd : I.debts[e].start = I.debts[e].deadline := hex I.debts[e] (List.getElem_mem e.2)
      rw [hsd, Finset.Icc_self, Finset.sum_singleton]
      dsimp only [σ]; simp [e.2]
    · intro v hv t
      rw [cashWithBailout_eq_cum]
      have hin : (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) =
          (exactIn I v t : ℚ) := by
        rw [exactIn_cast]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hpaid e t]
        split_ifs <;> first | rfl | omega
      have hout : (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) =
          (exactOut I v t : ℚ) := by
        rw [exactOut_cast]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hpaid e t]
        split_ifs <;> first | rfl | omega
      rw [hin, hout]
      have hdef := exactDeficitAt_le_exactMinBailoutAt I v t
      unfold exactDeficitAt at hdef
      have hnat : exactOut I v t ≤
        exactIn I v t + I.initAssets.getD v 0 + exactMinBailoutAt I v := by
        omega
      have hq : (exactOut I v t : ℚ) ≤
          (exactIn I v t : ℚ) + (I.initAsset v : ℚ) + (exactMinBailoutAt I v : ℚ) := by
        have : (I.initAssets.getD v 0 : ℚ) = (I.initAsset v : ℚ) := by simp
          [IDMInstance.initAsset_eq]
        rw [← this]; exact_mod_cast hnat
      have hBv : B v = (exactMinBailoutAt I v : ℚ) := by dsimp only [B]; simp only [hv, ↓reduceIte]
      rw [hBv]; linarith
  · rintro ⟨B, σ, hB, hcl⟩
    have hpaid : ∀ (e : Fin I.debts.length) (t : ℕ),
        IDMInstance.paidBy σ e.1 t =
          if I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0 := by
      intro e t
      have hsd : I.debts[e].start = I.debts[e].deadline := hex I.debts[e] (List.getElem_mem e.2)
      split_ifs with hle_t
      · exact paidBy_eq_amount_of_ge hI hcl e hle_t
      · exact paidBy_eq_zero_of_lt_start hcl e (by omega)
    have hBv_ge : ∀ v < I.numNodes, (exactMinBailoutAt I v : ℚ) ≤ B v := by
      intro v hv
      have hnnB : 0 ≤ B v := hB.nonneg hv
      unfold exactMinBailoutAt listMax
      rcases foldl_max_eq_init_or_mem (I.debts.map fun d => exactDeficitAt I v d.deadline) 0 with
        h0 | hmem
      · rw [h0]; simpa using hnnB
      · rcases List.mem_map.mp hmem with ⟨d, _, heq⟩
        rw [← heq]
        have hcash := hcl.2.2.2 v hv d.deadline
        rw [cashWithBailout_eq_cum] at hcash
        have hin : (∑ e : Fin I.debts.length,
            if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 d.deadline else 0) =
            (exactIn I v d.deadline : ℚ) := by
          rw [exactIn_cast]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hpaid e d.deadline]; split_ifs <;> first | rfl | omega
        have hout : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 d.deadline else 0) =
            (exactOut I v d.deadline : ℚ) := by
          rw [exactOut_cast]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hpaid e d.deadline]; split_ifs <;> first | rfl | omega
        rw [hin, hout] at hcash
        unfold exactDeficitAt
        by_cases hcmp : exactOut I v d.deadline ≤ exactIn I v d.deadline + I.initAssets.getD v 0
        · rw [Nat.sub_eq_zero_of_le hcmp]; simpa using hnnB
        · push Not at hcmp
          rw [Nat.cast_sub (le_of_lt hcmp), Nat.cast_add]
          have hinit_eq : (I.initAssets.getD v 0 : ℚ) = (I.initAsset v : ℚ) := by
            simp [IDMInstance.initAsset_eq]
          rw [hinit_eq]; linarith
    have hsum_le : (exactTotalMinBailout I : ℚ) ≤ (b : ℚ) := by
      unfold exactTotalMinBailout
      rw [hI.1]
      have hrange : (((List.range I.numNodes).map fun v => exactMinBailoutAt I v).sum : ℚ) =
          ∑ v ∈ Finset.range I.numNodes, (exactMinBailoutAt I v : ℚ) := by
        clear hB hcl hpaid hBv_ge
        induction I.numNodes with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Nat.cast_add, Finset.sum_range_succ, ih]
      rw [hrange]
      exact (Finset.sum_le_sum fun v hv => hBv_ge v (Finset.mem_range.mp hv)).trans hB.2
    exact_mod_cast hsum_le

private lemma computableInPolyTime_exactOut :
    ComputableInPolyTime (fun p : (IDMInstance × ℕ) × ℕ => exactOut p.1.1 p.1.2 p.2)
      (encPair (encPair encIDM encNat) encNat) encNat := by
  unfold exactOut
  let encIn := encPair (encPair encIDM encNat) encNat
  have hdebts : ComputableInPolyTime (fun p : (IDMInstance × ℕ) × ℕ => p.1.1.debts)
      encIn (encList encDebt) :=
    encIDM_debts_polyTime ((fst encIDM encNat).comp (fst _ _))
  have hfilt : ComputableInPolyTime
      (fun p : (IDMInstance × ℕ) × ℕ =>
        p.1.1.debts.filter fun d => decide (d.debtor = p.1.2 ∧ d.deadline ≤ p.2))
      encIn (encList encDebt) := by
    refine filterWithInput hdebts ?_
    have hv := (snd encIDM encNat).comp
      ((fst (encPair encIDM encNat) encNat).comp (fst encIn encDebt))
    have ht := (snd (encPair encIDM encNat) encNat).comp (fst encIn encDebt)
    have hd := snd encIn encDebt
    have h1 := decide_eq' (encDebt_debtor_polyTime hd) hv
    have h2 := binary_le' (encDebt_deadline_polyTime hd) ht
    exact (bool_and' h1 h2).of_enc_eq fun q => congrArg encBool (by simp)
  have hmap : ComputableInPolyTime
      (fun p : (IDMInstance × ℕ) × ℕ =>
        (p.1.1.debts.filter fun d => decide (d.debtor = p.1.2 ∧ d.deadline ≤ p.2)).map (·.amount))
      encIn (encList encNat) :=
    mapWithInput hfilt (encDebt_amount_polyTime (snd encIn encDebt))
  exact binary_sum.comp hmap

private lemma computableInPolyTime_exactIn :
    ComputableInPolyTime (fun p : (IDMInstance × ℕ) × ℕ => exactIn p.1.1 p.1.2 p.2)
      (encPair (encPair encIDM encNat) encNat) encNat := by
  unfold exactIn
  let encIn := encPair (encPair encIDM encNat) encNat
  have hdebts : ComputableInPolyTime (fun p : (IDMInstance × ℕ) × ℕ => p.1.1.debts)
      encIn (encList encDebt) :=
    encIDM_debts_polyTime ((fst encIDM encNat).comp (fst _ _))
  have hfilt : ComputableInPolyTime
      (fun p : (IDMInstance × ℕ) × ℕ =>
        p.1.1.debts.filter fun d => decide (d.creditor = p.1.2 ∧ d.deadline ≤ p.2))
      encIn (encList encDebt) := by
    refine filterWithInput hdebts ?_
    have hv := (snd encIDM encNat).comp
      ((fst (encPair encIDM encNat) encNat).comp (fst encIn encDebt))
    have ht := (snd (encPair encIDM encNat) encNat).comp (fst encIn encDebt)
    have hd := snd encIn encDebt
    have h1 := decide_eq' (encDebt_creditor_polyTime hd) hv
    have h2 := binary_le' (encDebt_deadline_polyTime hd) ht
    exact (bool_and' h1 h2).of_enc_eq fun q => congrArg encBool (by simp)
  have hmap : ComputableInPolyTime
      (fun p : (IDMInstance × ℕ) × ℕ =>
        (p.1.1.debts.filter fun d => decide (d.creditor = p.1.2 ∧ d.deadline ≤ p.2)).map (·.amount))
      encIn (encList encNat) :=
    mapWithInput hfilt (encDebt_amount_polyTime (snd encIn encDebt))
  exact binary_sum.comp hmap

private lemma computableInPolyTime_exactTotalMinBailout :
    ComputableInPolyTime exactTotalMinBailout encIDM encNat := by
  unfold exactTotalMinBailout
  have hn : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime id')
  have hmap : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).map fun v => exactMinBailoutAt I v)
      encIDM (encList encNat) := by
    refine mapWithInput (range.comp hn) ?_
    unfold exactMinBailoutAt
    have hI := fst encIDM encUnary
    have hvU := snd encIDM encUnary
    have hvB := unary_to_binary.comp hvU
    have hdefs : ComputableInPolyTime
        (fun p : IDMInstance × ℕ => p.1.debts.map fun d => exactDeficitAt p.1 p.2 d.deadline)
        (encPair encIDM encUnary) (encList encNat) := by
      refine mapWithInput (encIDM_debts_polyTime hI) ?_
      unfold exactDeficitAt
      let enc2 := encPair (encPair encIDM encUnary) encDebt
      have hI2 := hI.comp (fst (encPair encIDM encUnary) encDebt)
      have hvU2 := hvU.comp (fst (encPair encIDM encUnary) encDebt)
      have hvB2 := hvB.comp (fst (encPair encIDM encUnary) encDebt)
      have hdl2 := encDebt_deadline_polyTime (snd (encPair encIDM encUnary) encDebt)
      have harg := (hI2.prod hvB2).prod hdl2
      have hout := computableInPolyTime_exactOut.comp harg
      have hin := computableInPolyTime_exactIn.comp harg
      have hinit : ComputableInPolyTime
          (fun q : (IDMInstance × ℕ) × Debt => q.1.1.initAssets.getD q.1.2 0) enc2 encNat :=
        listGetDWithInput (encIDM_initAssets_polyTime hI2) hvU2 0
      exact binary_sub' hout (binary_add' hin hinit)
    exact computableInPolyTime_listMax.comp hdefs
  exact binary_sum.comp hmap

private lemma computableInPolyTime_decideExactIDM :
    ComputableInPolyTime decideExactIDM encIDMBound encBool := by
  unfold decideExactIDM
  have h1 := computableInPolyTime_isWellFormedBool.comp (fst encIDM encNat)
  have h2 := computableInPolyTime_hasExactDeadlinesBool.comp (fst encIDM encNat)
  have h3 := binary_le' (computableInPolyTime_exactTotalMinBailout.comp (fst encIDM encNat))
    (snd encIDM encNat)
  exact bool_and' (bool_and' h1 h2) h3

/-- **Theorem 10 (`thm:ptime-t1eqt2`, Bailout Minimization)**: For every variant (`AoN`, `PP`,
`FP`), `BailoutMinimization variant` restricted to exact-deadline instances (`D_{t₁} = D_{t₂}`) is
decidable in polynomial time. -/
public theorem bailoutMinimization_exact_mem_P (variant : PaymentVariant) :
    (BailoutMinimization variant ∩ {p | p.1.HasExactDeadlines}) ∈ P encIDMBound := by
  refine ⟨decideExactIDM, computableInPolyTime_decideExactIDM, fun ⟨I, b⟩ => ?_⟩
  unfold decideExactIDM
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true,
    isWellFormedBool_eq_true_iff, hasExactDeadlinesBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hmem, hex⟩
    exact ⟨⟨hmem.1, hex⟩, (exactTotalMinBailout_le_iff variant hmem.1 hex b).mpr hmem⟩
  · rintro ⟨⟨hI, hex⟩, hle⟩
    exact ⟨(exactTotalMinBailout_le_iff variant hI hex b).mp hle, hex⟩

/-- **Theorem 10 (`thm:ptime-t1eqt2`, Perfect Scheduling)**: For every variant (`AoN`, `PP`, `FP`),
`PerfectScheduling variant` restricted to exact-deadline instances (`D_{t₁} = D_{t₂}`) is
decidable in polynomial time. -/
public theorem perfectScheduling_exact_mem_P (variant : PaymentVariant) :
    (PerfectScheduling variant ∩ {I | I.HasExactDeadlines}) ∈ P encIDM := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := bailoutMinimization_exact_mem_P variant
  refine ⟨fun I => dec (I, 0),
    hdec_poly.comp (id'.prod (.const 0)), fun I => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    perfectScheduling_iff_bailoutMinimization_zero]
  exact hdec_iff (I, 0)

/-! ## Theorem 11: Polynomial-Time Solvability of Partial-Payment Scheduling on Out-Trees -/

/-- Unique incoming debtor of `v` in `I` (if any debt has creditor `v`). -/
@[expose] public def inParent (I : IDMInstance) (v : ℕ) : Option ℕ :=
  (I.debts.find? fun d => decide (d.creditor = v)).map (·.debtor)

/-- One parent-pointer step on `Option ℕ`. -/
@[expose] public def inParentStep (I : IDMInstance) (o : Option ℕ) : Option ℕ :=
  o.bind (inParent I)

/-- Polynomial-time recognizer for rooted out-trees (`IDMInstance.IsOutTree`). -/
@[expose] public def isOutTreeBool (I : IDMInstance) : Bool :=
  isWellFormedBool I &&
    decide (0 < I.initAssets.length) &&
    (I.debts.all fun d₁ => I.debts.all fun d₂ =>
      decide (d₁.creditor = d₂.creditor → d₁.debtor = d₂.debtor)) &&
    ((List.range I.initAssets.length).all fun v =>
      ((inParentStep I)^[I.initAssets.length] (some v)).isNone) &&
    decide (((List.range I.initAssets.length).countP fun v =>
      I.debts.all fun d => decide (d.creditor ≠ v)) = 1)

private lemma inParentStep_none (I : IDMInstance) (k : ℕ) :
    (inParentStep I)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, show inParentStep I none = none from rfl, ih]

private lemma inParent_eq_some_iff {I : IDMInstance}
    (huniq : ∀ d₁ ∈ I.debts, ∀ d₂ ∈ I.debts, d₁.creditor = d₂.creditor → d₁.debtor = d₂.debtor)
    (v u : ℕ) :
    inParent I v = some u ↔ ∃ d ∈ I.debts, d.creditor = v ∧ d.debtor = u := by
  unfold inParent
  constructor
  · intro h
    cases hf : I.debts.find? (fun d => decide (d.creditor = v)) with
    | none => simp [hf] at h
    | some d =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hm := List.mem_of_find?_eq_some hf
      have hc : d.creditor = v := by simpa using List.find?_some hf
      exact ⟨d, hm, hc, h⟩
  · rintro ⟨d, hd, hc, hu⟩
    cases hf : I.debts.find? (fun d' => decide (d'.creditor = v)) with
    | none =>
      have hno := List.find?_eq_none.mp hf d hd
      simp [hc] at hno
    | some d' =>
      have hm := List.mem_of_find?_eq_some hf
      have hc' : d'.creditor = v := by simpa using List.find?_some hf
      have hdeb : d'.debtor = d.debtor := huniq d' hm d hd (hc'.trans hc.symm)
      simp [hdeb, hu]

private lemma inParentStep_lt_numNodes {I : IDMInstance} (hI : I.IsWellFormed) :
    ∀ k v w, v < I.numNodes → (inParentStep I)^[k] (some v) = some w → w < I.numNodes := by
  intro k
  induction k with
  | zero => intro v w hv h; simp at h; omega
  | succ k ih =>
    intro v w hv h
    rw [Function.iterate_succ_apply] at h
    dsimp only [inParentStep, Option.bind_some] at h
    cases hp : inParent I v with
    | none => rw [hp, inParentStep_none] at h; cases h
    | some u =>
      rw [hp] at h
      unfold inParent at hp
      cases hf : I.debts.find? (fun d => decide (d.creditor = v)) with
      | none => simp [hf] at hp
      | some d =>
        simp only [hf, Option.map_some, Option.some.injEq] at hp
        have hu : u < I.numNodes := hp ▸ (hI.2 d (List.mem_of_find?_eq_some hf)).1
        exact ih u w hu h

private lemma depth_lt_numNodes_of_isOutTree {I : IDMInstance}
    {root : ℕ} {parent depth : ℕ → ℕ}
    (hdep0 : depth root = 0)
    (hpar : ∀ v < I.numNodes, v ≠ root → parent v < I.numNodes ∧ depth (parent v) + 1 = depth v) :
    ∀ v < I.numNodes, depth v < I.numNodes := by
  intro v hv
  have hchain : ∀ i ≤ depth v, parent^[i] v < I.numNodes ∧ depth (parent^[i] v) + i = depth v := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hv, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨hlt, hdep⟩ := ih (by omega)
      have hne : parent^[i] v ≠ root := by
        intro heq; rw [heq, hdep0] at hdep; omega
      obtain ⟨hlt', hdep'⟩ := hpar _ hlt hne
      rw [Function.iterate_succ_apply']
      exact ⟨hlt', by omega⟩
  have hinj : Function.Injective (fun i : Fin (depth v + 1) =>
      (⟨parent^[i.1] v, (hchain i.1 (Nat.le_of_lt_succ i.2)).1⟩ : Fin I.numNodes)) := by
    intro i j hij
    have h1 := (hchain i.1 (Nat.le_of_lt_succ i.2)).2
    have h2 := (hchain j.1 (Nat.le_of_lt_succ j.2)).2
    have heq : parent^[i.1] v = parent^[j.1] v := congrArg Fin.val hij
    rw [heq] at h1
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

public lemma isOutTreeBool_eq_true_iff (I : IDMInstance) :
    isOutTreeBool I = true ↔ I.IsOutTree := by
  unfold isOutTreeBool
  simp only [Bool.and_eq_true, isWellFormedBool_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨⟨⟨hI, hpos⟩, huniq⟩, hacyc⟩, hcnt⟩
    rw [hI.1] at hpos hacyc hcnt
    have hex : ∀ v < I.numNodes, ∃ k, (inParentStep I)^[k] (some v) = none :=
      fun v hv => ⟨I.numNodes, hacyc v hv⟩
    let steps : ℕ → ℕ := fun v =>
      if hv : v < I.numNodes then Nat.find (hex v hv) else 0
    have hsteps_pos : ∀ v < I.numNodes, 1 ≤ steps v := by
      intro v hv
      have hspec : (inParentStep I)^[steps v] (some v) = none := by
        dsimp only [steps]; simp only [hv, ↓reduceDIte]; exact Nat.find_spec (hex v hv)
      by_contra h0
      have hz : steps v = 0 := by omega
      rw [hz] at hspec; simp at hspec
    have hsteps_spec : ∀ v < I.numNodes, (inParentStep I)^[steps v] (some v) = none := by
      intro v hv; dsimp only [steps]; simp only [hv, ↓reduceDIte]; exact Nat.find_spec (hex v hv)
    have hsteps_min : ∀ v < I.numNodes, ∀ k < steps v,
        (inParentStep I)^[k] (some v) ≠ none := by
      intro v hv k hk
      dsimp only [steps] at hk; simp only [hv, ↓reduceDIte] at hk
      exact Nat.find_min (hex v hv) hk
    have hsteps_none : ∀ v < I.numNodes, inParent I v = none → steps v = 1 := by
      intro v hv hp
      have h1 : (inParentStep I)^[1] (some v) = none := by simp [inParentStep, hp]
      have hle : steps v ≤ 1 := by
        dsimp only [steps]; simp only [hv, ↓reduceDIte]; exact Nat.find_min' (hex v hv) h1
      have hge := hsteps_pos v hv
      omega
    have hsteps_some : ∀ v < I.numNodes, ∀ u, inParent I v = some u →
        u < I.numNodes ∧ steps v = steps u + 1 := by
      intro v hv u hp
      have hu : u < I.numNodes := by
        have hstep1 : (inParentStep I)^[1] (some v) = some u := by simp [inParentStep, hp]
        exact inParentStep_lt_numNodes hI 1 v u hv hstep1
      refine ⟨hu, ?_⟩
      have h1 : (inParentStep I)^[steps u + 1] (some v) = none := by
        rw [Function.iterate_succ_apply]
        simp only [inParentStep, Option.bind_some, hp]
        exact hsteps_spec u hu
      have hle : steps v ≤ steps u + 1 := by
        dsimp only [steps]; simp only [hv, ↓reduceDIte]; exact Nat.find_min' (hex v hv) h1
      have hge : steps u + 1 ≤ steps v := by
        by_contra hlt
        have hv1 := hsteps_pos v hv
        have hk : steps v - 1 < steps u := by omega
        have hne := hsteps_min u hu (steps v - 1) hk
        have heq : (inParentStep I)^[steps v - 1] (some u) = none := by
          have := hsteps_spec v hv
          rw [show steps v = (steps v - 1) + 1 by omega, Function.iterate_succ_apply] at this
          simpa [inParentStep, hp] using this
        exact hne heq
      omega
    have h0_prev : (inParentStep I)^[steps 0 - 1] (some 0) ≠ none :=
      hsteps_min 0 hpos (steps 0 - 1) (by have := hsteps_pos 0 hpos; omega)
    obtain ⟨root, hroot_eq⟩ := Option.ne_none_iff_exists'.mp h0_prev
    have hroot_lt : root < I.numNodes :=
      inParentStep_lt_numNodes hI (steps 0 - 1) 0 root hpos hroot_eq
    have hroot_in : inParent I root = none := by
      have hnext := hsteps_spec 0 hpos
      rw [show steps 0 = (steps 0 - 1) + 1 by have := hsteps_pos 0 hpos; omega,
        Function.iterate_succ_apply', hroot_eq] at hnext
      simpa [inParentStep] using hnext
    let parent : ℕ → ℕ := fun v => (inParent I v).getD root
    let depth : ℕ → ℕ := fun v =>
      if v = root then 0
      else if (inParentStep I)^[steps v - 1] (some v) = some root then steps v - 1
      else steps v
    refine ⟨hI, root, parent, depth, hroot_lt, by simp [depth], ?_, ?_, ?_⟩
    · intro v hv hne
      cases hp : inParent I v with
      | none =>
        have hpv : parent v = root := by simp [parent, hp]
        have hsv : steps v = 1 := hsteps_none v hv hp
        have hdv : depth v = 1 := by
          dsimp only [depth]
          simp only [hne, ↓reduceIte, hsv]
          simp [hne]
        rw [hpv, hdv]
        exact ⟨hroot_lt, by simp [depth]⟩
      | some u =>
        obtain ⟨hu, hsu⟩ := hsteps_some v hv u hp
        have hpv : parent v = u := by simp [parent, hp]
        rw [hpv]
        refine ⟨hu, ?_⟩
        by_cases hur : u = root
        · subst hur
          have hsr : steps u = 1 := hsteps_none u hu hroot_in
          have hstep1 : (inParentStep I)^[steps v - 1] (some v) = some u := by
            rw [hsu, hsr]; simp [inParentStep, hp]
          dsimp only [depth]
          simp only [↓reduceIte, hne, hstep1]
          omega
        · have hsame : (inParentStep I)^[steps v - 1] (some v) =
              (inParentStep I)^[steps u - 1] (some u) := by
            have hu1 := hsteps_pos u hu
            rw [show steps v - 1 = (steps u - 1) + 1 by omega, Function.iterate_succ_apply]
            simp [inParentStep, hp]
          dsimp only [depth]
          simp only [hur, hne, ↓reduceIte, hsame]
          split_ifs
          · have hu1 := hsteps_pos u hu; omega
          · omega
    · intro d hd
      have hin : inParent I d.creditor = some d.debtor :=
        (inParent_eq_some_iff huniq d.creditor d.debtor).mpr ⟨d, hd, rfl, rfl⟩
      refine ⟨fun hc => ?_, ?_⟩
      · rw [hc, hroot_in] at hin; cases hin
      · simp [parent, hin]
    · intro v hv hne
      by_contra hnone
      push Not at hnone
      let P : ℕ → Bool := fun w => I.debts.all fun d => decide (d.creditor ≠ w)
      have hlen : ((List.range I.numNodes).filter P).length = 1 := by
        simpa [P, List.countP_eq_length_filter] using hcnt
      have hv_mem : v ∈ (List.range I.numNodes).filter P := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hv, ?_⟩
        simp only [P, List.all_eq_true, decide_eq_true_eq]
        exact hnone
      have hroot_all : P root = true := by
        simp only [P, List.all_eq_true, decide_eq_true_eq]
        intro d hd heq
        have hin : inParent I d.creditor = some d.debtor :=
          (inParent_eq_some_iff huniq d.creditor d.debtor).mpr ⟨d, hd, rfl, rfl⟩
        rw [heq, hroot_in] at hin
        cases hin
      have hroot_mem : root ∈ (List.range I.numNodes).filter P :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hroot_lt, hroot_all⟩
      cases hflt : (List.range I.numNodes).filter P with
      | nil => simp [hflt] at hlen
      | cons a t =>
        cases t with
        | nil =>
          simp only [hflt, List.mem_singleton] at hv_mem hroot_mem
          exact hne (hv_mem.trans hroot_mem.symm)
        | cons b t' => simp [hflt] at hlen
  · rintro ⟨hI, root, parent, depth, hroot, hdep0, hpar, hedg, hconn⟩
    refine ⟨⟨⟨⟨hI, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hI.1]; omega
    · intro d₁ hd₁ d₂ hd₂ hceq
      rw [(hedg d₁ hd₁).2, (hedg d₂ hd₂).2, hceq]
    · intro v hv
      rw [hI.1] at hv
      have hstep : ∀ k v, v < I.numNodes → ∀ w, (inParentStep I)^[k] (some v) = some w →
          w < I.numNodes ∧ depth w + k = depth v := by
        intro k
        induction k with
        | zero =>
          intro v hv w hw
          simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hw
          subst hw; exact ⟨hv, rfl⟩
        | succ k ih =>
          intro v hv w hw
          rw [Function.iterate_succ_apply] at hw
          dsimp only [inParentStep, Option.bind_some] at hw
          cases hp : inParent I v with
          | none => rw [hp, inParentStep_none] at hw; cases hw
          | some u =>
            rw [hp] at hw
            unfold inParent at hp
            cases hf : I.debts.find? (fun d => decide (d.creditor = v)) with
            | none => simp [hf] at hp
            | some d =>
              simp only [hf, Option.map_some, Option.some.injEq] at hp
              have hdI := List.mem_of_find?_eq_some hf
              have hdc : d.creditor = v := by simpa using List.find?_some hf
              have hne : v ≠ root := hdc ▸ (hedg d hdI).1
              have hup : u = parent v := by rw [← hp, (hedg d hdI).2, hdc]
              obtain ⟨hu, hdu⟩ := hpar v hv hne
              rw [← hup] at hu hdu
              obtain ⟨hw_lt, hdw⟩ := ih u hu w hw
              exact ⟨hw_lt, by omega⟩
      cases hfin : (inParentStep I)^[I.initAssets.length] (some v) with
      | none => rfl
      | some w =>
        rw [hI.1] at hfin
        obtain ⟨_, hdw⟩ := hstep I.numNodes v hv w hfin
        have hlt := depth_lt_numNodes_of_isOutTree hdep0 hpar v hv
        omega
    · rw [hI.1]
      have hcongr : (List.range I.numNodes).countP
          (fun v => I.debts.all fun d => decide (d.creditor ≠ v)) =
          (List.range I.numNodes).countP (fun v => decide (v = root)) := by
        refine List.countP_congr fun v hv => ?_
        rw [List.mem_range] at hv
        simp only [List.all_eq_true, decide_eq_true_eq]
        constructor
        · intro hall
          by_contra hvr
          obtain ⟨d, hd, hdc⟩ := hconn v hv hvr
          exact hall d hd hdc
        · intro hvr d hd
          rw [hvr]
          exact (hedg d hd).1
      rw [hcongr]
      clear hcongr
      have hrange : ∀ n, (List.range n).countP (fun v => decide (v = root)) =
          if root < n then 1 else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
          by_cases hn : n = root
          · subst hn; simp
          · have hlt : (root < n + 1) ↔ (root < n) := by omega
            simp [hn, hlt]
      simpa [hroot] using hrange I.numNodes

private lemma computableInPolyTime_inParentStep :
    ComputableInPolyTime (fun p : IDMInstance × Option ℕ => inParentStep p.1 p.2)
      (encPair encIDM (encOption encNat)) (encOption encNat) := by
  unfold inParentStep inParent
  let encIn := encPair encIDM (encOption encNat)
  have hsome : ComputableInPolyTime
      (fun q : (IDMInstance × Option ℕ) × ℕ =>
        (q.1.1.debts.find? fun d => decide (d.creditor = q.2)).map (·.debtor))
      (encPair encIn encNat) (encOption encNat) := by
    have hfind : ComputableInPolyTime
        (fun q : (IDMInstance × Option ℕ) × ℕ =>
          q.1.1.debts.find? fun d => decide (d.creditor = q.2))
        (encPair encIn encNat) (encOption encDebt) := by
      refine findWithInput
        (encIDM_debts_polyTime ((fst encIDM (encOption encNat)).comp (fst _ _))) ?_
      exact decide_eq' (encDebt_creditor_polyTime (snd _ _)) ((snd encIn encNat).comp (fst _ _))
    exact optionMapWithInput hfind (encDebt_debtor_polyTime (snd _ _))
  exact (optionElimWithInput (snd encIDM (encOption encNat))
    (.const none) hsome).of_enc_eq fun p => by
    cases p.2 <;> rfl

private lemma computableInPolyTime_isOutTreeBool :
    ComputableInPolyTime isOutTreeBool encIDM encBool := by
  unfold isOutTreeBool
  have hn : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime id')
  have h1 := computableInPolyTime_isWellFormedBool
  have h2 : ComputableInPolyTime (fun I : IDMInstance => decide (0 < I.initAssets.length))
      encIDM encBool := by
    have hle := unary_le' (.const 1) hn
    exact hle.of_enc_eq fun I => congrArg encBool (by simp [Nat.succ_le_iff])
  have h3 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d₁ => I.debts.all fun d₂ =>
        decide (d₁.creditor = d₂.creditor → d₁.debtor = d₂.debtor))
      encIDM encBool := by
    refine allWithInput (encIDM_debts_polyTime id') ?_
    refine allWithInput (encIDM_debts_polyTime (fst encIDM encDebt)) ?_
    have hd1 := (snd encIDM encDebt).comp (fst (encPair encIDM encDebt) encDebt)
    have hd2 := snd (encPair encIDM encDebt) encDebt
    have hc := decide_eq' (encDebt_creditor_polyTime hd1) (encDebt_creditor_polyTime hd2)
    have hd := decide_eq' (encDebt_debtor_polyTime hd1) (encDebt_debtor_polyTime hd2)
    exact (bool_or' (bool_not.comp hc) hd).of_enc_eq fun q => congrArg encBool (by
      by_cases h : q.1.2.creditor = q.2.creditor <;> simp [h])
  have h4 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun v =>
        ((inParentStep I)^[I.initAssets.length] (some v)).isNone)
      encIDM encBool := by
    refine allWithInput (range.comp hn) ?_
    let encIn := encPair encIDM encUnary
    have hI := fst encIDM encUnary
    have hcnt := hn.comp hI
    have hinit : ComputableInPolyTime (fun p : IDMInstance × ℕ => some p.2)
        encIn (encOption encNat) :=
      (optionSome encNat).comp (unary_to_binary.comp (snd encIDM encUnary))
    have hbound : PolyBounded (fun p : IDMInstance × ℕ => (encIn p).length)
        (fun p => (encIn p).length + 4) :=
      PolyBounded.of_forall_le 5 1 fun p => by simp only [pow_one]; omega
    have hstates : ∀ (p : IDMInstance × ℕ) (i : ℕ), i ≤ p.1.initAssets.length →
        (encOption encNat ((inParentStep p.1)^[i] (some p.2))).length ≤ (encIn p).length + 4 := by
      intro ⟨I, v⟩ i _
      cases hval : (inParentStep I)^[i] (some v) with
      | none => simp [encOption]
      | some w =>
        have hlen_w : (encNat w).length ≤ (encIn (I, v)).length := by
          cases i with
          | zero =>
            simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hval
            subst hval
            have h1 : (encNat v).length ≤ v := by
              change v.bits.length ≤ v
              induction v using Nat.binaryRec with
              | zero => simp
              | bit b n ih =>
                by_cases h : b = false ∧ n = 0
                · rcases h with ⟨rfl, rfl⟩; simp
                · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all),
                    List.length_cons, Nat.bit_val]
                  cases b <;> simp at h ⊢ <;> omega
            have h2 : (encUnary v).length = v := List.length_replicate
            have h3 : (encUnary v).length ≤ (encIn (I, v)).length := by simp [encIn]
            omega
          | succ k =>
            rw [Function.iterate_succ_apply'] at hval
            cases hprev : (inParentStep I)^[k] (some v) with
            | none => rw [hprev] at hval; simp [inParentStep] at hval
            | some u =>
              rw [hprev] at hval
              dsimp only [inParentStep, Option.bind_some, inParent] at hval
              cases hf : I.debts.find? (fun d => decide (d.creditor = u)) with
              | none => simp [hf] at hval
              | some d =>
                simp only [hf, Option.map_some, Option.some.injEq] at hval
                subst hval
                have hdI := List.mem_of_find?_eq_some hf
                have h1 : (encNat d.debtor).length ≤ (encIDM I).length :=
                  (encDebt_debtor_length_le d).trans
                    ((length_le_encList_of_mem encDebt hdI).trans (encIDM_debts_length_le I))
                have h2 : (encIDM I).length ≤ (encIn (I, v)).length := by simp [encIn]; omega
                omega
        have hopt : (encOption encNat (some w)).length = (encNat w).length + 1 := by
          simp [encOption]
        omega
    have hiter := iterateWith hI hcnt hinit computableInPolyTime_inParentStep hbound hstates
    exact (bool_not.comp (optionIsSome hiter)).of_enc_eq fun p => congrArg encBool (by
      dsimp only [Function.comp_apply]
      cases (inParentStep p.1)^[p.1.initAssets.length] (some p.2) <;> rfl)
  have h5 : ComputableInPolyTime
      (fun I : IDMInstance => decide (((List.range I.initAssets.length).countP fun v =>
        I.debts.all fun d => decide (d.creditor ≠ v)) = 1))
      encIDM encBool := by
    have hcnt : ComputableInPolyTime
        (fun I : IDMInstance => (List.range I.initAssets.length).countP fun v =>
          I.debts.all fun d => decide (d.creditor ≠ v))
        encIDM encUnary := by
      refine countPWithInput (range.comp hn) ?_
      refine allWithInput (encIDM_debts_polyTime (fst encIDM encUnary)) ?_
      have hcred := encDebt_creditor_polyTime (snd (encPair encIDM encUnary) encDebt)
      have hv := unary_to_binary.comp
        ((snd encIDM encUnary).comp (fst (encPair encIDM encUnary) encDebt))
      exact (bool_not.comp (decide_eq' hcred hv)).of_enc_eq fun q => congrArg encBool (by
        simp)
    have hle1 := unary_le' hcnt (.const 1)
    have hge1 := unary_le' (.const 1) hcnt
    exact (bool_and' hle1 hge1).of_enc_eq fun I => congrArg encBool (by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega)
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

/-- **Theorem 11 (`thm:ptime out-tree`, Bailout Minimization)**: Partial-Payment Bailout
Minimization restricted to rooted out-trees (`IDMInstance.IsOutTree`) is decidable in polynomial
time. -/
public theorem bailoutMinimization_pp_outTree_mem_P :
    (BailoutMinimization .PP ∩ {p | p.1.IsOutTree}) ∈ P encIDMBound := by
  obtain ⟨decFP, hdecFP_poly, hdecFP_iff⟩ := bailoutMinimization_fp_mem_P
  refine ⟨fun p => isOutTreeBool p.1 && decFP p,
    bool_and' (computableInPolyTime_isOutTreeBool.comp (fst encIDM encNat)) hdecFP_poly,
    fun ⟨I, b⟩ => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true,
    isOutTreeBool_eq_true_iff, ← hdecFP_iff]
  constructor
  · rintro ⟨hmem, htree⟩
    exact ⟨htree, (bailoutMinimization_pp_iff_fp_of_isOutTree htree b).mp hmem⟩
  · rintro ⟨htree, hfp⟩
    exact ⟨(bailoutMinimization_pp_iff_fp_of_isOutTree htree b).mpr hfp, htree⟩

/-- **Theorem 11 (`thm:ptime out-tree`, Perfect Scheduling)**: Partial-Payment Perfect Scheduling
restricted to rooted out-trees (`IDMInstance.IsOutTree`) is decidable in polynomial time. -/
public theorem perfectScheduling_pp_outTree_mem_P :
    (PerfectScheduling .PP ∩ {I | I.IsOutTree}) ∈ P encIDM := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := bailoutMinimization_pp_outTree_mem_P
  refine ⟨fun I => dec (I, 0),
    hdec_poly.comp (id'.prod (.const 0)), fun I => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    perfectScheduling_iff_bailoutMinimization_zero]
  exact hdec_iff (I, 0)

/-! ## Joint Non-Vacuity Witnesses for Theorems 9, 10, and 11 -/

/-- Exact-deadline 2-bank instance `0(1) --3@1--> 1(0)` requiring minimum bailout `2` in every
variant (`AoN`, `PP`, `FP`). -/
@[expose] public def exactWitnessInstance : IDMInstance :=
  ⟨2, [⟨0, 1, 3, 1, 1⟩], [1, 0]⟩

public theorem exactWitnessInstance_mem (variant : PaymentVariant) :
    (exactWitnessInstance, 2) ∈ BailoutMinimization variant ∩ {p | p.1.HasExactDeadlines} := by
  have hI : exactWitnessInstance.IsWellFormed := by decide
  have hex : exactWitnessInstance.HasExactDeadlines :=
    (hasExactDeadlinesBool_eq_true_iff exactWitnessInstance).mp (by decide)
  refine ⟨(exactTotalMinBailout_le_iff variant hI hex 2).mp (by decide), hex⟩

public theorem fig2Instance_isOutTree : fig2Instance.IsOutTree :=
  (isOutTreeBool_eq_true_iff fig2Instance).mp (by decide)

public theorem fig2Instance_mem_thm11 :
    fig2Instance ∈ PerfectScheduling .PP ∩ {I | I.IsOutTree} :=
  ⟨fig2Instance_perfect_all .PP, fig2Instance_isOutTree⟩

end Papers.arxiv_2403_02198
