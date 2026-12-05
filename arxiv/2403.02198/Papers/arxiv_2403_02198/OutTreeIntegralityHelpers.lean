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

public import Papers.arxiv_2403_02198.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrality of Bailout Minimization on Rooted Out-Trees (Theorem 11 Support)

This module proves that on every rooted out-tree (`IDMInstance.IsOutTree`), `BailoutMinimization`
in the Partial-Payment (`PP`, integer) variant coincides with `BailoutMinimization` in the
Fractional-Payment (`FP`, rational) variant:

  `bailoutMinimization_pp_iff_fp_of_isOutTree :`
  `  I.IsOutTree → ((I, b) ∈ BailoutMinimization .PP ↔ (I, b) ∈ BailoutMinimization .FP)`.

Combined with Theorem 9 (`BailoutMinimization .FP ∈ P`) in `PolyTimeAlgs.lean`, this yields
Theorem 11 (`thm:ptime out-tree`) unconditionally under standard Lean axioms.

The proof follows the bottom-up leaf-reduction strategy of Section 5 (Theorem 11) via strong
induction on the depth-weighted total debt `∑ d ∈ I.debts, d.amount * (depth d.debtor + 1)`.
-/

namespace Papers.arxiv_2403_02198

open Finset

/-! ## Clean Characterization of Perfect Schedules -/

/-- A schedule `σ` is clean-perfect for `(I, variant, B)` if every payment meets `variant` (for
`PP`/`FP`), vanishes outside `[d.start, d.deadline]`, sums to `d.amount` over
`[d.start, d.deadline]`, and keeps every bank's cash non-negative at all times `t : ℕ`. -/
@[expose] public def IsCleanPerfect (I : IDMInstance) (variant : PaymentVariant)
    (B : ℕ → ℚ) (σ : Schedule) : Prop :=
  (∀ (e : Fin I.debts.length) (t : ℕ),
    match variant with
    | .AoN => σ e.1 t = 0 ∨ σ e.1 t = (I.debts[e].amount : ℚ)
    | .PP => ∃ n : ℕ, σ e.1 t = (n : ℚ)
    | .FP => 0 ≤ σ e.1 t) ∧
  (∀ (e : Fin I.debts.length) (t : ℕ),
    (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σ e.1 t = 0) ∧
  (∀ e : Fin I.debts.length,
    ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σ e.1 τ = (I.debts[e].amount : ℚ)) ∧
  (∀ v < I.numNodes, ∀ t : ℕ, 0 ≤ I.cashWithBailout B σ v t)

/-- Existence of a valid bailout of budget `b` and a clean perfect schedule for `(I, variant)`. -/
@[expose] public def HasCleanPerfect (I : IDMInstance) (variant : PaymentVariant) (b : ℕ) : Prop :=
  ∃ (B : ℕ → ℚ) (σ : Schedule),
    I.IsValidBailout variant b B ∧ IsCleanPerfect I variant B σ

public lemma isCleanPerfect_nonneg {I : IDMInstance} {variant : PaymentVariant}
    {B : ℕ → ℚ} {σ : Schedule} (h : IsCleanPerfect I variant B σ)
    (e : Fin I.debts.length) (t : ℕ) : 0 ≤ σ e.1 t := by
  have ht := h.1 e t
  cases variant with
  | AoN =>
    rcases ht with h0 | ha
    · linarith
    · rw [ha]; exact Nat.cast_nonneg _
  | PP =>
    rcases ht with ⟨n, hn⟩
    rw [hn]; exact Nat.cast_nonneg _
  | FP => exact ht

public lemma paidBy_eq_amount_of_ge {I : IDMInstance} {variant : PaymentVariant}
    {B : ℕ → ℚ} {σ : Schedule} (hI : I.IsWellFormed) (h : IsCleanPerfect I variant B σ)
    (e : Fin I.debts.length) {t : ℕ} (ht : I.debts[e].deadline ≤ t) :
    IDMInstance.paidBy σ e.1 t = (I.debts[e].amount : ℚ) := by
  have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
  dsimp only [IDMInstance.paidBy_eq]
  rw [← h.2.2.1 e]
  symm
  refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτ hnot => ?_)
  · simp only [Finset.mem_Icc] at hτ ⊢
    exact ⟨hd.2.2.2.1.trans hτ.1, hτ.2.trans ht⟩
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hτ hnot
    exact h.2.1 e τ hnot

public lemma paidBy_eq_zero_of_lt_start {I : IDMInstance} {variant : PaymentVariant}
    {B : ℕ → ℚ} {σ : Schedule} (h : IsCleanPerfect I variant B σ)
    (e : Fin I.debts.length) {t : ℕ} (ht : t < I.debts[e].start) :
    IDMInstance.paidBy σ e.1 t = 0 := by
  dsimp only [IDMInstance.paidBy_eq]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  simp only [Finset.mem_Icc] at hτ
  exact h.2.1 e τ (Or.inl (by omega))

public lemma paidBy_le_amount {I : IDMInstance} {variant : PaymentVariant}
    {B : ℕ → ℚ} {σ : Schedule} (hI : I.IsWellFormed) (h : IsCleanPerfect I variant B σ)
    (e : Fin I.debts.length) (t : ℕ) :
    IDMInstance.paidBy σ e.1 t ≤ (I.debts[e].amount : ℚ) := by
  rw [← paidBy_eq_amount_of_ge hI h e (le_max_left I.debts[e].deadline t)]
  dsimp only [IDMInstance.paidBy_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun τ hτ => by
      simp only [Finset.mem_Icc] at hτ ⊢
      exact ⟨hτ.1, hτ.2.trans (le_max_right _ _)⟩)
    (fun τ _ _ => isCleanPerfect_nonneg h e τ)

public lemma cashWithBailout_eq_cum (I : IDMInstance) (B : ℕ → ℚ) (σ : Schedule) (v t : ℕ) :
    I.cashWithBailout B σ v t =
      (I.initAsset v : ℚ) + B v +
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) -
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) := by
  dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq,
    IDMInstance.paidBy_eq]
  rw [Finset.sum_sub_distrib]
  have hin : (∑ τ ∈ Finset.Icc 1 t, ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then σ e.1 τ else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have hout : (∑ τ ∈ Finset.Icc 1 t, ∑ e : Fin I.debts.length,
      if I.debts[e].debtor = v then σ e.1 τ else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [hin, hout]
  ring

public lemma hasCleanPerfect_iff_mem_bailoutMinimization {I : IDMInstance}
    (hI : I.IsWellFormed) (variant : PaymentVariant) (b : ℕ) :
    HasCleanPerfect I variant b ↔ (I, b) ∈ BailoutMinimization variant := by
  constructor
  · rintro ⟨B, σ, hB, hcl⟩
    refine ⟨hI, B, σ, hB, ⟨⟨?_, fun v hv t _ => hcl.2.2.2 v hv t, ?_, ?_, ?_⟩, ?_⟩⟩
    · intro e t _ _
      exact hcl.1 e t
    · intro e
      dsimp only [IDMInstance.totalPaid_eq]
      have hdl := I.le_lifetime_of_mem (List.getElem_mem e.2)
      rw [paidBy_eq_amount_of_ge hI hcl e hdl]
    · intro e t _ hlt
      exact hcl.2.1 e t (Or.inl hlt)
    · intro v _ t ⟨_, _, e, _, hov, _⟩
      have hdl := hov.1
      have hlt := hov.2.2
      rw [paidBy_eq_amount_of_ge hI hcl e hdl] at hlt
      exact lt_irrefl _ hlt
    · intro e t hov
      have hlt := hov.2.2
      rw [paidBy_eq_amount_of_ge hI hcl e hov.1] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨_, B, σ, hB, hval, hnoov⟩
    let σ' : Schedule := fun e t =>
      if h : e < I.debts.length then
        if I.debts[e].start ≤ t ∧ t ≤ I.debts[e].deadline then σ e t else 0
      else 0
    have hσ_eq : ∀ (e : Fin I.debts.length) (t : ℕ), 1 ≤ t → t ≤ I.lifetime →
        σ' e.1 t = σ e.1 t := by
      intro e t ht1 htT
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      have hdlT := I.le_lifetime_of_mem (List.getElem_mem e.2)
      have hpaid_dl : IDMInstance.paidBy σ e.1 I.debts[e].deadline = (I.debts[e].amount : ℚ) := by
        have hnotov := hnoov e I.debts[e].deadline
        dsimp only [IDMInstance.IsOverdue_eq] at hnotov
        push Not at hnotov
        have hge : (I.debts[e].amount : ℚ) ≤ IDMInstance.paidBy σ e.1 I.debts[e].deadline :=
          hnotov le_rfl hdlT
        have hle : IDMInstance.paidBy σ e.1 I.debts[e].deadline ≤ I.totalPaid σ e.1 := by
          dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun τ hτ => by
              simp only [Finset.mem_Icc] at hτ ⊢
              exact ⟨hτ.1, hτ.2.trans hdlT⟩)
            (fun τ hτ _ => by
              simp only [Finset.mem_Icc] at hτ
              exact hval.1.nonneg e hτ.1 hτ.2)
        exact le_antisymm (hle.trans (hval.2.2.1 e)) hge
      have hzero_after : ∀ τ, I.debts[e].deadline < τ → τ ≤ I.lifetime → σ e.1 τ = 0 := by
        intro τ hgt hτT
        have hsum_split : I.totalPaid σ e.1 =
            IDMInstance.paidBy σ e.1 I.debts[e].deadline +
            ∑ s ∈ Finset.Icc (I.debts[e].deadline + 1) I.lifetime, σ e.1 s := by
          dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
          rw [← Finset.sum_union]
          · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          · rw [Finset.disjoint_left]
            intro s hs1 hs2
            simp only [Finset.mem_Icc] at hs1 hs2; omega
        have htail_le : ∑ s ∈ Finset.Icc (I.debts[e].deadline + 1) I.lifetime, σ e.1 s ≤ 0 := by
          have := hval.2.2.1 e
          linarith [hsum_split, hpaid_dl]
        have htail_nn : ∀ s ∈ Finset.Icc (I.debts[e].deadline + 1) I.lifetime, 0 ≤ σ e.1 s := by
          intro s hs
          simp only [Finset.mem_Icc] at hs
          exact hval.1.nonneg e (by omega) hs.2
        have htail_eq : ∑ s ∈ Finset.Icc (I.debts[e].deadline + 1) I.lifetime, σ e.1 s = 0 :=
          le_antisymm htail_le (Finset.sum_nonneg htail_nn)
        exact (Finset.sum_eq_zero_iff_of_nonneg htail_nn).mp htail_eq τ
          (Finset.mem_Icc.mpr ⟨by omega, hτT⟩)
      dsimp only [σ']
      simp only [e.2, ↓reduceDIte]
      by_cases hwin : I.debts[e].start ≤ t ∧ t ≤ I.debts[e].deadline
      · have hwin' : I.debts[e.1].start ≤ t ∧ t ≤ I.debts[e.1].deadline := hwin
        simp only [hwin', and_self, ↓reduceIte]
      · have hwin' : ¬(I.debts[e.1].start ≤ t ∧ t ≤ I.debts[e.1].deadline) := hwin
        simp only [hwin', ↓reduceIte]
        rcases lt_or_ge t I.debts[e].start with hlt | hge
        · exact (hval.2.2.2.1 e t ht1 hlt).symm
        · have hgt : I.debts[e].deadline < t := by omega
          exact (hzero_after t hgt htT).symm
    refine ⟨B, σ', hB, ?_, ?_, ?_, ?_⟩
    · intro e t
      dsimp only [σ']
      simp only [e.2, ↓reduceDIte]
      split_ifs with hwin
      · have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
        have hdlT := I.le_lifetime_of_mem (List.getElem_mem e.2)
        exact hval.1 e t (by simp only [Fin.getElem_fin] at hd; omega) (hwin.2.trans hdlT)
      · cases variant with
        | AoN => left; rfl
        | PP => exact ⟨0, by simp⟩
        | FP => exact le_rfl
    · intro e t hout
      dsimp only [σ']
      simp only [e.2, ↓reduceDIte]
      have hnot : ¬(I.debts[e.1].start ≤ t ∧ t ≤ I.debts[e.1].deadline) := by
        simp only [Fin.getElem_fin] at hout; omega
      simp only [hnot, ↓reduceIte]
    · intro e
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      have hdlT := I.le_lifetime_of_mem (List.getElem_mem e.2)
      have hpaid_dl : IDMInstance.paidBy σ e.1 I.debts[e].deadline = (I.debts[e].amount : ℚ) := by
        have hnotov := hnoov e I.debts[e].deadline
        dsimp only [IDMInstance.IsOverdue_eq] at hnotov
        push Not at hnotov
        have hge := hnotov le_rfl hdlT
        have hle : IDMInstance.paidBy σ e.1 I.debts[e].deadline ≤ I.totalPaid σ e.1 := by
          dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun τ hτ => by
              simp only [Finset.mem_Icc] at hτ ⊢
              exact ⟨hτ.1, hτ.2.trans hdlT⟩)
            (fun τ hτ _ => by
              simp only [Finset.mem_Icc] at hτ
              exact hval.1.nonneg e hτ.1 hτ.2)
        exact le_antisymm (hle.trans (hval.2.2.1 e)) hge
      rw [← hpaid_dl]
      dsimp only [IDMInstance.paidBy_eq]
      have hsub : ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σ' e.1 τ =
          ∑ τ ∈ Finset.Icc 1 I.debts[e].deadline, σ' e.1 τ := by
        refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτ hnot => ?_)
        · simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hd.2.2.2.1.trans hτ.1, hτ.2⟩
        · simp only [Finset.mem_Icc] at hτ hnot
          dsimp only [σ']
          simp only [e.2, ↓reduceDIte]
          have : ¬(I.debts[e.1].start ≤ τ ∧ τ ≤ I.debts[e.1].deadline) := by
            simp only [Fin.getElem_fin] at hnot; omega
          simp only [this, ↓reduceIte]
      rw [hsub]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      simp only [Finset.mem_Icc] at hτ
      exact hσ_eq e τ hτ.1 (hτ.2.trans hdlT)
    · intro v hv t
      have hcash_eq : ∀ s ≤ I.lifetime,
          I.cashWithBailout B σ' v s = I.cashWithBailout B σ v s := by
        intro s hs
        dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
          IDMInstance.outgoing_eq]
        congr 1
        refine Finset.sum_congr rfl fun τ hτ => ?_
        simp only [Finset.mem_Icc] at hτ
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs
          · exact hσ_eq e τ hτ.1 (hτ.2.trans hs)
          · rfl
        · refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs
          · exact hσ_eq e τ hτ.1 (hτ.2.trans hs)
          · rfl
      by_cases ht : t ≤ I.lifetime
      · rw [hcash_eq t ht]; exact hval.2.1 v hv t ht
      · have hgt : I.lifetime ≤ t := by omega
        have hconst : I.cashWithBailout B σ' v t = I.cashWithBailout B σ' v I.lifetime := by
          rw [cashWithBailout_eq_cum, cashWithBailout_eq_cum]
          have hp : ∀ e : Fin I.debts.length,
              IDMInstance.paidBy σ' e.1 t = IDMInstance.paidBy σ' e.1 I.lifetime := by
            intro e
            dsimp only [IDMInstance.paidBy_eq]
            symm
            refine Finset.sum_subset (fun τ hτ => by
                simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans hgt⟩)
              (fun τ hτ hnot => by
                simp only [Finset.mem_Icc] at hτ hnot
                have hdlT := I.le_lifetime_of_mem (List.getElem_mem e.2)
                dsimp only [σ']
                simp only [e.2, ↓reduceDIte]
                have : ¬(I.debts[e.1].start ≤ τ ∧ τ ≤ I.debts[e.1].deadline) := by omega
                simp only [this, ↓reduceIte])
          simp_rw [hp]
        rw [hconst, hcash_eq I.lifetime le_rfl]
        exact hval.2.1 v hv I.lifetime le_rfl

/-! ## Step A: Pushing Leaf-Directed Debts to Their Deadlines -/

/-- Tightens every debt owed by node `v` so that its start time equals its deadline. -/
@[expose] public def pushToDeadline (I : IDMInstance) (v : ℕ) : IDMInstance :=
  ⟨I.numNodes,
   I.debts.map fun d =>
     if d.debtor = v then ⟨d.debtor, d.creditor, d.amount, d.deadline, d.deadline⟩ else d,
   I.initAssets⟩

public theorem pushToDeadline_eq (I : IDMInstance) (v : ℕ) :
    pushToDeadline I v =
      ⟨I.numNodes,
       I.debts.map fun d =>
         if d.debtor = v then ⟨d.debtor, d.creditor, d.amount, d.deadline, d.deadline⟩ else d,
       I.initAssets⟩ := rfl

public lemma pushToDeadline_wf {I : IDMInstance} (hI : I.IsWellFormed) (v : ℕ) :
    (pushToDeadline I v).IsWellFormed := by
  refine ⟨hI.1, fun d hd => ?_⟩
  rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
  have h := hI.2 d0 hd0
  split_ifs
  · dsimp only [pushToDeadline]; omega
  · exact h

public lemma hasCleanPerfect_pushToDeadline_iff {I : IDMInstance} (hI : I.IsWellFormed)
    (v : ℕ) (hleaf : ∀ d ∈ I.debts, d.debtor = v → ∀ d' ∈ I.debts, d'.debtor ≠ d.creditor)
    (variant : PaymentVariant) (hvar : variant = .PP ∨ variant = .FP) (b : ℕ) :
    HasCleanPerfect (pushToDeadline I v) variant b ↔ HasCleanPerfect I variant b := by
  set I' := pushToDeadline I v
  have hlen : I'.debts.length = I.debts.length := by simp [I', pushToDeadline]
  have hget : ∀ (e : Fin I.debts.length),
      I'.debts[Fin.cast hlen.symm e] =
        if I.debts[e].debtor = v then
          ⟨I.debts[e].debtor, I.debts[e].creditor, I.debts[e].amount,
           I.debts[e].deadline, I.debts[e].deadline⟩
        else I.debts[e] := by
    intro e
    simp only [I', pushToDeadline, Fin.getElem_fin, List.getElem_map]
    rfl
  have hget' : ∀ (e : Fin I'.debts.length),
      I'.debts[e] =
        if I.debts[Fin.cast hlen e].debtor = v then
          ⟨I.debts[Fin.cast hlen e].debtor, I.debts[Fin.cast hlen e].creditor,
           I.debts[Fin.cast hlen e].amount, I.debts[Fin.cast hlen e].deadline,
           I.debts[Fin.cast hlen e].deadline⟩
        else I.debts[Fin.cast hlen e] := by
    intro e
    have h := hget (Fin.cast hlen e)
    simpa using h
  have hsum_in_eq : ∀ (τσ : Schedule) (u t : ℕ),
      (∑ e : Fin I'.debts.length,
        if I'.debts[e].creditor = u then IDMInstance.paidBy τσ e.1 t else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = u then IDMInstance.paidBy τσ e.1 t else 0 := by
    intro τσ u t
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun e => ?_
    have hc : I'.debts[e].creditor = I.debts[Fin.cast hlen e].creditor := by
      rw [hget' e]; split_ifs <;> rfl
    change (if I'.debts[e].creditor = u then IDMInstance.paidBy τσ e.1 t else 0) =
      if I.debts[Fin.cast hlen e].creditor = u then
        IDMInstance.paidBy τσ (Fin.cast hlen e).1 t else 0
    rw [hc]; rfl
  have hsum_out_eq : ∀ (τσ : Schedule) (u t : ℕ),
      (∑ e : Fin I'.debts.length,
        if I'.debts[e].debtor = u then IDMInstance.paidBy τσ e.1 t else 0) =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = u then IDMInstance.paidBy τσ e.1 t else 0 := by
    intro τσ u t
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun e => ?_
    have hd : I'.debts[e].debtor = I.debts[Fin.cast hlen e].debtor := by
      rw [hget' e]; split_ifs <;> rfl
    change (if I'.debts[e].debtor = u then IDMInstance.paidBy τσ e.1 t else 0) =
      if I.debts[Fin.cast hlen e].debtor = u then
        IDMInstance.paidBy τσ (Fin.cast hlen e).1 t else 0
    rw [hd]; rfl
  constructor
  · rintro ⟨B, σ, hB, hcl⟩
    refine ⟨B, σ, hB, ?_, ?_, ?_, ?_⟩
    · intro e t
      have h1 := hcl.1 (Fin.cast hlen.symm e) t
      rcases hvar with rfl | rfl <;> exact h1
    · intro e t hout
      have h1 := hcl.2.1 (Fin.cast hlen.symm e) t
      have hg := hget e
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      apply h1
      rw [hg]
      split_ifs
      · dsimp only; omega
      · exact hout
    · intro e
      have h1 := hcl.2.2.1 (Fin.cast hlen.symm e)
      have hg := hget e
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      rw [hg] at h1
      split_ifs at h1 with hdv
      · dsimp only at h1
        rw [← h1]
        symm
        refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτ hnot => ?_)
        · simp only [Finset.mem_Icc] at hτ ⊢; omega
        · simp only [Finset.mem_Icc] at hτ hnot
          have h0 := hcl.2.1 (Fin.cast hlen.symm e) τ
          rw [hg] at h0
          simp only [hdv, ↓reduceIte] at h0
          exact h0 (by omega)
      · exact h1
    · intro u hu t
      have h1 := hcl.2.2.2 u hu t
      rw [cashWithBailout_eq_cum] at h1 ⊢
      rw [← hsum_in_eq σ u t, ← hsum_out_eq σ u t]
      exact h1
  · rintro ⟨B, σ, hB, hcl⟩
    let σ' : Schedule := fun e t =>
      if h : e < I.debts.length then
        if I.debts[e].debtor = v then
          if t = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0
        else σ e t
      else 0
    have hcl' : IsCleanPerfect I' variant B σ' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e t
        have he : e.1 < I.debts.length := hlen ▸ e.2
        dsimp only [σ']
        simp only [he, ↓reduceDIte]
        split_ifs
        · rcases hvar with rfl | rfl
          · exact ⟨I.debts[e.1].amount, rfl⟩
          · exact Nat.cast_nonneg _
        · rcases hvar with rfl | rfl
          · exact ⟨0, by simp⟩
          · exact le_rfl
        · have h1 := hcl.1 ⟨e.1, he⟩ t
          rcases hvar with rfl | rfl <;> exact h1
      · intro e t hout
        have hg := hget' e
        rw [hg] at hout
        dsimp only [σ']
        have he : e.1 < I.debts.length := (Fin.cast hlen e).2
        simp only [he, ↓reduceDIte]
        by_cases hd : I.debts[Fin.cast hlen e].debtor = v
        · have hd' : I.debts[e.1].debtor = v := hd
          simp only [hd', ↓reduceIte]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at hout
          dsimp only at hout
          split_ifs with ht
          · exfalso; simp only [Fin.getElem_fin, Fin.val_cast] at hout; omega
          · rfl
        · have hd' : I.debts[e.1].debtor ≠ v := hd
          simp only [hd', ↓reduceIte]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at hout
          exact hcl.2.1 (Fin.cast hlen e) t hout
      · intro e
        have hg := hget' e
        rw [hg]
        have he : e.1 < I.debts.length := (Fin.cast hlen e).2
        by_cases hd : I.debts[Fin.cast hlen e].debtor = v
        · have hd' : I.debts[e.1].debtor = v := hd
          rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
          rw [Finset.Icc_self, Finset.sum_singleton]
          dsimp only [σ']
          simp only [he, ↓reduceDIte, hd', ↓reduceIte, Fin.getElem_fin, Fin.val_cast]
        · have hd' : I.debts[e.1].debtor ≠ v := hd
          rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
          rw [← hcl.2.2.1 (Fin.cast hlen e)]
          refine Finset.sum_congr rfl fun τ _ => ?_
          dsimp only [σ']
          simp only [he, ↓reduceDIte, hd', ↓reduceIte]
          rfl
      · intro u hu t
        rw [cashWithBailout_eq_cum, hsum_in_eq σ' u t, hsum_out_eq σ' u t]
        have hpaid_e : ∀ e : Fin I.debts.length,
            IDMInstance.paidBy σ' e.1 t =
              if I.debts[e].debtor = v then
                if I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0
              else IDMInstance.paidBy σ e.1 t := by
          intro e
          have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
          dsimp only [IDMInstance.paidBy_eq]
          by_cases hv : I.debts[e].debtor = v
          · have hv' : I.debts[e.1].debtor = v := hv
            simp only [hv, ↓reduceIte]
            have hterm : ∀ τ ∈ Finset.Icc 1 t,
                σ' e.1 τ = if τ = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0 := by
              intro τ _
              dsimp only [σ']
              simp only [e.2, ↓reduceDIte, hv', ↓reduceIte]
              rfl
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
            by_cases hle : I.debts[e].deadline ≤ t
            · have hmem : I.debts[e].deadline ∈ Finset.Icc 1 t :=
                Finset.mem_Icc.mpr ⟨by omega, hle⟩
              simp only [hmem, hle, ↓reduceIte]
            · have hnot : I.debts[e].deadline ∉ Finset.Icc 1 t := by
                simp only [Finset.mem_Icc]; omega
              simp only [hnot, hle, ↓reduceIte]
          · have hv' : I.debts[e.1].debtor ≠ v := hv
            simp only [hv, ↓reduceIte]
            refine Finset.sum_congr rfl fun τ _ => ?_
            dsimp only [σ']
            simp only [e.2, ↓reduceDIte, hv', ↓reduceIte]
        have hinit : I'.initAsset u = I.initAsset u := rfl
        rw [hinit]
        by_cases hleaf_u : ∃ d ∈ I.debts, d.debtor = v ∧ d.creditor = u
        · rcases hleaf_u with ⟨d0, hd0, hdv, hdu⟩
          have hout0 : (∑ e : Fin I.debts.length,
              if I.debts[e].debtor = u then IDMInstance.paidBy σ' e.1 t else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            have hne : I.debts[e].debtor ≠ u :=
              hdu ▸ hleaf d0 hd0 hdv I.debts[e] (List.getElem_mem e.2)
            simp only [hne, ↓reduceIte]
          rw [hout0, sub_zero]
          have hin_nn : 0 ≤ ∑ e : Fin I.debts.length,
              if I.debts[e].creditor = u then IDMInstance.paidBy σ' e.1 t else 0 := by
            refine Finset.sum_nonneg fun e _ => ?_
            split_ifs
            · rw [hpaid_e e]; split_ifs
              · exact Nat.cast_nonneg _
              · exact le_rfl
              · exact Finset.sum_nonneg fun τ _ => isCleanPerfect_nonneg hcl e τ
            · exact le_rfl
          have hBnn := hB.nonneg hu
          have hInn : (0 : ℚ) ≤ (I.initAsset u : ℚ) := Nat.cast_nonneg _
          linarith
        · push Not at hleaf_u
          have hin_eq : (∑ e : Fin I.debts.length,
              if I.debts[e].creditor = u then IDMInstance.paidBy σ' e.1 t else 0) =
              ∑ e : Fin I.debts.length,
                if I.debts[e].creditor = u then IDMInstance.paidBy σ e.1 t else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with hc
            · rw [hpaid_e e]
              have hne : I.debts[e].debtor ≠ v :=
                fun hv => hleaf_u I.debts[e] (List.getElem_mem e.2) hv hc
              simp only [hne, ↓reduceIte]
            · rfl
          have hout_le : (∑ e : Fin I.debts.length,
              if I.debts[e].debtor = u then IDMInstance.paidBy σ' e.1 t else 0) ≤
              ∑ e : Fin I.debts.length,
                if I.debts[e].debtor = u then IDMInstance.paidBy σ e.1 t else 0 := by
            refine Finset.sum_le_sum fun e _ => ?_
            split_ifs with hd
            · rw [hpaid_e e]
              split_ifs with hv hdl
              · rw [paidBy_eq_amount_of_ge hI hcl e hdl]
              · exact Finset.sum_nonneg fun τ _ => isCleanPerfect_nonneg hcl e τ
              · exact le_rfl
            · exact le_rfl
          have horig := hcl.2.2.2 u hu t
          rw [cashWithBailout_eq_cum] at horig
          linarith
    exact ⟨B, σ', hB, hcl'⟩

/-! ## Step B: Zeroing Bailout at a Non-Prefix-Insolvent Node -/

private def pullEarlySchedule (I : IDMInstance) (v t0 : ℕ) (α : ℚ) (σk : Schedule) : Schedule :=
  fun e τ =>
    if _ : e < I.debts.length then
      if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t0 then
        if τ = t0 then σk e t0 + α * ∑ s ∈ Finset.Icc (t0 + 1) I.lifetime, σk e s
        else if t0 < τ then (1 - α) * σk e τ
        else σk e τ
      else σk e τ
    else σk e τ

private lemma pullEarlySchedule_tot {I : IDMInstance} {v t0 : ℕ} {α : ℚ} {σk : Schedule}
    (hsupp : ∀ e : Fin I.debts.length, ∀ t,
      (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σk e.1 t = 0)
    (htot : ∀ e : Fin I.debts.length,
      ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σk e.1 τ = (I.debts[e].amount : ℚ))
    (e : Fin I.debts.length) :
    ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline,
      pullEarlySchedule I v t0 α σk e.1 τ = (I.debts[e].amount : ℚ) := by
  have hdlT : I.debts[e].deadline ≤ I.lifetime := I.le_lifetime_of_mem (List.getElem_mem e.2)
  set rem_e : ℚ := ∑ s ∈ Finset.Icc (t0 + 1) I.lifetime, σk e.1 s
  by_cases hcs : I.debts[e].creditor = v ∧ I.debts[e].start ≤ t0
  · have hcs' : I.debts[e.1].creditor = v ∧ I.debts[e.1].start ≤ t0 := hcs
    by_cases hle' : t0 ≤ I.debts[e].deadline
    · have hsplit_s : ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline,
          pullEarlySchedule I v t0 α σk e.1 τ =
          ∑ τ ∈ Finset.Icc I.debts[e].start t0, pullEarlySchedule I v t0 α σk e.1 τ +
          ∑ τ ∈ Finset.Icc (t0 + 1) I.debts[e].deadline, pullEarlySchedule I v t0 α σk e.1 τ := by
        rw [← Finset.sum_union]
        · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        · rw [Finset.disjoint_left]; intro τ h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hsplit_k : ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σk e.1 τ =
          ∑ τ ∈ Finset.Icc I.debts[e].start t0, σk e.1 τ +
          ∑ τ ∈ Finset.Icc (t0 + 1) I.debts[e].deadline, σk e.1 τ := by
        rw [← Finset.sum_union]
        · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        · rw [Finset.disjoint_left]; intro τ h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hrem_eq : rem_e = ∑ τ ∈ Finset.Icc (t0 + 1) I.debts[e].deadline, σk e.1 τ := by
        dsimp only [rem_e]
        symm
        refine Finset.sum_subset (fun τ hτ => by
            simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans hdlT⟩)
          (fun τ hτ hnot => by
            simp only [Finset.mem_Icc] at hτ hnot
            exact hsupp e τ (Or.inr (by omega)))
      have hleft : ∑ τ ∈ Finset.Icc I.debts[e].start t0, pullEarlySchedule I v t0 α σk e.1 τ =
          ∑ τ ∈ Finset.Icc I.debts[e].start t0, σk e.1 τ + α * rem_e := by
        have hmemL : t0 ∈ Finset.Icc I.debts[e].start t0 :=
          Finset.mem_Icc.mpr ⟨hcs.2, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmemL, ← Finset.add_sum_erase _ _ hmemL]
        have hat : pullEarlySchedule I v t0 α σk e.1 t0 = σk e.1 t0 + α * rem_e := by
          unfold pullEarlySchedule; simp only [e.2, ↓reduceDIte, hcs', and_self, ↓reduceIte]; rfl
        have hrest : ∑ τ ∈ (Finset.Icc I.debts[e].start t0).erase t0,
            pullEarlySchedule I v t0 α σk e.1 τ =
            ∑ τ ∈ (Finset.Icc I.debts[e].start t0).erase t0, σk e.1 τ := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have hne := (Finset.mem_erase.mp hτ).1
          have hleτ := (Finset.mem_Icc.mp (Finset.mem_erase.mp hτ).2).2
          have hnotgt : ¬(t0 < τ) := by omega
          unfold pullEarlySchedule
          simp only [e.2, ↓reduceDIte, hcs', and_self, hne, hnotgt, ↓reduceIte]
        rw [hat, hrest]; ring
      have hright : ∑ τ ∈ Finset.Icc (t0 + 1) I.debts[e].deadline,
          pullEarlySchedule I v t0 α σk e.1 τ = (1 - α) * rem_e := by
        rw [hrem_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have hgt : t0 < τ := by have := (Finset.mem_Icc.mp hτ).1; omega
        have hne : τ ≠ t0 := by omega
        unfold pullEarlySchedule
        simp only [e.2, ↓reduceDIte, hcs', and_self, hne, hgt, ↓reduceIte]
      rw [hsplit_s, hleft, hright, ← htot e, hsplit_k, ← hrem_eq]; ring
    · rw [← htot e]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      simp only [Finset.mem_Icc] at hτ
      have hne : τ ≠ t0 := by omega
      have hnotgt : ¬(t0 < τ) := by omega
      unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte, hcs', and_self, hne, hnotgt, ↓reduceIte]
  · have hcs' : ¬(I.debts[e.1].creditor = v ∧ I.debts[e.1].start ≤ t0) := hcs
    rw [← htot e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold pullEarlySchedule
    simp only [e.2, ↓reduceDIte, hcs', ↓reduceIte]

private lemma paidBy_creditor_sum_split (I : IDMInstance) (v t0 t : ℕ) (hgt : t0 < t)
    (τσ : Schedule) :
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy τσ e.1 t else 0) =
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy τσ e.1 t0 else 0) +
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc (t0 + 1) t, τσ e.1 τ else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · dsimp only [IDMInstance.paidBy_eq]
    rw [← Finset.sum_union]
    · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro τ h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
  · ring

private lemma pullEarlySchedule_paidBy_lt (I : IDMInstance) (v t0 : ℕ) (α : ℚ) (σk : Schedule)
    {s : ℕ} (hs : s < t0) :
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then
        IDMInstance.paidBy (pullEarlySchedule I v t0 α σk) e.1 s else 0) =
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy σk e.1 s else 0) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hc
  · have hc' : I.debts[e.1].creditor = v := hc
    dsimp only [IDMInstance.paidBy_eq]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [Finset.mem_Icc] at hτ
    have hne : τ ≠ t0 := by omega
    have hnotgt : ¬(t0 < τ) := by omega
    unfold pullEarlySchedule
    simp only [e.2, ↓reduceDIte, hc', true_and, hne, hnotgt, ↓reduceIte]
    split_ifs <;> rfl
  · rfl

private lemma pullEarlySchedule_paidBy_t0 (I : IDMInstance) (v t0 : ℕ) (ht0 : 1 ≤ t0)
    (α : ℚ) (σk : Schedule) :
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then
        IDMInstance.paidBy (pullEarlySchedule I v t0 α σk) e.1 t0 else 0) =
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy σk e.1 t0 else 0) +
    α * (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t0 then
        ∑ τ ∈ Finset.Icc (t0 + 1) I.lifetime, σk e.1 τ else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hc : I.debts[e].creditor = v
  · have hc' : I.debts[e.1].creditor = v := hc
    simp only [hc, true_and, ↓reduceIte]
    have hmem : t0 ∈ Finset.Icc 1 t0 := Finset.mem_Icc.mpr ⟨ht0, le_rfl⟩
    dsimp only [IDMInstance.paidBy_eq]
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ τ ∈ (Finset.Icc 1 t0).erase t0, pullEarlySchedule I v t0 α σk e.1 τ =
        ∑ τ ∈ (Finset.Icc 1 t0).erase t0, σk e.1 τ := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hne := (Finset.mem_erase.mp hτ).1
      have hleτ := (Finset.mem_Icc.mp (Finset.mem_erase.mp hτ).2).2
      have hnotgt : ¬(t0 < τ) := by omega
      unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte, hc', true_and, hne, hnotgt, ↓reduceIte]
      split_ifs <;> rfl
    rw [hrest]
    by_cases hs : I.debts[e].start ≤ t0
    · have hs' : I.debts[e.1].start ≤ t0 := hs
      simp only [hs, ↓reduceIte]
      have hat : pullEarlySchedule I v t0 α σk e.1 t0 =
          σk e.1 t0 + α * ∑ τ ∈ Finset.Icc (t0 + 1) I.lifetime, σk e.1 τ := by
        unfold pullEarlySchedule
        simp only [e.2, ↓reduceDIte, hc', hs', and_self, ↓reduceIte]
      rw [hat]; ring
    · have hs' : ¬(I.debts[e.1].start ≤ t0) := hs
      simp only [hs, ↓reduceIte, mul_zero, add_zero]
      have hat : pullEarlySchedule I v t0 α σk e.1 t0 = σk e.1 t0 := by
        unfold pullEarlySchedule
        simp only [e.2, ↓reduceDIte, hc', hs', and_false, ↓reduceIte]
      rw [hat]
  · simp only [hc, false_and, ↓reduceIte, mul_zero, add_zero]

private lemma zero_bailout_step {I : IDMInstance} (hI : I.IsWellFormed)
    {v : ℕ} {B : ℕ → ℚ} {σ : Schedule}
    (hnonpi : ∀ t : ℕ,
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0) ≤
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0))
    (hG_le_orig : ∀ t : ℕ,
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0) ≤
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) + B v)
    (k : ℕ) (σk : Schedule)
    (hnn : ∀ e : Fin I.debts.length, ∀ t, 0 ≤ σk e.1 t)
    (hsupp : ∀ e : Fin I.debts.length, ∀ t,
      (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σk e.1 t = 0)
    (htot : ∀ e : Fin I.debts.length,
      ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σk e.1 τ = (I.debts[e].amount : ℚ))
    (hother : ∀ e : Fin I.debts.length, I.debts[e].creditor ≠ v → ∀ t, σk e.1 t = σ e.1 t)
    (htail : ∀ e : Fin I.debts.length, I.debts[e].creditor = v → ∀ τ, k < τ → σk e.1 τ ≤ σ e.1 τ)
    (hge : ∀ s ≤ k,
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ s then (I.debts[e].amount : ℚ) else 0) ≤
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then IDMInstance.paidBy σk e.1 s else 0)
    (hle : ∀ t : ℕ,
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then IDMInstance.paidBy σk e.1 t else 0) ≤
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) + B v) :
    ∃ σ' : Schedule,
      (∀ e : Fin I.debts.length, ∀ t, 0 ≤ σ' e.1 t) ∧
      (∀ e : Fin I.debts.length, ∀ t,
        (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σ' e.1 t = 0) ∧
      (∀ e : Fin I.debts.length,
        ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σ' e.1 τ = (I.debts[e].amount : ℚ)) ∧
      (∀ e : Fin I.debts.length, I.debts[e].creditor ≠ v → ∀ t, σ' e.1 t = σ e.1 t) ∧
      (∀ e : Fin I.debts.length, I.debts[e].creditor = v → ∀ τ, k + 1 < τ → σ' e.1 τ ≤ σ e.1 τ) ∧
      (∀ s ≤ k + 1,
        (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ s then (I.debts[e].amount : ℚ) else 0) ≤
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ' e.1 s else 0) ∧
      (∀ t : ℕ,
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ' e.1 t else 0) ≤
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) + B v) := by
  let G : ℕ → ℚ := fun t =>
    ∑ e : Fin I.debts.length,
      if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0
  let F : Schedule → ℕ → ℚ := fun τσ t =>
    ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy τσ e.1 t else 0
  set t0 := k + 1
  by_cases hok : G t0 ≤ F σk t0
  · refine ⟨σk, hnn, hsupp, htot, hother, fun e he τ hτ => htail e he τ (by omega), ?_, hle⟩
    intro s hs
    rcases (show s ≤ k ∨ s = t0 by omega) with hs1 | rfl
    · exact hge s hs1
    · exact hok
  · push Not at hok
    set gap : ℚ := G t0 - F σk t0
    have hgap_pos : 0 < gap := sub_pos.mpr hok
    let rem : Fin I.debts.length → ℚ := fun e =>
      ∑ τ ∈ Finset.Icc (t0 + 1) I.lifetime, σk e.1 τ
    set avail : ℚ := ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t0 then rem e else 0
    have hsum_avail : F σk t0 + avail =
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t0 then
            (I.debts[e].amount : ℚ) else 0 := by
      dsimp only [F, avail]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      have hdlT := I.le_lifetime_of_mem (List.getElem_mem e.2)
      by_cases hc : I.debts[e].creditor = v
      · by_cases hs : I.debts[e].start ≤ t0
        · simp only [hc, hs, and_self, ↓reduceIte]
          dsimp only [rem, IDMInstance.paidBy_eq]
          have hsplit : ∑ τ ∈ Finset.Icc 1 t0, σk e.1 τ +
              ∑ τ ∈ Finset.Icc (t0 + 1) I.lifetime, σk e.1 τ =
              ∑ τ ∈ Finset.Icc 1 (max t0 I.lifetime), σk e.1 τ := by
            by_cases htT : t0 ≤ I.lifetime
            · rw [max_eq_right htT, ← Finset.sum_union]
              · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
              · rw [Finset.disjoint_left]; intro τ h1 h2
                simp only [Finset.mem_Icc] at h1 h2; omega
            · have hempty : Finset.Icc (t0 + 1) I.lifetime = ∅ := by
                ext τ; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hempty, Finset.sum_empty, add_zero, max_eq_left (by omega)]
          rw [hsplit, ← htot e]
          symm
          refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτ hnot => ?_)
          · simp only [Finset.mem_Icc] at hτ ⊢
            exact ⟨by omega, hτ.2.trans (hdlT.trans (le_max_right _ _))⟩
          · simp only [Finset.mem_Icc, not_and_or, not_le] at hτ hnot
            exact hsupp e τ hnot
        · simp only [hc, hs, and_false, ↓reduceIte, add_zero]
          dsimp only [IDMInstance.paidBy_eq]
          refine Finset.sum_eq_zero fun τ hτ => ?_
          simp only [Finset.mem_Icc] at hτ
          exact hsupp e τ (Or.inl (by omega))
      · simp only [hc, false_and, ↓reduceIte, add_zero]
    have havail_ge : gap ≤ avail := by
      have hnp := hnonpi t0
      change G t0 ≤ _ at hnp
      linarith [hnp, hsum_avail]
    have havail_pos : 0 < avail := hgap_pos.trans_le havail_ge
    have hα_pos : 0 < gap / avail := div_pos hgap_pos havail_pos
    have hα_le1 : gap / avail ≤ 1 := (div_le_one havail_pos).mpr havail_ge
    have hα_mul : (gap / avail) * avail = gap := div_mul_cancel₀ _ havail_pos.ne'
    generalize gap / avail = α at hα_pos hα_le1 hα_mul
    let σ' : Schedule := pullEarlySchedule I v t0 α σk
    have hrem_nn : ∀ e : Fin I.debts.length, 0 ≤ rem e := fun e =>
      Finset.sum_nonneg fun τ _ => hnn e τ
    have hσ'_nn : ∀ e : Fin I.debts.length, ∀ t, 0 ≤ σ' e.1 t := by
      intro e t
      dsimp only [σ']; unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte]
      split_ifs
      · have := hnn e t0; have := hrem_nn e; nlinarith
      · have := hnn e t; nlinarith
      · exact hnn e t
      · exact hnn e t
    have hσ'_supp : ∀ e : Fin I.debts.length, ∀ t,
        (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σ' e.1 t = 0 := by
      intro e t hout
      dsimp only [σ']; unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte]
      split_ifs with hcs ht0 hgt
      · subst ht0
        have hcs2 : I.debts[e].start ≤ t0 := hcs.2
        have hdl_lt : I.debts[e].deadline < t0 := by omega
        have hrem0 : rem e = 0 := Finset.sum_eq_zero fun τ hτ => by
          simp only [Finset.mem_Icc] at hτ
          exact hsupp e τ (Or.inr (by omega))
        have h0 := hsupp e t0 (Or.inr hdl_lt)
        change σk e.1 t0 + α * rem e = 0
        rw [h0, hrem0]; ring
      · rw [hsupp e t hout]; ring
      · exact hsupp e t hout
      · exact hsupp e t hout
    have hσ'_tot : ∀ e : Fin I.debts.length,
        ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σ' e.1 τ =
          (I.debts[e].amount : ℚ) :=
      pullEarlySchedule_tot hsupp htot
    have hσ'_other : ∀ e : Fin I.debts.length, I.debts[e].creditor ≠ v →
        ∀ t, σ' e.1 t = σ e.1 t := by
      intro e hne t
      have hne' : I.debts[e.1].creditor ≠ v := hne
      rw [← hother e hne t]
      dsimp only [σ']; unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte, hne', false_and, ↓reduceIte]
    have hσ'_tail : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
        ∀ τ, t0 < τ → σ' e.1 τ ≤ σ e.1 τ := by
      intro e hc τ hτ
      have hc' : I.debts[e.1].creditor = v := hc
      have h1 := htail e hc τ (by omega)
      have hne : τ ≠ t0 := by omega
      dsimp only [σ']; unfold pullEarlySchedule
      simp only [e.2, ↓reduceDIte, hc', true_and, hne, hτ, ↓reduceIte]
      split_ifs
      · have := hnn e τ; nlinarith
      · exact h1
    have hF_lt : ∀ s < t0, F σ' s = F σk s :=
      fun _ hs => pullEarlySchedule_paidBy_lt I v t0 α σk hs
    have hF_t0 : F σ' t0 = G t0 := by
      have hdiff : F σ' t0 = F σk t0 + α * avail :=
        pullEarlySchedule_paidBy_t0 I v t0 (by omega) α σk
      rw [hdiff, hα_mul]
      dsimp only [gap]
      ring
    refine ⟨σ', hσ'_nn, hσ'_supp, hσ'_tot, hσ'_other, hσ'_tail, ?_, ?_⟩
    · intro s hs
      change G s ≤ F σ' s
      rcases (show s < t0 ∨ s = t0 by omega) with hlt | rfl
      · rw [hF_lt s hlt]; exact hge s (by omega)
      · rw [hF_t0]
    · intro t
      rcases lt_trichotomy t t0 with hlt | rfl | hgt
      · change F σ' t ≤ F σ t + B v; rw [hF_lt t hlt]; exact hle t
      · change F σ' t0 ≤ F σ t0 + B v; rw [hF_t0]; exact hG_le_orig t0
      · have htail_sum : (∑ e : Fin I.debts.length,
            if I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc (t0 + 1) t, σ' e.1 τ else 0) ≤
            ∑ e : Fin I.debts.length,
              if I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc (t0 + 1) t, σ e.1 τ else 0 := by
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs with hc
          · exact Finset.sum_le_sum fun τ hτ => hσ'_tail e hc τ (by
              have := (Finset.mem_Icc.mp hτ).1; omega)
          · exact le_rfl
        have h1 : (∑ e : Fin I.debts.length,
            if I.debts[e].creditor = v then IDMInstance.paidBy σ' e.1 t0 else 0) ≤
            (∑ e : Fin I.debts.length,
              if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t0 else 0) + B v := by
          change F σ' t0 ≤ F σ t0 + B v; rw [hF_t0]; exact hG_le_orig t0
        rw [paidBy_creditor_sum_split I v t0 t hgt σ', paidBy_creditor_sum_split I v t0 t hgt σ]
        linarith [h1, htail_sum]

/-- If `v` has `initAsset v = 0`, all incoming debts of `v` come from a single parent `u ≠ v`,
all outgoing debts of `v` have exact deadlines (`start = deadline`), and `v` is not
prefix-insolvent, then any fractional clean-perfect solution can be converted into one with
`B' v = 0` (by transferring `B v` to `u` and pulling `u → v` payments earlier). -/
public lemma zero_bailout_at_nonPrefixInsolvent {I : IDMInstance} (hI : I.IsWellFormed)
    {u v : ℕ} (hu : u < I.numNodes) (hv : v < I.numNodes) (huv : u ≠ v)
    (hinit0 : I.initAsset v = 0)
    (hin_u : ∀ d ∈ I.debts, d.creditor = v → d.debtor = u)
    (hout_ex : ∀ d ∈ I.debts, d.debtor = v → d.start = d.deadline)
    (hnonpi : ∀ t : ℕ,
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0) ≤
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0))
    {b : ℕ} (hfp : HasCleanPerfect I .FP b) :
    ∃ (B' : ℕ → ℚ) (σ' : Schedule),
      I.IsValidBailout .FP b B' ∧ IsCleanPerfect I .FP B' σ' ∧ B' v = 0 := by
  rcases hfp with ⟨B, σ, hB, hcl⟩
  let G : ℕ → ℚ := fun t =>
    ∑ e : Fin I.debts.length,
      if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0
  let F : Schedule → ℕ → ℚ := fun τσ t =>
    ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then IDMInstance.paidBy τσ e.1 t else 0
  have hG_eq_out : ∀ t : ℕ,
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) = G t := by
    intro t
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : I.debts[e].debtor = v
    · have hex := hout_ex I.debts[e] (List.getElem_mem e.2) hd
      by_cases hle : I.debts[e].deadline ≤ t
      · simp only [hd, hle, and_self, ↓reduceIte]
        exact paidBy_eq_amount_of_ge hI hcl e hle
      · simp only [hd, hle, and_false, ↓reduceIte]
        exact paidBy_eq_zero_of_lt_start hcl e (by omega)
    · simp only [hd, false_and, ↓reduceIte]
  have hG_le_orig : ∀ t : ℕ, G t ≤ F σ t + B v := by
    intro t
    have hc := hcl.2.2.2 v hv t
    rw [cashWithBailout_eq_cum, hinit0, Nat.cast_zero, zero_add, hG_eq_out t] at hc
    dsimp only [F]; linarith
  have hstep_ind : ∀ k : ℕ, ∃ σk : Schedule,
      (∀ e : Fin I.debts.length, ∀ t, 0 ≤ σk e.1 t) ∧
      (∀ e : Fin I.debts.length, ∀ t,
        (t < I.debts[e].start ∨ I.debts[e].deadline < t) → σk e.1 t = 0) ∧
      (∀ e : Fin I.debts.length,
        ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σk e.1 τ = (I.debts[e].amount : ℚ)) ∧
      (∀ e : Fin I.debts.length, I.debts[e].creditor ≠ v → ∀ t, σk e.1 t = σ e.1 t) ∧
      (∀ e : Fin I.debts.length, I.debts[e].creditor = v → ∀ τ, k < τ → σk e.1 τ ≤ σ e.1 τ) ∧
      (∀ s ≤ k, G s ≤ F σk s) ∧
      (∀ t : ℕ, F σk t ≤ F σ t + B v) := by
    intro k
    induction k with
    | zero =>
      refine ⟨σ, hcl.1, hcl.2.1, hcl.2.2.1, fun _ _ _ => rfl, fun _ _ _ _ => le_rfl, ?_, ?_⟩
      · intro s hs
        have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
        subst hs0
        have hG0 : G 0 = 0 := Finset.sum_eq_zero fun e _ => by
          have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
          have hnot0 : ¬(I.debts[e].deadline ≤ 0) := by omega
          simp only [hnot0, and_false, ↓reduceIte]
        have hF0 : F σ 0 = 0 := Finset.sum_eq_zero fun e _ => by
          simp [IDMInstance.paidBy_eq]
        rw [hG0, hF0]
      · intro t; have hBv := hB.nonneg hv; linarith
    | succ k ih =>
      rcases ih with ⟨σk, hnn, hsupp, htot, hother, htail, hge, hle⟩
      exact zero_bailout_step hI hnonpi hG_le_orig k σk hnn hsupp htot hother htail hge hle
  rcases hstep_ind I.lifetime with ⟨σ', hnn, hsupp, htot, hother, _, hge, hle⟩
  let B' : ℕ → ℚ := fun w => if w = v then 0 else if w = u then B u + B v else B w
  have hB'_valid : I.IsValidBailout .FP b B' := by
    refine ⟨fun w hw => ?_, ?_⟩
    · dsimp only [B']
      split_ifs
      · exact le_rfl
      · linarith [hB.nonneg hu, hB.nonneg hv]
      · exact hB.nonneg hw
    · have hsum_eq : ∑ w ∈ Finset.range I.numNodes, B' w =
          ∑ w ∈ Finset.range I.numNodes, B w := by
        have hv_mem : v ∈ Finset.range I.numNodes := Finset.mem_range.mpr hv
        have hu_mem : u ∈ (Finset.range I.numNodes).erase v :=
          Finset.mem_erase.mpr ⟨huv, Finset.mem_range.mpr hu⟩
        rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hu_mem]
        symm
        rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hu_mem]
        have hrest : ∑ w ∈ ((Finset.range I.numNodes).erase v).erase u, B' w =
            ∑ w ∈ ((Finset.range I.numNodes).erase v).erase u, B w := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwu := (Finset.mem_erase.mp hw).1
          have hwv := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          dsimp only [B']; simp [hwv, hwu]
        rw [hrest]
        dsimp only [B']; simp [huv]; ring
      rw [hsum_eq]; exact hB.2
  have hcl' : IsCleanPerfect I .FP B' σ' := by
    refine ⟨hnn, hsupp, htot, fun w hw t => ?_⟩
    rw [cashWithBailout_eq_cum]
    by_cases hwv : w = v
    · rcases hwv with rfl
      have hB'v : B' w = 0 := by simp [B']
      rw [hinit0, Nat.cast_zero, hB'v, zero_add, zero_add]
      have hout_eq : (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = w then IDMInstance.paidBy σ' e.1 t else 0) = G t := by
        rw [← hG_eq_out t]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with hd
        · have hnc : I.debts[e].creditor ≠ w := fun hc => by
            have := hin_u I.debts[e] (List.getElem_mem e.2) hc; omega
          exact Finset.sum_congr rfl fun τ _ => hother e hnc τ
        · rfl
      rw [hout_eq]
      change 0 ≤ F σ' t - G t
      by_cases ht : t ≤ I.lifetime
      · linarith [hge t ht]
      · have hF_eq : F σ' t = F σ' I.lifetime := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs
          · dsimp only [IDMInstance.paidBy_eq]
            symm
            refine Finset.sum_subset (fun τ hτ => by
                simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, by omega⟩)
              (fun τ hτ hnot => by
                have hdlT : I.debts[e].deadline ≤ I.lifetime :=
                  I.le_lifetime_of_mem (List.getElem_mem e.2)
                simp only [Finset.mem_Icc] at hτ hnot
                exact hsupp e τ (Or.inr (by omega)))
          · rfl
        have hG_eq : G t = G I.lifetime := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have hdlT : I.debts[e].deadline ≤ I.lifetime :=
            I.le_lifetime_of_mem (List.getElem_mem e.2)
          have hdl1 : I.debts[e].deadline ≤ t := by omega
          simp only [Fin.getElem_fin] at hdl1 hdlT ⊢
          simp only [hdl1, hdlT]
        rw [hF_eq, hG_eq]
        linarith [hge I.lifetime le_rfl]
    · by_cases hwu : w = u
      · rcases hwu with rfl
        have hB'u : B' w = B w + B v := by dsimp only [B']; simp only [huv, ↓reduceIte]
        have hin_eq : (∑ e : Fin I.debts.length,
            if I.debts[e].creditor = w then IDMInstance.paidBy σ' e.1 t else 0) =
            ∑ e : Fin I.debts.length,
              if I.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with hc
          · exact Finset.sum_congr rfl fun τ _ => hother e (by omega) τ
          · rfl
        have hout_split : ∀ τσ : Schedule,
            (∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w then IDMInstance.paidBy τσ e.1 t else 0) =
            F τσ t + ∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w ∧ I.debts[e].creditor ≠ v then
                IDMInstance.paidBy τσ e.1 t else 0 := by
          intro τσ
          dsimp only [F]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hc : I.debts[e].creditor = v
          · have hd := hin_u I.debts[e] (List.getElem_mem e.2) hc
            simp only [Fin.getElem_fin] at hc hd ⊢
            simp [hc, hd]
          · by_cases hd : I.debts[e].debtor = w
            · simp only [Fin.getElem_fin] at hc hd ⊢
              simp [hc, hd]
            · simp only [Fin.getElem_fin] at hc hd ⊢
              simp [hc, hd]
        have hrest_eq : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = w ∧ I.debts[e].creditor ≠ v then
              IDMInstance.paidBy σ' e.1 t else 0) =
            ∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w ∧ I.debts[e].creditor ≠ v then
                IDMInstance.paidBy σ e.1 t else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with h
          · exact Finset.sum_congr rfl fun τ _ => hother e h.2 τ
          · rfl
        have horig := hcl.2.2.2 w hw t
        rw [cashWithBailout_eq_cum, hout_split σ] at horig
        rw [hB'u, hin_eq, hout_split σ', hrest_eq]
        linarith [hle t]
      · have hB'w : B' w = B w := by simp [B', hwv, hwu]
        have hin_eq : (∑ e : Fin I.debts.length,
            if I.debts[e].creditor = w then IDMInstance.paidBy σ' e.1 t else 0) =
            ∑ e : Fin I.debts.length,
              if I.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with hc
          · exact Finset.sum_congr rfl fun τ _ => hother e (by omega) τ
          · rfl
        have hout_eq : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = w then IDMInstance.paidBy σ' e.1 t else 0) =
            ∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w then IDMInstance.paidBy σ e.1 t else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with hd
          · have hnc : I.debts[e].creditor ≠ v := fun hc => by
              have := hin_u I.debts[e] (List.getElem_mem e.2) hc; omega
            exact Finset.sum_congr rfl fun τ _ => hother e hnc τ
          · rfl
        have horig := hcl.2.2.2 w hw t
        rw [cashWithBailout_eq_cum] at horig
        rw [hB'w, hin_eq, hout_eq]
        exact horig
  exact ⟨B', σ', hB'_valid, hcl', by simp [B']⟩


end Papers.arxiv_2403_02198
