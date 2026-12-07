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

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Interval Debt Model (IDM): Core Definitions and Decision Problems

Formalizes Section 2 of *Payment Scheduling in the Interval Debt Model*
(Friedetzky, Kutner, Mertzios, Stewart, Trehan, `arXiv:2403.02198`):

- `Debt`, `IDMInstance`, `IDMInstance.IsWellFormed`, `IDMInstance.lifetime`
- `PaymentVariant` (`AoN`, `PP`, `FP`)
- `Schedule`, `incoming`, `outgoing`, `cash`, `paidBy`, `totalPaid`, `IsOverdue`,
  `IsWithholding`, `IsValidSchedule`, `IsBankrupt`, `bankruptcyCount`, `IsInsolvent`,
  `IsPerfectSchedule`
- Binary (`encIDM`, `encIDMBound`) and unary (`encIDMUnary`) encodings for weak and strong
  complexity statements
- The four decision problems (`BankruptcyMinimization`, `PerfectScheduling`,
  `BailoutMinimization`, `BankruptcyMaximization`)
- Graph-theoretic restrictions (`IsDAG`, `IsMultiditree`, `IsOutTree`, `IsDirectedPath`,
  degree/debt/asset/diameter bounds)
- Basic equivalences and concrete witnesses from Section 2.
-/

public section

namespace Papers.arxiv_2403_02198

open Finset Turing.MultiTapeTM

/-- A single directed debt edge `(debtor, creditor)` with positive monetary amount and active
time interval `[start, deadline]`. -/
@[ext]
structure Debt where
  /-- The debtor bank `u`. -/
  debtor : ℕ
  /-- The creditor bank `v`. -/
  creditor : ℕ
  /-- The monetary amount `a = D_a(e)`. -/
  amount : ℕ
  /-- The earliest payment time `t₁ = D_{t₁}(e)`. -/
  start : ℕ
  /-- The latest on-time payment time `t₂ = D_{t₂}(e)`. -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of a `Debt` (all five numeric fields in binary). -/
enc_structure encDebt : Debt where
  debtor : encNat, creditor : encNat, amount : encNat, start : encNat, deadline : encNat

/-- Unary encoding of a `Debt` (all numeric fields in unary, for strong NP-completeness). -/
enc_structure encDebtUnary : Debt where
  debtor : encUnary, creditor : encUnary, amount : encUnary, start : encUnary, deadline : encUnary

/-- An Interval Debt Model (IDM) instance `(G, D, A⁰)` with `numNodes` banks indexed by
`0, …, numNodes - 1`, directed labelled debts `debts` (where parallel edges between the same
ordered pair receive contiguous indices in list order), and initial external assets
`initAssets`. -/
@[ext]
structure IDMInstance where
  /-- The number `n` of banks (nodes `0, …, numNodes - 1`). -/
  numNodes : ℕ
  /-- The list of directed debts `E` with their terms `D(e)`. -/
  debts : List Debt
  /-- Initial external assets `A⁰ = (c₀⁰, …, c_{n-1}⁰)`. -/
  initAssets : List ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `IDMInstance` (matching size `n + m + log T + b`). -/
enc_structure encIDM : IDMInstance where
  numNodes : encNat, debts : (encList encDebt), initAssets : (encList encNat)

/-- Unary encoding of `IDMInstance` (for strong NP-completeness). -/
enc_structure encIDMUnary : IDMInstance where
  numNodes : encUnary, debts : (encList encDebtUnary), initAssets : (encList encUnary)

/-- Binary encoding of an IDM instance paired with an integer bound `k` or `b`. -/
abbrev encIDMBound : (IDMInstance × ℕ) ↪ List Bool := encPair encIDM encNat

theorem encIDMBound_eq (x : IDMInstance × ℕ) : encIDMBound x = encPair encIDM encNat x := rfl

/-- The three payment variants of the Interval Debt Model (Section 2.3). -/
inductive PaymentVariant : Type
  /-- All-or-Nothing: every payment value is `0` or the full debt amount `D_a(e)`. -/
  | AoN
  /-- Partial Payments: payment values are non-negative integers. -/
  | PP
  /-- Fractional Payments: payment values are non-negative rationals. -/
  | FP
  deriving DecidableEq, Repr

/-- A payment schedule `σ` assigns a rational payment value `σ e t` to each debt index `e` and
time-stamp `t`. -/
abbrev Schedule : Type := ℕ → ℕ → ℚ

namespace IDMInstance

/-- Well-formedness of an IDM instance `(G, D, A⁰)`: `initAssets` has length `numNodes`, every
debt connects valid banks `< numNodes`, has positive amount `≥ 1`, and has `1 ≤ start ≤ deadline`.
-/
@[expose] def IsWellFormed (I : IDMInstance) : Prop :=
  I.initAssets.length = I.numNodes ∧
    ∀ d ∈ I.debts,
      d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
        1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline

instance instDecidableIsWellFormed (I : IDMInstance) : Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The lifetime `T` of an IDM instance: the greatest deadline appearing in any debt (or `0` if
`I.debts` is empty). -/
@[expose] def lifetime (I : IDMInstance) : ℕ :=
  I.debts.foldl (fun acc d => max acc d.deadline) 0

lemma foldl_max_ge_init (l : List Debt) (init : ℕ) :
    init ≤ l.foldl (fun acc d => max acc d.deadline) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init d.deadline).trans (ih _)

lemma le_lifetime_of_mem {I : IDMInstance} {d : Debt} (hd : d ∈ I.debts) :
    d.deadline ≤ I.lifetime := by
  unfold lifetime
  suffices ∀ (l : List Debt) (init : ℕ), d ∈ l →
      d.deadline ≤ l.foldl (fun acc x => max acc x.deadline) init from this I.debts 0 hd
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro init h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact (le_max_right init d.deadline).trans (foldl_max_ge_init xs _)
    · exact ih _ hxs

lemma lifetime_le_of_forall {I : IDMInstance} {T : ℕ}
    (h : ∀ d ∈ I.debts, d.deadline ≤ T) : I.lifetime ≤ T := by
  unfold lifetime
  suffices ∀ (l : List Debt) (init : ℕ), init ≤ T → (∀ d ∈ l, d.deadline ≤ T) →
      l.foldl (fun acc x => max acc x.deadline) init ≤ T from
    this I.debts 0 (Nat.zero_le T) h
  intro l
  induction l with
  | nil => intro init hi _; exact hi
  | cons x xs ih =>
    intro init hi hall
    simp only [List.foldl_cons]
    exact ih (max init x.deadline)
      (max_le hi (hall x List.mem_cons_self))
      (fun d hd => hall d (List.mem_cons_of_mem _ hd))

/-- Initial external assets `c_v⁰` of bank `v` (`0` if out of range). -/
@[expose] def initAsset (I : IDMInstance) (v : ℕ) : ℕ :=
  I.initAssets.getD v 0

/-- Total incoming payments `I_v^t` to bank `v` at time `t`. -/
@[expose] def incoming (I : IDMInstance) (σ : Schedule) (v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length, if I.debts[e].creditor = v then σ e.1 t else 0

/-- Total outgoing payments `O_v^t` from bank `v` at time `t`. -/
@[expose] def outgoing (I : IDMInstance) (σ : Schedule) (v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length, if I.debts[e].debtor = v then σ e.1 t else 0

/-- Cash assets `c_v^t` of bank `v` at time `t`, with an optional additive bailout vector `B`. -/
@[expose] def cashWithBailout (I : IDMInstance) (B : ℕ → ℚ) (σ : Schedule) (v t : ℕ) : ℚ :=
  (I.initAsset v : ℚ) + B v +
    ∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ)

/-- Cash assets `c_v^t` of bank `v` at time `t` without bailout. -/
@[expose] def cash (I : IDMInstance) (σ : Schedule) (v t : ℕ) : ℚ :=
  I.cashWithBailout (fun _ => 0) σ v t

lemma cashWithBailout_zero (I : IDMInstance) (B : ℕ → ℚ) (σ : Schedule) (v : ℕ) :
    I.cashWithBailout B σ v 0 = (I.initAsset v : ℚ) + B v := by
  change (I.initAsset v : ℚ) + B v +
    ∑ τ ∈ Finset.Icc 1 0, (I.incoming σ v τ - I.outgoing σ v τ) = (I.initAsset v : ℚ) + B v
  simp

lemma cash_zero (I : IDMInstance) (σ : Schedule) (v : ℕ) :
    I.cash σ v 0 = (I.initAsset v : ℚ) := by
  change I.cashWithBailout (fun _ => 0) σ v 0 = (I.initAsset v : ℚ)
  simpa using I.cashWithBailout_zero (fun _ => 0) σ v

lemma cashWithBailout_succ (I : IDMInstance) (B : ℕ → ℚ) (σ : Schedule) (v t : ℕ) :
    I.cashWithBailout B σ v (t + 1) =
      I.cashWithBailout B σ v t + I.incoming σ v (t + 1) - I.outgoing σ v (t + 1) := by
  change (I.initAsset v : ℚ) + B v +
      ∑ τ ∈ Finset.Icc 1 (t + 1), (I.incoming σ v τ - I.outgoing σ v τ) =
    (I.initAsset v : ℚ) + B v +
      (∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ)) +
      I.incoming σ v (t + 1) - I.outgoing σ v (t + 1)
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  ring

lemma cash_succ (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.cash σ v (t + 1) = I.cash σ v t + I.incoming σ v (t + 1) - I.outgoing σ v (t + 1) :=
  I.cashWithBailout_succ (fun _ => 0) σ v t

/-- Cumulative payments made toward debt index `e` up to and including time `t`. -/
@[expose] def paidBy (σ : Schedule) (e t : ℕ) : ℚ :=
  ∑ τ ∈ Finset.Icc 1 t, σ e τ

lemma paidBy_zero (σ : Schedule) (e : ℕ) : paidBy σ e 0 = 0 := by
  simp [paidBy]

lemma paidBy_succ (σ : Schedule) (e t : ℕ) :
    paidBy σ e (t + 1) = paidBy σ e t + σ e (t + 1) := by
  unfold paidBy
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- Total amount paid toward debt index `e` over the lifetime `[1, T]`. -/
@[expose] def totalPaid (I : IDMInstance) (σ : Schedule) (e : ℕ) : ℚ :=
  paidBy σ e I.lifetime

/-- Debt `e` is overdue at time `t` if `deadline ≤ t ≤ T` and less than `amount` has been paid
by time `t` (Definition 1). -/
@[expose] def IsOverdue (I : IDMInstance) (σ : Schedule) (e : Fin I.debts.length) (t : ℕ) :
    Prop :=
  I.debts[e].deadline ≤ t ∧ t ≤ I.lifetime ∧ paidBy σ e.1 t < (I.debts[e].amount : ℚ)

/-- Variant-specific payment value constraint for `1 ≤ t ≤ T` (Definition 4). -/
@[expose] def MeetsVariant (I : IDMInstance) (variant : PaymentVariant) (σ : Schedule) : Prop :=
  ∀ (e : Fin I.debts.length) (t : ℕ), 1 ≤ t → t ≤ I.lifetime →
    match variant with
    | .AoN => σ e.1 t = 0 ∨ σ e.1 t = (I.debts[e].amount : ℚ)
    | .PP => ∃ n : ℕ, σ e.1 t = (n : ℚ)
    | .FP => 0 ≤ σ e.1 t

lemma MeetsVariant.nonneg {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (h : I.MeetsVariant variant σ) (e : Fin I.debts.length) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ I.lifetime) : 0 ≤ σ e.1 t := by
  have he := h e t ht1 ht2
  cases variant with
  | AoN =>
    rcases he with h0 | ha
    · rw [h0]
    · rw [ha]; exact Nat.cast_nonneg _
  | PP =>
    rcases he with ⟨n, hn⟩
    rw [hn]; exact Nat.cast_nonneg _
  | FP => exact he

lemma paidBy_mono {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (h : I.MeetsVariant variant σ) (e : Fin I.debts.length) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ I.lifetime) :
    paidBy σ e.1 t₁ ≤ paidBy σ e.1 t₂ := by
  unfold paidBy
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro τ hτ
    simp only [Finset.mem_Icc] at hτ ⊢
    omega
  · intro τ hτ _
    simp only [Finset.mem_Icc] at hτ
    exact h.nonneg e hτ.1 (hτ.2.trans h2T)

/-- Bank `v` is withholding at time `t` (under bailout `B`) if it has an overdue debt at time `t`
and sufficient cash to make a legal payment toward it (Definition 1 & Lemma 1). -/
@[expose] def IsWithholdingWithBailout (I : IDMInstance) (variant : PaymentVariant)
    (B : ℕ → ℚ) (σ : Schedule) (v t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ I.lifetime ∧
    ∃ e : Fin I.debts.length,
      I.debts[e].debtor = v ∧ I.IsOverdue σ e t ∧
        match variant with
        | .AoN => (I.debts[e].amount : ℚ) ≤ I.cashWithBailout B σ v t
        | .PP => 0 < I.cashWithBailout B σ v t
        | .FP => 0 < I.cashWithBailout B σ v t

/-- Bank `v` is withholding at time `t` without bailout. -/
@[expose] def IsWithholding (I : IDMInstance) (variant : PaymentVariant)
    (σ : Schedule) (v t : ℕ) : Prop :=
  I.IsWithholdingWithBailout variant (fun _ => 0) σ v t

/-- Validity of a schedule `σ` under additive bailout `B` (Definition 1). -/
@[expose] def IsValidScheduleWithBailout (I : IDMInstance) (variant : PaymentVariant)
    (B : ℕ → ℚ) (σ : Schedule) : Prop :=
  I.MeetsVariant variant σ ∧
    (∀ v < I.numNodes, ∀ t ≤ I.lifetime, 0 ≤ I.cashWithBailout B σ v t) ∧
    (∀ e : Fin I.debts.length, I.totalPaid σ e.1 ≤ (I.debts[e].amount : ℚ)) ∧
    (∀ (e : Fin I.debts.length) (t : ℕ), 1 ≤ t → t < I.debts[e].start → σ e.1 t = 0) ∧
    (∀ v < I.numNodes, ∀ t, ¬ I.IsWithholdingWithBailout variant B σ v t)

/-- Validity of a schedule `σ` for `I` in variant `variant` (Definition 1). -/
@[expose] def IsValidSchedule (I : IDMInstance) (variant : PaymentVariant) (σ : Schedule) : Prop :=
  I.IsValidScheduleWithBailout variant (fun _ => 0) σ

/-- Bank `v` is bankrupt at time `t` if it is the debtor of an overdue debt at time `t`
(Definition 2). -/
@[expose] def IsBankruptAt (I : IDMInstance) (σ : Schedule) (v t : ℕ) : Prop :=
  ∃ e : Fin I.debts.length, I.debts[e].debtor = v ∧ I.IsOverdue σ e t

/-- Bank `v` is bankrupt under schedule `σ` if it is bankrupt at some time `t` (Definition 2). -/
@[expose] def IsBankrupt (I : IDMInstance) (σ : Schedule) (v : ℕ) : Prop :=
  ∃ t : ℕ, I.IsBankruptAt σ v t

/-- The number of distinct banks `< numNodes` that go bankrupt under schedule `σ`
(Definition 2). -/
noncomputable def bankruptcyCount (I : IDMInstance) (σ : Schedule) : ℕ := by
  classical
  exact ((Finset.range I.numNodes).filter (fun v => I.IsBankrupt σ v)).card

theorem bankruptcyCount_eq_card (I : IDMInstance) (σ : Schedule)
    [DecidablePred (I.IsBankrupt σ)] :
    I.bankruptcyCount σ = ((Finset.range I.numNodes).filter (fun v => I.IsBankrupt σ v)).card := by
  have _ : I.numNodes = I.numNodes := rfl
  unfold bankruptcyCount
  congr 1
  ext v
  simp

theorem bankruptcyCount_congr {I₁ I₂ : IDMInstance} {σ₁ σ₂ : Schedule}
    (hn : I₁.numNodes = I₂.numNodes)
    (hiff : ∀ v < I₁.numNodes, I₁.IsBankrupt σ₁ v ↔ I₂.IsBankrupt σ₂ v) :
    I₁.bankruptcyCount σ₁ = I₂.bankruptcyCount σ₂ := by
  classical
  rw [bankruptcyCount_eq_card, bankruptcyCount_eq_card]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, hn]
  exact and_congr_right fun hv => hiff v (hn ▸ hv)

/-- A schedule is perfect (under bailout `B`) if it is valid and no debt is ever overdue
(Section 2.5). -/
@[expose] def IsPerfectScheduleWithBailout (I : IDMInstance) (variant : PaymentVariant)
    (B : ℕ → ℚ) (σ : Schedule) : Prop :=
  I.IsValidScheduleWithBailout variant B σ ∧
    ∀ (e : Fin I.debts.length) (t : ℕ), ¬ I.IsOverdue σ e t

/-- A schedule is perfect for `I` in variant `variant` (Section 2.5). -/
@[expose] def IsPerfectSchedule (I : IDMInstance) (variant : PaymentVariant) (σ : Schedule) :
    Prop :=
  I.IsPerfectScheduleWithBailout variant (fun _ => 0) σ

/-- Bank `v` is insolvent if its initial external assets plus all incoming debt amounts are
strictly less than all outgoing debt amounts (Definition 3). -/
@[expose] def IsInsolvent (I : IDMInstance) (v : ℕ) : Prop :=
  I.initAsset v +
      (∑ e : Fin I.debts.length, if I.debts[e].creditor = v then I.debts[e].amount else 0) <
    ∑ e : Fin I.debts.length, if I.debts[e].debtor = v then I.debts[e].amount else 0

/-- Admissibility of a bailout vector `B : ℕ → ℚ` with total budget `b` in variant `variant`:
non-negative (and integer in AoN/PP), supported on `< numNodes`, summing to at most `b`. -/
@[expose] def IsValidBailout (I : IDMInstance) (variant : PaymentVariant)
    (b : ℕ) (B : ℕ → ℚ) : Prop :=
  (∀ v < I.numNodes,
    match variant with
    | .AoN => ∃ n : ℕ, B v = (n : ℚ)
    | .PP => ∃ n : ℕ, B v = (n : ℚ)
    | .FP => 0 ≤ B v) ∧
  (∑ v ∈ Finset.range I.numNodes, B v) ≤ (b : ℚ)

lemma IsValidBailout.nonneg {I : IDMInstance} {variant : PaymentVariant} {b : ℕ} {B : ℕ → ℚ}
    (hB : I.IsValidBailout variant b B) {v : ℕ} (hv : v < I.numNodes) : 0 ≤ B v := by
  have h := hB.1 v hv
  cases variant with
  | AoN => rcases h with ⟨n, hn⟩; rw [hn]; exact Nat.cast_nonneg _
  | PP => rcases h with ⟨n, hn⟩; rw [hn]; exact Nat.cast_nonneg _
  | FP => exact h

/-- Global cash conservation: the sum of cash assets across all banks is invariant over time. -/
theorem sum_cashWithBailout_eq (I : IDMInstance) (hI : I.IsWellFormed) (B : ℕ → ℚ)
    (σ : Schedule) (t : ℕ) :
    ∑ v ∈ Finset.range I.numNodes, I.cashWithBailout B σ v t =
      ∑ v ∈ Finset.range I.numNodes, ((I.initAsset v : ℚ) + B v) := by
  induction t with
  | zero =>
    apply Finset.sum_congr rfl
    intro v _
    exact I.cashWithBailout_zero B σ v
  | succ t ih =>
    have hstep : ∀ v ∈ Finset.range I.numNodes,
        I.cashWithBailout B σ v (t + 1) =
          I.cashWithBailout B σ v t + I.incoming σ v (t + 1) - I.outgoing σ v (t + 1) :=
      fun v _ => I.cashWithBailout_succ B σ v t
    rw [Finset.sum_congr rfl hstep]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ih]
    suffices hio :
        (∑ v ∈ Finset.range I.numNodes, I.incoming σ v (t + 1)) =
          ∑ v ∈ Finset.range I.numNodes, I.outgoing σ v (t + 1) by
      linarith
    unfold incoming outgoing
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range I.numNodes)]
    apply Finset.sum_congr rfl
    intro e _
    have he := hI.2 I.debts[e] (List.getElem_mem e.2)
    simp only [Finset.sum_ite_eq, Finset.mem_range, he.1, he.2.1, ↓reduceIte]

/-- Characterization of perfection: every debt is paid in full on or before its deadline. -/
theorem isPerfectScheduleWithBailout_iff {I : IDMInstance} {variant : PaymentVariant}
    {B : ℕ → ℚ} {σ : Schedule} :
    I.IsPerfectScheduleWithBailout variant B σ ↔
      I.IsValidScheduleWithBailout variant B σ ∧
        ∀ e : Fin I.debts.length, paidBy σ e.1 I.debts[e].deadline = (I.debts[e].amount : ℚ) := by
  constructor
  · rintro ⟨hval, hno⟩
    refine ⟨hval, fun e => ?_⟩
    have hdl : I.debts[e].deadline ≤ I.lifetime := le_lifetime_of_mem (List.getElem_mem e.2)
    have hle : paidBy σ e.1 I.debts[e].deadline ≤ (I.debts[e].amount : ℚ) :=
      (paidBy_mono hval.1 e hdl le_rfl).trans (hval.2.2.1 e)
    have hge : ¬ paidBy σ e.1 I.debts[e].deadline < (I.debts[e].amount : ℚ) := by
      intro hlt
      exact hno e I.debts[e].deadline ⟨le_rfl, hdl, hlt⟩
    linarith
  · rintro ⟨hval, hfull⟩
    refine ⟨hval, fun e t ⟨hdt, htT, hlt⟩ => ?_⟩
    have hmono := paidBy_mono hval.1 e hdt htT
    rw [hfull e] at hmono
    linarith

/-- Perfection is equivalent to having zero bankruptcies. -/
theorem isPerfectSchedule_iff_bankruptcyCount_zero {I : IDMInstance} (hI : I.IsWellFormed)
    {variant : PaymentVariant} {σ : Schedule} :
    I.IsPerfectSchedule variant σ ↔ I.IsValidSchedule variant σ ∧ I.bankruptcyCount σ = 0 := by
  constructor
  · rintro ⟨hval, hno⟩
    refine ⟨hval, ?_⟩
    classical
    unfold bankruptcyCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨t, e, _, hov⟩
    exact hno e t hov
  · rintro ⟨hval, hzero⟩
    refine ⟨hval, fun e t hov => ?_⟩
    classical
    unfold bankruptcyCount at hzero
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    have hdv : I.debts[e].debtor < I.numNodes := (hI.2 I.debts[e] (List.getElem_mem e.2)).1
    exact hzero (Finset.mem_range.mpr hdv) ⟨t, e, rfl, hov⟩

/-- Definition 3 (Section 2.3): an insolvent bank is bankrupt in every valid schedule. -/
theorem isBankrupt_of_isInsolvent {I : IDMInstance}
    {variant : PaymentVariant} {σ : Schedule} (hval : I.IsValidSchedule variant σ)
    {v : ℕ} (hv : v < I.numNodes) (hins : I.IsInsolvent v) :
    I.IsBankrupt σ v := by
  by_contra hnb
  have hall : ∀ e : Fin I.debts.length, I.debts[e].debtor = v →
      I.totalPaid σ e.1 = (I.debts[e].amount : ℚ) := by
    intro e he
    have hdl : I.debts[e].deadline ≤ I.lifetime := le_lifetime_of_mem (List.getElem_mem e.2)
    have hle : I.totalPaid σ e.1 ≤ (I.debts[e].amount : ℚ) := hval.2.2.1 e
    by_contra hne
    have hlt : I.totalPaid σ e.1 < (I.debts[e].amount : ℚ) := lt_of_le_of_ne hle hne
    exact hnb ⟨I.lifetime, e, he, hdl, le_rfl, hlt⟩
  have hcash : 0 ≤ I.cash σ v I.lifetime := hval.2.1 v hv I.lifetime le_rfl
  have hsumIn : ∑ τ ∈ Finset.Icc 1 I.lifetime, I.incoming σ v τ ≤
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then (I.debts[e].amount : ℚ) else 0 := by
    unfold incoming
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    split_ifs
    · exact hval.2.2.1 e
    · simp
  have hsumOut : ∑ τ ∈ Finset.Icc 1 I.lifetime, I.outgoing σ v τ =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then (I.debts[e].amount : ℚ) else 0 := by
    unfold outgoing
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with he
    · exact hall e he
    · simp
  have hcEq : I.cash σ v I.lifetime = (I.initAsset v : ℚ) +
      (∑ τ ∈ Finset.Icc 1 I.lifetime, I.incoming σ v τ) -
      (∑ τ ∈ Finset.Icc 1 I.lifetime, I.outgoing σ v τ) := by
    unfold cash cashWithBailout
    rw [Finset.sum_sub_distrib]
    ring
  have hinsQ : (I.initAsset v : ℚ) +
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v then (I.debts[e].amount : ℚ) else 0) <
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v then (I.debts[e].amount : ℚ) else 0 := by
    have h1 : ((I.initAsset v +
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then I.debts[e].amount else 0 : ℕ) : ℚ) <
        ((∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v then I.debts[e].amount else 0 : ℕ) : ℚ) := by
      exact_mod_cast hins
    simpa [Nat.cast_sum, apply_ite] using h1
  linarith

/-- Every valid PP schedule is a valid FP schedule (Section 2.5). -/
theorem IsValidSchedule.pp_to_fp {I : IDMInstance} {σ : Schedule}
    (h : I.IsValidSchedule .PP σ) : I.IsValidSchedule .FP σ := by
  refine ⟨fun e t ht1 ht2 => h.1.nonneg e ht1 ht2, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro v hv t hw
  exact h.2.2.2.2 v hv t hw

/-- On instances where every debt has amount `1`, every valid AoN schedule is a valid PP
schedule and vice versa (Section 2.5). -/
theorem isValidSchedule_aon_iff_pp_of_unit {I : IDMInstance}
    (hunit : ∀ d ∈ I.debts, d.amount = 1) {σ : Schedule} :
    I.IsValidSchedule .AoN σ ↔ I.IsValidSchedule .PP σ := by
  have hunitE : ∀ e : Fin I.debts.length, (I.debts[e].amount : ℚ) = 1 := fun e => by
    have := hunit I.debts[e] (List.getElem_mem e.2)
    exact_mod_cast this
  constructor
  · intro h
    have hmv : I.MeetsVariant .PP σ := by
      intro e t ht1 ht2
      rcases h.1 e t ht1 ht2 with h0 | ha
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨I.debts[e].amount, ha⟩
    refine ⟨hmv, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro v hv t ⟨ht1, htT, e, hed, hov, hpos⟩
    have hcashInt : ∃ k : ℤ, I.cash σ v t = (k : ℚ) := by
      have hin : ∀ τ, 1 ≤ τ → τ ≤ I.lifetime → ∃ k : ℤ, I.incoming σ v τ = (k : ℚ) := by
        intro τ h1 h2
        unfold incoming
        have : ∀ e' : Fin I.debts.length,
            ∃ k : ℤ, (if I.debts[e'].creditor = v then σ e'.1 τ else 0) = (k : ℚ) := by
          intro e'
          split_ifs
          · rcases hmv e' τ h1 h2 with ⟨n, hn⟩; exact ⟨n, by exact_mod_cast hn⟩
          · exact ⟨0, by simp⟩
        choose f hf using this
        refine ⟨∑ e' : Fin I.debts.length, f e', ?_⟩
        rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun e' _ => hf e'
      have hout : ∀ τ, 1 ≤ τ → τ ≤ I.lifetime → ∃ k : ℤ, I.outgoing σ v τ = (k : ℚ) := by
        intro τ h1 h2
        unfold outgoing
        have : ∀ e' : Fin I.debts.length,
            ∃ k : ℤ, (if I.debts[e'].debtor = v then σ e'.1 τ else 0) = (k : ℚ) := by
          intro e'
          split_ifs
          · rcases hmv e' τ h1 h2 with ⟨n, hn⟩; exact ⟨n, by exact_mod_cast hn⟩
          · exact ⟨0, by simp⟩
        choose f hf using this
        refine ⟨∑ e' : Fin I.debts.length, f e', ?_⟩
        rw [Int.cast_sum]
        exact Finset.sum_congr rfl fun e' _ => hf e'
      have hterm : ∀ τ ∈ Finset.Icc 1 t,
          ∃ k : ℤ, I.incoming σ v τ - I.outgoing σ v τ = (k : ℚ) := by
        intro τ hτ
        simp only [Finset.mem_Icc] at hτ
        rcases hin τ hτ.1 (hτ.2.trans htT) with ⟨ki, hki⟩
        rcases hout τ hτ.1 (hτ.2.trans htT) with ⟨ko, hko⟩
        exact ⟨ki - ko, by rw [hki, hko]; push_cast; ring⟩
      choose g hg using fun τ : {x // x ∈ Finset.Icc 1 t} => hterm τ.1 τ.2
      refine ⟨(I.initAsset v : ℤ) + ∑ τ ∈ (Finset.Icc 1 t).attach, g τ, ?_⟩
      unfold cash cashWithBailout
      rw [Int.cast_add, Int.cast_natCast, Int.cast_sum, add_zero]
      congr 1
      rw [← Finset.sum_attach (Finset.Icc 1 t)]
      exact Finset.sum_congr rfl fun τ _ => hg τ
    rcases hcashInt with ⟨k, hk⟩
    have hkpos : (0 : ℤ) < k := by
      have : (0 : ℚ) < (k : ℚ) := by rwa [← hk]
      exact_mod_cast this
    have hk1 : (1 : ℚ) ≤ I.cash σ v t := by
      rw [hk]
      have : (1 : ℤ) ≤ k := hkpos
      exact_mod_cast this
    exact h.2.2.2.2 v hv t ⟨ht1, htT, e, hed, hov, by rw [hunitE e]; exact hk1⟩
  · intro h
    have hmv : I.MeetsVariant .AoN σ := by
      intro e t ht1 ht2
      rcases h.1 e t ht1 ht2 with ⟨n, hn⟩
      have hle : σ e.1 t ≤ I.totalPaid σ e.1 := by
        unfold totalPaid paidBy
        exact Finset.single_le_sum (f := fun τ => σ e.1 τ)
          (fun τ hτ => by
            simp only [Finset.mem_Icc] at hτ
            exact h.1.nonneg e hτ.1 hτ.2)
          (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
      have hle1 : (n : ℚ) ≤ 1 := by
        calc (n : ℚ) = σ e.1 t := hn.symm
          _ ≤ I.totalPaid σ e.1 := hle
          _ ≤ (I.debts[e].amount : ℚ) := h.2.2.1 e
          _ = 1 := hunitE e
      have hn1 : n ≤ 1 := by exact_mod_cast hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · left; simpa using hn
      · right; rw [hn, hunitE e]; norm_num
    refine ⟨hmv, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro v hv t ⟨ht1, htT, e, hed, hov, hge⟩
    rw [hunitE e] at hge
    exact h.2.2.2.2 v hv t ⟨ht1, htT, e, hed, hov, by linarith⟩

/-- Every valid AoN schedule on a unit-debt instance is also a valid FP schedule (Section 2.5). -/
theorem isValidSchedule_aon_to_fp_of_unit {I : IDMInstance}
    (hunit : ∀ d ∈ I.debts, d.amount = 1) {σ : Schedule}
    (h : I.IsValidSchedule .AoN σ) : I.IsValidSchedule .FP σ :=
  ((isValidSchedule_aon_iff_pp_of_unit hunit).mp h).pp_to_fp

/-! ### Graph-theoretic properties and restrictions -/

/-- `I` is a directed acyclic graph (DAG) via a strict topological ordering `ord : ℕ → ℕ`. -/
@[expose] def IsDAG (I : IDMInstance) : Prop :=
  ∃ ord : ℕ → ℕ, ∀ d ∈ I.debts, ord d.debtor < ord d.creditor

/-- `I` is a DAG with longest directed path length at most `L` (in number of edges). -/
@[expose] def IsDAGWithMaxPathLen (I : IDMInstance) (L : ℕ) : Prop :=
  ∃ rank : ℕ → ℕ, (∀ v < I.numNodes, rank v ≤ L) ∧
    ∀ d ∈ I.debts, rank d.debtor < rank d.creditor

lemma IsDAGWithMaxPathLen.isDAG {I : IDMInstance} {L : ℕ}
    (h : I.IsDAGWithMaxPathLen L) : I.IsDAG :=
  let ⟨rank, _, hlt⟩ := h
  ⟨rank, hlt⟩

/-- Out-degree of bank `v` (counting all debt edges out of `v`). -/
@[expose] def outDegree (I : IDMInstance) (v : ℕ) : ℕ :=
  (I.debts.filter fun d => decide (d.debtor = v)).length

/-- In-degree of bank `v` (counting all debt edges into `v`). -/
@[expose] def inDegree (I : IDMInstance) (v : ℕ) : ℕ :=
  (I.debts.filter fun d => decide (d.creditor = v)).length

/-- The undirected footprint graph of `I` on `Fin I.numNodes` (ignoring orientations and
multi-edges, excluding self-loops). -/
@[expose] def footprint (I : IDMInstance) : SimpleGraph (Fin I.numNodes) where
  Adj u v := u ≠ v ∧ ∃ d ∈ I.debts,
    (d.debtor = u.1 ∧ d.creditor = v.1) ∨ (d.debtor = v.1 ∧ d.creditor = u.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, d, hd, h1 | h2⟩
    · exact ⟨hne.symm, d, hd, Or.inr h1⟩
    · exact ⟨hne.symm, d, hd, Or.inl h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `I` has no self-loop debts. -/
@[expose] def IsLoopless (I : IDMInstance) : Prop :=
  ∀ d ∈ I.debts, d.debtor ≠ d.creditor

/-- `I` is a multiditree if it is loopless and its undirected footprint is a tree
(connected and acyclic; Section 2.5). -/
@[expose] def IsMultiditree (I : IDMInstance) : Prop :=
  I.IsLoopless ∧ I.footprint.IsTree

/-- `I` is a rooted out-tree (arborescence) rooted at `root < numNodes` if it is a multiditree
in which every edge is directed away from `root`: equivalently, `I` is well-formed and there are
`root < numNodes` and `parent, depth : ℕ → ℕ` such that `depth root = 0`, every `v ≠ root`
satisfies `parent v < numNodes` and `depth (parent v) + 1 = depth v`, every debt goes
`parent v → v` (so `creditor ≠ root`), and every `v ≠ root` has at least one incoming debt. -/
@[expose] def IsOutTree (I : IDMInstance) : Prop :=
  I.IsWellFormed ∧
  ∃ (root : ℕ) (parent depth : ℕ → ℕ),
    root < I.numNodes ∧
    depth root = 0 ∧
    (∀ v < I.numNodes, v ≠ root → parent v < I.numNodes ∧ depth (parent v) + 1 = depth v) ∧
    (∀ d ∈ I.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor) ∧
    (∀ v < I.numNodes, v ≠ root → ∃ d ∈ I.debts, d.creditor = v)

/-- `I` is supported on a directed path of length `L` (`L + 1` nodes `0 → 1 → … → L`, with at
least one debt on every arc `i → i + 1`). -/
@[expose] def IsDirectedPath (I : IDMInstance) (L : ℕ) : Prop :=
  I.numNodes = L + 1 ∧
    (∀ d ∈ I.debts, d.creditor = d.debtor + 1) ∧
    (∀ i < L, ∃ d ∈ I.debts, d.debtor = i ∧ d.creditor = i + 1)

/-- Total number of debts between unordered pair `{u, v}` (in both directions). -/
@[expose] def pairDebtCount (I : IDMInstance) (u v : ℕ) : ℕ :=
  (I.debts.filter fun d =>
    decide ((d.debtor = u ∧ d.creditor = v) ∨ (d.debtor = v ∧ d.creditor = u))).length

/-- Total initial external assets across all banks. -/
@[expose] def totalInitAssets (I : IDMInstance) : ℕ :=
  I.initAssets.sum

/-- All debts have exact time-stamps (`D_{t₁}(e) = D_{t₂}(e)`). -/
@[expose] def HasExactDeadlines (I : IDMInstance) : Prop :=
  ∀ d ∈ I.debts, d.start = d.deadline

theorem IsWellFormed_eq (I : IDMInstance) :
    I.IsWellFormed = (I.initAssets.length = I.numNodes ∧
      ∀ d ∈ I.debts, d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
        1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline) := rfl

theorem lifetime_eq (I : IDMInstance) :
    I.lifetime = I.debts.foldl (fun acc d => max acc d.deadline) 0 := rfl

theorem initAsset_eq (I : IDMInstance) (v : ℕ) :
    I.initAsset v = I.initAssets.getD v 0 := rfl

theorem incoming_eq (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.incoming σ v t =
      ∑ e : Fin I.debts.length, if I.debts[e].creditor = v then σ e.1 t else 0 := rfl

theorem outgoing_eq (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.outgoing σ v t =
      ∑ e : Fin I.debts.length, if I.debts[e].debtor = v then σ e.1 t else 0 := rfl

theorem cashWithBailout_eq (I : IDMInstance) (B : ℕ → ℚ) (σ : Schedule) (v t : ℕ) :
    I.cashWithBailout B σ v t =
      (I.initAsset v : ℚ) + B v +
        ∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ) := rfl

theorem cash_eq (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.cash σ v t = I.cashWithBailout (fun _ => 0) σ v t := rfl

theorem paidBy_eq (σ : Schedule) (e t : ℕ) :
    paidBy σ e t = ∑ τ ∈ Finset.Icc 1 t, σ e τ := rfl

theorem totalPaid_eq (I : IDMInstance) (σ : Schedule) (e : ℕ) :
    I.totalPaid σ e = paidBy σ e I.lifetime := rfl

theorem IsOverdue_eq (I : IDMInstance) (σ : Schedule) (e : Fin I.debts.length) (t : ℕ) :
    I.IsOverdue σ e t =
      (I.debts[e].deadline ≤ t ∧ t ≤ I.lifetime ∧ paidBy σ e.1 t < (I.debts[e].amount : ℚ)) := rfl

theorem IsBankruptAt_eq (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.IsBankruptAt σ v t = (∃ e : Fin I.debts.length, I.debts[e].debtor = v ∧ I.IsOverdue σ e t) :=
  rfl

theorem IsBankrupt_eq (I : IDMInstance) (σ : Schedule) (v : ℕ) :
    I.IsBankrupt σ v = (∃ t : ℕ, I.IsBankruptAt σ v t) := rfl

theorem IsPerfectSchedule_eq (I : IDMInstance) (variant : PaymentVariant) (σ : Schedule) :
    I.IsPerfectSchedule variant σ = I.IsPerfectScheduleWithBailout variant (fun _ => 0) σ := rfl

theorem IsValidBailout_eq (I : IDMInstance) (variant : PaymentVariant) (b : ℕ) (B : ℕ → ℚ) :
    I.IsValidBailout variant b B =
      ((∀ v < I.numNodes,
          match variant with
          | .AoN => ∃ n : ℕ, B v = (n : ℚ)
          | .PP => ∃ n : ℕ, B v = (n : ℚ)
          | .FP => 0 ≤ B v) ∧
        (∑ v ∈ Finset.range I.numNodes, B v) ≤ (b : ℚ)) := rfl

theorem IsDAG_eq (I : IDMInstance) :
    I.IsDAG = (∃ ord : ℕ → ℕ, ∀ d ∈ I.debts, ord d.debtor < ord d.creditor) := rfl

theorem outDegree_eq (I : IDMInstance) (v : ℕ) :
    I.outDegree v = (I.debts.filter fun d => decide (d.debtor = v)).length := rfl

theorem inDegree_eq (I : IDMInstance) (v : ℕ) :
    I.inDegree v = (I.debts.filter fun d => decide (d.creditor = v)).length := rfl

theorem footprint_adj_eq (I : IDMInstance) (u v : Fin I.numNodes) :
    I.footprint.Adj u v = (u ≠ v ∧ ∃ d ∈ I.debts,
      (d.debtor = u.1 ∧ d.creditor = v.1) ∨ (d.debtor = v.1 ∧ d.creditor = u.1)) := rfl

theorem IsDirectedPath_eq (I : IDMInstance) (L : ℕ) :
    I.IsDirectedPath L =
      (I.numNodes = L + 1 ∧ (∀ d ∈ I.debts, d.creditor = d.debtor + 1) ∧
        (∀ i < L, ∃ d ∈ I.debts, d.debtor = i ∧ d.creditor = i + 1)) := rfl

theorem pairDebtCount_eq (I : IDMInstance) (u v : ℕ) :
    I.pairDebtCount u v = (I.debts.filter fun d =>
      decide ((d.debtor = u ∧ d.creditor = v) ∨ (d.debtor = v ∧ d.creditor = u))).length := rfl

theorem totalInitAssets_eq (I : IDMInstance) :
    I.totalInitAssets = I.initAssets.sum := rfl

theorem HasExactDeadlines_eq (I : IDMInstance) :
    I.HasExactDeadlines = (∀ d ∈ I.debts, d.start = d.deadline) := rfl

end IDMInstance

/-! ### The Four Decision Problems (Section 2.5) -/

/-- **Bankruptcy Minimization**: instances `(I, k)` where `I` is well-formed and admits a valid
schedule in `variant` with at most `k` bankrupt banks. -/
@[expose] def BankruptcyMinimization (variant : PaymentVariant) : Set (IDMInstance × ℕ) :=
  {p | p.1.IsWellFormed ∧ ∃ σ : Schedule,
    p.1.IsValidSchedule variant σ ∧ p.1.bankruptcyCount σ ≤ p.2}

/-- **Perfect Scheduling**: well-formed instances `I` admitting a perfect schedule in `variant`.
-/
@[expose] def PerfectScheduling (variant : PaymentVariant) : Set IDMInstance :=
  {I | I.IsWellFormed ∧ ∃ σ : Schedule, I.IsPerfectSchedule variant σ}

/-- **Bailout Minimization**: instances `(I, b)` where `I` is well-formed and admits a valid
bailout vector `B` of total sum at most `b` and a perfect schedule for `(I, B)` in `variant`. -/
@[expose] def BailoutMinimization (variant : PaymentVariant) : Set (IDMInstance × ℕ) :=
  {p | p.1.IsWellFormed ∧ ∃ (B : ℕ → ℚ) (σ : Schedule),
    p.1.IsValidBailout variant p.2 B ∧ p.1.IsPerfectScheduleWithBailout variant B σ}

/-- **Bankruptcy Maximization**: instances `(I, k)` where `I` is well-formed and admits a valid
schedule in `variant` with at least `k` bankrupt banks. -/
@[expose] def BankruptcyMaximization (variant : PaymentVariant) : Set (IDMInstance × ℕ) :=
  {p | p.1.IsWellFormed ∧ ∃ σ : Schedule,
    p.1.IsValidSchedule variant σ ∧ p.2 ≤ p.1.bankruptcyCount σ}

/-- Section 2.5: `Perfect Scheduling` is equivalent to `Bankruptcy Minimization` with `k = 0`. -/
theorem perfectScheduling_iff_bankruptcyMinimization_zero (variant : PaymentVariant)
    (I : IDMInstance) :
    I ∈ PerfectScheduling variant ↔ (I, 0) ∈ BankruptcyMinimization variant := by
  constructor
  · rintro ⟨hI, σ, hperf⟩
    obtain ⟨hval, h0⟩ := (I.isPerfectSchedule_iff_bankruptcyCount_zero hI).mp hperf
    exact ⟨hI, σ, hval, le_of_eq h0⟩
  · rintro ⟨hI, σ, hval, hle⟩
    exact ⟨hI, σ,
      (I.isPerfectSchedule_iff_bankruptcyCount_zero hI).mpr ⟨hval, Nat.eq_zero_of_le_zero hle⟩⟩

/-- Section 2.5: `Perfect Scheduling` is equivalent to `Bailout Minimization` with `b = 0`. -/
theorem perfectScheduling_iff_bailoutMinimization_zero (variant : PaymentVariant)
    (I : IDMInstance) :
    I ∈ PerfectScheduling variant ↔ (I, 0) ∈ BailoutMinimization variant := by
  constructor
  · rintro ⟨hI, σ, hperf⟩
    refine ⟨hI, (fun _ => 0), σ, ?_, hperf⟩
    refine ⟨fun _ _ => ?_, by simp⟩
    cases variant with
    | AoN => exact ⟨0, by simp⟩
    | PP => exact ⟨0, by simp⟩
    | FP => exact le_rfl
  · rintro ⟨hI, B, σ, hB, hperf⟩
    have hB0 : ∀ v < I.numNodes, B v = 0 := by
      have hsum_le : ∑ v ∈ Finset.range I.numNodes, B v ≤ 0 := by simpa using hB.2
      have hnonneg : ∀ v ∈ Finset.range I.numNodes, 0 ≤ B v :=
        fun v hv => hB.nonneg (Finset.mem_range.mp hv)
      have hsum_eq : ∑ v ∈ Finset.range I.numNodes, B v = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
      intro v hv
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq v (Finset.mem_range.mpr hv)
    have hcashEq : ∀ v < I.numNodes, ∀ t,
        I.cashWithBailout B σ v t = I.cashWithBailout (fun _ => 0) σ v t := by
      intro v hv t
      simp [IDMInstance.cashWithBailout, hB0 v hv]
    refine ⟨hI, σ, ⟨⟨hperf.1.1, ?_, hperf.1.2.2.1, hperf.1.2.2.2.1, ?_⟩, hperf.2⟩⟩
    · intro v hv t ht
      rw [← hcashEq v hv t]
      exact hperf.1.2.1 v hv t ht
    · intro v hv t ⟨ht1, htT, e, hed, hov, hcas⟩
      apply hperf.1.2.2.2.2 v hv t
      refine ⟨ht1, htT, e, hed, hov, ?_⟩
      cases variant with
      | AoN => rwa [hcashEq v hv t]
      | PP => rwa [hcashEq v hv t]
      | FP => rwa [hcashEq v hv t]

/-! ### Non-Vacuity Witnesses from Section 2 -/

/-- The 3-node illustrative example from Figure 2 (`tcs_idm.tex:265-278`):
`u(1) --1@[1,2]--> v(0) --1@1--> w(0)`. -/
@[expose] def fig2Instance : IDMInstance :=
  ⟨3, [⟨0, 1, 1, 1, 2⟩, ⟨1, 2, 1, 1, 1⟩], [1, 0, 0]⟩

theorem fig2Instance_isWellFormed : fig2Instance.IsWellFormed := by
  decide

theorem fig2Instance_perfect_all (variant : PaymentVariant) :
    fig2Instance ∈ PerfectScheduling variant := by
  refine ⟨fig2Instance_isWellFormed, fun _ t => if t = 1 then 1 else 0, ?_⟩
  rw [IDMInstance.isPerfectSchedule_iff_bankruptcyCount_zero fig2Instance_isWellFormed]
  have hlife : fig2Instance.lifetime = 2 := by decide
  have hmv : fig2Instance.MeetsVariant variant (fun _ t => if t = 1 then 1 else 0) := by
    intro e t _ _
    cases variant with
    | AoN =>
      fin_cases e <;> by_cases h : t = 1 <;> simp [fig2Instance, h]
    | PP =>
      by_cases h : t = 1
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
    | FP =>
      by_cases h : t = 1 <;> simp [h]
  have hvalid : fig2Instance.IsValidSchedule variant (fun _ t => if t = 1 then 1 else 0) := by
    refine ⟨hmv, ?_, ?_, ?_, ?_⟩
    · intro v hv t ht
      dsimp only [fig2Instance] at hv
      rw [hlife] at ht
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      have hrat : ∀ a b : ℕ, b ≤ 1 + a → (0 : ℚ) ≤ 1 + ((a : ℚ) - (b : ℚ)) := fun a b h => by
        have hq : (b : ℚ) ≤ 1 + (a : ℚ) := by exact_mod_cast h
        linarith
      have hcash1 : ∀ u,
          fig2Instance.cashWithBailout (fun _ => 0) (fun _ s => if s = 1 then 1 else 0) u 1 =
            (fig2Instance.initAsset u : ℚ) +
              ((#(Finset.univ.filter fun e : Fin fig2Instance.debts.length =>
                  fig2Instance.debts[e.1].creditor = u) : ℕ) : ℚ) -
              ((#(Finset.univ.filter fun e : Fin fig2Instance.debts.length =>
                  fig2Instance.debts[e.1].debtor = u) : ℕ) : ℚ) := by
        intro u
        simp [IDMInstance.cashWithBailout, IDMInstance.incoming, IDMInstance.outgoing,
          add_sub_assoc]
      have hcash2 : ∀ u,
          fig2Instance.cashWithBailout (fun _ => 0) (fun _ s => if s = 1 then 1 else 0) u 2 =
            fig2Instance.cashWithBailout (fun _ => 0) (fun _ s => if s = 1 then 1 else 0) u 1 := by
        intro u
        simp [IDMInstance.cashWithBailout, IDMInstance.incoming, IDMInstance.outgoing, hIcc2]
      interval_cases t
      · simp [IDMInstance.cashWithBailout, IDMInstance.incoming, IDMInstance.outgoing]
      · rw [hcash1]
        interval_cases v
        · rw [show fig2Instance.initAsset 0 = 1 from rfl, add_sub_assoc]
          exact hrat _ _ (by decide)
        · rw [show fig2Instance.initAsset 1 = 0 from rfl, Nat.cast_zero, zero_add, sub_nonneg]
          exact_mod_cast (by decide :
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].debtor = 1) ≤
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].creditor = 1))
        · rw [show fig2Instance.initAsset 2 = 0 from rfl, Nat.cast_zero, zero_add, sub_nonneg]
          exact_mod_cast (by decide :
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].debtor = 2) ≤
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].creditor = 2))
      · rw [hcash2, hcash1]
        interval_cases v
        · rw [show fig2Instance.initAsset 0 = 1 from rfl, add_sub_assoc]
          exact hrat _ _ (by decide)
        · rw [show fig2Instance.initAsset 1 = 0 from rfl, Nat.cast_zero, zero_add, sub_nonneg]
          exact_mod_cast (by decide :
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].debtor = 1) ≤
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].creditor = 1))
        · rw [show fig2Instance.initAsset 2 = 0 from rfl, Nat.cast_zero, zero_add, sub_nonneg]
          exact_mod_cast (by decide :
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].debtor = 2) ≤
            #(Finset.univ.filter fun e : Fin 2 => fig2Instance.debts[e.1].creditor = 2))
    · intro e
      rw [IDMInstance.totalPaid, hlife]
      fin_cases e <;> simp [IDMInstance.paidBy, fig2Instance]
    · intro e t _ hlt
      fin_cases e <;> simp [fig2Instance] at hlt <;> omega
    · intro v _ t ⟨_, htT, e, _, ⟨hdt, _, hlt⟩, _⟩
      rw [hlife] at htT
      fin_cases e <;>
        simp [fig2Instance, IDMInstance.paidBy] at hdt hlt <;>
        interval_cases t <;> norm_num at hlt
  refine ⟨hvalid, ?_⟩
  classical
  unfold IDMInstance.bankruptcyCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨t, e, _, hdt, htT, hlt⟩
  rw [hlife] at htT
  fin_cases e <;> simp [fig2Instance, IDMInstance.paidBy] at hdt hlt <;>
    interval_cases t <;> norm_num at hlt

end Papers.arxiv_2403_02198
