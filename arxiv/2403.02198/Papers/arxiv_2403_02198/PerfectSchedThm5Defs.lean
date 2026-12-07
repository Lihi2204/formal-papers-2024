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

public import Papers.arxiv_2403_02198.CanonicalAndNP
public import Papers.arxiv_2403_02198.ThreeSatThreePrep

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared List / Sum Utilities -/

theorem list_sum_range_eq_finset {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

theorem thm5_list_sum_flatMap_Q {α : Type} (l : List α) (f : α → List Debt) (g : Debt → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change ((f a ++ as.flatMap f).map g).sum =
      ((f a).map g).sum + (as.map fun x => ((f x).map g).sum).sum
    simp [List.map_append, List.sum_append, ih]

theorem fin_debts_sum_eq_list_map_sum (I : IDMInstance) (g : Debt → ℚ) :
    (∑ e : Fin I.debts.length, g I.debts[e]) = (I.debts.map g).sum := by
  rw [Fin.sum_univ_def]
  change ((List.finRange I.debts.length).map fun e : Fin I.debts.length => g I.debts[e.1]).sum =
    (I.debts.map g).sum
  conv_rhs => rw [← List.map_getElem_finRange (l := I.debts), List.map_map]
  rfl

theorem totalInitAssets_eq_sum_range (I : IDMInstance) (hI : I.IsWellFormed) :
    (I.totalInitAssets : ℚ) = ∑ v ∈ Finset.range I.numNodes, (I.initAsset v : ℚ) := by
  dsimp only [IDMInstance.totalInitAssets_eq, IDMInstance.initAsset_eq]
  have hlen := hI.1
  rw [← hlen]
  have haux : ∀ L : List ℕ, (L.sum : ℚ) = ∑ v ∈ Finset.range L.length, (L.getD v 0 : ℚ) := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.sum_cons, Nat.cast_add, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]
  exact haux I.initAssets

/-! ### Theorem 5: `PerfectScheduling` with `totalInitAssets = 1` (`AoN` & `PP`) -/

/-- Fixed no-instance for Theorem 5: well-formed with `totalInitAssets = 1` and no perfect
schedule. -/
@[expose] def thm5NoInstance : IDMInstance :=
  ⟨2, [⟨0, 1, 2, 1, 1⟩], [1, 0]⟩

theorem thm5NoInstance_wf : thm5NoInstance.IsWellFormed := by decide

theorem thm5NoInstance_totalInitAssets : thm5NoInstance.totalInitAssets = 1 := by decide

theorem thm5NoInstance_not_perfect (variant : PaymentVariant) :
    thm5NoInstance ∉ PerfectScheduling variant := by
  rintro ⟨_, σ, hperf⟩
  have hval := hperf.1
  have hfull := (IDMInstance.isPerfectScheduleWithBailout_iff.mp hperf).2 ⟨0, by decide⟩
  simp only [thm5NoInstance, IDMInstance.paidBy_eq] at hfull
  norm_num at hfull
  have hcash := hval.2.1 0 (by decide) 1 (by decide)
  change (0 : ℚ) ≤ (1 : ℚ) + 0 +
    ∑ τ ∈ Finset.Icc 1 1, (thm5NoInstance.incoming σ 0 τ - thm5NoInstance.outgoing σ 0 τ) at hcash
  rw [Finset.Icc_self, Finset.sum_singleton] at hcash
  have hin : thm5NoInstance.incoming σ 0 1 = 0 := by
    dsimp only [IDMInstance.incoming_eq]
    change (∑ e : Fin 1, if thm5NoInstance.debts[e.1].creditor = 0 then σ e.1 1 else 0) = 0
    rw [Fin.sum_univ_one]; simp [thm5NoInstance]
  have hout : thm5NoInstance.outgoing σ 0 1 = σ 0 1 := by
    dsimp only [IDMInstance.outgoing_eq]
    change (∑ e : Fin 1, if thm5NoInstance.debts[e.1].debtor = 0 then σ e.1 1 else 0) = σ 0 1
    rw [Fin.sum_univ_one]; simp [thm5NoInstance]
  rw [hin, hout] at hcash
  linarith

/-- Decidable validity check for `SourcedDigraph.IsValid`. -/
@[expose] def sourcedDigraphValidBool (G : SourcedDigraph) : Bool :=
  decide (1 ≤ G.numNodes) &&
    (G.edges.all fun e => decide (e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2))

theorem sourcedDigraphValidBool_eq_true_iff (G : SourcedDigraph) :
    sourcedDigraphValidBool G = true ↔ G.IsValid := by
  change (decide (1 ≤ G.numNodes) &&
      (G.edges.all fun e => decide (e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2))) = true ↔
    1 ≤ G.numNodes ∧ ∀ e ∈ G.edges, e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2
  simp [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- Normalized duplicate-free edge list of `G` restricted to `u, v < G.numNodes, u ≠ v`. -/
@[expose] def thm5CleanEdges (G : SourcedDigraph) : List (ℕ × ℕ) :=
  (List.range G.numNodes).flatMap fun u =>
    ((List.range G.numNodes).filter fun v =>
      decide (u ≠ v) && G.edges.any fun e => decide (e.1 = u ∧ e.2 = v)).map fun v => (u, v)

theorem mem_thm5CleanEdges_iff {G : SourcedDigraph} (hG : G.IsValid) {u v : ℕ} :
    (u, v) ∈ thm5CleanEdges G ↔ (u, v) ∈ G.edges := by
  unfold thm5CleanEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨u', _, v', ⟨_, _, ⟨e, he, he1, he2⟩⟩, rfl, rfl⟩
    have : e = (u', v') := Prod.ext he1 he2
    rwa [← this]
  · intro huv
    have hb := hG.2 (u, v) huv
    exact ⟨u, hb.1, v, ⟨hb.2.1, hb.2.2, ⟨(u, v), huv, rfl, rfl⟩⟩, rfl, rfl⟩

theorem thm5CleanEdges_nodup (G : SourcedDigraph) : (thm5CleanEdges G).Nodup := by
  unfold thm5CleanEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · exact List.nodup_range.pairwise_of_forall_ne fun u _ u' _ hne p hp1 hp2 => by
      simp only [List.mem_map, List.mem_filter] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

/-- The `at-least-once(i)` gadget debts (`tcs_idm.tex:1361-1404`) with `T = 2 * n + 1`. -/
@[expose] def thm5GadgetDebts (n i : ℕ) : List Debt :=
  let L := 3 * i
  let C := 3 * i + 1
  let R := 3 * i + 2
  ((List.range n).map fun k => ⟨L, C, 1, 2 * k + 1, 2 * k + 1⟩) ++
    List.replicate (n - 1) ⟨C, L, 1, 1, 2 * n⟩ ++
    ((List.range n).map fun k => ⟨C, R, 1, 2 * k + 2, 2 * k + 2⟩) ++
    List.replicate (n - 1) ⟨R, C, 1, 1, 2 * n⟩ ++
    [⟨R, L, 1, 2 * n + 1, 2 * n + 1⟩]

/-- Core Theorem 5 IDM instance for a valid `SourcedDigraph`. -/
@[expose] def thm5RedCore (G : SourcedDigraph) : IDMInstance :=
  let n := G.numNodes
  let T := 2 * n + 1
  let gadgetDebts := (List.range n).flatMap (thm5GadgetDebts n)
  let edgeDebts := (thm5CleanEdges G).flatMap fun e =>
    [⟨3 * e.1 + 2, 3 * e.2, 1, 1, T⟩, ⟨3 * e.2, 3 * e.1 + 2, 1, T, T⟩]
  ⟨3 * n, gadgetDebts ++ edgeDebts, 1 :: List.replicate (3 * n - 1) 0⟩

/-- Total polynomial-time reduction for Theorem 5. -/
@[expose] def thm5Red (G : SourcedDigraph) : IDMInstance :=
  if sourcedDigraphValidBool G then thm5RedCore G else thm5NoInstance

theorem sourcedDigraphValidBool_eq (G : SourcedDigraph) :
    sourcedDigraphValidBool G = (decide (1 ≤ G.numNodes) &&
      (G.edges.all fun e => decide (e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2))) := rfl

theorem thm5CleanEdges_eq (G : SourcedDigraph) :
    thm5CleanEdges G =
      (List.range G.numNodes).flatMap fun u =>
        ((List.range G.numNodes).filter fun v =>
          decide (u ≠ v) && G.edges.any fun e => decide (e.1 = u ∧ e.2 = v)).map fun v => (u, v) :=
  rfl

theorem thm5GadgetDebts_eq (n i : ℕ) :
    thm5GadgetDebts n i =
      let L := 3 * i; let C := 3 * i + 1; let R := 3 * i + 2
      ((List.range n).map fun k => ⟨L, C, 1, 2 * k + 1, 2 * k + 1⟩) ++
        List.replicate (n - 1) ⟨C, L, 1, 1, 2 * n⟩ ++
        ((List.range n).map fun k => ⟨C, R, 1, 2 * k + 2, 2 * k + 2⟩) ++
        List.replicate (n - 1) ⟨R, C, 1, 1, 2 * n⟩ ++
        [⟨R, L, 1, 2 * n + 1, 2 * n + 1⟩] := rfl

theorem thm5RedCore_eq (G : SourcedDigraph) :
    thm5RedCore G =
      let n := G.numNodes; let T := 2 * n + 1
      ⟨3 * n,
        ((List.range n).flatMap (thm5GadgetDebts n)) ++
        ((thm5CleanEdges G).flatMap fun e =>
          [⟨3 * e.1 + 2, 3 * e.2, 1, 1, T⟩, ⟨3 * e.2, 3 * e.1 + 2, 1, T, T⟩]),
        1 :: List.replicate (3 * n - 1) 0⟩ := rfl

theorem thm5Red_eq (G : SourcedDigraph) :
    thm5Red G = if sourcedDigraphValidBool G then thm5RedCore G else thm5NoInstance := rfl

theorem thm5RedCore_wf {G : SourcedDigraph} (hG : G.IsValid) :
    (thm5RedCore G).IsWellFormed := by
  have hn : 1 ≤ G.numNodes := hG.1
  refine ⟨by simp [thm5RedCore]; omega, fun d hd => ?_⟩
  simp only [thm5RedCore, List.mem_append, List.mem_flatMap, List.mem_range] at hd
  rcases hd with ⟨i, hi, hgi⟩ | ⟨e, he, hed⟩
  · simp only [thm5GadgetDebts, List.mem_append, List.mem_map, List.mem_range,
      List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hgi
    rcases hgi with (((⟨k, _, rfl⟩ | ⟨_, rfl⟩) | ⟨k, _, rfl⟩) | ⟨_, rfl⟩) | rfl <;>
      dsimp only [thm5RedCore] <;> omega
  · have hb := hG.2 e ((mem_thm5CleanEdges_iff hG).mp he)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;> dsimp only [thm5RedCore] <;> omega

theorem thm5RedCore_unit {G : SourcedDigraph} :
    ∀ d ∈ (thm5RedCore G).debts, d.amount = 1 := by
  intro d hd
  simp only [thm5RedCore, List.mem_append, List.mem_flatMap, List.mem_range] at hd
  rcases hd with ⟨_, _, hgi⟩ | ⟨_, _, hed⟩
  · simp only [thm5GadgetDebts, List.mem_append, List.mem_map, List.mem_range,
      List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hgi
    rcases hgi with (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;> rfl

theorem thm5RedCore_totalInitAssets {G : SourcedDigraph} :
    (thm5RedCore G).totalInitAssets = 1 := by
  simp [thm5RedCore, IDMInstance.totalInitAssets_eq]

theorem thm5RedCore_lifetime {G : SourcedDigraph} (hG : G.IsValid) :
    (thm5RedCore G).lifetime = 2 * G.numNodes + 1 := by
  have hn : 1 ≤ G.numNodes := hG.1
  apply le_antisymm
  · apply IDMInstance.lifetime_le_of_forall
    intro d hd
    simp only [thm5RedCore, List.mem_append, List.mem_flatMap, List.mem_range] at hd
    rcases hd with ⟨i, hi, hgi⟩ | ⟨e, he, hed⟩
    · simp only [thm5GadgetDebts, List.mem_append, List.mem_map, List.mem_range,
        List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hgi
      rcases hgi with (((⟨k, hk, rfl⟩ | ⟨_, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨_, rfl⟩) | rfl <;>
        dsimp only <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl <;> dsimp only <;> omega
  · have hmem : (⟨2, 0, 1, 2 * G.numNodes + 1, 2 * G.numNodes + 1⟩ : Debt) ∈
        (thm5RedCore G).debts := by
      simp only [thm5RedCore, List.mem_append, List.mem_flatMap, List.mem_range]
      left; refine ⟨0, by omega, ?_⟩
      simp [thm5GadgetDebts]
    exact (thm5RedCore G).le_lifetime_of_mem hmem

/-- Helper: cumulative payment flow from `u` to `v` up to time `t`. -/
private def cumEdgeFlow (I : IDMInstance) (σ : Schedule) (u v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length,
    if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0

private lemma cumEdgeFlow_zero (I : IDMInstance) (σ : Schedule) (u v : ℕ) :
    cumEdgeFlow I σ u v 0 = 0 := by
  simp [cumEdgeFlow, IDMInstance.paidBy_zero]

private lemma cumEdgeFlow_succ (I : IDMInstance) (σ : Schedule) (u v t : ℕ) :
    cumEdgeFlow I σ u v (t + 1) - cumEdgeFlow I σ u v t =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then σ e.1 (t + 1) else 0 := by
  unfold cumEdgeFlow
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> simp [IDMInstance.paidBy_succ]

private lemma cumEdgeFlow_mono {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (u v : ℕ) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2T : t₂ ≤ I.lifetime) :
    cumEdgeFlow I σ u v t₁ ≤ cumEdgeFlow I σ u v t₂ := by
  unfold cumEdgeFlow
  apply Finset.sum_le_sum; intro e _
  split_ifs
  · exact IDMInstance.paidBy_mono hval.1 e h12 h2T
  · exact le_rfl

private lemma cash_eq_init_add_cumEdgeFlow (I : IDMInstance) (hI : I.IsWellFormed)
    (σ : Schedule) (v t : ℕ) :
    I.cash σ v t = (I.initAsset v : ℚ) +
      (∑ u ∈ Finset.range I.numNodes, cumEdgeFlow I σ u v t) -
      (∑ w ∈ Finset.range I.numNodes, cumEdgeFlow I σ v w t) := by
  dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
    IDMInstance.outgoing_eq, IDMInstance.paidBy_eq, cumEdgeFlow]
  rw [add_zero, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 t),
    Finset.sum_comm (s := Finset.range I.numNodes), Finset.sum_comm (s := Finset.range I.numNodes)]
  have hin : ∀ e : Fin I.debts.length,
      (∑ τ ∈ Finset.Icc 1 t, if I.debts[e].creditor = v then σ e.1 τ else 0) =
      ∑ u ∈ Finset.range I.numNodes,
        if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ
        else 0 := by
    intro e
    have hdb : I.debts[e].debtor < I.numNodes := (hI.2 _ (List.getElem_mem e.2)).1
    by_cases hcr : I.debts[e].creditor = v
    · simp only [hcr, ↓reduceIte, and_true]
      symm; rw [Finset.sum_eq_single I.debts[e].debtor]
      · simp
      · intro u _ hne; simp only [Fin.getElem_fin] at hne; simp [hne.symm]
      · intro hnm; exact absurd (Finset.mem_range.mpr hdb) hnm
    · simp only [hcr, ↓reduceIte, and_false, Finset.sum_const_zero]
  have hout : ∀ e : Fin I.debts.length,
      (∑ τ ∈ Finset.Icc 1 t, if I.debts[e].debtor = v then σ e.1 τ else 0) =
      ∑ w ∈ Finset.range I.numNodes,
        if I.debts[e].debtor = v ∧ I.debts[e].creditor = w then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ
        else 0 := by
    intro e
    have hcr : I.debts[e].creditor < I.numNodes := (hI.2 _ (List.getElem_mem e.2)).2.1
    by_cases hdb : I.debts[e].debtor = v
    · simp only [hdb, ↓reduceIte, true_and]
      symm; rw [Finset.sum_eq_single I.debts[e].creditor]
      · simp
      · intro w _ hne; simp only [Fin.getElem_fin] at hne; simp [hne.symm]
      · intro hnm; exact absurd (Finset.mem_range.mpr hcr) hnm
    · simp only [hdb, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun e _ => hin e, Finset.sum_congr rfl fun e _ => hout e]
  ring

/-- Soundness of Theorem 5 (Claim 1, `tcs_idm.tex:1414-1422`) via exact linear flow conservation. -/
theorem thm5RedCore_sound {G : SourcedDigraph} (hG : G.IsValid)
    (hperf : thm5RedCore G ∈ PerfectScheduling .PP) : G ∈ SourcedDirHamPath := by
  rcases hperf with ⟨hwf, σ, hperf⟩
  set I := thm5RedCore G
  set n := G.numNodes
  have hn : 1 ≤ n := hG.1
  have hlife : I.lifetime = 2 * n + 1 := thm5RedCore_lifetime hG
  have hval : I.IsValidSchedule .PP σ := hperf.1
  have hfull : ∀ e : Fin I.debts.length,
      IDMInstance.paidBy σ e.1 I.debts[e].deadline = (I.debts[e].amount : ℚ) :=
    (IDMInstance.isPerfectScheduleWithBailout_iff.mp hperf).2
  -- Classify all debts of `I`:
  have hdebt_mem : ∀ d ∈ I.debts,
      (∃ i < n, ∃ k < n, d = ⟨3 * i, 3 * i + 1, 1, 2 * k + 1, 2 * k + 1⟩) ∨
      (∃ i < n, d = ⟨3 * i + 1, 3 * i, 1, 1, 2 * n⟩) ∨
      (∃ i < n, ∃ k < n, d = ⟨3 * i + 1, 3 * i + 2, 1, 2 * k + 2, 2 * k + 2⟩) ∨
      (∃ i < n, d = ⟨3 * i + 2, 3 * i + 1, 1, 1, 2 * n⟩) ∨
      (∃ i < n, d = ⟨3 * i + 2, 3 * i, 1, 2 * n + 1, 2 * n + 1⟩) ∨
      (∃ u v, (u, v) ∈ G.edges ∧ d = ⟨3 * u + 2, 3 * v, 1, 1, 2 * n + 1⟩) ∨
      (∃ u v, (u, v) ∈ G.edges ∧ d = ⟨3 * v, 3 * u + 2, 1, 2 * n + 1, 2 * n + 1⟩) := by
    intro d hd
    simp only [I, thm5RedCore, List.mem_append, List.mem_flatMap, List.mem_range] at hd
    rcases hd with ⟨i, hi, hgi⟩ | ⟨e, he, hed⟩
    · simp only [thm5GadgetDebts, List.mem_append, List.mem_map, List.mem_range,
        List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hgi
      rcases hgi with (((⟨k, hk, rfl⟩ | ⟨_, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨_, rfl⟩) | rfl
      · exact Or.inl ⟨i, hi, k, hk, rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k, hk, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
    · have heG : (e.1, e.2) ∈ G.edges := (mem_thm5CleanEdges_iff hG).mp he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1, e.2, heG, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1, e.2, heG, rfl⟩)))))
  -- Every payment `σ e t` is a non-negative integer, hence every `cash v t` is an integer!
  have hcash_int : ∀ v < 3 * n, ∀ t ≤ 2 * n + 1, ∃ z : ℕ, I.cash σ v t = (z : ℚ) := by
    intro v hv t ht
    have hnn : 0 ≤ I.cash σ v t := hval.2.1 v hv t (by omega)
    have hint : ∃ z : ℤ, I.cash σ v t = (z : ℚ) := by
      have hin : ∀ τ ∈ Finset.Icc 1 t, ∃ z : ℤ, I.incoming σ v τ = (z : ℚ) := by
        intro τ hτ
        simp only [Finset.mem_Icc] at hτ
        have hall : ∀ e : Fin I.debts.length,
            ∃ z : ℤ, (if I.debts[e].creditor = v then σ e.1 τ else 0) = (z : ℚ) := by
          intro e; split_ifs
          · rcases hval.1 e τ hτ.1 (by omega) with ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
          · exact ⟨0, by simp⟩
        choose f hf using hall
        refine ⟨∑ e, f e, ?_⟩
        rw [IDMInstance.incoming_eq, Int.cast_sum]
        exact Finset.sum_congr rfl fun e _ => hf e
      have hout : ∀ τ ∈ Finset.Icc 1 t, ∃ z : ℤ, I.outgoing σ v τ = (z : ℚ) := by
        intro τ hτ
        simp only [Finset.mem_Icc] at hτ
        have hall : ∀ e : Fin I.debts.length,
            ∃ z : ℤ, (if I.debts[e].debtor = v then σ e.1 τ else 0) = (z : ℚ) := by
          intro e; split_ifs
          · rcases hval.1 e τ hτ.1 (by omega) with ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
          · exact ⟨0, by simp⟩
        choose f hf using hall
        refine ⟨∑ e, f e, ?_⟩
        rw [IDMInstance.outgoing_eq, Int.cast_sum]
        exact Finset.sum_congr rfl fun e _ => hf e
      choose fi hfi using fun τ : {x // x ∈ Finset.Icc 1 t} => hin τ.1 τ.2
      choose fo hfo using fun τ : {x // x ∈ Finset.Icc 1 t} => hout τ.1 τ.2
      refine ⟨(I.initAsset v : ℤ) + ∑ τ ∈ (Finset.Icc 1 t).attach, (fi τ - fo τ), ?_⟩
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
      rw [add_zero, Int.cast_add, Int.cast_natCast, Int.cast_sum]
      congr 1; rw [← Finset.sum_attach (Finset.Icc 1 t)]
      exact Finset.sum_congr rfl fun τ _ => by rw [Int.cast_sub, hfi τ, hfo τ]
    rcases hint with ⟨z, hz⟩
    have hz0 : (0 : ℤ) ≤ z := by
      have : (0 : ℚ) ≤ (z : ℚ) := by linarith
      exact_mod_cast this
    exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
  -- Global cash sum equals 1 at every time `t`:
  have hsum_cash : ∀ t, ∑ v ∈ Finset.range (3 * n), I.cash σ v t = 1 := by
    intro t
    have h1 := I.sum_cashWithBailout_eq hwf (fun _ => 0) σ t
    simp only [add_zero] at h1
    have hnum : I.numNodes = 3 * n := rfl
    rw [← hnum]
    change ∑ v ∈ Finset.range I.numNodes, I.cashWithBailout (fun _ => 0) σ v t = 1
    rw [h1, ← totalInitAssets_eq_sum_range I hwf, thm5RedCore_totalInitAssets]; norm_num
  -- Zero flow on pairs with no active debt up to `2 * n`:
  have hzero_pair : ∀ u v t, t ≤ 2 * n →
      (∀ d ∈ I.debts, d.debtor = u → d.creditor = v → 2 * n + 1 ≤ d.start) →
      cumEdgeFlow I σ u v t = 0 := by
    intro u v t ht hno
    unfold cumEdgeFlow
    apply Finset.sum_eq_zero; intro e _
    split_ifs with huv
    · dsimp only [IDMInstance.paidBy_eq]
      apply Finset.sum_eq_zero; intro τ hτ
      simp only [Finset.mem_Icc] at hτ
      have hst := hno I.debts[e] (List.getElem_mem e.2) huv.1 huv.2
      exact hval.2.2.2.1 e τ hτ.1 (by omega)
    · rfl
  -- Define `a i t` and `b i t` for `i < n`, `t ≤ 2 * n`:
  let a : ℕ → ℕ → ℚ := fun i t => cumEdgeFlow I σ (3 * i) (3 * i + 1) t -
    cumEdgeFlow I σ (3 * i + 1) (3 * i) t
  let b : ℕ → ℕ → ℚ := fun i t => cumEdgeFlow I σ (3 * i + 1) (3 * i + 2) t -
    cumEdgeFlow I σ (3 * i + 2) (3 * i + 1) t
  -- Exact cash equations for `C_i`, `R_i`, `L_i` for `t ≤ 2 * n`:
  have hcash_C : ∀ i < n, ∀ t ≤ 2 * n, I.cash σ (3 * i + 1) t = a i t - b i t := by
    intro i hi t ht
    rw [cash_eq_init_add_cumEdgeFlow I hwf σ (3 * i + 1) t]
    have hinit : I.initAsset (3 * i + 1) = 0 := by
      simp [I, thm5RedCore, IDMInstance.initAsset_eq]
    have hnum : I.numNodes = 3 * n := rfl
    rw [hinit, Nat.cast_zero, zero_add, hnum]
    have hin_eq : (∑ u ∈ Finset.range (3 * n), cumEdgeFlow I σ u (3 * i + 1) t) =
        cumEdgeFlow I σ (3 * i) (3 * i + 1) t + cumEdgeFlow I σ (3 * i + 2) (3 * i + 1) t := by
      rw [← Finset.sum_subset (s₁ := {3 * i, 3 * i + 2})
        (by intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            rcases hx with rfl | rfl <;> omega)]
      · rw [Finset.sum_pair (by omega)]
      · intro u _ hnu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnu
        apply hzero_pair u (3 * i + 1) t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr <;> omega
    have hout_eq : (∑ w ∈ Finset.range (3 * n), cumEdgeFlow I σ (3 * i + 1) w t) =
        cumEdgeFlow I σ (3 * i + 1) (3 * i) t + cumEdgeFlow I σ (3 * i + 1) (3 * i + 2) t := by
      rw [← Finset.sum_subset (s₁ := {3 * i, 3 * i + 2})
        (by intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            rcases hx with rfl | rfl <;> omega)]
      · rw [Finset.sum_pair (by omega)]
      · intro w _ hnw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnw
        apply hzero_pair (3 * i + 1) w t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr <;> omega
    rw [hin_eq, hout_eq]; dsimp only [a, b]; ring
  have hcash_R : ∀ i < n, ∀ t ≤ 2 * n, I.cash σ (3 * i + 2) t =
      b i t - ∑ j ∈ Finset.range n, cumEdgeFlow I σ (3 * i + 2) (3 * j) t := by
    intro i hi t ht
    rw [cash_eq_init_add_cumEdgeFlow I hwf σ (3 * i + 2) t]
    have hinit : I.initAsset (3 * i + 2) = 0 := by
      simp [I, thm5RedCore, IDMInstance.initAsset_eq]
    have hnum : I.numNodes = 3 * n := rfl
    rw [hinit, Nat.cast_zero, zero_add, hnum]
    have hin_eq : (∑ u ∈ Finset.range (3 * n), cumEdgeFlow I σ u (3 * i + 2) t) =
        cumEdgeFlow I σ (3 * i + 1) (3 * i + 2) t := by
      rw [Finset.sum_eq_single (3 * i + 1)]
      · intro u _ hne
        apply hzero_pair u (3 * i + 2) t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    have hout_eq : (∑ w ∈ Finset.range (3 * n), cumEdgeFlow I σ (3 * i + 2) w t) =
        cumEdgeFlow I σ (3 * i + 2) (3 * i + 1) t +
          ∑ j ∈ Finset.range n, cumEdgeFlow I σ (3 * i + 2) (3 * j) t := by
      let S0 : Finset ℕ := (Finset.range n).image (fun j => 3 * j)
      have hsub : insert (3 * i + 1) S0 ⊆ Finset.range (3 * n) := by
        intro x hx; simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with rfl | ⟨j, hj, rfl⟩ <;> omega
      rw [← Finset.sum_subset hsub]
      · have hnm : 3 * i + 1 ∉ S0 := by
          simp only [S0, Finset.mem_image, Finset.mem_range]; rintro ⟨j, _, hj⟩; omega
        rw [Finset.sum_insert hnm, Finset.sum_image (fun x _ y _ hxy => by omega)]
      · intro w _ hnw
        simp only [Finset.mem_insert, S0, Finset.mem_image, Finset.mem_range, not_or] at hnw
        apply hzero_pair (3 * i + 2) w t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', heG, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢
        · omega
        · omega
        · omega
        · omega
        · omega
        · exfalso; exact hnw.2 ⟨v', (hG.2 _ heG).2.1, hcr⟩
        · omega
    rw [hin_eq, hout_eq]; dsimp only [b]; ring
  have hcash_L : ∀ i < n, ∀ t ≤ 2 * n, I.cash σ (3 * i) t =
      (if i = 0 then (1 : ℚ) else 0) +
        (∑ j ∈ Finset.range n, cumEdgeFlow I σ (3 * j + 2) (3 * i) t) - a i t := by
    intro i hi t ht
    rw [cash_eq_init_add_cumEdgeFlow I hwf σ (3 * i) t]
    have hinit : (I.initAsset (3 * i) : ℚ) = if i = 0 then 1 else 0 := by
      cases i with
      | zero => simp [I, thm5RedCore, IDMInstance.initAsset_eq]
      | succ k =>
        have : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
        rw [this]; simp [I, thm5RedCore, IDMInstance.initAsset_eq]
    have hnum : I.numNodes = 3 * n := rfl
    rw [hinit, hnum]
    have hin_eq : (∑ u ∈ Finset.range (3 * n), cumEdgeFlow I σ u (3 * i) t) =
        cumEdgeFlow I σ (3 * i + 1) (3 * i) t +
          ∑ j ∈ Finset.range n, cumEdgeFlow I σ (3 * j + 2) (3 * i) t := by
      let S2 : Finset ℕ := (Finset.range n).image (fun j => 3 * j + 2)
      have hsub : insert (3 * i + 1) S2 ⊆ Finset.range (3 * n) := by
        intro x hx; simp only [Finset.mem_insert, S2, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with rfl | ⟨j, hj, rfl⟩ <;> omega
      rw [← Finset.sum_subset hsub]
      · have hnm : 3 * i + 1 ∉ S2 := by
          simp only [S2, Finset.mem_image, Finset.mem_range]; rintro ⟨j, _, hj⟩; omega
        rw [Finset.sum_insert hnm, Finset.sum_image (fun x _ y _ hxy => by omega)]
      · intro u _ hnu
        simp only [Finset.mem_insert, S2, Finset.mem_image, Finset.mem_range, not_or] at hnu
        apply hzero_pair u (3 * i) t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', heG, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢
        · omega
        · omega
        · omega
        · omega
        · omega
        · exfalso; exact hnu.2 ⟨u', (hG.2 _ heG).1, hdb⟩
        · omega
    have hout_eq : (∑ w ∈ Finset.range (3 * n), cumEdgeFlow I σ (3 * i) w t) =
        cumEdgeFlow I σ (3 * i) (3 * i + 1) t := by
      rw [Finset.sum_eq_single (3 * i + 1)]
      · intro w _ hne
        apply hzero_pair (3 * i) w t ht; intro d hd hdb hcr
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    rw [hin_eq, hout_eq]; dsimp only [a]; ring
  -- Values at `t = 2 * n`: `a i (2 * n) = 1` and `b i (2 * n) = 1`:
  have hcum_full : ∀ u v, (∀ d ∈ I.debts, d.debtor = u → d.creditor = v → d.deadline ≤ 2 * n) →
      cumEdgeFlow I σ u v (2 * n) =
        (I.debts.map fun d => if d.debtor = u ∧ d.creditor = v then (d.amount : ℚ) else 0).sum := by
    intro u v hdl
    rw [← fin_debts_sum_eq_list_map_sum]
    unfold cumEdgeFlow
    apply Finset.sum_congr rfl; intro e _
    split_ifs with huv
    · have hd := hdl _ (List.getElem_mem e.2) huv.1 huv.2
      have hge := IDMInstance.paidBy_mono hval.1 e hd (by omega)
      have hle := (IDMInstance.paidBy_mono hval.1 e (by omega : 2 * n ≤ I.lifetime) le_rfl).trans
        (hval.2.2.1 e)
      have hfe := hfull e
      simp only [Fin.getElem_fin] at hfe hle ⊢
      rw [hfe] at hge; linarith
    · rfl
  have hcount_gadget : ∀ i < n,
      (I.debts.map fun d =>
        if d.debtor = 3 * i ∧ d.creditor = 3 * i + 1 then (d.amount : ℚ) else 0).sum = (n : ℚ) ∧
      (I.debts.map fun d =>
        if d.debtor = 3 * i + 1 ∧ d.creditor = 3 * i then (d.amount : ℚ) else 0).sum =
          ((n - 1 : ℕ) : ℚ) ∧
      (I.debts.map fun d =>
        if d.debtor = 3 * i + 1 ∧ d.creditor = 3 * i + 2 then (d.amount : ℚ) else 0).sum = (n : ℚ) ∧
      (I.debts.map fun d =>
        if d.debtor = 3 * i + 2 ∧ d.creditor = 3 * i + 1 then (d.amount : ℚ) else 0).sum =
          ((n - 1 : ℕ) : ℚ) := by
    intro i hi
    have hcalc : ∀ u v : ℕ, (u = 3 * i ∧ v = 3 * i + 1) ∨ (u = 3 * i + 1 ∧ v = 3 * i) ∨
        (u = 3 * i + 1 ∧ v = 3 * i + 2) ∨ (u = 3 * i + 2 ∧ v = 3 * i + 1) →
        (I.debts.map fun d => if d.debtor = u ∧ d.creditor = v then (d.amount : ℚ) else 0).sum =
        ((thm5GadgetDebts n i).map fun d =>
          if d.debtor = u ∧ d.creditor = v then (d.amount : ℚ) else 0).sum := by
      intro u v huv
      simp only [I, thm5RedCore, List.map_append, List.sum_append, thm5_list_sum_flatMap_Q]
      have hedge0 : ((thm5CleanEdges G).map fun e =>
          (([⟨3 * e.1 + 2, 3 * e.2, 1, 1, 2 * n + 1⟩,
             ⟨3 * e.2, 3 * e.1 + 2, 1, 2 * n + 1, 2 * n + 1⟩] : List Debt).map fun d =>
            if d.debtor = u ∧ d.creditor = v then (d.amount : ℚ) else 0).sum).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 : ¬ (3 * e.1 + 2 = u ∧ 3 * e.2 = v) := by rcases huv with h | h | h | h <;> omega
        have h2 : ¬ (3 * e.2 = u ∧ 3 * e.1 + 2 = v) := by rcases huv with h | h | h | h <;> omega
        simp [h1, h2]
      rw [hedge0, add_zero, list_sum_range_eq_finset, Finset.sum_eq_single i]
      · intro j _ hne
        apply List.sum_eq_zero; intro x hx
        rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
        simp only [thm5GadgetDebts, List.mem_append, List.mem_map, List.mem_range,
          List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) | rfl <;>
          (split_ifs with hc
           · dsimp only at hc; rcases huv with h | h | h | h <;> omega
           · rfl)
      · intro hnm; exact absurd (Finset.mem_range.mpr hi) hnm
    have hrep : ∀ (k : ℕ) (x : ℚ), ((List.replicate k x).sum) = (k : ℚ) * x := fun k x => by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcalc _ _ (Or.inl ⟨rfl, rfl⟩)]
      simp only [thm5GadgetDebts, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_replicate, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.cast_one, add_zero, hrep]
      simp
    · rw [hcalc _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))]
      simp only [thm5GadgetDebts, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_replicate, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.cast_one, add_zero, hrep]
      simp
    · rw [hcalc _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
      simp only [thm5GadgetDebts, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_replicate, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.cast_one, add_zero, hrep]
      simp
    · rw [hcalc _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
      simp only [thm5GadgetDebts, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_replicate, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.cast_one, add_zero, hrep]
      simp
  have ha_end : ∀ i < n, a i (2 * n) = 1 := by
    intro i hi
    have hc := hcount_gadget i hi
    dsimp only [a]
    rw [hcum_full (3 * i) (3 * i + 1) (fun d hd hdb hcr => by
        rcases hdebt_mem d hd with ⟨j, _, k, hk, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega),
      hcum_full (3 * i + 1) (3 * i) (fun d hd hdb hcr => by
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega),
      hc.1, hc.2.1]
    have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  have hb_end : ∀ i < n, b i (2 * n) = 1 := by
    intro i hi
    have hc := hcount_gadget i hi
    dsimp only [b]
    rw [hcum_full (3 * i + 1) (3 * i + 2) (fun d hd hdb hcr => by
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, hk, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega),
      hcum_full (3 * i + 2) (3 * i + 1) (fun d hd hdb hcr => by
        rcases hdebt_mem d hd with ⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, k, _, rfl⟩ |
          ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', _, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
          dsimp only at hdb hcr ⊢ <;> omega),
      hc.2.2.1, hc.2.2.2]
    have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    linarith
  -- Step inequalities: `b i (2k+1) ≤ b i (2k)` and `a i (2k+2) ≤ a i (2k+1)`:
  have hstep_b_odd : ∀ i < n, ∀ k < n, b i (2 * k + 1) ≤ b i (2 * k) := by
    intro i hi k hk
    dsimp only [b]
    have hcr0 : cumEdgeFlow I σ (3 * i + 1) (3 * i + 2) (2 * k + 1) -
        cumEdgeFlow I σ (3 * i + 1) (3 * i + 2) (2 * k) = 0 := by
      rw [cumEdgeFlow_succ]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with huv
      · simp only [Fin.getElem_fin] at huv
        rcases hdebt_mem _ (List.getElem_mem e.2) with ⟨j, _, m, _, hd⟩ | ⟨j, _, hd⟩ |
          ⟨j, _, m, hm, hd⟩ | ⟨j, _, hd⟩ | ⟨j, _, hd⟩ | ⟨u', v', _, hd⟩ | ⟨u', v', _, hd⟩
        all_goals rw [hd] at huv; dsimp only at huv
        any_goals omega
        · by_cases hlt : 2 * k + 1 < 2 * m + 2
          · exact hval.2.2.2.1 e (2 * k + 1) (by omega)
              (by simp only [Fin.getElem_fin]; rw [hd]; dsimp only; omega)
          · have hgt : 2 * m + 2 < 2 * k + 1 := by omega
            have hpaid := hfull e
            simp only [Fin.getElem_fin] at hpaid
            rw [hd] at hpaid; dsimp only at hpaid
            have htot := hval.2.2.1 e
            simp only [Fin.getElem_fin] at htot
            rw [hd] at htot; dsimp only at htot
            have hnn := hval.1.nonneg e (t := 2 * k + 1) (by omega) (by omega)
            have hsub : insert (2 * k + 1) (Finset.Icc 1 (2 * m + 2)) ⊆
                Finset.Icc 1 I.lifetime := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢
              rcases hx with rfl | ⟨h1, h2⟩ <;> omega
            have hle : σ e.1 (2 * k + 1) + IDMInstance.paidBy σ e.1 (2 * m + 2) ≤
                I.totalPaid σ e.1 := by
              dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
              rw [← Finset.sum_insert (by simp; omega)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
                hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
            linarith
      · rfl
    have hrc_mono := cumEdgeFlow_mono hval (3 * i + 2) (3 * i + 1)
      (show 2 * k ≤ 2 * k + 1 by omega) (by omega)
    linarith
  have hstep_a_even : ∀ i < n, ∀ k < n, a i (2 * k + 2) ≤ a i (2 * k + 1) := by
    intro i hi k hk
    dsimp only [a]
    have hlc0 : cumEdgeFlow I σ (3 * i) (3 * i + 1) (2 * k + 2) -
        cumEdgeFlow I σ (3 * i) (3 * i + 1) (2 * k + 1) = 0 := by
      rw [cumEdgeFlow_succ]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with huv
      · simp only [Fin.getElem_fin] at huv
        rcases hdebt_mem _ (List.getElem_mem e.2) with ⟨j, _, m, hm, hd⟩ | ⟨j, _, hd⟩ |
          ⟨j, _, m, _, hd⟩ | ⟨j, _, hd⟩ | ⟨j, _, hd⟩ | ⟨u', v', _, hd⟩ | ⟨u', v', _, hd⟩
        all_goals rw [hd] at huv; dsimp only at huv
        any_goals omega
        · by_cases hlt : 2 * k + 2 < 2 * m + 1
          · exact hval.2.2.2.1 e (2 * k + 2) (by omega)
              (by simp only [Fin.getElem_fin]; rw [hd]; dsimp only; omega)
          · have hgt : 2 * m + 1 < 2 * k + 2 := by omega
            have hpaid := hfull e
            simp only [Fin.getElem_fin] at hpaid
            rw [hd] at hpaid; dsimp only at hpaid
            have htot := hval.2.2.1 e
            simp only [Fin.getElem_fin] at htot
            rw [hd] at htot; dsimp only at htot
            have hnn := hval.1.nonneg e (t := 2 * k + 2) (by omega) (by omega)
            have hsub : insert (2 * k + 2) (Finset.Icc 1 (2 * m + 1)) ⊆
                Finset.Icc 1 I.lifetime := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢
              rcases hx with rfl | ⟨h1, h2⟩ <;> omega
            have hle : σ e.1 (2 * k + 2) + IDMInstance.paidBy σ e.1 (2 * m + 1) ≤
                I.totalPaid σ e.1 := by
              dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
              rw [← Finset.sum_insert (by simp; omega)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
                hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
            linarith
      · rfl
    have hcl_mono := cumEdgeFlow_mono hval (3 * i + 1) (3 * i)
      (show 2 * k + 1 ≤ 2 * k + 2 by omega) (by omega)
    linarith
  -- Aggregate sums `A t` and `B t`:
  let A : ℕ → ℚ := fun t => ∑ i ∈ Finset.range n, a i t
  let B : ℕ → ℚ := fun t => ∑ i ∈ Finset.range n, b i t
  have hAB_bounds : ∀ t ≤ 2 * n, B t ≤ A t ∧ A t ≤ B t + 1 := by
    intro t ht
    have hdiff : A t - B t = ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) t := by
      dsimp only [A, B]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => (hcash_C i (Finset.mem_range.mp hi) t ht).symm
    have hnn : 0 ≤ ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) t :=
      Finset.sum_nonneg fun i hi =>
        hval.2.1 (3 * i + 1)
          (by have hi' := Finset.mem_range.mp hi; simp only [I, thm5RedCore]; omega) t (by omega)
    have hle1 : ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) t ≤ 1 := by
      rw [← hsum_cash t]
      let S1 : Finset ℕ := (Finset.range n).image (fun i => 3 * i + 1)
      have hsub : S1 ⊆ Finset.range (3 * n) := by
        intro x hx; simp only [S1, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with ⟨i, hi, rfl⟩; omega
      calc ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) t
          = ∑ x ∈ S1, I.cash σ x t :=
            (Finset.sum_image (f := fun x => I.cash σ x t) fun x _ y _ hxy => by omega).symm
        _ ≤ ∑ x ∈ Finset.range (3 * n), I.cash σ x t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
              hval.2.1 x (by dsimp only [I, thm5RedCore]; exact Finset.mem_range.mp hx) t (by omega)
    constructor <;> linarith
  have hB_le : ∀ k ≤ n, B (2 * k) ≤ (k : ℚ) := by
    intro k hk
    induction k with
    | zero => simp [B, b, cumEdgeFlow_zero]
    | succ m ih =>
      have hm := ih (by omega)
      have h1 : B (2 * m + 1) ≤ B (2 * m) :=
        Finset.sum_le_sum fun i hi => hstep_b_odd i (Finset.mem_range.mp hi) m (by omega)
      have h2 : A (2 * m + 1) ≤ B (2 * m + 1) + 1 := (hAB_bounds (2 * m + 1) (by omega)).2
      have h3 : A (2 * m + 2) ≤ A (2 * m + 1) :=
        Finset.sum_le_sum fun i hi => hstep_a_even i (Finset.mem_range.mp hi) m (by omega)
      have h4 : B (2 * m + 2) ≤ A (2 * m + 2) := (hAB_bounds (2 * m + 2) (by omega)).1
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]; linarith
  have hB_end : B (2 * n) = (n : ℚ) := by
    dsimp only [B]; rw [Finset.sum_congr rfl fun i hi => hb_end i (Finset.mem_range.mp hi)]; simp
  have hB_eq : ∀ k ≤ n, B (2 * k) = (k : ℚ) := by
    intro k hk
    -- Backward induction from `n` down to `k` via `B (2*(m+1)) ≤ B (2*m) + 1`:
    have hstep_up : ∀ m < n, B (2 * (m + 1)) ≤ B (2 * m) + 1 := fun m hm => by
      have h1 : B (2 * m + 1) ≤ B (2 * m) :=
        Finset.sum_le_sum fun i hi => hstep_b_odd i (Finset.mem_range.mp hi) m hm
      have h2 := (hAB_bounds (2 * m + 1) (by omega)).2
      have h3 : A (2 * m + 2) ≤ A (2 * m + 1) :=
        Finset.sum_le_sum fun i hi => hstep_a_even i (Finset.mem_range.mp hi) m hm
      have h4 := (hAB_bounds (2 * m + 2) (by omega)).1
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; linarith
    have hge : ∀ d ≤ n, B (2 * (n - d)) ≥ ((n - d : ℕ) : ℚ) := by
      intro d hd; induction d with
      | zero => simp [hB_end]
      | succ j ih =>
        have hstep := hstep_up (n - (j + 1)) (by omega)
        have hprev := ih (by omega)
        rw [show n - (j + 1) + 1 = n - j by omega] at hstep
        have hcast : ((n - j : ℕ) : ℚ) = ((n - (j + 1) : ℕ) : ℚ) + 1 := by
          exact_mod_cast (show n - j = n - (j + 1) + 1 by omega)
        linarith
    have h1 := hB_le k hk
    have h2 := hge (n - k) (by omega)
    rw [show n - (n - k) = k by omega] at h2
    linarith
  -- Equality holds at EVERY intermediate step for every `k < n`!
  have hstep_eq : ∀ k < n,
      B (2 * k + 1) = (k : ℚ) ∧ A (2 * k + 1) = (k : ℚ) + 1 ∧
      A (2 * k + 2) = (k : ℚ) + 1 ∧ B (2 * k + 2) = (k : ℚ) + 1 := by
    intro k hk
    have hBk := hB_eq k (by omega)
    have hBk1 : B (2 * k + 2) = (k : ℚ) + 1 := by
      have := hB_eq (k + 1) (by omega)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.cast_add, Nat.cast_one] at this; exact this
    have h1 : B (2 * k + 1) ≤ B (2 * k) :=
      Finset.sum_le_sum fun i hi => hstep_b_odd i (Finset.mem_range.mp hi) k hk
    have h2 := (hAB_bounds (2 * k + 1) (by omega)).2
    have h3 : A (2 * k + 2) ≤ A (2 * k + 1) :=
      Finset.sum_le_sum fun i hi => hstep_a_even i (Finset.mem_range.mp hi) k hk
    have h4 := (hAB_bounds (2 * k + 2) (by omega)).1
    exact ⟨by linarith, by linarith, by linarith, hBk1⟩
  -- Pointwise step equalities:
  have hb_odd_eq : ∀ i < n, ∀ k < n, b i (2 * k + 1) = b i (2 * k) := by
    intro i hi k hk
    by_contra hne
    have hlt : b i (2 * k + 1) < b i (2 * k) := lt_of_le_of_ne (hstep_b_odd i hi k hk) hne
    have hstrict : B (2 * k + 1) < B (2 * k) :=
      Finset.sum_lt_sum (fun j hj => hstep_b_odd j (Finset.mem_range.mp hj) k hk)
        ⟨i, Finset.mem_range.mpr hi, hlt⟩
    linarith [(hstep_eq k hk).1, hB_eq k (by omega)]
  have ha_even_eq : ∀ i < n, ∀ k < n, a i (2 * k + 2) = a i (2 * k + 1) := by
    intro i hi k hk
    by_contra hne
    have hlt : a i (2 * k + 2) < a i (2 * k + 1) := lt_of_le_of_ne (hstep_a_even i hi k hk) hne
    have hstrict : A (2 * k + 2) < A (2 * k + 1) :=
      Finset.sum_lt_sum (fun j hj => hstep_a_even j (Finset.mem_range.mp hj) k hk)
        ⟨i, Finset.mem_range.mpr hi, hlt⟩
    linarith [(hstep_eq k hk).2.1, (hstep_eq k hk).2.2.1]
  have hab_even_eq : ∀ i < n, ∀ k < n, a i (2 * k + 2) = b i (2 * k + 2) := by
    intro i hi k hk
    have hnn : ∀ j ∈ Finset.range n, 0 ≤ a j (2 * k + 2) - b j (2 * k + 2) := fun j hj => by
      rw [← hcash_C j (Finset.mem_range.mp hj) (2 * k + 2) (by omega)]
      exact hval.2.1 (3 * j + 1)
        (by dsimp only [I, thm5RedCore]; have := Finset.mem_range.mp hj; omega)
        (2 * k + 2) (by omega)
    have hsum0 : ∑ j ∈ Finset.range n, (a j (2 * k + 2) - b j (2 * k + 2)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith [(hstep_eq k hk).2.2.1, (hstep_eq k hk).2.2.2]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_range.mpr hi)
    linarith
  -- At each odd time `2 * k + 1`, there is a unique `p k < n` with `cash (3 * p k + 1) (2*k+1) =
  -- 1`!
  have hex_p : ∀ k < n, ∃ pk < n,
      I.cash σ (3 * pk + 1) (2 * k + 1) = 1 ∧
      ∀ v < 3 * n, v ≠ 3 * pk + 1 → I.cash σ v (2 * k + 1) = 0 := by
    intro k hk
    have hsumC : ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) (2 * k + 1) = 1 := by
      rw [Finset.sum_congr rfl fun i hi => hcash_C i (Finset.mem_range.mp hi) (2 * k +
        1) (by omega),
        Finset.sum_sub_distrib]
      linarith [(hstep_eq k hk).1, (hstep_eq k hk).2.1]
    have hex1 : ∃ pk ∈ Finset.range n, 0 < I.cash σ (3 * pk + 1) (2 * k + 1) := by
      by_contra hall; push Not at hall
      have hle0 : ∑ i ∈ Finset.range n, I.cash σ (3 * i + 1) (2 * k + 1) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    rcases hex1 with ⟨pk, hpk_mem, hpk_pos⟩
    have hpk : pk < n := Finset.mem_range.mp hpk_mem
    obtain ⟨z, hz⟩ := hcash_int (3 * pk + 1) (by omega) (2 * k + 1) (by omega)
    have hz1 : 1 ≤ z := by
      have : (0 : ℚ) < (z : ℚ) := by linarith
      have : 0 < z := by exact_mod_cast this
      omega
    have hzle1 : (z : ℚ) ≤ 1 := by
      rw [← hz, ← hsum_cash (2 * k + 1)]
      exact Finset.single_le_sum (f := fun v => I.cash σ v (2 * k + 1))
        (fun v hv => hval.2.1 v (by dsimp only [I, thm5RedCore]; exact Finset.mem_range.mp hv)
          (2 * k + 1) (by omega))
        (Finset.mem_range.mpr (by omega))
    have hcash1 : I.cash σ (3 * pk + 1) (2 * k + 1) = 1 := by
      have h1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz1
      linarith
    refine ⟨pk, hpk, hcash1, fun v hv hne => ?_⟩
    have hnn : ∀ u ∈ Finset.range (3 * n), 0 ≤ I.cash σ u (2 * k + 1) := fun u hu =>
      hval.2.1 u (by dsimp only [I, thm5RedCore]; exact Finset.mem_range.mp hu)
        (2 * k + 1) (by omega)
    have htot := hsum_cash (2 * k + 1)
    have hsum_er : ∑ u ∈ (Finset.range (3 * n)).erase (3 * pk + 1), I.cash σ u (2 * k + 1) = 0 := by
      have hadd := Finset.add_sum_erase (Finset.range (3 * n)) (fun u => I.cash σ u (2 * k + 1))
        (a := 3 * pk + 1) (Finset.mem_range.mpr (by omega))
      rw [← hadd, hcash1] at htot; linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      hnn u (Finset.mem_of_mem_erase hu)).mp hsum_er v
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hv⟩)
  choose p hp_lt hp_one hp_zero using hex_p
  -- Key recursion: `b i (2*k+2) = b i (2*k) + (if i = p k hk then 1 else 0)`!
  have hb_rec : ∀ i < n, ∀ (k : ℕ) (hk : k < n),
      b i (2 * (k + 1)) = b i (2 * k) + if i = p k hk then 1 else 0 := by
    intro i hi k hk
    have h1 := hab_even_eq i hi k hk
    have h2 := ha_even_eq i hi k hk
    have h3 := hcash_C i hi (2 * k + 1) (by omega)
    have h4 := hb_odd_eq i hi k hk
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    by_cases heq : i = p k hk
    · subst heq; simp only [↓reduceIte]; have h5 := hp_one k hk; linarith
    · simp only [heq, ↓reduceIte]; have h5 :=
      hp_zero k hk (3 * i + 1) (by omega) (by omega); linarith
  -- Sum `hb_rec` over `k = 0..n-1`: every `i < n` appears ONCE in `p`!
  have hb_sum : ∀ i < n, ∀ m (hm : m ≤ n),
      b i (2 * m) = ∑ k : Fin m, if i = p k.1 (lt_of_lt_of_le k.2 hm) then (1 : ℚ) else 0 := by
    intro i hi m hm
    induction m with
    | zero => simp [b, cumEdgeFlow_zero]
    | succ r ih =>
      rw [hb_rec i hi r (by omega), ih (by omega), Fin.sum_univ_castSucc]; simp
  -- Construct the Hamiltonian path list `P : List ℕ := (List.finRange n).map fun k => p k.1 k.2`:
  let P : List ℕ := (List.finRange n).map fun k => p k.1 k.2
  have hP_count : ∀ i < n, (P.count i : ℚ) = 1 := by
    intro i hi
    have h1 := hb_end i hi
    rw [hb_sum i hi n le_rfl] at h1
    have hcnt : (P.count i : ℚ) = ∑ k : Fin n, if i = p k.1 k.2 then (1 : ℚ) else 0 := by
      dsimp only [P]
      have haux : ∀ (L : List (Fin n)),
          ((L.map fun k => p k.1 k.2).count i : ℚ) =
            (L.map fun k => if i = p k.1 k.2 then (1 : ℚ) else 0).sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.count_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
          by_cases h : i = p x.1 x.2
          · simp [h, add_comm]
          · have hne : p x.1 x.2 ≠ i := fun h' => h h'.symm
            simp [h, hne]
      rw [haux (List.finRange n), Fin.sum_univ_def]
    linarith
  have hP_nodup : P.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro i
    by_cases hi : i < n
    · have h1 : P.count i = 1 := by exact_mod_cast hP_count i hi
      omega
    · have h0 : i ∉ P := by
        simp only [P, List.mem_map, List.mem_finRange, true_and]
        rintro ⟨k, rfl⟩; exact hi (hp_lt k.1 k.2)
      rw [List.count_eq_zero.mpr h0]; omega
  have hP_mem : ∀ v, v ∈ P ↔ v < n := by
    intro v; constructor
    · intro hv; simp only [P, List.mem_map, List.mem_finRange, true_and] at hv
      rcases hv with ⟨k, rfl⟩; exact hp_lt k.1 k.2
    · intro hv
      have h1 : P.count v = 1 := by exact_mod_cast hP_count v hv
      exact List.count_pos_iff.mp (by omega)
  -- Show `p 0 _ = 0`:
  have hp0 : p 0 (by omega) = 0 := by
    have hR0 : ∀ j < n, ∑ i ∈ Finset.range n, cumEdgeFlow I σ (3 * j + 2) (3 * i) 1 = 0 := by
      intro j hj
      have h1 := hcash_R j hj 1 (by omega)
      have hbj : b j 1 = 0 := by rw [hb_odd_eq j hj 0 (by omega)]; simp [b, cumEdgeFlow_zero]
      have hnn : 0 ≤ I.cash σ (3 * j + 2) 1 :=
        hval.2.1 (3 * j + 2) (by simp [I, thm5RedCore]; omega) 1 (by omega)
      have hsnn : 0 ≤ ∑ i ∈ Finset.range n, cumEdgeFlow I σ (3 * j + 2) (3 * i) 1 :=
        Finset.sum_nonneg fun i _ =>
          (cumEdgeFlow_zero I σ (3 * j + 2) (3 * i)) ▸
            cumEdgeFlow_mono hval (3 * j + 2) (3 * i) (Nat.zero_le 1) (by omega)
      linarith
    have hflow0 : ∀ j < n, cumEdgeFlow I σ (3 * j + 2) (3 * p 0 (by omega)) 1 = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        (cumEdgeFlow_zero I σ (3 * j + 2) (3 * i)) ▸
          cumEdgeFlow_mono hval (3 * j + 2) (3 * i) (Nat.zero_le 1) (by omega)).mp
        (hR0 j hj) (p 0 (by omega)) (Finset.mem_range.mpr (hp_lt 0 (by omega)))
    have hL := hcash_L (p 0 (by omega)) (hp_lt 0 (by omega)) 1 (by omega)
    have hsum0 : ∑ j ∈ Finset.range n, cumEdgeFlow I σ (3 * j + 2) (3 * p 0 (by omega)) 1 = 0 :=
      Finset.sum_eq_zero fun j hj => hflow0 j (Finset.mem_range.mp hj)
    have ha1 : a (p 0 (by omega)) 1 = 1 := by
      have hC := hcash_C (p 0 (by omega)) (hp_lt 0 (by omega)) 1 (by omega)
      have hbj : b (p 0 (by omega)) 1 = 0 := by
        rw [hb_odd_eq _ (hp_lt 0 (by omega)) 0 (by omega)]; simp [b, cumEdgeFlow_zero]
      have h1 := hp_one 0 (by omega)
      linarith
    have hLnn : 0 ≤ I.cash σ (3 * p 0 (by omega)) 1 :=
      hval.2.1 (3 * p 0 (by omega))
        (by have := hp_lt 0 (by omega); simp only [I, thm5RedCore]; omega) 1 (by omega)
    rw [hsum0, ha1] at hL
    by_contra hne
    simp only [hne, ↓reduceIte] at hL; linarith
  have hP_head : P.head? = some 0 := by
    have hlen : 0 < P.length := by simp [P]; omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
    simp only [P, List.getElem_map, List.getElem_finRange, Option.some.injEq]
    exact hp0
  -- Show `(p k, p (k+1)) ∈ G.edges` for all `k + 1 < n`!
  have hP_edge : ∀ (k : ℕ) (hk : k + 1 < n), (p k (by omega), p (k + 1) hk) ∈ G.edges := by
    intro k hk
    set u := p k (by omega)
    set v := p (k + 1) hk
    have hu : u < n := hp_lt k (by omega)
    have hv : v < n := hp_lt (k + 1) hk
    have hne_uv : u ≠ v := by
      intro heq
      have h1 : P.count u = 1 := by exact_mod_cast hP_count u hu
      have hsub : [k, k + 1] = ([⟨k, by omega⟩, ⟨k + 1, hk⟩] : List (Fin n)).map Fin.val := rfl
      have hnod := hP_nodup
      have hget1 : P[k]'(by simp [P]; omega) = u := by simp [P, u]
      have hget2 : P[k + 1]'(by simp [P]; omega) = v := by simp [P, v]
      have hne_get := (List.nodup_iff_injective_getElem.mp hnod).ne
        (show (⟨k, by simp [P]; omega⟩ : Fin P.length) ≠ ⟨k + 1, by simp [P]; omega⟩ by
          simp [Fin.ext_iff])
      exact hne_get (by rw [hget1, hget2, heq])
    -- For every `j ≠ u`, `cumEdgeFlow (3*j+2) (3*v)` is constant between `2*k+1` and `2*k+3`!
    have hother0 : ∀ j < n, j ≠ u →
        cumEdgeFlow I σ (3 * j + 2) (3 * v) (2 * k + 3) -
          cumEdgeFlow I σ (3 * j + 2) (3 * v) (2 * k + 1) = 0 := by
      intro j hj hju
      have hR1 := hcash_R j hj (2 * k + 1) (by omega)
      have hR3 := hcash_R j hj (2 * k + 3) (by omega)
      have hc1 : I.cash σ (3 * j + 2) (2 * k + 1) = 0 :=
        hp_zero k (by omega) (3 * j + 2) (by omega) (by omega)
      have hc3 : I.cash σ (3 * j + 2) (2 * k + 3) = 0 :=
        hp_zero (k + 1) hk (3 * j + 2) (by omega) (by omega)
      have hb_eq_j : b j (2 * k + 3) = b j (2 * k + 1) := by
        rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, hb_odd_eq j hj (k + 1) hk,
          hb_rec j hj k (by omega)]
        simp only [show j ≠ p k (by omega) from hju, ↓reduceIte, add_zero,
          hb_odd_eq j hj k (by omega)]
      have hsum_eq : ∑ i ∈ Finset.range n,
          (cumEdgeFlow I σ (3 * j + 2) (3 * i) (2 * k + 3) -
            cumEdgeFlow I σ (3 * j + 2) (3 * i) (2 * k + 1)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        sub_nonneg.mpr (cumEdgeFlow_mono hval (3 * j + 2) (3 * i) (by omega) (by omega))).mp
        hsum_eq v (Finset.mem_range.mpr hv)
    -- At `L_v`, `a v (2*k+3) - a v (2*k+1) = 1` and `cash(L_v, 2*k+1) = cash(L_v, 2*k+3) = 0`:
    have ha_inc : a v (2 * k + 3) - a v (2 * k + 1) = 1 := by
      have h1 := hcash_C v hv (2 * k + 3) (by omega)
      have h2 := hp_one (k + 1) hk
      have h3 := hb_odd_eq v hv (k + 1) hk
      have h4 := hb_rec v hv k (by omega)
      have h5 := hab_even_eq v hv k (by omega)
      have h6 := ha_even_eq v hv k (by omega)
      have h7 : v ≠ p k (by omega) := hne_uv.symm
      simp only [h7, ↓reduceIte, add_zero] at h4
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at h2 h3
      rw [show 2 * (k + 1) = 2 * k + 2 by omega] at h3 h4
      linarith
    have hL1 := hcash_L v hv (2 * k + 1) (by omega)
    have hL3 := hcash_L v hv (2 * k + 3) (by omega)
    have hcL1 : I.cash σ (3 * v) (2 * k + 1) = 0 :=
      hp_zero k (by omega) (3 * v) (by omega) (by omega)
    have hcL3 : I.cash σ (3 * v) (2 * k + 3) = 0 := hp_zero (k + 1) hk (3 * v) (by omega) (by omega)
    have hsum_in : ∑ j ∈ Finset.range n,
        (cumEdgeFlow I σ (3 * j + 2) (3 * v) (2 * k + 3) -
          cumEdgeFlow I σ (3 * j + 2) (3 * v) (2 * k + 1)) = 1 := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_eq_single u (fun j hj hju => hother0 j (Finset.mem_range.mp hj) hju)
      (fun hnm => absurd (Finset.mem_range.mpr hu) hnm)] at hsum_in
    -- Therefore `cumEdgeFlow I σ (3 * u + 2) (3 * v) (2 * k + 3) ≠ 0`, so an active edge exists!
    have hpos : cumEdgeFlow I σ (3 * u + 2) (3 * v) (2 * k + 3) ≠ 0 := by
      have hge := cumEdgeFlow_mono hval (3 * u + 2) (3 * v) (Nat.zero_le (2 * k + 1)) (by omega)
      rw [cumEdgeFlow_zero] at hge; linarith
    by_contra hnot
    apply hpos
    apply hzero_pair (3 * u + 2) (3 * v) (2 * k + 3) (by omega)
    intro d hd hdb hcr
    rcases hdebt_mem d hd with ⟨j, _, m, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, m, _, rfl⟩ |
      ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨u', v', heG, rfl⟩ | ⟨u', v', _, rfl⟩ <;>
      dsimp only at hdb hcr ⊢
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hu' : u' = u := by omega
      have hv' : v' = v := by omega
      subst hu'; subst hv'; exact absurd heG hnot
    · omega
  have hP_chain : P.IsChain fun u v => (u, v) ∈ G.edges := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [P, List.length_map, List.length_finRange] at hk
    simp only [P, List.getElem_map, List.getElem_finRange]
    exact hP_edge k hk
  exact ⟨hG, P, hP_nodup, hP_mem, hP_head, hP_chain⟩

end Papers.arxiv_2403_02198
