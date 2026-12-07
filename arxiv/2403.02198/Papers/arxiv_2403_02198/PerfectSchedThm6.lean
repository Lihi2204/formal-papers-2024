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

public import Papers.arxiv_2403_02198.PerfectSchedThm6a
public import Papers.arxiv_2403_02198.ThreePartitionUnary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 6(b): Strong NP-Completeness of `AoN PerfectScheduling` on Path of Length 3 -/

private def thm6CumEdgeFlow (I : IDMInstance) (σ : Schedule) (u v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length,
    if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0

private lemma thm6_cash_eq_init_add_cumEdgeFlow (I : IDMInstance) (hwf : I.IsWellFormed)
    (σ : Schedule) (v t : ℕ) :
    I.cash σ v t = (I.initAsset v : ℚ) +
      (∑ u ∈ Finset.range I.numNodes, thm6CumEdgeFlow I σ u v t) -
      (∑ w ∈ Finset.range I.numNodes, thm6CumEdgeFlow I σ v w t) := by
  have hcin : (∑ u ∈ Finset.range I.numNodes, thm6CumEdgeFlow I σ u v t) =
      ∑ τ ∈ Finset.Icc 1 t, I.incoming σ v τ := by
    dsimp only [thm6CumEdgeFlow, IDMInstance.incoming_eq, IDMInstance.paidBy_eq]
    rw [Finset.sum_comm]
    calc (∑ e : Fin I.debts.length, ∑ u ∈ Finset.range I.numNodes,
            if I.debts[e].debtor = u ∧ I.debts[e].creditor = v
            then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0)
        = ∑ e : Fin I.debts.length,
            if I.debts[e].creditor = v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
          apply Finset.sum_congr rfl; intro e _
          have hd_lt := (hwf.2 _ (List.getElem_mem e.2)).1
          rw [Finset.sum_eq_single I.debts[e].debtor]
          · simp
          · intro u _ hne; simp only [Fin.getElem_fin] at hne ⊢; simp [hne.symm]
          · intro hnm; exact absurd (Finset.mem_range.mpr hd_lt) hnm
      _ = ∑ τ ∈ Finset.Icc 1 t, ∑ e : Fin I.debts.length,
            if I.debts[e].creditor = v then σ e.1 τ else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
          split_ifs <;> simp
  have hcout : (∑ w ∈ Finset.range I.numNodes, thm6CumEdgeFlow I σ v w t) =
      ∑ τ ∈ Finset.Icc 1 t, I.outgoing σ v τ := by
    dsimp only [thm6CumEdgeFlow, IDMInstance.outgoing_eq, IDMInstance.paidBy_eq]
    rw [Finset.sum_comm]
    calc (∑ e : Fin I.debts.length, ∑ w ∈ Finset.range I.numNodes,
            if I.debts[e].debtor = v ∧ I.debts[e].creditor = w
            then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0)
        = ∑ e : Fin I.debts.length,
            if I.debts[e].debtor = v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
          apply Finset.sum_congr rfl; intro e _
          have hc_lt := (hwf.2 _ (List.getElem_mem e.2)).2.1
          rw [Finset.sum_eq_single I.debts[e].creditor]
          · simp
          · intro w _ hne; simp only [Fin.getElem_fin] at hne ⊢; simp [hne.symm]
          · intro hnm; exact absurd (Finset.mem_range.mpr hc_lt) hnm
      _ = ∑ τ ∈ Finset.Icc 1 t, ∑ e : Fin I.debts.length,
            if I.debts[e].debtor = v then σ e.1 τ else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
          split_ifs <;> simp
  dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
  rw [hcin, hcout, Finset.sum_sub_distrib]; ring

/-- Decidable check that a `ThreePartitionInstance` satisfies the structural preconditions. -/
@[expose] def threePartValidBool (P : ThreePartitionInstance) : Bool :=
  decide (1 ≤ P.items.length ∧ P.items.length % 3 = 0 ∧ 1 ≤ P.target) &&
    (P.items.all fun a => decide (P.target < 4 * a ∧ 2 * a < P.target)) &&
    decide (P.items.sum = (P.items.length / 3) * P.target)

/-- Unary-polynomial reduction from `ThreePartition` to `AoN PerfectScheduling` on a directed path
of length 3 (Theorem 6(b), `tcs_idm.tex:1619-1665`). Since `ThreePartition` enforces strict bounds
`B / 4 < a < B / 2`, any subset summing to `B` automatically has cardinality exactly 3. -/
@[expose] def thm6bRed (P : ThreePartitionInstance) : IDMInstance :=
  if threePartValidBool P then
    let m := P.items.length / 3
    let B := P.target
    ⟨4,
      ((List.range m).map fun t => ⟨0, 1, B, t + 1, t + 1⟩) ++
        (P.items.map fun a => ⟨1, 2, a, 1, m⟩) ++
        ((List.range m).map fun t => ⟨2, 3, B, t + 1, t + 1⟩),
      [m * B, 0, 0, 0]⟩
  else
    thm6NoInstance

private lemma thm6b_split_sum {m len lenD : ℕ} (hlen3m : len = 3 * m) (hlenD : lenD = 5 * m)
    (f : Fin lenD → ℚ) :
    (∑ e : Fin lenD, f e) =
      (∑ k : Fin m, f ⟨k.1, by omega⟩) +
      (∑ i : Fin len, f ⟨m + i.1, by omega⟩) +
      (∑ k : Fin m, f ⟨4 * m + k.1, by omega⟩) := by
  let S1 := Finset.univ.image fun k : Fin m => (⟨k.1, by omega⟩ : Fin lenD)
  let S2 := Finset.univ.image fun i : Fin len => (⟨m + i.1, by omega⟩ : Fin lenD)
  let S3 := Finset.univ.image fun k : Fin m => (⟨4 * m + k.1, by omega⟩ : Fin lenD)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at h1 h2
    rcases h1 with ⟨k, hk⟩; rcases h2 with ⟨i, hi⟩; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro e h12 h3
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.ext_iff] at h12 h3
    rcases h3 with ⟨k3, hk3⟩
    rcases h12 with ⟨k1, hk1⟩ | ⟨i, hi⟩ <;> omega
  have hunion : (Finset.univ : Finset (Fin lenD)) = S1 ∪ S2 ∪ S3 := by
    ext e; simp only [Finset.mem_univ, Finset.mem_union, S1, S2, S3, Finset.mem_image,
      true_and, Fin.ext_iff, true_iff]
    by_cases h1 : e.1 < m
    · left; left; exact ⟨⟨e.1, h1⟩, rfl⟩
    · by_cases h2 : e.1 < 4 * m
      · left; right; exact ⟨⟨e.1 - m, by omega⟩, by dsimp only; omega⟩
      · right; exact ⟨⟨e.1 - 4 * m, by omega⟩, by dsimp only; omega⟩
  rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12,
    Finset.sum_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; exact this)),
    Finset.sum_image (fun x _ y _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)),
    Finset.sum_image (fun x _ y _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega))]

private lemma thm6bRed_mem_iff (P : ThreePartitionInstance) :
    thm6bRed P ∈ (PerfectScheduling .AoN ∩ {I | I.IsDirectedPath 3}) ↔ P ∈ ThreePartition := by
  unfold thm6bRed
  by_cases hv : threePartValidBool P = true
  · simp only [hv, ↓reduceIte]
    simp only [threePartValidBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    rcases hv with ⟨⟨⟨hlen1, hmod3, hB1⟩, hbounds⟩, hsum_eq⟩
    set m := P.items.length / 3
    set B := P.target
    have hm1 : 1 ≤ m := by omega
    have hlen3m : P.items.length = 3 * m := by omega
    have hpos : ∀ a ∈ P.items, 1 ≤ a := fun a ha => by have := (hbounds a ha).1; omega
    set I : IDMInstance :=
      ⟨4,
        ((List.range m).map fun t => ⟨0, 1, B, t + 1, t + 1⟩) ++
          (P.items.map fun a => ⟨1, 2, a, 1, m⟩) ++
          ((List.range m).map fun t => ⟨2, 3, B, t + 1, t + 1⟩),
        [m * B, 0, 0, 0]⟩
    have hwf : I.IsWellFormed := by
      refine ⟨rfl, fun d hd => ?_⟩
      simp only [I, List.mem_append, List.mem_map, List.mem_range] at hd
      rcases hd with (⟨t, ht, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨t, ht, rfl⟩
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only [I]; omega,
          by dsimp only [I]; omega, by dsimp only [I]; omega⟩
      · have := hpos a ha
        exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only [I]; omega,
          by dsimp only [I]; omega, by dsimp only [I]; omega⟩
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only [I]; omega,
          by dsimp only [I]; omega, by dsimp only [I]; omega⟩
    have hpath : I.IsDirectedPath 3 := by
      refine ⟨rfl, fun d hd => ?_, fun i hi => ?_⟩
      · simp only [I, List.mem_append, List.mem_map, List.mem_range] at hd
        rcases hd with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
      · interval_cases i
        · exact ⟨⟨0, 1, B, 1, 1⟩, by
            simp only [I, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl ⟨0, hm1, rfl⟩), rfl, rfl⟩
        · have hne : P.items ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
          exact ⟨⟨1, 2, a, 1, m⟩, by
            simp only [I, List.mem_append, List.mem_map]
            exact Or.inl (Or.inr ⟨a, ha, rfl⟩), rfl, rfl⟩
        · exact ⟨⟨2, 3, B, 1, 1⟩, by
            simp only [I, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨0, hm1, rfl⟩, rfl, rfl⟩
    have hlife : I.lifetime = m := by
      apply le_antisymm
      · apply IDMInstance.lifetime_le_of_forall; intro d hd
        simp only [I, List.mem_append, List.mem_map, List.mem_range] at hd
        rcases hd with (⟨t, ht, rfl⟩ | ⟨_, _, rfl⟩) | ⟨t, ht, rfl⟩ <;> dsimp only <;> omega
      · have hmem : (⟨0, 1, B, m, m⟩ : Debt) ∈ I.debts := by
          simp only [I, List.mem_append, List.mem_map, List.mem_range]
          left; left; exact ⟨m - 1, by omega, by congr 1 <;> omega⟩
        exact I.le_lifetime_of_mem hmem
    have hlenD : I.debts.length = 5 * m := by simp [I, hlen3m]; omega
    have hd_pre : ∀ k (hk : k < m), I.debts[k]'(by omega) = ⟨0, 1, B, k + 1, k + 1⟩ := by
      intro k hk; simp only [I]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    have hd_mid : ∀ i : Fin P.items.length,
        I.debts[m + i.1]'(by omega) = ⟨1, 2, P.items[i], 1, m⟩ := by
      intro i; simp only [I]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    have hd_suf : ∀ k (hk : k < m), I.debts[4 * m + k]'(by omega) = ⟨2, 3, B, k + 1, k + 1⟩ := by
      intro k hk; simp only [I]
      rw [List.getElem_append_right (by simp [hlen3m]; omega)]
      simp [hlen3m, show 4 * m + k - (m + 3 * m) = k by omega]
    have hsplit : ∀ f : Fin I.debts.length → ℚ,
        (∑ e : Fin I.debts.length, f e) =
          (∑ k : Fin m, f ⟨k.1, by omega⟩) +
          (∑ i : Fin P.items.length, f ⟨m + i.1, by omega⟩) +
          (∑ k : Fin m, f ⟨4 * m + k.1, by omega⟩) :=
      thm6b_split_sum hlen3m hlenD
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpath, and_true]
    constructor
    · rintro ⟨_, σ, hperf⟩
      have hval := hperf.1
      have hfull := (IDMInstance.isPerfectScheduleWithBailout_iff.mp hperf).2
      have hpre_paid : ∀ k (hk : k < m), ∀ t ≤ m,
          IDMInstance.paidBy σ k t = if k + 1 ≤ t then (B : ℚ) else 0 := by
        intro k hk t ht
        have hfk := hfull ⟨k, by omega⟩
        rw [Fin.getElem_fin, hd_pre k hk] at hfk; dsimp only at hfk
        have htot := hval.2.2.1 ⟨k, by omega⟩
        rw [Fin.getElem_fin, hd_pre k hk] at htot; dsimp only at htot
        by_cases hle : k + 1 ≤ t
        · simp only [hle, ↓reduceIte]
          have hge := IDMInstance.paidBy_mono hval.1 ⟨k, by omega⟩ hle (by omega)
          have hle2 := (IDMInstance.paidBy_mono hval.1 ⟨k, by omega⟩
            (by omega : t ≤ I.lifetime) le_rfl).trans htot
          linarith
        · simp only [hle, ↓reduceIte]; dsimp only [IDMInstance.paidBy_eq]
          apply Finset.sum_eq_zero; intro τ hτ
          have := Finset.mem_Icc.mp hτ
          apply hval.2.2.2.1 ⟨k, by omega⟩ τ this.1
          rw [Fin.getElem_fin, hd_pre k hk]; dsimp only; omega
      have hsuf_paid : ∀ k (hk : k < m), ∀ t ≤ m,
          IDMInstance.paidBy σ (4 * m + k) t = if k + 1 ≤ t then (B : ℚ) else 0 := by
        intro k hk t ht
        have hfk := hfull ⟨4 * m + k, by omega⟩
        rw [Fin.getElem_fin, hd_suf k hk] at hfk; dsimp only at hfk
        have htot := hval.2.2.1 ⟨4 * m + k, by omega⟩
        rw [Fin.getElem_fin, hd_suf k hk] at htot; dsimp only at htot
        by_cases hle : k + 1 ≤ t
        · simp only [hle, ↓reduceIte]
          have hge := IDMInstance.paidBy_mono hval.1 ⟨4 * m + k, by omega⟩ hle (by omega)
          have hle2 := (IDMInstance.paidBy_mono hval.1 ⟨4 * m + k, by omega⟩
            (by omega : t ≤ I.lifetime) le_rfl).trans htot
          linarith
        · simp only [hle, ↓reduceIte]; dsimp only [IDMInstance.paidBy_eq]
          apply Finset.sum_eq_zero; intro τ hτ
          have := Finset.mem_Icc.mp hτ
          apply hval.2.2.2.1 ⟨4 * m + k, by omega⟩ τ this.1
          rw [Fin.getElem_fin, hd_suf k hk]; dsimp only; omega
      have hsum_lt_B : ∀ t ≤ m, (∑ k : Fin m, if k.1 < t then (B : ℚ) else 0) =
        (t : ℚ) * (B : ℚ) := by
        intro t ht
        rw [Fin.sum_univ_eq_sum_range (fun k => if k < t then (B : ℚ) else 0),
          ← Finset.sum_subset (s₁ := Finset.range t) (Finset.range_mono ht)]
        · have heq : (∑ k ∈ Finset.range t, if k < t then (B : ℚ) else 0) =
              ∑ _k ∈ Finset.range t, (B : ℚ) :=
            Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
          rw [heq]; simp
        · intro k _ hnt; simp [show ¬ k < t by simpa using hnt]
      have hcum_01 : ∀ t ≤ m, thm6CumEdgeFlow I σ 0 1 t = (t : ℚ) * (B : ℚ) := by
        intro t ht; unfold thm6CumEdgeFlow; rw [hsplit]
        have h1 : (∑ k : Fin m, if (I.debts[k.1]'(by omega)).debtor = 0 ∧
            (I.debts[k.1]'(by omega)).creditor = 1 then IDMInstance.paidBy σ k.1 t else 0) =
            (t : ℚ) * (B : ℚ) := by
          rw [← hsum_lt_B t ht]; apply Finset.sum_congr rfl; intro k _
          rw [hd_pre k.1 k.2]; dsimp only
          simp only [and_self, ↓reduceIte, hpre_paid k.1 k.2 t ht]
          by_cases hlt : k.1 < t
          · simp only [show k.1 + 1 ≤ t by omega, hlt, ↓reduceIte]
          · simp only [show ¬ (k.1 + 1 ≤ t) by omega, hlt, ↓reduceIte]
        have h2 : (∑ i : Fin P.items.length, if (I.debts[m + i.1]'(by omega)).debtor = 0 ∧
            (I.debts[m + i.1]'(by omega)).creditor = 1
            then IDMInstance.paidBy σ (m + i.1) t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _; rw [hd_mid i]; simp
        have h3 : (∑ k : Fin m, if (I.debts[4 * m + k.1]'(by omega)).debtor = 0 ∧
            (I.debts[4 * m + k.1]'(by omega)).creditor = 1
            then IDMInstance.paidBy σ (4 * m + k.1) t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [hd_suf k.1 k.2]; simp
        simp only [Fin.getElem_fin, h1, h2, h3, add_zero]
      have hcum_23 : ∀ t ≤ m, thm6CumEdgeFlow I σ 2 3 t = (t : ℚ) * (B : ℚ) := by
        intro t ht; unfold thm6CumEdgeFlow; rw [hsplit]
        have h1 : (∑ k : Fin m, if (I.debts[k.1]'(by omega)).debtor = 2 ∧
            (I.debts[k.1]'(by omega)).creditor = 3 then IDMInstance.paidBy σ k.1 t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [hd_pre k.1 k.2]; simp
        have h2 : (∑ i : Fin P.items.length, if (I.debts[m + i.1]'(by omega)).debtor = 2 ∧
            (I.debts[m + i.1]'(by omega)).creditor = 3
            then IDMInstance.paidBy σ (m + i.1) t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _; rw [hd_mid i]; simp
        have h3 : (∑ k : Fin m, if (I.debts[4 * m + k.1]'(by omega)).debtor = 2 ∧
            (I.debts[4 * m + k.1]'(by omega)).creditor = 3
            then IDMInstance.paidBy σ (4 * m + k.1) t else 0) = (t : ℚ) * (B : ℚ) := by
          rw [← hsum_lt_B t ht]; apply Finset.sum_congr rfl; intro k _
          rw [hd_suf k.1 k.2]; dsimp only
          simp only [and_self, ↓reduceIte, hsuf_paid k.1 k.2 t ht]
          by_cases hlt : k.1 < t
          · simp only [show k.1 + 1 ≤ t by omega, hlt, ↓reduceIte]
          · simp only [show ¬ (k.1 + 1 ≤ t) by omega, hlt, ↓reduceIte]
        simp only [Fin.getElem_fin, h1, h2, h3, zero_add]
      have hcum_12 : ∀ t ≤ m,
          thm6CumEdgeFlow I σ 1 2 t =
            ∑ i : Fin P.items.length, IDMInstance.paidBy σ (m + i.1) t := by
        intro t _; unfold thm6CumEdgeFlow; rw [hsplit]
        have h1 : (∑ k : Fin m, if (I.debts[k.1]'(by omega)).debtor = 1 ∧
            (I.debts[k.1]'(by omega)).creditor = 2 then IDMInstance.paidBy σ k.1 t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [hd_pre k.1 k.2]; simp
        have h3 : (∑ k : Fin m, if (I.debts[4 * m + k.1]'(by omega)).debtor = 1 ∧
            (I.debts[4 * m + k.1]'(by omega)).creditor = 2
            then IDMInstance.paidBy σ (4 * m + k.1) t else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [hd_suf k.1 k.2]; simp
        have h2 : (∑ i : Fin P.items.length, if (I.debts[m + i.1]'(by omega)).debtor = 1 ∧
            (I.debts[m + i.1]'(by omega)).creditor = 2
            then IDMInstance.paidBy σ (m + i.1) t else 0) =
            ∑ i : Fin P.items.length, IDMInstance.paidBy σ (m + i.1) t := by
          apply Finset.sum_congr rfl; intro i _; rw [hd_mid i]; simp
        simp only [Fin.getElem_fin, h1, h2, h3, zero_add, add_zero]
      have hcum_zero : ∀ u v t, v ≠ u + 1 → thm6CumEdgeFlow I σ u v t = 0 := by
        intro u v t hne; unfold thm6CumEdgeFlow; apply Finset.sum_eq_zero; intro e _
        have hcr := hpath.2.1 _ (List.getElem_mem e.2)
        split_ifs with huv
        · simp only [Fin.getElem_fin] at huv; omega
        · rfl
      have hcum_12_eq : ∀ t ≤ m, thm6CumEdgeFlow I σ 1 2 t = (t : ℚ) * (B : ℚ) := by
        intro t ht
        have hc1 := hval.2.1 1 (by dsimp only [I]; omega) t (by omega)
        have hc2 := hval.2.1 2 (by dsimp only [I]; omega) t (by omega)
        change 0 ≤ I.cash σ 1 t at hc1; change 0 ≤ I.cash σ 2 t at hc2
        rw [thm6_cash_eq_init_add_cumEdgeFlow I hwf σ 1 t] at hc1
        rw [thm6_cash_eq_init_add_cumEdgeFlow I hwf σ 2 t] at hc2
        have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
        have hnum : I.numNodes = 4 := rfl
        simp only [hnum, hr4, show I.initAsset 1 = 0 from rfl, show I.initAsset 2 = 0 from rfl,
          Nat.cast_zero, zero_add, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
          or_self, not_false_eq_true] at hc1 hc2
        simp only [hcum_zero 1 1 t (by decide),
          hcum_zero 3 1 t (by decide), hcum_zero 1 0 t (by decide), hcum_zero 1 3 t (by decide),
          hcum_zero 0 2 t (by decide), hcum_zero 2 2 t (by decide), hcum_zero 3 2 t (by decide),
          hcum_zero 2 0 t (by decide), hcum_zero 2 1 t (by decide), add_zero, zero_add,
          hcum_01 t ht, hcum_23 t ht] at hc1 hc2
        linarith
      have hstep_B : ∀ b : Fin m, (∑ i : Fin P.items.length, σ (m + i.1) (b.1 + 1)) = (B : ℚ) := by
        intro b
        have h1 := hcum_12_eq (b.1 + 1) (by omega)
        have h2 := hcum_12_eq b.1 (by omega)
        rw [hcum_12 (b.1 + 1) (by omega)] at h1
        rw [hcum_12 b.1 (by omega)] at h2
        have hdiff : (∑ i : Fin P.items.length, σ (m + i.1) (b.1 + 1)) =
            (∑ i : Fin P.items.length, IDMInstance.paidBy σ (m + i.1) (b.1 + 1)) -
            (∑ i : Fin P.items.length, IDMInstance.paidBy σ (m + i.1) b.1) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [IDMInstance.paidBy_succ]; ring
        rw [hdiff, h1, h2]; push_cast; ring
      have hex_t : ∀ i : Fin P.items.length,
          ∃ b : Fin m, σ (m + i.1) (b.1 + 1) = (P.items[i] : ℚ) ∧
            ∀ b' : Fin m, b' ≠ b → σ (m + i.1) (b'.1 + 1) = 0 := by
        intro i
        have hfi := hfull ⟨m + i.1, by omega⟩
        rw [Fin.getElem_fin, hd_mid i] at hfi; dsimp only at hfi
        have hai_pos : (0 : ℚ) < (P.items[i] : ℚ) := by
          exact_mod_cast (show 0 < P.items[i] by
            have := hpos P.items[i] (List.getElem_mem i.2); omega)
        have hsum_m : (∑ b : Fin m, σ (m + i.1) (b.1 + 1)) = (P.items[i] : ℚ) := by
          rw [← hfi]; dsimp only [IDMInstance.paidBy_eq]
          rw [Fin.sum_univ_eq_sum_range (fun k => σ (m + i.1) (k + 1))]
          refine Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun τ hτ => ⟨τ - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hτ; omega),
              by have := Finset.mem_Icc.mp hτ; omega⟩)
            (fun _ _ => rfl)
        have hex1 : ∃ b : Fin m, σ (m + i.1) (b.1 + 1) ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero fun b _ => hall b] at hsum_m; linarith
        rcases hex1 with ⟨b, hb_ne⟩
        have haon_b := hval.1 ⟨m + i.1, by omega⟩ (b.1 + 1) (by omega) (by omega)
        change σ (m + i.1) (b.1 + 1) = 0 ∨
          σ (m + i.1) (b.1 + 1) = ((I.debts[m + i.1]'(by omega)).amount : ℚ) at haon_b
        rw [hd_mid i] at haon_b
        have hb_eq : σ (m + i.1) (b.1 + 1) = (P.items[i] : ℚ) := haon_b.resolve_left hb_ne
        refine ⟨b, hb_eq, fun b' hne => ?_⟩
        have hrest0 : ∑ c ∈ Finset.univ.erase b, σ (m + i.1) (c.1 + 1) = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun c : Fin m => σ (m + i.1) (c.1 + 1))
            (Finset.mem_univ b)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
          hval.1.nonneg ⟨m + i.1, by omega⟩ (by omega) (by omega)).mp hrest0 b'
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b'⟩)
      choose assign hassign_eq hassign_zero using hex_t
      refine ⟨m, hm1, hlen3m, hbounds, assign, fun b => ?_⟩
      have hbin_sum : (∑ i ∈ Finset.univ.filter fun i : Fin P.items.length => assign i = b,
          P.items[i]) = B := by
        have hq : ((∑ i ∈ Finset.univ.filter fun i : Fin P.items.length => assign i = b,
            P.items[i] : ℕ) : ℚ) = (B : ℚ) := by
          rw [Nat.cast_sum, ← hstep_B b, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro i _
          by_cases hab : assign i = b
          · simp only [hab, ↓reduceIte]; rw [← hab, hassign_eq i]
          · simp only [hab, ↓reduceIte, hassign_zero i b (Ne.symm hab)]
        exact_mod_cast hq
      have hcard : (Finset.univ.filter fun i : Fin P.items.length => assign i = b).card = 3 := by
        set S := Finset.univ.filter fun i : Fin P.items.length => assign i = b
        have hneS : S.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hbin_sum; omega
        have h4 : S.card * B < 4 * B := by
          have h1 : ∑ _i ∈ S, B = S.card * B := by simp
          have h2 : ∑ i ∈ S, 4 * P.items[i] = 4 * B := by rw [← Finset.mul_sum, hbin_sum]
          rw [← h1, ← h2]
          exact Finset.sum_lt_sum_of_nonempty hneS fun i _ => (hbounds _ (List.getElem_mem i.2)).1
        have h2 : 2 * B < S.card * B := by
          have h1 : ∑ _i ∈ S, B = S.card * B := by simp
          have h2' : ∑ i ∈ S, 2 * P.items[i] = 2 * B := by rw [← Finset.mul_sum, hbin_sum]
          rw [← h1, ← h2']
          exact Finset.sum_lt_sum_of_nonempty hneS fun i _ => (hbounds _ (List.getElem_mem i.2)).2
        nlinarith
      exact ⟨hcard, hbin_sum⟩
    · rintro ⟨m', _, hlen', _, assign, hassign⟩
      have hm_eq : m' = m := by omega
      subst hm_eq
      let payT : ℕ → ℕ := fun e =>
        if e < m then e + 1
        else if h : e - m < P.items.length then (assign ⟨e - m, h⟩).1 + 1
        else e - 4 * m + 1
      let σ : Schedule := fun e t =>
        if h : e < I.debts.length then if t = payT e then (I.debts[e].amount : ℚ) else 0 else 0
      have htb : ∀ e : Fin I.debts.length,
          I.debts[e].start ≤ payT e.1 ∧ payT e.1 ≤ I.debts[e].deadline := by
        intro e
        by_cases h1 : e.1 < m
        · have hd := hd_pre e.1 h1
          change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
          rw [hd]; simp [payT, h1]
        · by_cases h2 : e.1 < 4 * m
          · have hi : e.1 - m < P.items.length := by omega
            have hd : I.debts[e.1]'e.2 = ⟨1, 2, P.items[e.1 - m]'hi, 1, m⟩ := by
              have := hd_mid ⟨e.1 - m, hi⟩; convert this using 2; dsimp only; omega
            change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
            rw [hd]; simp only [payT, h1, ↓reduceIte, hi, ↓reduceDIte]
            have := (assign ⟨e.1 - m, hi⟩).2; omega
          · have hk : e.1 - 4 * m < m := by omega
            have hd : I.debts[e.1]'e.2 = ⟨2, 3, B, e.1 - 4 * m + 1, e.1 - 4 * m + 1⟩ := by
              have := hd_suf (e.1 - 4 * m) hk; convert this using 2; omega
            change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
            rw [hd]; simp only [payT, h1, ↓reduceIte, show ¬ (e.1 - m < P.items.length) by omega,
              ↓reduceDIte]; omega
      have hnet : ∀ v < 4, ∀ t, 1 ≤ t → t ≤ m →
          I.incoming σ v t - I.outgoing σ v t =
            if v = 0 then -(B : ℚ) else if v = 3 then (B : ℚ) else 0 := by
        intro v hv t ht1 htm
        let b : Fin m := ⟨t - 1, by omega⟩
        have hb1 : b.1 + 1 = t := by dsimp only [b]; omega
        have hmid_t : (∑ i : Fin P.items.length, σ (m + i.1) t) = (B : ℚ) := by
          have hsum := (hassign b).2
          have hq : ((∑ i ∈ Finset.univ.filter fun i : Fin P.items.length => assign i = b,
              P.items[i] : ℕ) : ℚ) = (B : ℚ) := by exact_mod_cast hsum
          rw [← hq, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro i _
          have hdm := hd_mid i
          simp only [σ, show m + i.1 < I.debts.length by omega, ↓reduceDIte, hdm, payT,
            show ¬ (m + i.1 < m) by omega, ↓reduceIte, Nat.add_sub_cancel_left, i.2]
          by_cases hab : assign i = b
          · simp only [hab, hb1, ↓reduceIte]
          · have hne : t ≠ (assign i).1 + 1 := fun h =>
              hab (Fin.ext (by dsimp only [b]; omega))
            simp only [hab, hne, ↓reduceIte]
        have hpre_t : (∑ k : Fin m, σ k.1 t) = (B : ℚ) := by
          rw [Finset.sum_eq_single b]
          · have hd := hd_pre b.1 b.2
            simp only [σ, show b.1 < I.debts.length by omega, ↓reduceDIte, hd, payT, b.2,
              ↓reduceIte, hb1]
          · intro k _ hne
            have hkt : t ≠ k.1 + 1 := fun h => hne (Fin.ext (by dsimp only [b]; omega))
            simp only [σ, show k.1 < I.debts.length by omega, ↓reduceDIte, payT, k.2, ↓reduceIte,
              hkt]
          · intro hnm; exact absurd (Finset.mem_univ b) hnm
        have hsuf_t : (∑ k : Fin m, σ (4 * m + k.1) t) = (B : ℚ) := by
          rw [Finset.sum_eq_single b]
          · have hd := hd_suf b.1 b.2
            simp only [σ, show 4 * m + b.1 < I.debts.length by omega, ↓reduceDIte, hd, payT,
              show ¬ (4 * m + b.1 < m) by omega, show ¬ (4 * m + b.1 - m < P.items.length) by omega,
              ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hb1]
          · intro k _ hne
            have hkt : t ≠ k.1 + 1 := fun h => hne (Fin.ext (by dsimp only [b]; omega))
            simp only [σ, show 4 * m + k.1 < I.debts.length by omega, ↓reduceDIte, payT,
              show ¬ (4 * m + k.1 < m) by omega, show ¬ (4 * m + k.1 - m < P.items.length) by omega,
              ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hkt]
          · intro hnm; exact absurd (Finset.mem_univ b) hnm
        dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
        rw [hsplit, hsplit]
        have hin_pre : (∑ k : Fin m, if (I.debts[k.1]'(by omega)).creditor =
          v then σ k.1 t else 0) =
            if v = 1 then (B : ℚ) else 0 := by
          by_cases h1 : v = 1
          · subst h1; simp only [↓reduceIte]; rw [← hpre_t]
            apply Finset.sum_congr rfl; intro k _; rw [hd_pre k.1 k.2]; simp
          · simp only [h1, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
            rw [hd_pre k.1 k.2]; simp [show (1 : ℕ) ≠ v by omega]
        have hin_mid : (∑ i : Fin P.items.length,
            if (I.debts[m + i.1]'(by omega)).creditor = v then σ (m + i.1) t else 0) =
            if v = 2 then (B : ℚ) else 0 := by
          by_cases h2 : v = 2
          · subst h2; simp only [↓reduceIte]; rw [← hmid_t]
            apply Finset.sum_congr rfl; intro i _; rw [hd_mid i]; simp
          · simp only [h2, ↓reduceIte]; apply Finset.sum_eq_zero; intro i _
            rw [hd_mid i]; simp [show (2 : ℕ) ≠ v by omega]
        have hin_suf : (∑ k : Fin m,
            if (I.debts[4 * m + k.1]'(by omega)).creditor = v then σ (4 * m + k.1) t else 0) =
            if v = 3 then (B : ℚ) else 0 := by
          by_cases h3 : v = 3
          · subst h3; simp only [↓reduceIte]; rw [← hsuf_t]
            apply Finset.sum_congr rfl; intro k _; rw [hd_suf k.1 k.2]; simp
          · simp only [h3, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
            rw [hd_suf k.1 k.2]; simp [show (3 : ℕ) ≠ v by omega]
        have hout_pre : (∑ k : Fin m, if (I.debts[k.1]'(by omega)).debtor = v then σ k.1 t else 0) =
            if v = 0 then (B : ℚ) else 0 := by
          by_cases h0 : v = 0
          · subst h0; simp only [↓reduceIte]; rw [← hpre_t]
            apply Finset.sum_congr rfl; intro k _; rw [hd_pre k.1 k.2]; simp
          · simp only [h0, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
            rw [hd_pre k.1 k.2]; simp [show (0 : ℕ) ≠ v by omega]
        have hout_mid : (∑ i : Fin P.items.length,
            if (I.debts[m + i.1]'(by omega)).debtor = v then σ (m + i.1) t else 0) =
            if v = 1 then (B : ℚ) else 0 := by
          by_cases h1 : v = 1
          · subst h1; simp only [↓reduceIte]; rw [← hmid_t]
            apply Finset.sum_congr rfl; intro i _; rw [hd_mid i]; simp
          · simp only [h1, ↓reduceIte]; apply Finset.sum_eq_zero; intro i _
            rw [hd_mid i]; simp [show (1 : ℕ) ≠ v by omega]
        have hout_suf : (∑ k : Fin m,
            if (I.debts[4 * m + k.1]'(by omega)).debtor = v then σ (4 * m + k.1) t else 0) =
            if v = 2 then (B : ℚ) else 0 := by
          by_cases h2 : v = 2
          · subst h2; simp only [↓reduceIte]; rw [← hsuf_t]
            apply Finset.sum_congr rfl; intro k _; rw [hd_suf k.1 k.2]; simp
          · simp only [h2, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
            rw [hd_suf k.1 k.2]; simp [show (2 : ℕ) ≠ v by omega]
        simp only [Fin.getElem_fin, hin_pre, hin_mid, hin_suf, hout_pre, hout_mid, hout_suf]
        interval_cases v <;> norm_num
      have hpaid : ∀ e : Fin I.debts.length, ∀ t ≤ m,
          IDMInstance.paidBy σ e.1 t = if payT e.1 ≤ t then (I.debts[e].amount : ℚ) else 0 := by
        intro e t ht
        have hb := htb e
        have hst : 1 ≤ I.debts[e].start := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.1
        dsimp only [IDMInstance.paidBy_eq]
        by_cases hle : payT e.1 ≤ t
        · simp only [hle, ↓reduceIte]; rw [Finset.sum_eq_single (payT e.1)]
          · simp [σ, e.2]
          · intro τ _ hne; simp [σ, e.2, hne]
          · intro hnm; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnm
        · simp only [hle, ↓reduceIte]; apply Finset.sum_eq_zero; intro τ hτ
          have := (Finset.mem_Icc.mp hτ).2; simp [σ, e.2, show τ ≠ payT e.1 by omega]
      refine ⟨hwf, σ, ?_⟩
      rw [IDMInstance.IsPerfectSchedule_eq, IDMInstance.isPerfectScheduleWithBailout_iff]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro e t _ _; dsimp only [σ]; simp only [e.2, ↓reduceDIte]; split_ifs <;> simp
      · intro v hv t ht
        rw [hlife] at ht; dsimp only [I] at hv
        change 0 ≤ I.cash σ v t
        have hcash_formula : I.cash σ v t =
            if v = 0 then ((m - t : ℕ) : ℚ) * (B : ℚ)
            else if v = 3 then (t : ℚ) * (B : ℚ) else 0 := by
          induction t with
          | zero =>
            rw [IDMInstance.cash_zero]
            interval_cases v <;> simp [I, IDMInstance.initAsset_eq]
          | succ k ih =>
            rw [IDMInstance.cash_succ, ih (by omega)]
            have hn := hnet v hv (k + 1) (by omega) ht
            have hm_cast : ((m - k : ℕ) : ℚ) = ((m - (k + 1) : ℕ) : ℚ) + 1 := by
              exact_mod_cast (show m - k = m - (k + 1) + 1 by omega)
            interval_cases v <;> simp [hm_cast] at hn ⊢ <;> linarith
        rw [hcash_formula]; split_ifs <;> positivity
      · intro e; rw [IDMInstance.totalPaid_eq, hlife, hpaid e m le_rfl]
        split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      · intro e t _ hlt; have hb := htb e; dsimp only [σ]
        simp only [e.2, ↓reduceDIte, show t ≠ payT e.1 by omega, ↓reduceIte]
      · intro v _ t ⟨_, htT, e, _, ⟨hdt, _, hov⟩, _⟩
        rw [hlife] at htT; rw [hpaid e t htT] at hov
        have hb := htb e; simp only [show payT e.1 ≤ t by omega, ↓reduceIte] at hov; linarith
      · intro e
        have hdl : I.debts[e].deadline ≤ m := by
          rw [← hlife]; exact I.le_lifetime_of_mem (List.getElem_mem e.2)
        rw [hpaid e _ hdl]; simp only [(htb e).2, ↓reduceIte]
  · simp only [hv]
    refine ⟨fun h => absurd h.1 thm6NoInstance_props.1, fun hP => ?_⟩
    exfalso; apply hv
    rcases hP with ⟨m, hm1, hlen, hbounds, assign, hassign⟩
    have hsum_all : P.items.sum = m * P.target := by
      have h1 : P.items.sum = ∑ i : Fin P.items.length, P.items[i] := by
        rw [Fin.sum_univ_def]
        change P.items.sum = ((List.finRange P.items.length).map fun i : Fin P.items.length =>
          P.items[i.1]).sum
        rw [List.map_getElem_finRange]
      rw [h1]
      have hfiber : (∑ i : Fin P.items.length, P.items[i]) =
          ∑ b : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin P.items.length => assign i = b),
            P.items[i] := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp
        · intro b1 _ b2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [hfiber, Finset.sum_congr rfl fun b _ => (hassign b).2]; simp
    have hB1 : 1 ≤ P.target := by
      have h0 : (⟨0, by omega⟩ : Fin P.items.length).1 < P.items.length := by omega
      have hb := hbounds P.items[0] (List.getElem_mem h0); omega
    simp only [threePartValidBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨by omega, by omega, hB1⟩, hbounds⟩,
      by rw [hsum_all, hlen, Nat.mul_div_cancel_left m (by decide)]⟩

private theorem computableInPolyTime_thm6bRed :
    ComputableInPolyTime thm6bRed encThreePartUnary encIDMUnary := by
  have hid : ComputableInPolyTime (fun P : ThreePartitionInstance => P)
      encThreePartUnary encThreePartUnary := by fun_prop
  have hitems := encThreePartUnary_items_polyTime hid
  have htarget := encThreePartUnary_target_polyTime hid
  have hlenU := (ComputableInPolyTime.length_list encUnary).comp hitems
  have hitemsBin : ComputableInPolyTime (fun P : ThreePartitionInstance => P.items)
      encThreePartUnary (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun P : ThreePartitionInstance => P.items.map (fun x : ℕ => x))
        encThreePartUnary (encList encNat) :=
      ComputableInPolyTime.mapWithInput hitems (unary_to_binary.comp (snd _ _))
    rwa [show (fun P : ThreePartitionInstance => P.items.map (fun x : ℕ => x)) =
        (fun P : ThreePartitionInstance => P.items) from funext fun P => by simp] at hmap
  have hsumBin : ComputableInPolyTime (fun P : ThreePartitionInstance => P.items.sum)
      encThreePartUnary encNat := binary_sum.comp hitemsBin
  have hm := (ComputableInPolyTime.unary_div_const 3).comp hlenU
  have hmB : ComputableInPolyTime
      (fun P : ThreePartitionInstance => (P.items.length / 3) * P.target)
      encThreePartUnary encUnary :=
    (show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 * s.2)
      (encPair encUnary encUnary) encUnary by fun_prop).comp (hm.prod htarget)
  have hmBBin : ComputableInPolyTime
      (fun P : ThreePartitionInstance => (P.items.length / 3) * P.target)
      encThreePartUnary encNat := unary_to_binary.comp hmB
  have hvalid : ComputableInPolyTime threePartValidBool encThreePartUnary encBool := by
    have h1 : ComputableInPolyTime
        (fun P : ThreePartitionInstance =>
          decide (1 ≤ P.items.length) && decide (3 * (P.items.length / 3) = P.items.length) &&
            decide (1 ≤ P.target))
        encThreePartUnary encBool := by
      have h3m : ComputableInPolyTime
          (fun P : ThreePartitionInstance => 3 * (P.items.length / 3))
          encThreePartUnary encUnary :=
        (show ComputableInPolyTime (fun k : ℕ => 3 * k) encUnary encUnary by fun_prop).comp hm
      have ha := (show ComputableInPolyTime (fun k : ℕ => decide (1 ≤ k))
        encUnary encBool by fun_prop).comp hlenU
      have hb := (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
        (encPair encUnary encUnary) encBool by fun_prop).comp (h3m.prod hlenU)
      have hc := (show ComputableInPolyTime (fun k : ℕ => decide (1 ≤ k))
        encUnary encBool by fun_prop).comp htarget
      exact (ha.bool_and' hb).bool_and' hc
    have hall : ComputableInPolyTime
        (fun P : ThreePartitionInstance => P.items.all fun a =>
          decide (P.target < 4 * a ∧ 2 * a < P.target))
        encThreePartUnary encBool := by
      refine ComputableInPolyTime.allWithInput hitems ?_
      have ht' := htarget.comp (fst encThreePartUnary encUnary)
      have ha' := snd encThreePartUnary encUnary
      have h4a := (show ComputableInPolyTime (fun a : ℕ => 4 * a)
        encUnary encUnary by fun_prop).comp ha'
      have h2a := (show ComputableInPolyTime (fun a : ℕ => 2 * a)
        encUnary encUnary by fun_prop).comp ha'
      have hc1 := (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
        (encPair encUnary encUnary) encBool by fun_prop).comp (ht'.prod h4a)
      have hc2 := (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
        (encPair encUnary encUnary) encBool by fun_prop).comp (h2a.prod ht')
      have hand := hc1.bool_and' hc2
      convert hand using 1
      funext p; simp
    have hsumEq : ComputableInPolyTime
        (fun P : ThreePartitionInstance => decide (P.items.sum = (P.items.length / 3) * P.target))
        encThreePartUnary encBool := hsumBin.decide_eq' hmBBin
    have hallValid := (h1.bool_and' hall).bool_and' hsumEq
    convert hallValid using 1
    funext P; unfold threePartValidBool
    exact Bool.eq_iff_iff.mpr (by simp [Bool.and_eq_true, and_assoc]; omega)
  have hrng := (show ComputableInPolyTime List.range encUnary (encList encUnary) by
    fun_prop).comp hm
  have hpre : ComputableInPolyTime
      (fun P : ThreePartitionInstance =>
        (List.range (P.items.length / 3)).map fun t => (⟨0, 1, P.target, t + 1, t + 1⟩ : Debt))
      encThreePartUnary (encList encDebtUnary) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hs1 := (show ComputableInPolyTime (fun t : ℕ => t + 1)
      encUnary encUnary by fun_prop).comp (snd encThreePartUnary encUnary)
    exact encDebtUnary_mk_polyTime (const 0) (const 1)
      (htarget.comp (fst encThreePartUnary encUnary)) hs1 hs1
  have hmid : ComputableInPolyTime
      (fun P : ThreePartitionInstance =>
        P.items.map fun a => (⟨1, 2, a, 1, P.items.length / 3⟩ : Debt))
      encThreePartUnary (encList encDebtUnary) := by
    refine ComputableInPolyTime.mapWithInput hitems ?_
    exact encDebtUnary_mk_polyTime (const 1) (const 2) (snd _ _) (const 1)
      (hm.comp (fst encThreePartUnary encUnary))
  have hsuf : ComputableInPolyTime
      (fun P : ThreePartitionInstance =>
        (List.range (P.items.length / 3)).map fun t => (⟨2, 3, P.target, t + 1, t + 1⟩ : Debt))
      encThreePartUnary (encList encDebtUnary) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hs1 := (show ComputableInPolyTime (fun t : ℕ => t + 1)
      encUnary encUnary by fun_prop).comp (snd encThreePartUnary encUnary)
    exact encDebtUnary_mk_polyTime (const 2) (const 3)
      (htarget.comp (fst encThreePartUnary encUnary)) hs1 hs1
  have hassets : ComputableInPolyTime
      (fun P : ThreePartitionInstance => [(P.items.length / 3) * P.target, 0, 0, 0])
      encThreePartUnary (encList encUnary) := by
    have h := (ComputableInPolyTime.cons encUnary).comp (hmB.prod (const ([0, 0, 0] : List ℕ)))
    dsimp only [Function.comp_def] at h; exact h
  have hinst : ComputableInPolyTime
      (fun P : ThreePartitionInstance =>
        let m := P.items.length / 3; let B := P.target
        (⟨4, ((List.range m).map fun t => ⟨0, 1, B, t + 1, t + 1⟩) ++
          (P.items.map fun a => ⟨1, 2, a, 1, m⟩) ++
          ((List.range m).map fun t => ⟨2, 3, B, t + 1, t + 1⟩),
          [m * B, 0, 0, 0]⟩ : IDMInstance))
      encThreePartUnary encIDMUnary :=
    encIDMUnary_mk_polyTime (const 4) ((hpre.listAppend' hmid).listAppend' hsuf) hassets
  unfold thm6bRed; dsimp only
  exact ComputableInPolyTime.ite hvalid hinst (const thm6NoInstance)

/-- **Theorem 6(b)** (`thm:AoN3path`, `tcs_idm.tex:1619-1665`):
`PerfectScheduling .AoN` restricted to directed paths of length 3 (with unrestricted lifetime `T`)
is strongly NP-complete (NP-complete under unary encoding `encIDMUnary`). -/
theorem theorem6b_perfectScheduling_AoN_path3_strongly_npComplete :
    NPComplete encIDMUnary (PerfectScheduling .AoN ∩ {I | I.IsDirectedPath 3}) := by
  constructor
  · obtain ⟨p, V, hV, hmem⟩ := perfectScheduling_mem_NP_unary .AoN
    have hc : ComputableInPolyTime (isDirectedPathBool 3) encIDMUnary encBool :=
      (computableInPolyTime_isDirectedPathBool 3).comp
        computableInPolyTime_id_encIDMUnary_to_encIDM
    have hV' : ComputableInPolyTime
        (fun x : IDMInstance × List Bool => isDirectedPathBool 3 x.1 && V x)
        (encPair encIDMUnary encBits) encBool :=
      ((hc.comp (fst encIDMUnary encBits)).prod hV).trans
        (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', ?_⟩
    intro I
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true,
      isDirectedPathBool_eq_true_iff, hmem I]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩; exact ⟨w, hwl, hrest, hVw⟩
    · rintro ⟨w, hwl, hrest, hVw⟩; exact ⟨⟨w, hwl, hVw⟩, hrest⟩
  · exact threePartitionUnary_npHard.trans
      ⟨thm6bRed, computableInPolyTime_thm6bRed, fun P => (thm6bRed_mem_iff P).symm⟩

/-- Non-vacuity witness for Theorem 6: `thm6aYesInstance` is an AoN-perfectly-schedulable
directed path of length 3 with `lifetime = 2`. -/
theorem theorem6_nonvacuous :
    thm6aYesInstance ∈ (PerfectScheduling .AoN ∩ {I | I.IsDirectedPath 3 ∧ I.lifetime = 2}) :=
  ⟨thm6aYesInstance_props.1, thm6aYesInstance_props.2⟩

end Papers.arxiv_2403_02198
