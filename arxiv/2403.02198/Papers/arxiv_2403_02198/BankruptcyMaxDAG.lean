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

public import Papers.arxiv_2403_02198.BankruptcyMaxDAGDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private lemma thm7RedCore_debt_cases (G : SubcubicISInstance)
    (e : Fin (thm7RedCore G).1.debts.length) :
    (∃ j < G.edges.length,
      (e.1 = 2 * j ∧ (thm7RedCore G).1.debts[e] =
        ⟨j, G.edges.length + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩) ∨
      (e.1 = 2 * j + 1 ∧ (thm7RedCore G).1.debts[e] =
        ⟨j, G.edges.length + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩)) ∨
    (∃ u < G.numNodes, e.1 = 2 * G.edges.length + u ∧ (thm7RedCore G).1.debts[e] =
      ⟨G.edges.length + u, G.edges.length + G.numNodes + u, 1, 2, 2⟩) := by
  have hlen : (thm7RedCore G).1.debts.length = 2 * G.edges.length + G.numNodes :=
    thm7RedCore_debts_length G
  by_cases hlt : e.1 < 2 * G.edges.length
  · left; refine ⟨e.1 / 2, by omega, ?_⟩
    rcases (show e.1 = 2 * (e.1 / 2) ∨ e.1 = 2 * (e.1 / 2) + 1 by omega) with h | h
    · left; refine ⟨h, ?_⟩
      have heq : (thm7RedCore G).1.debts[e] =
          (thm7RedCore G).1.debts[2 * (e.1 / 2)]'(by omega) := by
        simp only [Fin.getElem_fin]; congr 1
      rw [heq, (thm7RedCore_getElem_edge G (e.1 / 2) (by omega)).1]
    · right; refine ⟨h, ?_⟩
      have heq : (thm7RedCore G).1.debts[e] =
          (thm7RedCore G).1.debts[2 * (e.1 / 2) + 1]'(by omega) := by
        simp only [Fin.getElem_fin]; congr 1
      rw [heq, (thm7RedCore_getElem_edge G (e.1 / 2) (by omega)).2]
  · right; refine ⟨e.1 - 2 * G.edges.length, by omega, by omega, ?_⟩
    have heq : (thm7RedCore G).1.debts[e] =
        (thm7RedCore G).1.debts[2 * G.edges.length + (e.1 - 2 * G.edges.length)]'(by omega) := by
      simp only [Fin.getElem_fin]; congr 1; omega
    rw [heq, thm7RedCore_getElem_vert G (e.1 - 2 * G.edges.length) (by omega)]

private lemma thm7RedCore_sound (variant : PaymentVariant) {G : SubcubicISInstance}
    (hG : G.IsValid) (hn : 1 ≤ G.numNodes) :
    thm7RedCore G ∈ BankruptcyMaximization variant → G ∈ SubcubicIndependentSet := by
  set I := (thm7RedCore G).1
  set n := G.numNodes
  set m := G.edges.length
  have hwf := thm7RedCore_isWellFormed hG
  have hlife : I.lifetime = 2 := (thm7RedCore_restriction hG hn).1
  have hlen : I.debts.length = 2 * m + n := thm7RedCore_debts_length G
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rintro ⟨_, σ, hval, hcnt⟩
  change m + G.target ≤ I.bankruptcyCount σ at hcnt
  -- Every sink `m + n + v` has no outgoing debts, hence is never bankrupt.
  have hsink_nb : ∀ v < n, ¬ I.IsBankrupt σ (m + n + v) := by
    intro v hv ⟨_, e, hdeb, _⟩
    rcases thm7RedCore_debt_cases G e with ⟨j, hj, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, hu, _, hd⟩ <;>
      rw [hd] at hdeb <;> dsimp only at hdeb <;> omega
  -- Step 1: For every edge `j < m`, `q_j` pays total `2` at `t = 1` across `2*j` and `2*j + 1`.
  have hedge_sum2 : ∀ j (hj : j < m), σ (2 * j) 1 + σ (2 * j + 1) 1 = 2 := by
    intro j hj
    let e0 : Fin I.debts.length := ⟨2 * j, by omega⟩
    let e1 : Fin I.debts.length := ⟨2 * j + 1, by omega⟩
    have he0 : I.debts[e0] = ⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩ :=
      (thm7RedCore_getElem_edge G j hj).1
    have he1 : I.debts[e1] = ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩ :=
      (thm7RedCore_getElem_edge G j hj).2
    have hin0 : I.incoming σ j 1 = 0 := by
      dsimp only [IDMInstance.incoming_eq]; apply Finset.sum_eq_zero; intro e _
      have hcr_ne : I.debts[e].creditor ≠ j := by
        rcases thm7RedCore_debt_cases G e with ⟨j', _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
          rw [hd] <;> dsimp only <;> omega
      simp only [hcr_ne, ↓reduceIte]
    have hout_eq : I.outgoing σ j 1 = σ (2 * j) 1 + σ (2 * j + 1) 1 := by
      dsimp only [IDMInstance.outgoing_eq]
      rw [← Finset.sum_subset (s₁ := {e0, e1}) (Finset.subset_univ _),
        Finset.sum_pair (by
          intro h; have := congrArg Fin.val h; dsimp only [e0, e1] at this; omega)]
      · simp [e0, e1, he0, he1]
      · intro e _ hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        have hdeb_ne : I.debts[e].debtor ≠ j := by
          rcases thm7RedCore_debt_cases G e with ⟨j', _, ⟨he, hd⟩ | ⟨he, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
            rw [hd] <;> dsimp only
          · intro h; apply hne.1; exact Fin.ext (by dsimp only [e0]; omega)
          · intro h; apply hne.2; exact Fin.ext (by dsimp only [e1]; omega)
          · omega
        simp only [hdeb_ne, ↓reduceIte]
    have hcash1 : I.cash σ j 1 = 2 - (σ (2 * j) 1 + σ (2 * j + 1) 1) := by
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
      rw [hIcc1, Finset.sum_singleton, thm7RedCore_initAsset,
        ite_eq_left_iff.mpr (fun h => absurd hj h), hin0, hout_eq]
      simp only [Nat.cast_ofNat]; ring
    have hnn : 0 ≤ I.cash σ j 1 :=
      hval.2.1 j (by dsimp only [I, thm7RedCore_eq]; omega) 1 (by rw [hlife]; decide)
    have hle2 : σ (2 * j) 1 + σ (2 * j + 1) 1 ≤ 2 := by linarith
    have h0nn : 0 ≤ σ (2 * j) 1 := hval.1.nonneg e0 le_rfl (by rw [hlife]; decide)
    have h1nn : 0 ≤ σ (2 * j + 1) 1 := hval.1.nonneg e1 le_rfl (by rw [hlife]; decide)
    by_contra hne
    have hlt2 : σ (2 * j) 1 + σ (2 * j + 1) 1 < 2 := lt_of_le_of_ne hle2 hne
    have hov0 : I.IsOverdue σ e0 1 := by
      refine ⟨by rw [he0], by rw [hlife]; decide, ?_⟩
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, he0]
      dsimp only [e0]; norm_num; linarith
    have hnw := hval.2.2.2.2 j (by dsimp only [I, thm7RedCore_eq]; omega) 1
    apply hnw
    refine ⟨le_rfl, by rw [hlife]; decide, e0, by rw [he0], hov0, ?_⟩
    cases variant with
    | PP => simpa [IDMInstance.cash_eq] using (show 0 < I.cash σ j 1 by linarith)
    | FP => simpa [IDMInstance.cash_eq] using (show 0 < I.cash σ j 1 by linarith)
    | AoN =>
      have h0a := hval.1 e0 1 le_rfl (by rw [hlife]; decide)
      have h1a := hval.1 e1 1 le_rfl (by rw [hlife]; decide)
      rw [he0] at h0a; rw [he1] at h1a
      dsimp only [e0, e1] at h0a h1a
      norm_num at h0a h1a
      rcases h0a with h0z | h0t <;> rcases h1a with h1z | h1t
      · rw [he0]; dsimp only; rw [show I.cashWithBailout (fun _ => 0) σ j 1 = I.cash σ j 1 from
          rfl, hcash1, h0z, h1z]; norm_num
      · linarith
      · linarith
      · linarith
  -- Step 2: If vertex `u < n` receives `≥ 1` at `t = 1`, then `m + u` is NOT bankrupt.
  have hrecv_nb : ∀ u (hu : u < n), (1 : ℚ) ≤ I.incoming σ (m + u) 1 →
      ¬ I.IsBankrupt σ (m + u) := by
    intro u hu hin1 ⟨t, e, hdeb, hdl, htT, hlt⟩
    have hde_pair : e.1 = 2 * m + u ∧ I.debts[e] = ⟨m + u, m + n + u, 1, 2, 2⟩ := by
      rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u', _, he, hd⟩ <;>
        rw [hd] at hdeb <;> dsimp only at hdeb
      · omega
      · omega
      · have : u' = u := by omega
        subst this; exact ⟨he, hd⟩
    obtain ⟨he_eq, hde⟩ := hde_pair
    have ht2 : t = 2 := by rw [hde] at hdl; dsimp only at hdl; rw [hlife] at htT; omega
    subst ht2
    have hσ1 : σ e.1 1 = 0 := hval.2.2.2.1 e 1 le_rfl (by rw [hde]; dsimp only; omega)
    have hpaid : IDMInstance.paidBy σ e.1 2 = σ e.1 2 := by
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair (by decide), hσ1, zero_add]
    rw [hpaid, hde] at hlt; dsimp only at hlt; norm_num at hlt
    have hin2_nn : 0 ≤ I.incoming σ (m + u) 2 := Finset.sum_nonneg fun e' _ => by
      split_ifs
      · exact hval.1.nonneg e' (by decide) (by rw [hlife])
      · exact le_rfl
    have he_uniq : ∀ e' : Fin I.debts.length, I.debts[e'].debtor = m + u → e' = e := by
      intro e' hd'
      rcases thm7RedCore_debt_cases G e' with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u', _, he', hd⟩ <;>
        rw [hd] at hd' <;> dsimp only at hd'
      · omega
      · omega
      · exact Fin.ext (by omega)
    have hout1 : I.outgoing σ (m + u) 1 = 0 := by
      dsimp only [IDMInstance.outgoing_eq]; apply Finset.sum_eq_zero; intro e' _
      by_cases hd' : I.debts[e'].debtor = m + u
      · rw [he_uniq e' hd']; simp only [hσ1, ite_self]
      · simp only [hd', ↓reduceIte]
    have hout2 : I.outgoing σ (m + u) 2 = σ e.1 2 := by
      dsimp only [IDMInstance.outgoing_eq]
      rw [Finset.sum_eq_single e]
      · simp only [hdeb, ↓reduceIte]
      · intro e' _ hne
        have hd' : I.debts[e'].debtor ≠ m + u := fun h => hne (he_uniq e' h)
        simp only [hd', ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ e) h
    have hcash2 : I.cash σ (m + u) 2 =
        I.incoming σ (m + u) 1 + I.incoming σ (m + u) 2 - σ e.1 2 := by
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
      rw [hIcc2, Finset.sum_pair (by decide), thm7RedCore_initAsset,
        ite_eq_right_iff.mpr (fun h => by omega), hout1, hout2]
      simp only [Nat.cast_zero, add_zero, zero_add, sub_zero]; ring
    have hnw := hval.2.2.2.2 (m + u) (by dsimp only [I, thm7RedCore_eq]; omega) 2
    apply hnw
    refine ⟨by decide, by rw [hlife], e, hdeb,
      ⟨hdl, htT, by rw [hpaid, hde]; simpa using hlt⟩, ?_⟩
    cases variant with
    | PP => simpa [IDMInstance.cash_eq] using (show 0 < I.cash σ (m + u) 2 by linarith)
    | FP => simpa [IDMInstance.cash_eq] using (show 0 < I.cash σ (m + u) 2 by linarith)
    | AoN =>
      have haon := hval.1 e 2 (by decide) (by rw [hlife])
      rw [hde] at haon; dsimp only at haon
      rcases haon with h0 | h1
      · rw [hde]; dsimp only
        rw [show I.cashWithBailout (fun _ => 0) σ (m + u) 2 = I.cash σ (m + u) 2 from rfl,
          hcash2, h0]; norm_num; linarith
      · norm_num at h1; linarith
  -- Step 3: Extract independent set `S = {v < n | I.IsBankrupt σ (m + v)}`.
  classical
  let S : Finset ℕ := (Finset.range n).filter fun v => I.IsBankrupt σ (m + v)
  refine ⟨hG, S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1, ?_, ?_⟩
  · -- `G.target ≤ S.card`
    have hsub : (Finset.range I.numNodes).filter (fun v => I.IsBankrupt σ v) ⊆
        Finset.range m ∪ S.image (fun v => m + v) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, S, Finset.mem_filter]
      by_cases hvm : v < m
      · exact Or.inl hvm
      · right
        by_cases hvn : v < m + n
        · exact ⟨v - m, ⟨by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact hv.2⟩, by omega⟩
        · exfalso
          have hv' : v - (m + n) < n := by dsimp only [I, thm7RedCore_eq] at hv; omega
          have heq : m + n + (v - (m + n)) = v := by omega
          exact hsink_nb (v - (m + n)) hv' (by rw [heq]; exact hv.2)
    have hle := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (Finset.range m) (S.image (fun v => m + v))
    have himg : (S.image (fun v => m + v)).card = S.card :=
      Finset.card_image_of_injective S fun _ _ h => by omega
    rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
    rw [Finset.card_range, himg] at hle2
    omega
  · -- `S` is an independent set of `G`!
    intro e he ⟨huS, hwS⟩
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp he
    have hgetD : G.edges.getD j (0, 0) = e := by rw [List.getD_eq_getElem _ _ hj, hjeq]
    have hsum := hedge_sum2 j hj
    have hge1 : (1 : ℚ) ≤ σ (2 * j) 1 ∨ (1 : ℚ) ≤ σ (2 * j + 1) 1 := by
      by_contra hlt; push Not at hlt; linarith
    have hin_ge : ∀ (idx : Fin I.debts.length) (w : ℕ), I.debts[idx].creditor = w →
        σ idx.1 1 ≤ I.incoming σ w 1 := by
      intro idx w hcr
      dsimp only [IDMInstance.incoming_eq]
      have hterm : (if I.debts[idx].creditor = w then σ idx.1 1 else 0) ≤
          ∑ e' : Fin I.debts.length, if I.debts[e'].creditor = w then σ e'.1 1 else 0 :=
        Finset.single_le_sum
          (f := fun e' : Fin I.debts.length => if I.debts[e'].creditor = w then σ e'.1 1 else 0)
          (fun e' _ => by
            split_ifs
            · exact hval.1.nonneg e' le_rfl (by rw [hlife]; decide)
            · exact le_rfl) (Finset.mem_univ idx)
      rw [ite_eq_left_iff.mpr (fun h => absurd hcr h)] at hterm
      exact hterm
    rcases hge1 with h1 | h2
    · let e0 : Fin I.debts.length := ⟨2 * j, by omega⟩
      have hcr : I.debts[e0].creditor = m + e.1 := by
        change (I.debts[2 * j]'(by omega)).creditor = _
        rw [(thm7RedCore_getElem_edge G j hj).1, hgetD]
      have hin1 := h1.trans (hin_ge e0 (m + e.1) hcr)
      exact hrecv_nb e.1 (Finset.mem_range.mp (Finset.mem_filter.mp huS).1) hin1
        (Finset.mem_filter.mp huS).2
    · let e1 : Fin I.debts.length := ⟨2 * j + 1, by omega⟩
      have hcr : I.debts[e1].creditor = m + e.2 := by
        change (I.debts[2 * j + 1]'(by omega)).creditor = _
        rw [(thm7RedCore_getElem_edge G j hj).2, hgetD]
      have hin1 := h2.trans (hin_ge e1 (m + e.2) hcr)
      exact hrecv_nb e.2 (Finset.mem_range.mp (Finset.mem_filter.mp hwS).1) hin1
        (Finset.mem_filter.mp hwS).2

private lemma thm7RedCore_complete (variant : PaymentVariant) {G : SubcubicISInstance}
    (hG : G.IsValid) (hn : 1 ≤ G.numNodes) :
    G ∈ SubcubicIndependentSet → thm7RedCore G ∈ BankruptcyMaximization variant := by
  set I := (thm7RedCore G).1
  set n := G.numNodes
  set m := G.edges.length
  have hwf := thm7RedCore_isWellFormed hG
  have hlife : I.lifetime = 2 := (thm7RedCore_restriction hG hn).1
  have hlen : I.debts.length = 2 * m + n := thm7RedCore_debts_length G
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  -- `≥ m + S.card ≥ m + G.target` bankruptcies!
  classical
  rintro ⟨_, S, hSlt, hScard, hSind⟩
  -- For edge `j`, pick the endpoint NOT in `S` (preferring `e.1` if `e.1 ∉ S`).
  let payFirst (j : ℕ) : Bool := decide ((G.edges.getD j (0, 0)).1 ∉ S)
  -- Whether vertex `v` receives a payment of `2` from at least one edge at `t = 1`.
  let vertFunded (v : ℕ) : Bool :=
    (List.range m).any fun j =>
      let e := G.edges.getD j (0, 0)
      if payFirst j then decide (e.1 = v) else decide (e.2 = v)
  let σ : Schedule := fun e t =>
    if e < 2 * m then
      if t = 1 then
        let j := e / 2
        if e % 2 = 0 then (if payFirst j then 2 else 0)
        else (if payFirst j then 0 else 2)
      else 0
    else if e < 2 * m + n then
      if t = 2 ∧ vertFunded (e - 2 * m) then 1 else 0
    else 0
  have hfunded_not_S : ∀ v ∈ S, vertFunded v = false := by
    intro v hv
    unfold vertFunded
    rw [Bool.eq_false_iff]; intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨j, hj, hmatch⟩
    have hj' := List.mem_range.mp hj
    have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    cases hpf : payFirst j
    · simp only [hpf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hmatch
      have hin1 : (G.edges.getD j (0, 0)).1 ∈ S := by
        unfold payFirst at hpf; simpa using hpf
      exact hSind _ he_mem ⟨hin1, hmatch ▸ hv⟩
    · simp only [hpf, ↓reduceIte, decide_eq_true_eq] at hmatch
      have hnotS : (G.edges.getD j (0, 0)).1 ∉ S := of_decide_eq_true hpf
      exact hnotS (hmatch ▸ hv)
  have hmv : I.MeetsVariant variant σ := by
    intro e t _ _
    rcases thm7RedCore_debt_cases G e with ⟨j, hj, ⟨he, hd⟩ | ⟨he, hd⟩⟩ | ⟨u, hu, he, hd⟩
    · have hlt : e.1 < 2 * m := by omega
      cases variant with
      | AoN =>
        rw [hd]; dsimp only [σ]; simp only [hlt, ↓reduceIte, Nat.cast_ofNat]
        split_ifs <;> simp
      | PP =>
        dsimp only [σ]; simp only [hlt, ↓reduceIte]
        split_ifs <;> first | exact ⟨2, Nat.cast_ofNat.symm⟩ | exact ⟨0, Nat.cast_zero.symm⟩
      | FP =>
        dsimp only [σ]; simp only [hlt, ↓reduceIte]; split_ifs <;> norm_num
    · have hlt : e.1 < 2 * m := by omega
      cases variant with
      | AoN =>
        rw [hd]; dsimp only [σ]; simp only [hlt, ↓reduceIte, Nat.cast_ofNat]
        split_ifs <;> simp
      | PP =>
        dsimp only [σ]; simp only [hlt, ↓reduceIte]
        split_ifs <;> first | exact ⟨2, Nat.cast_ofNat.symm⟩ | exact ⟨0, Nat.cast_zero.symm⟩
      | FP =>
        dsimp only [σ]; simp only [hlt, ↓reduceIte]; split_ifs <;> norm_num
    · have hlt : ¬ e.1 < 2 * m := by omega
      have hlt2 : e.1 < 2 * m + n := by omega
      cases variant with
      | AoN =>
        rw [hd]; dsimp only [σ]; simp only [hlt, hlt2, ↓reduceIte, Nat.cast_one]
        split_ifs <;> simp
      | PP =>
        dsimp only [σ]; simp only [hlt, hlt2, ↓reduceIte]
        split_ifs <;> first | exact ⟨1, Nat.cast_one.symm⟩ | exact ⟨0, Nat.cast_zero.symm⟩
      | FP =>
        dsimp only [σ]; simp only [hlt, hlt2, ↓reduceIte]; split_ifs <;> norm_num
  have hin_edge_zero : ∀ j < m, ∀ t, I.incoming σ j t = 0 := by
    intro j hj t; dsimp only [IDMInstance.incoming_eq]; apply Finset.sum_eq_zero; intro e _
    have hcr : I.debts[e].creditor ≠ j := by
      rcases thm7RedCore_debt_cases G e with ⟨j', _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
        rw [hd] <;> dsimp only <;> omega
    simp only [hcr, ↓reduceIte]
  have hout_edge : ∀ j (hj : j < m) t, I.outgoing σ j t = if t = 1 then 2 else 0 := by
    intro j hj t
    let e0 : Fin I.debts.length := ⟨2 * j, by omega⟩
    let e1 : Fin I.debts.length := ⟨2 * j + 1, by omega⟩
    have he0 : I.debts[e0] = ⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩ :=
      (thm7RedCore_getElem_edge G j hj).1
    have he1 : I.debts[e1] = ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩ :=
      (thm7RedCore_getElem_edge G j hj).2
    dsimp only [IDMInstance.outgoing_eq]
    rw [← Finset.sum_subset (s₁ := {e0, e1}) (Finset.subset_univ _),
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp only [e0, e1] at this; omega)]
    · simp only [he0, he1, ↓reduceIte, e0, e1, σ, show 2 * j < 2 * m by omega,
        show 2 * j + 1 < 2 * m by omega, show (2 * j) / 2 = j by omega,
        show (2 * j + 1) / 2 = j by omega, show (2 * j) % 2 = 0 by omega,
        show (2 * j + 1) % 2 ≠ 0 by omega]
      by_cases ht1 : t = 1 <;> by_cases hp : payFirst j = true <;> simp [ht1, hp]
    · intro e _ hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      have hdeb : I.debts[e].debtor ≠ j := by
        rcases thm7RedCore_debt_cases G e with ⟨j', _, ⟨he, hd⟩ | ⟨he, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
          rw [hd] <;> dsimp only
        · intro h; apply hne.1; exact Fin.ext (by dsimp only [e0]; omega)
        · intro h; apply hne.2; exact Fin.ext (by dsimp only [e1]; omega)
        · omega
      simp only [hdeb, ↓reduceIte]
  have hin_vert1_iff : ∀ v < n,
      (vertFunded v = true → (2 : ℚ) ≤ I.incoming σ (m + v) 1) ∧
      (vertFunded v = false → I.incoming σ (m + v) 1 = 0) := by
    intro v hv
    constructor
    · intro hf
      unfold vertFunded at hf; rw [List.any_eq_true] at hf
      rcases hf with ⟨j, hj, hmatch⟩
      have hj' := List.mem_range.mp hj
      cases hpf : payFirst j
      · simp only [hpf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hmatch
        let e1 : Fin I.debts.length := ⟨2 * j + 1, by omega⟩
        have hcr : I.debts[e1].creditor = m + v := by
          change (I.debts[2 * j + 1]'(by omega)).creditor = m + v
          rw [(thm7RedCore_getElem_edge G j hj').2, hmatch]
        have hterm : (if I.debts[e1].creditor = m + v then σ e1.1 1 else 0) ≤
            I.incoming σ (m + v) 1 :=
          Finset.single_le_sum
            (f := fun e' : Fin I.debts.length =>
              if I.debts[e'].creditor = m + v then σ e'.1 1 else 0)
            (fun e' _ => by
              split_ifs
              · exact hmv.nonneg e' le_rfl (by omega)
              · exact le_rfl)
            (Finset.mem_univ e1)
        have hv2 : σ e1.1 1 = 2 := by
          simp [e1, σ, show 2 * j + 1 < 2 * m by omega, show (2 * j + 1) / 2 = j by omega, hpf]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcr h), hv2] at hterm; exact hterm
      · simp only [hpf, ↓reduceIte, decide_eq_true_eq] at hmatch
        let e0 : Fin I.debts.length := ⟨2 * j, by omega⟩
        have hcr : I.debts[e0].creditor = m + v := by
          change (I.debts[2 * j]'(by omega)).creditor = m + v
          rw [(thm7RedCore_getElem_edge G j hj').1, hmatch]
        have hterm : (if I.debts[e0].creditor = m + v then σ e0.1 1 else 0) ≤
            I.incoming σ (m + v) 1 :=
          Finset.single_le_sum
            (f := fun e' : Fin I.debts.length =>
              if I.debts[e'].creditor = m + v then σ e'.1 1 else 0)
            (fun e' _ => by
              split_ifs
              · exact hmv.nonneg e' le_rfl (by omega)
              · exact le_rfl)
            (Finset.mem_univ e0)
        have hv2 : σ e0.1 1 = 2 := by
          simp [e0, σ, show 2 * j < 2 * m by omega, show (2 * j) / 2 = j by omega, hpf]
        rw [ite_eq_left_iff.mpr (fun h => absurd hcr h), hv2] at hterm; exact hterm
    · intro hnf
      dsimp only [IDMInstance.incoming_eq]; apply Finset.sum_eq_zero; intro e _
      rcases thm7RedCore_debt_cases G e with ⟨j, hj, ⟨he, hd⟩ | ⟨he, hd⟩⟩ | ⟨u, _, _, hd⟩
      · have hno : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
            else decide ((G.edges.getD j (0, 0)).2 = v)) = false := by
          by_contra ht
          have ht' : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
              else decide ((G.edges.getD j (0, 0)).2 = v)) = true := by
            cases h : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
              else decide ((G.edges.getD j (0, 0)).2 = v)) <;> simp_all
          have hvf : vertFunded v = true :=
            List.any_eq_true.mpr ⟨j, List.mem_range.mpr (show j < m from hj), ht'⟩
          rw [hnf] at hvf; cases hvf
        rw [hd]; dsimp only
        cases hpf : payFirst j
        · simp [σ, he, show 2 * j < 2 * m by omega, show (2 * j) / 2 = j by omega, hpf]
        · simp only [hpf, ↓reduceIte, decide_eq_false_iff_not] at hno
          simp only [show G.edges.length + (G.edges.getD j (0, 0)).1 ≠ m + v by omega, ↓reduceIte]
      · have hno : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
            else decide ((G.edges.getD j (0, 0)).2 = v)) = false := by
          by_contra ht
          have ht' : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
              else decide ((G.edges.getD j (0, 0)).2 = v)) = true := by
            cases h : (if payFirst j then decide ((G.edges.getD j (0, 0)).1 = v)
              else decide ((G.edges.getD j (0, 0)).2 = v)) <;> simp_all
          have hvf : vertFunded v = true :=
            List.any_eq_true.mpr ⟨j, List.mem_range.mpr (show j < m from hj), ht'⟩
          rw [hnf] at hvf; cases hvf
        rw [hd]; dsimp only
        cases hpf : payFirst j
        · simp only [hpf, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hno
          simp only [show G.edges.length + (G.edges.getD j (0, 0)).2 ≠ m + v by omega, ↓reduceIte]
        · simp [σ, he, show 2 * j + 1 < 2 * m by omega, show (2 * j + 1) / 2 = j by omega, hpf]
      · rw [hd]; dsimp only
        simp only [show G.edges.length + G.numNodes + u ≠ m + v by omega, ↓reduceIte]
  have hin_vert2_zero : ∀ v < n, I.incoming σ (m + v) 2 = 0 := by
    intro v hv; dsimp only [IDMInstance.incoming_eq]; apply Finset.sum_eq_zero; intro e _
    rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨he, _⟩ | ⟨he, _⟩⟩ | ⟨u, _, _, hd⟩
    · simp [σ, show e.1 < 2 * m by omega]
    · simp [σ, show e.1 < 2 * m by omega]
    · rw [hd]; dsimp only
      simp only [show G.edges.length + G.numNodes + u ≠ m + v by omega, ↓reduceIte]
  have hout_vert : ∀ v (hv : v < n) t,
      I.outgoing σ (m + v) t = if t = 2 ∧ vertFunded v then 1 else 0 := by
    intro v hv t
    let ev : Fin I.debts.length := ⟨2 * m + v, by omega⟩
    dsimp only [IDMInstance.outgoing_eq]
    rw [Finset.sum_eq_single ev]
    · have hdeb : I.debts[ev].debtor = m + v := by
        change (I.debts[2 * m + v]'(by omega)).debtor = m + v
        rw [thm7RedCore_getElem_vert G v hv]
      rw [ite_eq_left_iff.mpr (fun h => absurd hdeb h)]
      dsimp only [ev, σ]
      simp only [show ¬ (2 * m + v < 2 * m) by omega, show 2 * m + v < 2 * m + n by omega,
        Nat.add_sub_cancel_left, ↓reduceIte]
    · intro e' _ hne
      have hdeb : I.debts[e'].debtor ≠ m + v := by
        rcases thm7RedCore_debt_cases G e' with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, he', hd⟩ <;>
          rw [hd] <;> dsimp only
        · omega
        · omega
        · intro h; exact hne (Fin.ext (by dsimp only [ev]; omega))
      simp only [hdeb, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ ev) h
  have hout_sink : ∀ v < n, ∀ t, I.outgoing σ (m + n + v) t = 0 := by
    intro v hv t; dsimp only [IDMInstance.outgoing_eq]; apply Finset.sum_eq_zero; intro e _
    have hdeb : I.debts[e].debtor ≠ m + n + v := by
      rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
        rw [hd] <;> dsimp only <;> omega
    simp only [hdeb, ↓reduceIte]
  have hvalid : I.IsValidSchedule variant σ := by
    refine ⟨hmv, ?_, ?_, ?_, ?_⟩
    · intro v hv t ht
      rw [hlife] at ht
      by_cases hvm : v < m
      · interval_cases t
        · rw [I.cashWithBailout_zero, add_zero]; exact Nat.cast_nonneg (α := ℚ) _
        · dsimp only [IDMInstance.cashWithBailout_eq]
          rw [hIcc1, Finset.sum_singleton, thm7RedCore_initAsset,
            ite_eq_left_iff.mpr (fun h => absurd hvm h), hin_edge_zero v hvm 1, hout_edge v hvm 1]
          norm_num
        · dsimp only [IDMInstance.cashWithBailout_eq]
          rw [hIcc2, Finset.sum_pair (by decide), thm7RedCore_initAsset,
            ite_eq_left_iff.mpr (fun h => absurd hvm h), hin_edge_zero v hvm 1,
            hin_edge_zero v hvm 2, hout_edge v hvm 1, hout_edge v hvm 2]
          norm_num
      · by_cases hvn : v < m + n
        · set v0 := v - m
          have hv0 : v0 < n := by omega
          have hveq : v = m + v0 := by omega
          rw [hveq]
          interval_cases t
          · rw [I.cashWithBailout_zero]; simp
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc1, Finset.sum_singleton, thm7RedCore_initAsset,
              ite_eq_right_iff.mpr (fun h => by omega), hout_vert v0 hv0 1]
            have hin_nn : 0 ≤ I.incoming σ (m + v0) 1 := Finset.sum_nonneg fun e' _ => by
              split_ifs
              · exact hmv.nonneg e' le_rfl (by omega)
              · exact le_rfl
            simp; linarith
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc2, Finset.sum_pair (by decide), thm7RedCore_initAsset,
              ite_eq_right_iff.mpr (fun h => by omega), hin_vert2_zero v0 hv0,
              hout_vert v0 hv0 1, hout_vert v0 hv0 2]
            cases hf : vertFunded v0
            · rw [(hin_vert1_iff v0 hv0).2 hf]; norm_num
            · have := (hin_vert1_iff v0 hv0).1 hf; simp; linarith
        · set v0 := v - (m + n)
          have hv0 : v0 < n := by dsimp only [I, thm7RedCore_eq] at hv; omega
          have hveq : v = m + n + v0 := by omega
          rw [hveq]
          dsimp only [IDMInstance.cashWithBailout_eq]
          have hnn : 0 ≤ ∑ τ ∈ Finset.Icc 1 t,
              (I.incoming σ (m + n + v0) τ - I.outgoing σ (m + n + v0) τ) :=
            Finset.sum_nonneg fun τ hτ => by
              rw [hout_sink v0 hv0 τ, sub_zero]
              exact Finset.sum_nonneg fun e' _ => by
                split_ifs
                · exact hmv.nonneg e' (Finset.mem_Icc.mp hτ).1
                    ((Finset.mem_Icc.mp hτ).2.trans (by omega))
                · exact le_rfl
          have ha := Nat.cast_nonneg (α := ℚ) (I.initAsset (m + n + v0))
          linarith
    · intro e; dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
      rw [hlife, hIcc2, Finset.sum_pair (by decide)]
      rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨he, hd⟩ | ⟨he, hd⟩⟩ | ⟨u, _, he, hd⟩
      · rw [hd]; dsimp only [σ]
        simp only [show e.1 < 2 * m by omega, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, Nat.cast_ofNat]
        split_ifs <;> norm_num
      · rw [hd]; dsimp only [σ]
        simp only [show e.1 < 2 * m by omega, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, Nat.cast_ofNat]
        split_ifs <;> norm_num
      · rw [hd]; dsimp only [σ]
        simp only [show ¬ e.1 < 2 * m by omega, show e.1 < 2 * m + n by omega, ↓reduceIte,
          show (1 : ℕ) ≠ 2 by decide, false_and, Nat.cast_one]
        split_ifs <;> norm_num
    · intro e t ht1 hlt
      rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, he, hd⟩
      · rw [hd] at hlt; dsimp only at hlt; omega
      · rw [hd] at hlt; dsimp only at hlt; omega
      · rw [hd] at hlt; dsimp only at hlt
        have ht1' : t = 1 := by omega
        subst ht1'; simp [σ, show ¬ e.1 < 2 * m by omega, show e.1 < 2 * m + n by omega]
    · intro v hv t ⟨ht1, htT, e, hdeb, ⟨hdl, _, hlt⟩, hcash⟩
      rw [hlife] at htT
      by_cases hvm : v < m
      · have hc0 : I.cashWithBailout (fun _ => 0) σ v t = 0 := by
          interval_cases t
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc1, Finset.sum_singleton, thm7RedCore_initAsset,
              ite_eq_left_iff.mpr (fun h => absurd hvm h), hin_edge_zero v hvm 1, hout_edge v hvm 1]
            norm_num
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc2, Finset.sum_pair (by decide), thm7RedCore_initAsset,
              ite_eq_left_iff.mpr (fun h => absurd hvm h), hin_edge_zero v hvm 1,
              hin_edge_zero v hvm 2, hout_edge v hvm 1, hout_edge v hvm 2]
            norm_num
        rw [hc0] at hcash
        cases variant with
        | AoN =>
          have hpos : (1 : ℚ) ≤ (I.debts[e].amount : ℚ) := by
            exact_mod_cast (hwf.2 _ (List.getElem_mem e.2)).2.2.1
          linarith
        | PP => linarith
        | FP => linarith
      · by_cases hvn : v < m + n
        · set v0 := v - m
          have hv0 : v0 < n := by omega
          have hde_pair : e.1 = 2 * m + v0 ∧ I.debts[e] = ⟨m + v0, m + n + v0, 1, 2, 2⟩ := by
            rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u', _, he, hd⟩ <;>
              rw [hd] at hdeb <;> dsimp only at hdeb
            · omega
            · omega
            · have : u' = v0 := by omega
              subst this; exact ⟨he, hd⟩
          obtain ⟨he_eq, hde⟩ := hde_pair
          have ht2 : t = 2 := by rw [hde] at hdl; dsimp only at hdl; omega
          subst ht2
          cases hf : vertFunded v0
          · have hc0 : I.cashWithBailout (fun _ => 0) σ v 2 = 0 := by
              have hveq : v = m + v0 := by omega
              rw [hveq]; dsimp only [IDMInstance.cashWithBailout_eq]
              rw [hIcc2, Finset.sum_pair (by decide), thm7RedCore_initAsset,
                ite_eq_right_iff.mpr (fun h => by omega), (hin_vert1_iff v0 hv0).2 hf,
                hin_vert2_zero v0 hv0, hout_vert v0 hv0 1, hout_vert v0 hv0 2, hf]
              norm_num
            rw [hc0] at hcash
            cases variant with
            | AoN => rw [hde] at hcash; dsimp only at hcash; norm_num at hcash
            | PP => linarith
            | FP => linarith
          · dsimp only [IDMInstance.paidBy_eq] at hlt
            rw [hIcc2, Finset.sum_pair (by decide), hde] at hlt
            simp only [he_eq, σ, show ¬ (2 * m + v0 < 2 * m) by omega,
              show 2 * m + v0 < 2 * m + n by omega, Nat.add_sub_cancel_left, hf, and_true,
              ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, zero_add, Nat.cast_one] at hlt
            linarith
        · exfalso
          have hv0 : v - (m + n) < n := by dsimp only [I, thm7RedCore_eq] at hv; omega
          rcases thm7RedCore_debt_cases G e with ⟨j, _, ⟨_, hd⟩ | ⟨_, hd⟩⟩ | ⟨u, _, _, hd⟩ <;>
            rw [hd] at hdeb <;> dsimp only at hdeb <;> omega
  -- Now count bankruptcies: all `j < m` AND all `m + v` for `v ∈ S` are bankrupt!
  refine ⟨hwf, σ, hvalid, ?_⟩
  rw [IDMInstance.bankruptcyCount_eq_card]
  have hsub : Finset.range m ∪ S.image (fun v => m + v) ⊆
      (Finset.range I.numNodes).filter (fun v => I.IsBankrupt σ v) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with hjm | ⟨v, hvS, rfl⟩
    · refine ⟨by dsimp only [I, thm7RedCore_eq]; omega, 1, ?_⟩
      by_cases hpf : payFirst x = true
      · refine ⟨⟨2 * x + 1, by omega⟩, ?_, ?_, by omega, ?_⟩
        · change (I.debts[2 * x + 1]'(by omega)).debtor = x
          rw [(thm7RedCore_getElem_edge G x hjm).2]
        · change (I.debts[2 * x + 1]'(by omega)).deadline ≤ 1
          rw [(thm7RedCore_getElem_edge G x hjm).2]
        · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
          change σ (2 * x + 1) 1 < ((I.debts[2 * x + 1]'(by omega)).amount : ℚ)
          rw [(thm7RedCore_getElem_edge G x hjm).2]
          simp [σ, show 2 * x + 1 < 2 * m by omega, show (2 * x + 1) / 2 = x by omega, hpf]
      · refine ⟨⟨2 * x, by omega⟩, ?_, ?_, by omega, ?_⟩
        · change (I.debts[2 * x]'(by omega)).debtor = x
          rw [(thm7RedCore_getElem_edge G x hjm).1]
        · change (I.debts[2 * x]'(by omega)).deadline ≤ 1
          rw [(thm7RedCore_getElem_edge G x hjm).1]
        · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
          change σ (2 * x) 1 < ((I.debts[2 * x]'(by omega)).amount : ℚ)
          rw [(thm7RedCore_getElem_edge G x hjm).1]
          simp [σ, show 2 * x < 2 * m by omega, show (2 * x) / 2 = x by omega, hpf]
    · have hvn := hSlt v hvS
      have hnf := hfunded_not_S v hvS
      refine ⟨by dsimp only [I, thm7RedCore_eq]; omega, 2, ⟨2 * m +
        v, by omega⟩, ?_, ?_, by omega, ?_⟩
      · change (I.debts[2 * m + v]'(by omega)).debtor = m + v
        rw [thm7RedCore_getElem_vert G v hvn]
      · change (I.debts[2 * m + v]'(by omega)).deadline ≤ 2
        rw [thm7RedCore_getElem_vert G v hvn]
      · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair (by decide)]
        change σ (2 * m + v) 1 + σ (2 * m + v) 2 < ((I.debts[2 * m + v]'(by omega)).amount : ℚ)
        rw [thm7RedCore_getElem_vert G v hvn]
        simp [σ, show ¬ (2 * m + v < 2 * m) by omega, show 2 * m + v < 2 * m + n by omega, hnf]
  have hdisj : Disjoint (Finset.range m) (S.image (fun v => m + v)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_image] at hx2
    rcases hx2 with ⟨_, _, rfl⟩; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range,
    Finset.card_image_of_injective S fun _ _ h => by omega] at hcard
  dsimp only [thm7RedCore_eq, I, m] at hcard ⊢; omega

private lemma thm7RedCore_mem_iff (variant : PaymentVariant) {G : SubcubicISInstance}
    (hG : G.IsValid) (hn : 1 ≤ G.numNodes) :
    thm7RedCore G ∈ BankruptcyMaximization variant ↔ G ∈ SubcubicIndependentSet :=
  ⟨thm7RedCore_sound variant hG hn, thm7RedCore_complete variant hG hn⟩

private lemma computableInPolyTime_thm7Reduction :
    ComputableInPolyTime thm7Reduction encSubcubicIS encIDMBound := by
  have hcore : ComputableInPolyTime thm7RedCore encSubcubicIS encIDMBound := by
    change ComputableInPolyTime (fun G => thm7RedCore G) encSubcubicIS encIDMBound
    dsimp only [thm7RedCore_eq]
    have hnumU : ComputableInPolyTime (fun G : SubcubicISInstance => G.numNodes)
        encSubcubicIS encUnary := encSubcubicIS_numNodes_polyTime (by fun_prop)
    have hedges : ComputableInPolyTime (fun G : SubcubicISInstance => G.edges)
        encSubcubicIS (encList (encPair encNat encNat)) :=
          encSubcubicIS_edges_polyTime (by fun_prop)
    have hmU : ComputableInPolyTime (fun G : SubcubicISInstance => G.edges.length)
        encSubcubicIS encUnary :=
      (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hedges
    have hmB : ComputableInPolyTime (fun G : SubcubicISInstance => G.edges.length)
        encSubcubicIS encNat := unary_to_binary.comp hmU
    have htar : ComputableInPolyTime (fun G : SubcubicISInstance => G.target)
        encSubcubicIS encNat := encSubcubicIS_target_polyTime (by fun_prop)
    have hnumNodes : ComputableInPolyTime (fun G : SubcubicISInstance => G.edges.length +
      2 * G.numNodes)
        encSubcubicIS encNat :=
      unary_to_binary.comp ((show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 2 * p.2)
        (encPair encUnary encUnary) encUnary by fun_prop).comp (hmU.prod hnumU))
    have hedgeDebts : ComputableInPolyTime
        (fun G : SubcubicISInstance =>
          (List.range G.edges.length).flatMap fun j =>
            let e := G.edges.getD j (0, 0)
            [⟨j, G.edges.length + e.1, 2, 1, 1⟩, ⟨j, G.edges.length + e.2, 2, 1, 1⟩])
        encSubcubicIS (encList encDebt) := by
      have hr := (show ComputableInPolyTime List.range encUnary (encList encUnary) by
        fun_prop).comp hmU
      refine ComputableInPolyTime.flatMapWithInput hr ?_
      have hjU : ComputableInPolyTime (fun p : SubcubicISInstance × ℕ => p.2)
          (encPair encSubcubicIS encUnary) encUnary := snd _ _
      have hjB := unary_to_binary.comp hjU
      have hmB' := hmB.comp (fst encSubcubicIS encUnary)
      have he : ComputableInPolyTime
          (fun p : SubcubicISInstance × ℕ => p.1.edges.getD p.2 (0, 0))
          (encPair encSubcubicIS encUnary) (encPair encNat encNat) :=
        ((hedges.comp (fst _ _)).prod hjU).trans (ComputableInPolyTime.listGetD (0, 0))
      have he1 : ComputableInPolyTime
          (fun p : SubcubicISInstance × ℕ => p.1.edges.length + (p.1.edges.getD p.2 (0, 0)).1)
          (encPair encSubcubicIS encUnary) encNat :=
        (show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 + s.2)
          (encPair encNat encNat) encNat by fun_prop).comp (hmB'.prod ((fst _ _).comp he))
      have he2 : ComputableInPolyTime
          (fun p : SubcubicISInstance × ℕ => p.1.edges.length + (p.1.edges.getD p.2 (0, 0)).2)
          (encPair encSubcubicIS encUnary) encNat :=
        (show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 + s.2)
          (encPair encNat encNat) encNat by fun_prop).comp (hmB'.prod ((snd _ _).comp he))
      have d1 := encDebt_mk_polyTime hjB he1 (const 2) (const 1) (const 1)
      have d2 := encDebt_mk_polyTime hjB he2 (const 2) (const 1) (const 1)
      have hl2 : ComputableInPolyTime
          (fun p : SubcubicISInstance × ℕ =>
            [(⟨p.2, p.1.edges.length + (p.1.edges.getD p.2 (0, 0)).2, 2, 1, 1⟩ : Debt)])
          (encPair encSubcubicIS encUnary) (encList encDebt) := by
        have h := (ComputableInPolyTime.cons encDebt).comp (d2.prod (const ([] : List Debt)))
        dsimp only [Function.comp_def] at h; exact h
      have h := (ComputableInPolyTime.cons encDebt).comp (d1.prod hl2)
      dsimp only [Function.comp_def] at h; exact h
    have hvertDebts : ComputableInPolyTime
        (fun G : SubcubicISInstance =>
          (List.range G.numNodes).map fun v =>
            (⟨G.edges.length + v, G.edges.length + G.numNodes + v, 1, 2, 2⟩ : Debt))
        encSubcubicIS (encList encDebt) := by
      have hr := (show ComputableInPolyTime List.range encUnary (encList encUnary) by
        fun_prop).comp hnumU
      refine ComputableInPolyTime.mapWithInput hr ?_
      have hvU : ComputableInPolyTime (fun p : SubcubicISInstance × ℕ => p.2)
          (encPair encSubcubicIS encUnary) encUnary := snd _ _
      have hmU' := hmU.comp (fst encSubcubicIS encUnary)
      have hnU' := hnumU.comp (fst encSubcubicIS encUnary)
      have hdeb : ComputableInPolyTime (fun p : SubcubicISInstance × ℕ => p.1.edges.length + p.2)
          (encPair encSubcubicIS encUnary) encNat :=
        unary_to_binary.comp ((show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 + s.2)
          (encPair encUnary encUnary) encUnary by fun_prop).comp (hmU'.prod hvU))
      have hcred : ComputableInPolyTime
          (fun p : SubcubicISInstance × ℕ => p.1.edges.length + p.1.numNodes + p.2)
          (encPair encSubcubicIS encUnary) encNat :=
        unary_to_binary.comp ((show ComputableInPolyTime (fun s : (ℕ × ℕ) × ℕ => s.1.1 + s.1.2 +
          s.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary by fun_prop).comp
            ((hmU'.prod hnU').prod hvU))
      exact encDebt_mk_polyTime hdeb hcred (const 1) (const 2) (const 2)
    have hdebts := ComputableInPolyTime.listAppend' hedgeDebts hvertDebts
    have hrep : ∀ c : ℕ, ComputableInPolyTime (fun k : ℕ => List.replicate k c)
        encUnary (encList encNat) := fun c => by
      have hmap : ComputableInPolyTime (fun k : ℕ => (List.range k).map fun _ => c)
          encUnary (encList encNat) :=
        ComputableInPolyTime.mapWithInput (by fun_prop) (const c)
      rwa [show (fun k : ℕ => (List.range k).map fun _ => c) =
          (fun k => List.replicate k c) from funext fun k => by simp] at hmap
    have hassets := ComputableInPolyTime.listAppend' ((hrep 2).comp hmU)
      ((hrep 0).comp ((show ComputableInPolyTime (fun n : ℕ => 2 * n)
        encUnary encUnary by fun_prop).comp hnumU))
    have hI := encIDM_mk_polyTime hnumNodes hdebts hassets
    have hk := (show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 + s.2)
      (encPair encNat encNat) encNat by fun_prop).comp (hmB.prod htar)
    exact hI.prod hk
  exact hcore.comp computableInPolyTime_normalizeSubcubicIS

/-- **Theorem 7 (`thm:bankmax`, `tcs_idm.tex:1672-1794`)**:
For each of the AoN, PP, and FP variants, `BankruptcyMaximization` is NP-complete even when
restricted to instances with `T = 2`, a DAG, out-degree ≤ 2, in-degree ≤ 3, all debt amounts ≤ 2,
and all initial external assets ≤ 3. -/
theorem thm7_bankruptcyMaximization_npComplete (variant : PaymentVariant) :
    NPComplete encIDMBound
      (BankruptcyMaximization variant ∩ {p | BankruptcyMaxDAGRestriction p.1}) := by
  constructor
  · obtain ⟨p, V, hV, hmem⟩ := bankruptcyMaximization_mem_NP variant
    have hc : ComputableInPolyTime (fun x : IDMInstance × ℕ => bankruptcyMaxDAGRestrictionBool x.1)
        encIDMBound encBool :=
      computableInPolyTime_bankruptcyMaxDAGRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => bankruptcyMaxDAGRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', ?_⟩
    intro ⟨I, k⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, k)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, k)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (bankruptcyMaxDAGRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, k) ∈ BankruptcyMaximization variant := (hmem (I, k)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (bankruptcyMaxDAGRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · refine subcubicIndependentSet_npHard.trans ⟨thm7Reduction, computableInPolyTime_thm7Reduction,
    ?_⟩
    intro G
    obtain ⟨hval, hn, _⟩ := normalizeSubcubicIS_valid G
    have hrest := thm7RedCore_restriction hval hn
    simp only [thm7Reduction_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, hrest, and_true]
    exact (normalizeSubcubicIS_mem_iff G).symm.trans (thm7RedCore_mem_iff variant hval hn).symm

/-- Non-vacuity yes-witness for Theorem 7 across all three variants. -/
theorem thm7_nonvacuous_yes (variant : PaymentVariant) :
    thm7Reduction ⟨2, [(0, 1)], 1⟩ ∈
      BankruptcyMaximization variant ∩ {p | BankruptcyMaxDAGRestriction p.1} := by
  obtain ⟨hval, hn, _⟩ := normalizeSubcubicIS_valid ⟨2, [(0, 1)], 1⟩
  refine ⟨?_, thm7RedCore_restriction hval hn⟩
  rw [thm7Reduction_eq, thm7RedCore_mem_iff variant hval hn, normalizeSubcubicIS_mem_iff]
  exact subcubicIS_yes_valid

/-- Non-vacuity no-witness for Theorem 7 across all three variants. -/
theorem thm7_nonvacuous_no (variant : PaymentVariant) :
    BankruptcyMaxDAGRestriction (thm7Reduction ⟨2, [(0, 1)], 2⟩).1 ∧
      thm7Reduction ⟨2, [(0, 1)], 2⟩ ∉ BankruptcyMaximization variant := by
  obtain ⟨hval, hn, _⟩ := normalizeSubcubicIS_valid ⟨2, [(0, 1)], 2⟩
  refine ⟨thm7RedCore_restriction hval hn, ?_⟩
  rw [thm7Reduction_eq, thm7RedCore_mem_iff variant hval hn, normalizeSubcubicIS_mem_iff]
  exact subcubicIS_no_valid.2

/-! ### Compiling Counterexample to the Figure 15 Proof in FP -/

/-- Exact Figure 15 instance (`tcs_idm.tex:1718-1744`) for the unsatisfiable 1-variable 3-clause
formula `(x) ∧ (x) ∧ (¬x)` (`n = 1, m = 3`, chain length `m + 1 = 4`, Claim 9 target
`2n + n(m + 1) + m = 9`):
- `0`: `s₀` (asset 3), `1`: `x₀`, `2`: `¬x₀`,
- `3, 4, 5, 6`: `Tchain(4)` ending at sink `15`,
- `7, 8, 9, 10`: `Fchain(4)` ending at sink `15`,
- `11, 12, 13`: clause nodes `q₁, q₂, q₃`,
- `14`: clause sink `d`, `15`: chain sink. -/
@[expose] def fig15FPCounterexample : IDMInstance :=
  ⟨16,
    [ ⟨0, 1, 3, 1, 1⟩, ⟨0, 2, 3, 1, 1⟩,
      ⟨1, 3, 1, 1, 1⟩, ⟨3, 4, 1, 1, 1⟩, ⟨4, 5, 1, 1, 1⟩, ⟨5, 6, 1, 1, 1⟩, ⟨6, 15, 1, 1, 1⟩,
      ⟨2, 7, 1, 1, 1⟩, ⟨7, 8, 1, 1, 1⟩, ⟨8, 9, 1, 1, 1⟩, ⟨9, 10, 1, 1, 1⟩, ⟨10, 15, 1, 1, 1⟩,
      ⟨2, 11, 1, 2, 2⟩, ⟨2, 12, 1, 2, 2⟩, ⟨1, 13, 1, 2, 2⟩,
      ⟨11, 14, 1, 2, 2⟩, ⟨12, 14, 1, 2, 2⟩, ⟨13, 14, 1, 2, 2⟩ ],
    [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- Fractional payment schedule on `fig15FPCounterexample`: `s₀` splits `1/2` to `x₀` and `5/2` to
`¬x₀`, cascading `1/2` through `Tchain(4)` while `¬x₀` pays `1` to `Fchain(4)` and splits its
remaining `3/2` as `3/4` to `q₁` and `3/4` to `q₂`, bankrupting 10 banks (`> 9`). -/
@[expose] def fig15FPSched : Schedule := fun e t =>
  match e, t with
  | 0, 1 => 1 / 2
  | 1, 1 => 5 / 2
  | 2, 1 => 1 / 2 | 3, 1 => 1 / 2 | 4, 1 => 1 / 2 | 5, 1 => 1 / 2 | 6, 1 => 1 / 2
  | 7, 1 => 1     | 8, 1 => 1     | 9, 1 => 1     | 10, 1 => 1    | 11, 1 => 1
  | 12, 2 => 3 / 4 | 13, 2 => 3 / 4 | 14, 2 => 0
  | 15, 2 => 3 / 4 | 16, 2 => 3 / 4 | 17, 2 => 0
  | _, _ => 0

private lemma fig15_in1 (v : ℕ) :
    fig15FPCounterexample.incoming fig15FPSched v 1 =
      (if 1 = v then (1 / 2 : ℚ) else 0) + (if 2 = v then 5 / 2 else 0) +
      (if 3 = v then 1 / 2 else 0) + (if 4 = v then 1 / 2 else 0) +
      (if 5 = v then 1 / 2 else 0) + (if 6 = v then 1 / 2 else 0) +
      (if 15 = v then 1 / 2 else 0) + (if 7 = v then 1 else 0) +
      (if 8 = v then 1 else 0) + (if 9 = v then 1 else 0) +
      (if 10 = v then 1 else 0) + (if 15 = v then 1 else 0) := by
  dsimp only [IDMInstance.incoming_eq]
  change (∑ e : Fin 18, if fig15FPCounterexample.debts[e.1].creditor = v
    then fig15FPSched e.1 1 else 0) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    fig15FPCounterexample, List.getElem_cons_zero, List.getElem_cons_succ, fig15FPSched,
    ite_self, add_zero]
  ring

private lemma fig15_out1 (v : ℕ) :
    fig15FPCounterexample.outgoing fig15FPSched v 1 =
      (if 0 = v then (1 / 2 : ℚ) else 0) + (if 0 = v then 5 / 2 else 0) +
      (if 1 = v then 1 / 2 else 0) + (if 3 = v then 1 / 2 else 0) +
      (if 4 = v then 1 / 2 else 0) + (if 5 = v then 1 / 2 else 0) +
      (if 6 = v then 1 / 2 else 0) + (if 2 = v then 1 else 0) +
      (if 7 = v then 1 else 0) + (if 8 = v then 1 else 0) +
      (if 9 = v then 1 else 0) + (if 10 = v then 1 else 0) := by
  dsimp only [IDMInstance.outgoing_eq]
  change (∑ e : Fin 18, if fig15FPCounterexample.debts[e.1].debtor = v
    then fig15FPSched e.1 1 else 0) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    fig15FPCounterexample, List.getElem_cons_zero, List.getElem_cons_succ, fig15FPSched,
    ite_self, add_zero]
  ring

private lemma fig15_in2 (v : ℕ) :
    fig15FPCounterexample.incoming fig15FPSched v 2 =
      (if 11 = v then (3 / 4 : ℚ) else 0) + (if 12 = v then 3 / 4 else 0) +
      (if 14 = v then 3 / 4 else 0) + (if 14 = v then 3 / 4 else 0) := by
  dsimp only [IDMInstance.incoming_eq]
  change (∑ e : Fin 18, if fig15FPCounterexample.debts[e.1].creditor = v
    then fig15FPSched e.1 2 else 0) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    fig15FPCounterexample, List.getElem_cons_zero, List.getElem_cons_succ, fig15FPSched,
    ite_self, add_zero, zero_add]
  ring

private lemma fig15_out2 (v : ℕ) :
    fig15FPCounterexample.outgoing fig15FPSched v 2 =
      (if 2 = v then (3 / 4 : ℚ) else 0) + (if 2 = v then 3 / 4 else 0) +
      (if 11 = v then 3 / 4 else 0) + (if 12 = v then 3 / 4 else 0) := by
  dsimp only [IDMInstance.outgoing_eq]
  change (∑ e : Fin 18, if fig15FPCounterexample.debts[e.1].debtor = v
    then fig15FPSched e.1 2 else 0) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    fig15FPCounterexample, List.getElem_cons_zero, List.getElem_cons_succ, fig15FPSched,
    ite_self, add_zero, zero_add]
  ring

private lemma fig15_cash_val : ∀ v < 16, ∀ t ≤ 2,
    0 ≤ fig15FPCounterexample.cashWithBailout (fun _ => 0) fig15FPSched v t ∧
    ((v ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ) ∧ t = 1 →
        fig15FPCounterexample.cashWithBailout (fun _ => 0) fig15FPSched v t = 0) ∧
     (v ∈ ({0, 1, 2, 3, 4, 5, 6, 11, 12, 13} : Finset ℕ) ∧ t = 2 →
        fig15FPCounterexample.cashWithBailout (fun _ => 0) fig15FPSched v t = 0)) := by
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  intro v hv t ht
  interval_cases t
  · simp only [IDMInstance.cashWithBailout_zero, add_zero, Nat.cast_nonneg,
      show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, and_false, IsEmpty.forall_iff,
      and_self]
  · dsimp only [IDMInstance.cashWithBailout_eq]
    rw [hIcc1, Finset.sum_singleton, fig15_in1, fig15_out1]
    interval_cases v <;>
      norm_num [fig15FPCounterexample, IDMInstance.initAsset_eq]
  · dsimp only [IDMInstance.cashWithBailout_eq]
    rw [hIcc2, Finset.sum_pair (by decide), fig15_in1, fig15_out1, fig15_in2, fig15_out2]
    interval_cases v <;>
      norm_num [fig15FPCounterexample, IDMInstance.initAsset_eq]

private lemma fig15_debt_cases : ∀ (e : Fin fig15FPCounterexample.debts.length) (t : Fin 3),
    1 ≤ t.1 → fig15FPCounterexample.debts[e].deadline ≤ t.1 →
    (7 ≤ e.1 ∧ e.1 ≤ 11) ∨
    (t.1 = 1 ∧ fig15FPCounterexample.debts[e].debtor ∈ ({0, 1, 3, 4, 5, 6} : Finset ℕ)) ∨
    (t.1 = 2 ∧ fig15FPCounterexample.debts[e].debtor ∈
      ({0, 1, 2, 3, 4, 5, 6, 11, 12, 13} : Finset ℕ)) := by decide

/-- Formal witness that `(fig15FPCounterexample, 9) ∈ BankruptcyMaximization .FP` (with 10 bankrupt
nodes, strictly exceeding the Claim 8/9 count `2n + n(m + 1) + m = 9`), despite the underlying
formula `(x) ∧ (x) ∧ (¬x)` being unsatisfiable. -/
theorem fig15FPCounterexample_mem_FP :
    (fig15FPCounterexample, 9) ∈ BankruptcyMaximization .FP := by
  have hwf : fig15FPCounterexample.IsWellFormed := by decide
  have hlife : fig15FPCounterexample.lifetime = 2 := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hmv : fig15FPCounterexample.MeetsVariant .FP fig15FPSched := by
    intro e t ht1 ht2; rw [hlife] at ht2
    fin_cases e <;> interval_cases t <;> norm_num [fig15FPSched]
  have hval : fig15FPCounterexample.IsValidSchedule .FP fig15FPSched := by
    refine ⟨hmv, fun v hv t ht => (fig15_cash_val v hv t (hlife ▸ ht)).1, ?_, ?_, ?_⟩
    · intro e; dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
      rw [hlife, hIcc2, Finset.sum_pair (by decide)]
      fin_cases e <;> norm_num [fig15FPCounterexample, fig15FPSched]
    · intro e t ht1 hlt
      fin_cases e <;> norm_num [fig15FPCounterexample] at hlt
      all_goals first
        | omega
        | (have ht1' : t = 1 := by omega
           subst ht1'; dsimp only; rfl)
    · intro v hv t ⟨ht1, htT, e, hdeb, ⟨hdl, _, hlt⟩, hpos⟩
      rw [hlife] at htT
      rcases fig15_debt_cases e ⟨t, by omega⟩ ht1 hdl with ⟨h7, h11⟩ | ⟨ht1', hmem⟩ | ⟨ht2', hmem⟩
      · have hpaid1 : IDMInstance.paidBy fig15FPSched e.1 t = 1 ∧
            fig15FPCounterexample.debts[e].amount = 1 := by
          have he_cases : e.1 = 7 ∨ e.1 = 8 ∨ e.1 = 9 ∨ e.1 = 10 ∨ e.1 = 11 := by omega
          rcases e with ⟨ei, hlt_e⟩; dsimp only at he_cases
          dsimp only [IDMInstance.paidBy_eq]
          rcases he_cases with rfl | rfl | rfl | rfl | rfl <;> interval_cases t <;>
            simp only [hIcc1, hIcc2, Finset.sum_singleton,
              Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
              fig15FPCounterexample, fig15FPSched] <;> norm_num
        rw [hpaid1.1, hpaid1.2] at hlt; norm_num at hlt
      · dsimp only at ht1'; subst ht1'; rw [hdeb] at hmem
        have hc0 := (fig15_cash_val v hv 1 (by decide)).2.1 ⟨hmem, rfl⟩
        linarith
      · dsimp only at ht2'; subst ht2'; rw [hdeb] at hmem
        have hc0 := (fig15_cash_val v hv 2 (by decide)).2.2 ⟨hmem, rfl⟩
        linarith
  refine ⟨hwf, fig15FPSched, hval, ?_⟩
  classical
  rw [IDMInstance.bankruptcyCount_eq_card]
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have hsub : ({0, 1, 2, 3, 4, 5, 6, 11, 12, 13} : Finset ℕ) ⊆
      (Finset.range 16).filter (fun v => fig15FPCounterexample.IsBankrupt fig15FPSched v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, 1, ⟨0, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 1, ⟨2, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 2, ⟨12, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair h12]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 1, ⟨3, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 1, ⟨4, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 1, ⟨5, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 1, ⟨6, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 2, ⟨15, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair h12]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 2, ⟨16, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair h12]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
    · exact ⟨by decide, 2, ⟨17, by decide⟩, rfl, by decide, by omega, by
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair h12]
        simp only [fig15FPCounterexample, fig15FPSched]; norm_num⟩
  have hcard := Finset.card_le_card hsub
  have h10 : ({0, 1, 2, 3, 4, 5, 6, 11, 12, 13} : Finset ℕ).card = 10 := by decide
  dsimp only [fig15FPCounterexample] at hcard ⊢; omega


end Papers.arxiv_2403_02198
