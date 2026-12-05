module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.HypergraphSim

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# `CONGEST` Simulation & General Claim 9 Compilation (Section 4)

This module formalizes the `CONGEST` side of **Claim 10** (`clm:AlgorithmReductionSimulation`) and
**Claim 9** (`clm:AlgorithmReductionComplexity`) of arXiv:2402.13985:

- `simCongest`: graph-independent `CONGEST` compiler simulating any `UniformHypergraphProtocol`
  with `BitVec B_msg` vertex-to-hyperedge messages over `G` using `BitVec B` messages
  (`B ≥ max (b + 1) B_msg`) in `(r + 1) * Δ` rounds (`Δ` rounds for triangle discovery plus `Δ`
  rounds per hypergraph round).
- `simCongest_coherent`: proves **Claim 10** (`CONGEST` `V_e`- and `V_t`-coherency preservation).
- `simCongest_selectedEdges`: proves **Claim 9, Item 2** for uniform hypergraph protocols.
- `claim9_local_simulation` & `claim9_congest_simulation`: prove **Claim 9** Items 1 & 2 for
  arbitrary `HypergraphProtocol`s on `reducedHypergraph G`.
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 1. `CONGEST` Simulation of Uniform Hypergraph Protocols (Claim 10 & Claim 9 Item 2) -/

section CongestSimulation

/-- Local state of a node `u` in `simCongest Δ B_msg B U`: pipelines neighbor IDs over the first
`Δ` rounds, then pipelines `v^e → e^t` messages over `Δ` rounds per hypergraph round using
`BitVec B` messages. -/
structure SimCongestState (VInput VState EState : Type*) (B_msg : ℕ) where
  /-- Node identifier `id u`. -/
  myId : ℕ
  /-- Incident edge inputs `id v ↦ vInp {u, v}`. -/
  myInp : ℕ → VInput
  /-- Neighbor identifier set `(G.neighborFinset u).image id`. -/
  myNbrs : Finset ℕ
  /-- Partially or fully received neighbor sets from each neighbor. -/
  nbrsOf : ℕ → Finset ℕ
  /-- Current simulated hypergraph node state for each incident edge ID `s(myId, nb)`. -/
  vStates : Sym2 ℕ → Option VState
  /-- Current simulated hypergraph edge state for each incident triangle ID `{myId, a, b}`. -/
  eStates : Finset ℕ → Option EState
  /-- Per-round buffer of `v^e → e^t` `BitVec B_msg` messages received during the current
  `Δ`-round phase. -/
  msgBuf : ℕ → ℕ → Option (BitVec B_msg)
  /-- Historical node states `r ↦ vStates` for `VertexEssentialInfo` extraction. -/
  vTrace : ℕ → Sym2 ℕ → Option VState
  /-- Historical hyperedge states `r ↦ eStates` for `EdgeEssentialInfo` extraction. -/
  eTrace : ℕ → Finset ℕ → Option EState
  /-- Historical incoming node messages to each incident triangle at hypergraph round `r`. -/
  eRecvTrace : ℕ → Finset ℕ → Sym2 ℕ → Option (BitVec B_msg)

/-- Send function of `simCongest Δ B_msg B U`. -/
@[expose] def simCongestSend {VInput VState EState MsgE : Type*} (Δ B_msg B : ℕ)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (t : ℕ) (st : SimCongestState VInput VState EState B_msg) (destId : ℕ) : BitVec B :=
  if t < Δ then
    let L := st.myNbrs.sort (· ≤ ·)
    if h : t < L.length then BitVec.ofNat B (L[t] + 1) else 0
  else if Δ = 0 then 0
  else
    let i := (t - Δ) / Δ
    let k := (t - Δ) % Δ
    let L := (st.myNbrs ∩ st.nbrsOf destId).sort (· ≤ ·)
    if destId ∈ st.myNbrs then
      if h : k < L.length then
        match st.vStates s(st.myId, L[k]) with
        | some vs => BitVec.setWidth B (U.sendV i s(st.myId, L[k]) vs {st.myId, destId, L[k]})
        | none => 0
      else 0
    else 0

/-- Receive transition of `simCongest Δ B_msg B U`. -/
@[expose] def simCongestRecv {VInput VState EState MsgE : Type*} (Δ B_msg B : ℕ)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (t : ℕ) (st : SimCongestState VInput VState EState B_msg) (inc : ℕ → Option (BitVec B)) :
    SimCongestState VInput VState EState B_msg :=
  if t < Δ then
    let nbrsOf' : ℕ → Finset ℕ := fun nb =>
      if nb ∈ st.myNbrs then
        match inc nb with
        | some bv => if bv.toNat ≠ 0 then insert (bv.toNat - 1) (st.nbrsOf nb) else st.nbrsOf nb
        | none => st.nbrsOf nb
      else st.nbrsOf nb
    if t + 1 = Δ then
      let initPair := simInitHypergraphState U st.myId st.myInp st.myNbrs nbrsOf'
      { st with
        nbrsOf := nbrsOf'
        vStates := initPair.1
        eStates := initPair.2
        vTrace := fun k eid => if k = 0 then initPair.1 eid else none
        eTrace := fun k tid => if k = 0 then initPair.2 tid else none }
    else
      { st with nbrsOf := nbrsOf' }
  else if Δ = 0 then st
  else
    let i := (t - Δ) / Δ
    let k := (t - Δ) % Δ
    let msgBuf' : ℕ → ℕ → Option (BitVec B_msg) := fun nb third =>
      if nb ∈ st.myNbrs then
        let L := (st.myNbrs ∩ st.nbrsOf nb).sort (· ≤ ·)
        if h : k < L.length then
          if L[k] = third then (inc nb).map (BitVec.setWidth B_msg) else st.msgBuf nb third
        else st.msgBuf nb third
      else st.msgBuf nb third
    if k + 1 = Δ then
      let step := simStepHypergraphState U i st.myId st.myNbrs st.vStates st.eStates msgBuf'
      { st with
        vStates := step.1
        eStates := step.2.1
        msgBuf := fun _ _ => none
        vTrace := fun m eid => if m = i + 1 then step.1 eid else st.vTrace m eid
        eTrace := fun m tid => if m = i + 1 then step.2.1 tid else st.eTrace m tid
        eRecvTrace := fun m tid vid =>
          if m = i then step.2.2 tid vid else st.eRecvTrace m tid vid }
    else
      { st with msgBuf := msgBuf' }

/-- Graph-independent `CONGEST` compiler simulating any `UniformHypergraphProtocol` `U` with
`BitVec B_msg` vertex-to-hyperedge messages over `G` using `BitVec B` messages (`B ≥ max (b + 1)
B_msg`) in `(r + 1) * Δ` rounds (`Δ` rounds for triangle discovery plus `Δ` rounds per hypergraph
round). -/
@[expose] def simCongest {VInput VState EState MsgE : Type*} (Δ B_msg B : ℕ)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE) :
    CongestProtocol ℕ (ℕ → VInput) (SimCongestState VInput VState EState B_msg) (ℕ → Bool) B where
  init myId inp nbrs :=
    { myId := myId
      myInp := inp
      myNbrs := nbrs
      nbrsOf := fun _ => ∅
      vStates := fun _ => none
      eStates := fun _ => none
      msgBuf := fun _ _ => none
      vTrace := fun _ _ => none
      eTrace := fun _ _ => none
      eRecvTrace := fun _ _ _ => none }
  send := simCongestSend Δ B_msg B U
  recv := simCongestRecv Δ B_msg B U
  output st nbId :=
    match st.vStates s(st.myId, nbId) with
    | some vs => U.outputV s(st.myId, nbId) vs
    | none => false

private lemma bitVec_ofNat_succ_toNat {b B x : ℕ} (hx : x < 2 ^ b) (hB : b + 1 ≤ B) :
    (BitVec.ofNat B (x + 1)).toNat = x + 1 := by
  have h1 : x + 1 < 2 ^ (b + 1) := by
    have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : 2 ^ (b + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le h1 h2)

private lemma bitVec_setWidth_roundtrip {B_msg B : ℕ} (hB : B_msg ≤ B) (m : BitVec B_msg) :
    BitVec.setWidth B_msg (BitVec.setWidth B m) = m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have hlt : m.toNat < 2 ^ B := lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) hB)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt m.isLt]

private lemma simCongestRecv_static {VInput VState EState MsgE : Type*} (Δ B_msg B : ℕ)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (t : ℕ) (st : SimCongestState VInput VState EState B_msg) (inc : ℕ → Option (BitVec B)) :
    (simCongestRecv Δ B_msg B U t st inc).myId = st.myId ∧
    (simCongestRecv Δ B_msg B U t st inc).myNbrs = st.myNbrs ∧
    (simCongestRecv Δ B_msg B U t st inc).myInp = st.myInp := by
  unfold simCongestRecv
  by_cases h1 : t < Δ
  · rw [ite_eq_left h1]; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : Δ = 0
    · rw [ite_eq_left h2]; exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right h2]; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Exact round-by-round simulation invariant for `simCongest Δ B_msg B U` when `1 ≤ Δ`:
after `(r + 1) * Δ` `CONGEST` rounds, every node `u` holds the exact round-`r` state and full trace
of every incident edge `e` and incident triangle `t` of `reducedHypergraph G`. -/
theorem simCongest_state_spec {V VInput VState EState MsgE : Type*}
    [Fintype V] [DecidableEq V] {b Δ B_msg B : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hB_id : b + 1 ≤ B) (hB_msg : B_msg ≤ B)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    {id : V → ℕ} (hid : Function.Injective id) (hid_lt : ∀ v : V, id v < 2 ^ b)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    ∀ u : V,
      let st := (simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u
      st.myId = id u ∧
      st.myNbrs = (G.neighborFinset u).image id ∧
      (∀ v, G.Adj u v → st.nbrsOf (id v) = (G.neighborFinset v).image id) ∧
      st.msgBuf = (fun _ _ => none) ∧
      (∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 →
        st.vStates (edgeIdOf id e) = some (P.vState r e)) ∧
      (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
        st.eStates (triIdOf id t) = some (P.eState r t)) ∧
      (∀ tid, st.eStates tid ≠ none →
        ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 ∧ triIdOf id t = tid) ∧
      (∀ eid, st.vStates eid ≠ none →
        ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 ∧ edgeIdOf id e = eid) ∧
      (∀ k ≤ r, ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 →
        st.vTrace k (edgeIdOf id e) = some (P.vState k e)) ∧
      (∀ k ≤ r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
        st.eTrace k (triIdOf id t) = some (P.eState k t)) ∧
      (∀ k < r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
        ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
          st.eRecvTrace k (triIdOf id t) (edgeIdOf id e) =
            if e ∈ (reducedHypergraph G).verts t then some (P.sendV k e (P.vState k e) t) else none)
              := by
  intro P
  have hΔ_ne : Δ ≠ 0 := by omega
  -- Static invariants `myId`, `myNbrs`, `myInp` hold at every round `t`.
  have hstatic : ∀ t (w : V),
      ((simCongest Δ B_msg B U).state G id inp t w).myId = id w ∧
      ((simCongest Δ B_msg B U).state G id inp t w).myNbrs = (G.neighborFinset w).image id ∧
      ((simCongest Δ B_msg B U).state G id inp t w).myInp = inp w := by
    intro t
    induction t with
    | zero =>
      intro w
      refine ⟨rfl, ?_, rfl⟩
      simp only [LocalProtocol.state_zero, simCongest]
      congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
    | succ t ih =>
      intro w
      obtain ⟨h1, h2, h3⟩ := ih w
      rw [LocalProtocol.state_succ]
      have hs := simCongestRecv_static Δ B_msg B U t
        ((simCongest Δ B_msg B U).state G id inp t w)
        ((simCongest Δ B_msg B U).incoming G id t ((simCongest Δ B_msg B U).state G id inp t) w)
      exact ⟨hs.1.trans h1, hs.2.1.trans h2, hs.2.2.trans h3⟩
  -- Phase 0 (`t ≤ Δ`): after `t` rounds, `nbrsOf (id v)` holds the prefix `L.take t` of `v`'s
  -- sorted neighbor IDs.
  have hphase0 : ∀ t ≤ Δ, ∀ (u v : V), G.Adj u v →
      ∀ z : ℕ, z ∈ ((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v) ↔
        ∃ j : ℕ, ∃ hj : j < (((G.neighborFinset v).image id).sort (· ≤ ·)).length,
          j < t ∧ (((G.neighborFinset v).image id).sort (· ≤ ·))[j] = z := by
    intro t
    induction t with
    | zero =>
      intro _ u v _ z
      simp [LocalProtocol.state_zero, simCongest]
    | succ t ih =>
      intro ht u v huv z
      have htlt : t < Δ := by omega
      have hnb_u : id v ∈ ((simCongest Δ B_msg B U).state G id inp t u).myNbrs := by
        rw [(hstatic t u).2.1]
        exact Finset.mem_image_of_mem id ((G.mem_neighborFinset u v).mpr huv)
      have hnbrs_step : ((simCongest Δ B_msg B U).state G id inp (t + 1) u).nbrsOf (id v) =
          let inc := (simCongest Δ B_msg B U).incoming G id t
            ((simCongest Δ B_msg B U).state G id inp t) u
          match inc (id v) with
          | some bv =>
              if bv.toNat ≠ 0 then
                insert (bv.toNat - 1) (((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v))
              else ((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v)
          | none => ((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v) := by
        rw [LocalProtocol.state_succ]
        change (simCongestRecv Δ B_msg B U t _ _).nbrsOf (id v) = _
        unfold simCongestRecv
        rw [ite_eq_left_of_eq_true _ _ (eq_true htlt)]
        split_ifs <;> simp only [hnb_u, ↓reduceIte]
      rw [hnbrs_step]
      dsimp only
      rw [localProtocol_incoming_eq _ _ hid t _ huv]
      change z ∈ (match simCongestSend Δ B_msg B U t
          ((simCongest Δ B_msg B U).state G id inp t v) (id u) with
        | bv => if bv.toNat ≠ 0 then
            insert (bv.toNat - 1) (((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v))
          else ((simCongest Δ B_msg B U).state G id inp t u).nbrsOf (id v)) ↔ _
      dsimp only
      unfold simCongestSend
      rw [ite_eq_left_of_eq_true _ _ (eq_true htlt), (hstatic t v).2.1]
      set Lv := ((G.neighborFinset v).image id).sort (· ≤ ·)
      by_cases hlen : t < Lv.length
      · rw [dite_eq_left_of_eq_true (eq_true hlen)]
        have hmem_sort : Lv[t] ∈ (G.neighborFinset v).image id :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
        obtain ⟨w, _, hwid⟩ := Finset.mem_image.mp hmem_sort
        have htoNat : (BitVec.ofNat B (Lv[t] + 1)).toNat = Lv[t] + 1 :=
          bitVec_ofNat_succ_toNat (hwid ▸ hid_lt w) hB_id
        rw [htoNat, ite_eq_left_of_eq_true _ _ (eq_true (Nat.succ_ne_zero _)), Nat.add_sub_cancel,
          Finset.mem_insert, ih (by omega) u v huv z]
        constructor
        · rintro (rfl | ⟨j, hj, hjt, rfl⟩)
          · exact ⟨t, hlen, Nat.lt_succ_self t, rfl⟩
          · exact ⟨j, hj, Nat.lt_succ_of_lt hjt, rfl⟩
        · rintro ⟨j, hj, hjt, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | rfl
          · exact Or.inr ⟨j, hj, hlt, rfl⟩
          · exact Or.inl rfl
      · rw [dite_eq_right_of_eq_false (eq_false hlen)]
        rw [show (0 : BitVec B).toNat = 0 from rfl, ite_eq_right (by omega : ¬ (0 : ℕ) ≠ 0)]
        rw [ih (by omega) u v huv z]
        constructor
        · rintro ⟨j, hj, hjt, rfl⟩; exact ⟨j, hj, Nat.lt_succ_of_lt hjt, rfl⟩
        · rintro ⟨j, hj, hjt, rfl⟩
          have hjlt : j < t := lt_of_lt_of_le hj (not_lt.mp hlen)
          exact ⟨j, hj, hjlt, rfl⟩
  have hnbrs_at_Δ : ∀ (u v : V), G.Adj u v →
      ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf (id v) =
        (G.neighborFinset v).image id := by
    intro u v huv
    ext z
    rw [hphase0 Δ le_rfl u v huv z]
    set Lv := ((G.neighborFinset v).image id).sort (· ≤ ·)
    have hLv_len : Lv.length ≤ Δ := by
      rw [Finset.length_sort, Finset.card_image_of_injective _ hid]
      exact hdeg v
    constructor
    · rintro ⟨j, hj, _, rfl⟩
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    · intro hz
      have hzL : z ∈ Lv := (Finset.mem_sort (· ≤ ·)).mpr hz
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hzL
      exact ⟨j, hj, lt_of_lt_of_le hj hLv_len, hget⟩
  -- `nbrsOf` never changes for `t ≥ Δ`.
  have hnbrs_stable : ∀ t ≥ Δ, ∀ u : V,
      ((simCongest Δ B_msg B U).state G id inp t u).nbrsOf =
        ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      have hge : ¬ (Δ + m < Δ) := by omega
      rw [show Δ + (m + 1) = (Δ + m) + 1 by omega, LocalProtocol.state_succ]
      change (simCongestRecv Δ B_msg B U (Δ + m) _ _).nbrsOf = _
      unfold simCongestRecv
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge),
        ite_eq_right_of_eq_false _ _ (eq_false hΔ_ne)]
      dsimp only
      split_ifs <;> exact ih (by omega) u
  induction r with
  | zero =>
    intro u
    rw [zero_add, one_mul]
    have hprev : Δ = (Δ - 1) + 1 := by omega
    have hst_eq : (simCongest Δ B_msg B U).state G id inp Δ u =
        (simCongest Δ B_msg B U).state G id inp ((Δ - 1) + 1) u := by rw [← hprev]
    have hinit := simInitHypergraphState_spec U G hid hinp u (hnbrs_at_Δ u)
    have hmsg0 : ((simCongest Δ B_msg B U).state G id inp Δ u).msgBuf = fun _ _ => none := by
      have haux : ∀ k ≤ Δ, ((simCongest Δ B_msg B U).state G id inp k u).msgBuf =
        fun _ _ => none := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          rw [LocalProtocol.state_succ]
          change (simCongestRecv Δ B_msg B U k _ _).msgBuf = _
          unfold simCongestRecv
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          split_ifs <;> exact ihk (by omega)
      exact haux Δ le_rfl
    have hpair_eq :
        ((simCongest Δ B_msg B U).state G id inp Δ u).vStates =
          (simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id)
            ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf).1 ∧
        ((simCongest Δ B_msg B U).state G id inp Δ u).eStates =
          (simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id)
            ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf).2 ∧
        ((simCongest Δ B_msg B U).state G id inp Δ u).vTrace =
          (fun k eid => if k = 0 then
            (simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id)
              ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf).1 eid else none) ∧
        ((simCongest Δ B_msg B U).state G id inp Δ u).eTrace =
          (fun k tid => if k = 0 then
            (simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id)
              ((simCongest Δ B_msg B U).state G id inp Δ u).nbrsOf).2 tid else none) := by
      set stp := (simCongest Δ B_msg B U).state G id inp (Δ - 1) u
      set incp := (simCongest Δ B_msg B U).incoming G id (Δ - 1)
        ((simCongest Δ B_msg B U).state G id inp (Δ - 1)) u
      have h1 := (hstatic (Δ - 1) u).1
      have h2 := (hstatic (Δ - 1) u).2.1
      have h3 := (hstatic (Δ - 1) u).2.2
      have hlt : Δ - 1 < Δ := by omega
      have heq : Δ - 1 + 1 = Δ := by omega
      let nbrsOf' : ℕ → Finset ℕ := fun nb =>
        if nb ∈ stp.myNbrs then
          match incp nb with
          | some bv => if bv.toNat ≠ 0 then insert (bv.toNat - 1) (stp.nbrsOf nb) else stp.nbrsOf nb
          | none => stp.nbrsOf nb
        else stp.nbrsOf nb
      have hrec : (simCongest Δ B_msg B U).state G id inp Δ u =
          let initPair := simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id)
            nbrsOf'
          { stp with
            nbrsOf := nbrsOf'
            vStates := initPair.1
            eStates := initPair.2
            vTrace := fun k eid => if k = 0 then initPair.1 eid else none
            eTrace := fun k tid => if k = 0 then initPair.2 tid else none } := by
        rw [hst_eq, LocalProtocol.state_succ]
        change simCongestRecv Δ B_msg B U (Δ - 1) stp incp = _
        unfold simCongestRecv
        rw [ite_eq_left hlt, ite_eq_left heq]
        dsimp only [nbrsOf']
        rw [h1, h2, h3]
      rw [hrec]
      exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨(hstatic Δ u).1, (hstatic Δ u).2.1, hnbrs_at_Δ u, hmsg0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e hu; rw [hpair_eq.1]; exact hinit.1 e hu
    · intro t hu; rw [hpair_eq.2.1]; exact hinit.2.1 t hu
    · intro tid hne; rw [hpair_eq.2.1] at hne; exact hinit.2.2.1 tid hne
    · intro eid hne; rw [hpair_eq.1] at hne; exact hinit.2.2.2 eid hne
    · intro k hk e hu
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [hpair_eq.2.2.1]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact hinit.1 e hu
    · intro k hk t hu
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [hpair_eq.2.2.2]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact hinit.2.1 t hu
    · intro k hk; omega
  | succ r ih =>
    set t0 := (r + 1) * Δ
    -- During sub-rounds `t0 + k` (`0 ≤ k < Δ`), `vStates`/`eStates`/`vTrace`/`eTrace`/`eRecvTrace`
    -- remain frozen at their round-`t0` values while `msgBuf` accumulates the first `k` messages.
    have hsub : ∀ k < Δ, ∀ w : V,
        ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).vStates =
          ((simCongest Δ B_msg B U).state G id inp t0 w).vStates ∧
        ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).eStates =
          ((simCongest Δ B_msg B U).state G id inp t0 w).eStates ∧
        ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).vTrace =
          ((simCongest Δ B_msg B U).state G id inp t0 w).vTrace ∧
        ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).eTrace =
          ((simCongest Δ B_msg B U).state G id inp t0 w).eTrace ∧
        ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).eRecvTrace =
          ((simCongest Δ B_msg B U).state G id inp t0 w).eRecvTrace ∧
        ∀ (x : V), G.Adj w x → ∀ (j : ℕ)
          (hj : j < (((G.neighborFinset w).image id ∩ (G.neighborFinset x).image id).sort (· ≤
            ·)).length),
          j < k →
          let L := ((G.neighborFinset w).image id ∩ (G.neighborFinset x).image id).sort (· ≤ ·)
          ((simCongest Δ B_msg B U).state G id inp (t0 + k) w).msgBuf (id x) (L[j]) =
            match ((simCongest Δ B_msg B U).state G id inp t0 x).vStates s(id x, L[j]) with
            | some vs => some (U.sendV r s(id x, L[j]) vs {id x, id w, L[j]})
            | none => some 0 := by
      intro k
      induction k with
      | zero =>
        intro _ w
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ h => by omega⟩
      | succ k ihk =>
        intro hk w
        obtain ⟨hv0, he0, hvTr0, heTr0, heR0, hbuf0⟩ := ihk (by omega) w
        have hnotlt : ¬ (t0 + k < Δ) := by
          have : Δ ≤ t0 := Nat.le_mul_of_pos_left Δ (Nat.succ_pos r)
          omega
        have hdiv : (t0 + k - Δ) / Δ = r := by
          have hsub_eq : t0 + k - Δ = r * Δ + k := by dsimp only [t0]; rw [Nat.succ_mul]; omega
          rw [hsub_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            add_zero]
        have hmod : (t0 + k - Δ) % Δ = k := by
          have hsub_eq : t0 + k - Δ = r * Δ + k := by dsimp only [t0]; rw [Nat.succ_mul]; omega
          rw [hsub_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hkne : k + 1 ≠ Δ := by omega
        rw [show t0 + (k + 1) = (t0 + k) + 1 by omega, LocalProtocol.state_succ]
        set stw := (simCongest Δ B_msg B U).state G id inp (t0 + k) w
        set incw := (simCongest Δ B_msg B U).incoming G id (t0 + k)
          ((simCongest Δ B_msg B U).state G id inp (t0 + k)) w
        have hstep_rw : simCongestRecv Δ B_msg B U (t0 + k) stw incw =
            { stw with
              msgBuf := fun nb third =>
                if nb ∈ stw.myNbrs then
                  let L := (stw.myNbrs ∩ stw.nbrsOf nb).sort (· ≤ ·)
                  if h : k < L.length then
                    if L[k] = third then (incw nb).map (BitVec.setWidth B_msg)
                    else stw.msgBuf nb third
                  else stw.msgBuf nb third
                else stw.msgBuf nb third } := by
          unfold simCongestRecv
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
            ite_eq_right_of_eq_false _ _ (eq_false hΔ_ne),
            hmod, ite_eq_right_of_eq_false _ _ (eq_false hkne)]
        refine ⟨by rw [show ((simCongest Δ B_msg B U).recv (t0 + k) stw incw) =
          _ from hstep_rw]; exact hv0,
          by rw [show ((simCongest Δ B_msg B U).recv (t0 + k) stw incw) =
            _ from hstep_rw]; exact he0,
          by rw [show ((simCongest Δ B_msg B U).recv (t0 + k) stw incw) =
            _ from hstep_rw]; exact hvTr0,
          by rw [show ((simCongest Δ B_msg B U).recv (t0 + k) stw incw) =
            _ from hstep_rw]; exact heTr0,
          by rw [show ((simCongest Δ B_msg B U).recv (t0 + k) stw incw) =
            _ from hstep_rw]; exact heR0,
          ?_⟩
        intro x hwx j hj hjk
        change (simCongestRecv Δ B_msg B U (t0 + k) stw incw).msgBuf (id x) _ = _
        rw [hstep_rw]
        dsimp only
        have hx_nb : id x ∈ stw.myNbrs := by
          rw [(hstatic (t0 + k) w).2.1]
          exact Finset.mem_image_of_mem id ((G.mem_neighborFinset w x).mpr hwx)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx_nb), (hstatic (t0 + k) w).2.1,
          hnbrs_stable (t0 + k) (by omega) w, hnbrs_at_Δ w x hwx]
        set L := ((G.neighborFinset w).image id ∩ (G.neighborFinset x).image id).sort (· ≤ ·)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | hjk_eq
        · by_cases hklen : k < L.length
          · rw [dite_eq_left_of_eq_true (eq_true hklen)]
            have hne_elem : L[k] ≠ L[j] := by
              intro heq
              have hnd : L.Nodup := Finset.sort_nodup _ _
              have := (List.Nodup.getElem_inj_iff hnd).mp heq
              omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne_elem)]
            exact hbuf0 x hwx j hj hlt
          · rw [dite_eq_right_of_eq_false (eq_false hklen)]
            exact hbuf0 x hwx j hj hlt
        · subst j
          rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          dsimp only [incw]
          rw [localProtocol_incoming_eq _ _ hid (t0 + k) _ hwx]
          change Option.map (BitVec.setWidth B_msg)
            (some (simCongestSend Δ B_msg B U (t0 + k)
              ((simCongest Δ B_msg B U).state G id inp (t0 + k) x) (id w))) = _
          unfold simCongestSend
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
            ite_eq_right_of_eq_false _ _ (eq_false hΔ_ne),
            hdiv, hmod]
          have hw_nb : id w ∈ ((simCongest Δ B_msg B U).state G id inp (t0 + k) x).myNbrs := by
            rw [(hstatic (t0 + k) x).2.1]
            exact Finset.mem_image_of_mem id ((G.mem_neighborFinset x w).mpr hwx.symm)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hw_nb), (hstatic (t0 + k) x).1,
            (hstatic (t0 + k) x).2.1, hnbrs_stable (t0 + k) (by omega) x,
            hnbrs_at_Δ x w hwx.symm, Finset.inter_comm, dite_eq_left_of_eq_true (eq_true hj),
            (ihk (by omega) x).1]
          cases hvs : ((simCongest Δ B_msg B U).state G id inp t0 x).vStates s(id x, L[k]) with
          | none =>
            simp only [Option.map_some]
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp
          | some vs =>
            simp only [Option.map_some, bitVec_setWidth_roundtrip hB_msg]
    -- Now take the final sub-round `k = Δ - 1` (advancing `t0 + (Δ - 1)` to `(r + 2) * Δ`).
    intro u
    have hstep_eq : (r + 1 + 1) * Δ = (t0 + (Δ - 1)) + 1 := by
      dsimp only [t0]; rw [Nat.succ_mul]; omega
    have hnotlt : ¬ (t0 + (Δ - 1) < Δ) := by
      have : Δ ≤ t0 := Nat.le_mul_of_pos_left Δ (Nat.succ_pos r)
      omega
    have hdiv : (t0 + (Δ - 1) - Δ) / Δ = r := by
      have hsub_eq : t0 + (Δ - 1) - Δ = r * Δ + (Δ - 1) := by
        dsimp only [t0]; rw [Nat.succ_mul]; omega
      rw [hsub_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (t0 + (Δ - 1) - Δ) % Δ = Δ - 1 := by
      have hsub_eq : t0 + (Δ - 1) - Δ = r * Δ + (Δ - 1) := by
        dsimp only [t0]; rw [Nat.succ_mul]; omega
      rw [hsub_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hkeq : (Δ - 1) + 1 = Δ := by omega
    obtain ⟨hmyId, hmyNbrs, hnbrs, _, hv_eq, he_eq, he_supp, hv_supp, hvTr, heTr, heRecvTr⟩ := ih u
    obtain ⟨hv_frz, he_frz, hvTr_frz, heTr_frz, heR_frz, hbuf_prev⟩ := hsub (Δ - 1) (by omega) u
    let msgBuf_fin : ℕ → ℕ → Option (BitVec B_msg) := fun nb third =>
      if nb ∈ ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).myNbrs then
        let L := (((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).myNbrs ∩
          ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).nbrsOf nb).sort (· ≤ ·)
        if h : Δ - 1 < L.length then
          if L[Δ - 1] = third then
            ((simCongest Δ B_msg B U).incoming G id (t0 + (Δ - 1))
              ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1))) u nb).map
              (BitVec.setWidth B_msg)
          else ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).msgBuf nb third
        else ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).msgBuf nb third
      else ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).msgBuf nb third
    have hopp : ∀ (t : {t : Finset V // t ∈ G.cliqueFinset 3}) (x y : V)
        (_hu : u ∈ t.1) (hx : x ∈ t.1) (hy : y ∈ t.1) (_hxu : x ≠ u) (_hyu : y ≠ u) (hxy : x ≠ y)
        (_hlt : id x < id y),
        let exy : {e : Sym2 V // e ∈ G.edgeFinset} :=
          ⟨s(x, y), G.mem_edgeFinset.mpr ((SimpleGraph.mem_cliqueFinset_iff.mp t.2).1 hx hy hxy)⟩
        msgBuf_fin (id x) (id y) = some (P.sendV r exy (P.vState r exy) t) := by
      intro t x y hu hx hy hxu hyu hxy _ exy
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp t.2
      have hux : G.Adj u x := hcl.1 hu hx hxu.symm
      have huy : G.Adj u y := hcl.1 hu hy hyu.symm
      have hxy_adj : G.Adj x y := hcl.1 hx hy hxy
      have hx_nb : id x ∈ ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u).myNbrs := by
        rw [(hstatic (t0 + (Δ - 1)) u).2.1]
        exact Finset.mem_image_of_mem id ((G.mem_neighborFinset u x).mpr hux)
      set L := ((G.neighborFinset u).image id ∩ (G.neighborFinset x).image id).sort (· ≤ ·)
      have hL_len : L.length ≤ Δ := by
        rw [Finset.length_sort]
        calc ((G.neighborFinset u).image id ∩ (G.neighborFinset x).image id).card
            ≤ ((G.neighborFinset u).image id).card := Finset.card_le_card Finset.inter_subset_left
          _ = (G.neighborFinset u).card := Finset.card_image_of_injective _ hid
          _ ≤ Δ := hdeg u
      have hy_in_L : id y ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem id ((G.mem_neighborFinset u y).mpr huy),
         Finset.mem_image_of_mem id ((G.mem_neighborFinset x y).mpr hxy_adj)⟩)
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hy_in_L
      have hj_le : j ≤ Δ - 1 := by omega
      have hvx : ((simCongest Δ B_msg B U).state G id inp t0 x).vStates s(id x, id y) =
          some (P.vState r exy) := (ih x).2.2.2.2.1 exy (by simp [exy])
      have htid : ({id x, id u, id y} : Finset ℕ) = triIdOf id t := by
        have ht3 : t.1 = {x, u, y} := by
          have hsub' : ({x, u, y} : Finset V) ⊆ t.1 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({x, u, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hyu.symm]
            · simp [hxu, hxy]
          exact (Finset.eq_of_subset_of_card_le hsub' (by rw [hcard3, hcl.2])).symm
        rw [triIdOf_eq_image, ht3]
        simp [Finset.image_insert]
      dsimp only [msgBuf_fin]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx_nb), (hstatic (t0 + (Δ - 1)) u).2.1,
        hnbrs_stable (t0 + (Δ - 1)) (by omega) u, hnbrs_at_Δ u x hux]
      rcases lt_or_eq_of_le hj_le with hjlt | rfl
      · have hprev_val := hbuf_prev x hux j hj hjlt
        dsimp only at hprev_val
        rw [hj_eq, hvx, htid] at hprev_val
        by_cases hlen : Δ - 1 < L.length
        · rw [dite_eq_left_of_eq_true (eq_true hlen)]
          have hne_elem : L[Δ - 1] ≠ id y := by
            rw [← hj_eq]
            intro heq
            have hnd : L.Nodup := Finset.sort_nodup _ _
            have := (List.Nodup.getElem_inj_iff hnd).mp heq
            omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_elem)]
          exact hprev_val
        · rw [dite_eq_right_of_eq_false (eq_false hlen)]
          exact hprev_val
      · rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj_eq),
          localProtocol_incoming_eq _ _ hid (t0 + (Δ - 1)) _ hux]
        change Option.map (BitVec.setWidth B_msg)
          (some (simCongestSend Δ B_msg B U (t0 + (Δ - 1))
            ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) x) (id u))) = _
        unfold simCongestSend
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
          ite_eq_right_of_eq_false _ _ (eq_false hΔ_ne),
          hdiv, hmod]
        have hu_nb : id u ∈ ((simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) x).myNbrs := by
          rw [(hstatic (t0 + (Δ - 1)) x).2.1]
          exact Finset.mem_image_of_mem id ((G.mem_neighborFinset x u).mpr hux.symm)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hu_nb), (hstatic (t0 + (Δ - 1)) x).1,
          (hstatic (t0 + (Δ - 1)) x).2.1, hnbrs_stable (t0 + (Δ - 1)) (by omega) x,
          hnbrs_at_Δ x u hux.symm, Finset.inter_comm, dite_eq_left_of_eq_true (eq_true hj), hj_eq,
          (hsub (Δ - 1) (by omega) x).1, hvx, htid]
        simp only [Option.map_some, bitVec_setWidth_roundtrip hB_msg]
        rfl
    have hstep := simStepHypergraphState_spec U G hid vInp r u (oppMsg := msgBuf_fin)
      hv_eq he_eq he_supp hv_supp hopp
    have hfin_rw : (simCongest Δ B_msg B U).state G id inp ((r + 1 + 1) * Δ) u =
        let st_prev := (simCongest Δ B_msg B U).state G id inp (t0 + (Δ - 1)) u
        let step := simStepHypergraphState U r (id u) ((G.neighborFinset u).image id)
          ((simCongest Δ B_msg B U).state G id inp t0 u).vStates
          ((simCongest Δ B_msg B U).state G id inp t0 u).eStates msgBuf_fin
        { st_prev with
          vStates := step.1
          eStates := step.2.1
          msgBuf := fun _ _ => none
          vTrace := fun m eid => if m = r + 1 then step.1 eid else st_prev.vTrace m eid
          eTrace := fun m tid => if m = r + 1 then step.2.1 tid else st_prev.eTrace m tid
          eRecvTrace := fun m tid vid =>
            if m = r then step.2.2 tid vid else st_prev.eRecvTrace m tid vid } := by
      rw [hstep_eq, LocalProtocol.state_succ]
      change simCongestRecv Δ B_msg B U (t0 + (Δ - 1)) _ _ = _
      unfold simCongestRecv
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
        ite_eq_right_of_eq_false _ _ (eq_false hΔ_ne),
        hdiv, hmod, ite_eq_left_of_eq_true _ _ (eq_true hkeq)]
      dsimp only [msgBuf_fin]
      rw [(hstatic (t0 + (Δ - 1)) u).1, (hstatic (t0 + (Δ - 1)) u).2.1, hv_frz, he_frz]
    have hge_Δ : Δ ≤ (r + 1 + 1) * Δ := Nat.le_mul_of_pos_left Δ (Nat.succ_pos (r + 1))
    refine ⟨(hstatic _ u).1, (hstatic _ u).2.1,
      by rw [hnbrs_stable _ hge_Δ]; exact hnbrs_at_Δ u,
      by rw [hfin_rw], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e hu; rw [hfin_rw]; exact hstep.1 e hu
    · intro t hu; rw [hfin_rw]; exact hstep.2.1 t hu
    · intro tid hne; rw [hfin_rw] at hne; exact hstep.2.2.2.1 tid hne
    · intro eid hne; rw [hfin_rw] at hne; exact hstep.2.2.2.2 eid hne
    · intro k hk e hu
      rw [hfin_rw]; dsimp only
      by_cases hkr : k = r + 1
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hstep.1 e hu
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr), hvTr_frz]; exact hvTr k (by omega) e hu
    · intro k hk t hu
      rw [hfin_rw]; dsimp only
      by_cases hkr : k = r + 1
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hstep.2.1 t hu
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr), heTr_frz]; exact heTr k (by omega) t hu
    · intro k hk t hu e
      rw [hfin_rw]; dsimp only
      by_cases hkr : k = r
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hstep.2.2.1 t hu e
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr),
        heR_frz]; exact heRecvTr k (by omega) t hu e

/-- Local extraction of `VertexEssentialInfo` from a node's `SimCongestState` (Claim 10 Item 4). -/
@[expose] noncomputable def extractCongestVertexInfo {V VInput VState EState MsgE : Type*}
    [Fintype V] [DecidableEq V] {B_msg : ℕ}
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput)
    (r : ℕ) (e : {e : Sym2 V // e ∈ G.edgeFinset})
    (st : SimCongestState VInput VState EState B_msg) :
    Option (VertexEssentialInfo
      (U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp) e r) :=
  let _ := Classical.propDecidable
    ((∀ k : Fin (r + 1), (st.vTrace k.val (edgeIdOf id e)).isSome) ∧
      (∀ k : Fin r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
        e ∈ (reducedHypergraph G).verts t → (st.eTrace k.val (triIdOf id t)).isSome))
  if h : (∀ k : Fin (r + 1), (st.vTrace k.val (edgeIdOf id e)).isSome) ∧
      (∀ k : Fin r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
        e ∈ (reducedHypergraph G).verts t → (st.eTrace k.val (triIdOf id t)).isSome) then
    some
      { stateTrace := fun k => (st.vTrace k.val (edgeIdOf id e)).get (h.1 k)
        sentTrace := fun k t =>
          U.sendV k.val (edgeIdOf id e) ((st.vTrace k.val (edgeIdOf id e)).get
            (h.1 ⟨k.val, by omega⟩)) (triIdOf id t)
        recvTrace := fun k t =>
          if ht : e ∈ (reducedHypergraph G).verts t then
            some (U.sendE k.val (triIdOf id t)
              ((st.eTrace k.val (triIdOf id t)).get (h.2 k t ht)) (edgeIdOf id e))
          else none }
  else none

/-- Local extraction of `EdgeEssentialInfo` from a node's `SimCongestState` (Claim 10 Item 4). -/
@[expose] noncomputable def extractCongestEdgeInfo {V VInput VState EState MsgE : Type*}
    [Fintype V] [DecidableEq V] {B_msg : ℕ}
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput)
    (r : ℕ) (t : {t : Finset V // t ∈ G.cliqueFinset 3})
    (st : SimCongestState VInput VState EState B_msg) :
    Option (EdgeEssentialInfo
      (U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp) t r) :=
  let _ := Classical.propDecidable (∀ k : Fin (r + 1), (st.eTrace k.val (triIdOf id t)).isSome)
  if h : ∀ k : Fin (r + 1), (st.eTrace k.val (triIdOf id t)).isSome then
    some
      { stateTrace := fun k => (st.eTrace k.val (triIdOf id t)).get (h k)
        sentTrace := fun k e =>
          U.sendE k.val (triIdOf id t) ((st.eTrace k.val (triIdOf id t)).get
            (h ⟨k.val, by omega⟩)) (edgeIdOf id e)
        recvTrace := fun k e => st.eRecvTrace k.val (triIdOf id t) (edgeIdOf id e) }
  else none

/-- **Claim 10 (`CONGEST` coherency)** (`clm:AlgorithmReductionSimulation`, Items 1–4):
After `(r + 1) * Δ` `CONGEST` rounds of `simCongest Δ B_msg B U` on `G`, for every edge `e` of `G`
its endpoints `V_e` are `I^{Alg}_{v^e, r}`-coherent, and for every triangle `t` of `G` its vertices
`V_t` are `I^{Alg}_{e^t, r}`-coherent. -/
theorem simCongest_coherent {V VInput VState EState MsgE : Type*}
    [Fintype V] [DecidableEq V] {b Δ B_msg B : ℕ}
    (hΔ_pos : 1 ≤ Δ) (hB_id : b + 1 ≤ B) (hB_msg : B_msg ≤ B)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    {id : V → ℕ} (hid : Function.Injective id) (hid_lt : ∀ v : V, id v < 2 ^ b)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    (∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
      IsCoherent {u : V | u ∈ e.1}
        (fun u => extractCongestVertexInfo U G id vInp r e
          ((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u))
        (vertexEssentialInfo P e r)) ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
      IsCoherent (t.1 : Set V)
        (fun u => extractCongestEdgeInfo U G id vInp r t
          ((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u))
        (edgeEssentialInfo P t r)) := by
  intro P
  have hspec := simCongest_state_spec hΔ_pos hB_id hB_msg U G hdeg hid hid_lt hinp r
  refine ⟨?_, ?_⟩
  · intro e
    rw [isCoherent_iff]
    intro u hu
    obtain ⟨_, _, _, _, _, _, _, _, hvTr, heTr, _⟩ := hspec u
    have hcond : (∀ k : Fin (r + 1),
          (((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u).vTrace k.val
            (edgeIdOf id e)).isSome) ∧
        (∀ k : Fin r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
          e ∈ (reducedHypergraph G).verts t →
            (((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u).eTrace k.val
              (triIdOf id t)).isSome) := by
      refine ⟨fun k => by rw [hvTr k.val (by omega) e hu]; rfl, fun k t ht => ?_⟩
      have hcov : EdgeCoversTriangle e.1 t.1 := mem_reducedHypergraph_verts_iff.mp ht
      rw [heTr k.val (by omega) t (hcov u hu)]
      rfl
    dsimp only [extractCongestVertexInfo]
    rw [dite_eq_left hcond]
    congr 1
    apply VertexEssentialInfo.ext
    · funext k
      have h1 := hvTr k.val (by omega) e hu
      simp only [h1, Option.get_some]; rfl
    · funext k t
      have h1 := hvTr k.val (by omega) e hu
      simp only [h1, Option.get_some]; rfl
    · funext k t
      rw [vertexEssentialInfo_recvTrace]
      dsimp only
      by_cases ht : e ∈ (reducedHypergraph G).verts t
      · rw [dite_eq_left ht, ite_eq_left ht]
        have hcov : EdgeCoversTriangle e.1 t.1 := mem_reducedHypergraph_verts_iff.mp ht
        have h1 := heTr k.val (by omega) t (hcov u hu)
        simp only [h1, Option.get_some]; rfl
      · rw [dite_eq_right ht, ite_eq_right ht]
  · intro t
    rw [isCoherent_iff]
    intro u hu
    obtain ⟨_, _, _, _, _, _, _, _, _, heTr, heRecvTr⟩ := hspec u
    have hcond : ∀ k : Fin (r + 1),
        (((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u).eTrace k.val
          (triIdOf id t)).isSome :=
      fun k => by rw [heTr k.val (by omega) t hu]; rfl
    dsimp only [extractCongestEdgeInfo]
    rw [dite_eq_left hcond]
    congr 1
    apply EdgeEssentialInfo.ext
    · funext k
      have h1 := heTr k.val (by omega) t hu
      simp only [h1, Option.get_some]; rfl
    · funext k e
      have h1 := heTr k.val (by omega) t hu
      simp only [h1, Option.get_some]; rfl
    · funext k e
      have h1 := heRecvTr k.val k.isLt t hu e
      rw [edgeEssentialInfo_recvTrace]
      change (((simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u).eRecvTrace k.val
        (triIdOf id t) (edgeIdOf id e)) = _
      rw [h1]
      by_cases hin : e ∈ (reducedHypergraph G).verts t
      · rw [ite_eq_left hin, ite_eq_left hin]
      · rw [ite_eq_right hin, ite_eq_right hin]

/-- **Claim 9, Item 2 (uniform version)** (`clm:AlgorithmReductionComplexity`, Section 4):
Simulating a `UniformHypergraphProtocol` `U` with `BitVec B_msg` node-to-hyperedge messages via
`simCongest Δ B_msg B U` for `(r + 1) * Δ` `CONGEST` rounds (`B ≥ max (b + 1) B_msg`) selects the
exact same edge set as `P.outputCover r` (holds for all `Δ : ℕ`, including `Δ = 0`). -/
theorem simCongest_selectedEdges {V VInput VState EState MsgE : Type*}
    [Fintype V] [DecidableEq V] {b Δ B_msg B : ℕ}
    (hB_id : b + 1 ≤ B) (hB_msg : B_msg ≤ B)
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState (BitVec B_msg) MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    {id : V → ℕ} (hid : Function.Injective id) (hid_lt : ∀ v : V, id v < 2 ^ b)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    selectedEdges G id ((simCongest Δ B_msg B U).run G id inp ((r + 1) * Δ)) =
      (P.outputCover r).map (Function.Embedding.subtype _) := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      have hno : ¬ G.Adj u v := by
        intro huv
        have hpos : 1 ≤ (G.neighborFinset u).card :=
          Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
        have := hdeg u
        omega
      rw [mk_mem_selectedEdges_iff]
      simp [hno]
  · have hΔ_pos : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
    have hspec := simCongest_state_spec hΔ_pos hB_id hB_msg U G hdeg hid hid_lt hinp r
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_selectedEdges_iff]
      simp only [Finset.mem_map, Function.Embedding.coe_subtype,
        HypergraphProtocol.mem_outputCover_iff, Subtype.exists, exists_and_right,
        exists_eq_right, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨huv, hout⟩
        refine ⟨huv, ?_⟩
        let e0 : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        rcases hout with hu_out | hv_out
        · obtain ⟨huId, _, _, _, huv_st, _, _, _, _, _, _⟩ := hspec u
          set stu := (simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u
          change (match stu.vStates s(stu.myId, id v) with
            | some vs => U.outputV s(stu.myId, id v) vs | none => false) = true at hu_out
          rw [huId] at hu_out
          have h1 : stu.vStates s(id u, id v) = some _ := huv_st e0 (by simp [e0])
          rw [h1] at hu_out
          exact hu_out
        · obtain ⟨hvId, _, _, _, hvu_st, _, _, _, _, _, _⟩ := hspec v
          set stv := (simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) v
          change (match stv.vStates s(stv.myId, id u) with
            | some vs => U.outputV s(stv.myId, id u) vs | none => false) = true at hv_out
          rw [hvId, Sym2.eq_swap] at hv_out
          have h1 : stv.vStates s(id u, id v) = some _ := hvu_st e0 (by simp [e0])
          rw [h1] at hv_out
          exact hv_out
      · rintro ⟨huv, hout⟩
        refine ⟨huv, Or.inl ?_⟩
        let e0 : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        obtain ⟨huId, _, _, _, huv_st, _, _, _, _, _, _⟩ := hspec u
        set stu := (simCongest Δ B_msg B U).state G id inp ((r + 1) * Δ) u
        change (match stu.vStates s(stu.myId, id v) with
          | some vs => U.outputV s(stu.myId, id v) vs | none => false) = true
        rw [huId]
        have h1 : stu.vStates s(id u, id v) = some _ := huv_st e0 (by simp [e0])
        rw [h1]
        exact hout

end CongestSimulation

/-! ### 2. Claim 9 (`clm:AlgorithmReductionComplexity`) for Arbitrary `HypergraphProtocol`s -/

section Claim9General

/-- Wrap an arbitrary `HypergraphProtocol` on `reducedHypergraph G` as a
`UniformHypergraphProtocol` on `Sym2 ℕ`/`Finset ℕ` via `id` (preserving exact `BitVec B_msg`
vertex-to-hyperedge messages when `MsgV = BitVec B_msg`). -/
@[expose] noncomputable def embedHypergraphProtocol {V VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V] [Inhabited MsgV]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (P : HypergraphProtocol {e : Sym2 V // e ∈ G.edgeFinset}
      {t : Finset V // t ∈ G.cliqueFinset 3} VState EState MsgV MsgE (reducedHypergraph G)) :
    UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) Unit (Option VState) (Option EState)
      MsgV (Option MsgE) where
  initV eid _ _ :=
    let _ := Classical.propDecidable (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid)
    if h : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid then
      some (P.initV (Classical.choose h))
    else none
  initE tid _ :=
    let _ := Classical.propDecidable
      (∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid)
    if h : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid then
      some (P.initE (Classical.choose h))
    else none
  sendV r eid st tid :=
    match st with
    | some s =>
        let _ := Classical.propDecidable
          (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid)
        let _ := Classical.propDecidable
          (∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid)
        if he : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid then
          if ht : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid then
            P.sendV r (Classical.choose he) s (Classical.choose ht)
          else default
        else default
    | none => default
  sendE r tid st eid :=
    match st with
    | some s =>
        let _ := Classical.propDecidable
          (∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid)
        let _ := Classical.propDecidable
          (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid)
        if ht : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid then
          if he : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid then
            some (P.sendE r (Classical.choose ht) s (Classical.choose he))
          else none
        else none
    | none => none
  recvV r eid st inc :=
    match st with
    | some s =>
        let _ := Classical.propDecidable
          (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid)
        if he : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid then
          some (P.recvV r (Classical.choose he) s fun t =>
            (inc (triIdOf id t)).join)
        else none
    | none => none
  recvE r tid st inc :=
    match st with
    | some s =>
        let _ := Classical.propDecidable
          (∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid)
        if ht : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid then
          some (P.recvE r (Classical.choose ht) s fun e => inc (edgeIdOf id e))
        else none
    | none => none
  outputV eid st :=
    match st with
    | some s =>
        let _ := Classical.propDecidable
          (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid)
        if he : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = eid then
          P.outputV (Classical.choose he) s
        else false
    | none => false

private lemma embedHypergraphProtocol_states {V VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V] [Inhabited MsgV]
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (P : HypergraphProtocol {e : Sym2 V // e ∈ G.edgeFinset}
      {t : Finset V // t ∈ G.cliqueFinset 3} VState EState MsgV MsgE (reducedHypergraph G))
    (r : ℕ) :
    let P' := (embedHypergraphProtocol G id P).toHypergraphProtocol
      (reducedHypergraph G) (edgeIdOf id) (triIdOf id) (fun _ => ())
    (∀ e, P'.vState r e = some (P.vState r e)) ∧
    (∀ t, P'.eState r t = some (P.eState r t)) := by
  intro P'
  have hE : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
      ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = edgeIdOf id e := fun e => ⟨e, rfl⟩
  have hT : ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
      ∃ t' : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t' = triIdOf id t :=
        fun t => ⟨t, rfl⟩
  induction r with
  | zero =>
    constructor
    · intro e
      rw [HypergraphProtocol.vState_zero, HypergraphProtocol.vState_zero]
      dsimp only [P']
      rw [UniformHypergraphProtocol.toHypergraphProtocol_initV]
      dsimp only [embedHypergraphProtocol]
      rw [dite_eq_left_of_eq_true (eq_true (hE e)),
        edgeIdOf_injective hid (Classical.choose_spec (hE e))]
    · intro t
      rw [HypergraphProtocol.eState_zero, HypergraphProtocol.eState_zero]
      dsimp only [P']
      rw [UniformHypergraphProtocol.toHypergraphProtocol_initE]
      dsimp only [embedHypergraphProtocol]
      rw [dite_eq_left_of_eq_true (eq_true (hT t)),
        triIdOf_injective hid (Classical.choose_spec (hT t))]
  | succ r ih =>
    constructor
    · intro e
      let incV' : Finset ℕ → Option (Option MsgE) := fun tid =>
        let _ := Classical.propDecidable (∃ t' : {t : Finset V // t ∈ G.cliqueFinset 3},
          triIdOf id t' = tid)
        if h : ∃ t' : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t' = tid then
          (let _ := Classical.decEq {e : Sym2 V // e ∈ G.edgeFinset}
           fun t => if e ∈ (reducedHypergraph G).verts t then
             some (P'.sendE r t (P'.eState r t) e) else none) (Classical.choose h)
        else none
      have hstep : P'.vState (r + 1) e =
          (embedHypergraphProtocol G id P).recvV r (edgeIdOf id e) (P'.vState r e) incV' := rfl
      rw [hstep, ih.1 e]
      dsimp only [embedHypergraphProtocol]
      rw [dite_eq_left_of_eq_true (eq_true (hE e)),
        edgeIdOf_injective hid (Classical.choose_spec (hE e))]
      congr 1; congr 1
      funext t
      dsimp only [incV']
      rw [dite_eq_left_of_eq_true (eq_true (hT t)),
        triIdOf_injective hid (Classical.choose_spec (hT t))]
      by_cases hin : e ∈ (reducedHypergraph G).verts t
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        change Option.join (some ((embedHypergraphProtocol G id P).sendE r (triIdOf id t)
          (P'.eState r t) (edgeIdOf id e))) = _
        rw [ih.2 t]
        dsimp only [embedHypergraphProtocol]
        rw [dite_eq_left_of_eq_true (eq_true (hT t)),
          triIdOf_injective hid (Classical.choose_spec (hT t)),
          dite_eq_left_of_eq_true (eq_true (hE e)),
          edgeIdOf_injective hid (Classical.choose_spec (hE e)),
          ite_eq_left hin]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_eq_right hin]
        rfl
    · intro t
      let incE' : Sym2 ℕ → Option MsgV := fun eid =>
        let _ := Classical.propDecidable (∃ e' : {e : Sym2 V // e ∈ G.edgeFinset},
          edgeIdOf id e' = eid)
        if h : ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = eid then
          (let _ := Classical.decEq {e : Sym2 V // e ∈ G.edgeFinset}
           fun e => if e ∈ (reducedHypergraph G).verts t then
             some (P'.sendV r e (P'.vState r e) t) else none) (Classical.choose h)
        else none
      have hstep : P'.eState (r + 1) t =
          (embedHypergraphProtocol G id P).recvE r (triIdOf id t) (P'.eState r t) incE' := rfl
      rw [hstep, ih.2 t]
      dsimp only [embedHypergraphProtocol]
      rw [dite_eq_left_of_eq_true (eq_true (hT t)),
        triIdOf_injective hid (Classical.choose_spec (hT t))]
      congr 1; congr 1
      funext e
      dsimp only [incE']
      rw [dite_eq_left_of_eq_true (eq_true (hE e)),
        edgeIdOf_injective hid (Classical.choose_spec (hE e))]
      by_cases hin : e ∈ (reducedHypergraph G).verts t
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hin)]
        change some ((embedHypergraphProtocol G id P).sendV r (edgeIdOf id e)
          (P'.vState r e) (triIdOf id t)) = _
        rw [ih.1 e]
        dsimp only [embedHypergraphProtocol]
        rw [dite_eq_left_of_eq_true (eq_true (hE e)),
          edgeIdOf_injective hid (Classical.choose_spec (hE e)),
          dite_eq_left_of_eq_true (eq_true (hT t)),
          triIdOf_injective hid (Classical.choose_spec (hT t)),
          ite_eq_left hin]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_eq_right hin]

/-- **Claim 9, Item 1** (`clm:AlgorithmReductionComplexity`, Section 4):
Any `r`-round `HypergraphProtocol` `P` on `reducedHypergraph G` can be simulated on `G` in `r + 1`
(`O(r)`) `LOCAL` rounds with identical selected edge cover. -/
theorem claim9_local_simulation.{u₁, u₂, u₃, u₄, u₅}
    {V : Type u₁} {VState : Type u₂} {EState : Type u₃} {MsgV : Type u₄} {MsgE : Type u₅}
    [Fintype V] [DecidableEq V] [Inhabited MsgV]
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (P : HypergraphProtocol {e : Sym2 V // e ∈ G.edgeFinset}
      {t : Finset V // t ∈ G.cliqueFinset 3} VState EState MsgV MsgE (reducedHypergraph G))
    (r : ℕ) :
    ∃ (State : Type (max u₂ u₃ u₄)) (Msg : Type u₄)
      (Q : LocalProtocol ℕ (ℕ → Unit) State Msg (ℕ → Bool)),
      selectedEdges G id (Q.run G id (fun _ _ => ()) (r + 1)) =
        (P.outputCover r).map (Function.Embedding.subtype _) := by
  let U := embedHypergraphProtocol G id P
  refine ⟨SimLocalState Unit (Option VState) (Option EState) MsgV, SimLocalMsg MsgV, simLocal U, ?_⟩
  rw [simLocal_selectedEdges U G hid (vInp := fun _ => ()) (fun _ _ _ => rfl) r]
  congr 1
  ext e
  rw [HypergraphProtocol.mem_outputCover_iff, HypergraphProtocol.mem_outputCover_iff]
  have hst := (embedHypergraphProtocol_states G hid P r).1 e
  change U.outputV (edgeIdOf id e)
    ((U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) (fun _ => ())).vState
      r e) = true ↔ _
  rw [hst]
  dsimp only [U, embedHypergraphProtocol]
  have hE : ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = edgeIdOf id e := ⟨e, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hE), edgeIdOf_injective hid (Classical.choose_spec hE)]

/-- **Claim 9, Item 2** (`clm:AlgorithmReductionComplexity`, Section 4):
Any `r`-round `CONGEST` `HypergraphProtocol` `P` on `reducedHypergraph G` with `BitVec B_msg`
messages can be simulated on `G` in `(r + 1) * Δ` (`O(Δ * r)`) `CONGEST` rounds with `BitVec B`
messages (`B ≥ max (b + 1) B_msg`) and identical selected edge cover. -/
theorem claim9_congest_simulation.{u₁, u₂, u₃, u₅}
    {V : Type u₁} {VState : Type u₂} {EState : Type u₃} {MsgE : Type u₅}
    [Fintype V] [DecidableEq V] {b Δ B_msg B : ℕ}
    (hB_id : b + 1 ≤ B) (hB_msg : B_msg ≤ B)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ)
    {id : V → ℕ} (hid : Function.Injective id) (hid_lt : ∀ v : V, id v < 2 ^ b)
    (P : HypergraphProtocol {e : Sym2 V // e ∈ G.edgeFinset}
      {t : Finset V // t ∈ G.cliqueFinset 3} VState EState (BitVec B_msg) MsgE
      (reducedHypergraph G))
    (r : ℕ) :
    ∃ (State : Type (max u₂ u₃)) (Q : CongestProtocol ℕ (ℕ → Unit) State (ℕ → Bool) B),
      selectedEdges G id (Q.run G id (fun _ _ => ()) ((r + 1) * Δ)) =
        (P.outputCover r).map (Function.Embedding.subtype _) := by
  let U := embedHypergraphProtocol G id P
  refine ⟨SimCongestState Unit (Option VState) (Option EState) B_msg, simCongest Δ B_msg B U, ?_⟩
  rw [simCongest_selectedEdges hB_id hB_msg U G hdeg hid hid_lt (vInp := fun _ => ())
    (fun _ _ _ => rfl) r]
  congr 1
  ext e
  rw [HypergraphProtocol.mem_outputCover_iff, HypergraphProtocol.mem_outputCover_iff]
  have hst := (embedHypergraphProtocol_states G hid P r).1 e
  change U.outputV (edgeIdOf id e)
    ((U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) (fun _ => ())).vState
      r e) = true ↔ _
  rw [hst]
  dsimp only [U, embedHypergraphProtocol]
  have hE : ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = edgeIdOf id e := ⟨e, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hE), edgeIdOf_injective hid (Classical.choose_spec hE)]

end Claim9General

end Papers.arxiv_2402_13985
