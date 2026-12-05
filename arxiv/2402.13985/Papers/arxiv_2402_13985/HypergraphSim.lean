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

public import Papers.arxiv_2402_13985.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# `LOCAL` Simulation of Hypergraph Protocols on `H_G` over `G` (Section 4)

This module formalizes Observation 2, uniform ID-labeled hypergraph protocols, and the `LOCAL`
simulation side of Claims 9 and 10 of arXiv:2402.13985:

- **Observation 2** (`obs:EssentialInformation`): the essential information `I^{Alg}_{v, i}` /
  `I^{Alg}_{e, i}` after round `i` determines the round-`(i + 1)` messages sent by `v` / `e`.
- **Uniform ID-based hypergraph protocols** (`UniformHypergraphProtocol`) and their instantiation
  on `reducedHypergraph G`.
- **Claim 10 (`LOCAL` coherency)** (`clm:AlgorithmReductionSimulation`, Items 1–4): triangle
  discovery in `1` round, `v^e → e^t` message delivery in `1` round, `0`-round `e^t → v^e`
  local simulation, and `V_e`- / `V_t`-coherency preservation (`simLocal_coherent`).
- **Claim 9, Item 1 (uniform)** (`clm:AlgorithmReductionComplexity`): compiling any `r`-round
  `UniformHypergraphProtocol` on `reducedHypergraph G` into an `(r + 1)`-round `LOCAL` protocol
  (`simLocal`) on `G` with identical selected edge cover (`simLocal_selectedEdges`).
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 1. Observation 2 (`obs:EssentialInformation`) & Essential-Information Updates -/

section Observation2

variable {V E VState EState MsgV MsgE : Type*} {H : FinHypergraph V E}

/-- Round-`i` message sent by hypergraph node `v` to `e`, computed solely from `I^{Alg}_{v, i}`. -/
@[expose] def vertexSendOfEssentialInfo
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) {v : V} {i : ℕ}
    (I : VertexEssentialInfo P v i) (e : E) : MsgV :=
  P.sendV i v (I.stateTrace ⟨i, Nat.lt_succ_self i⟩) e

/-- Round-`i` message sent by hypergraph hyperedge `e` to `v`, computed solely from
`I^{Alg}_{e, i}`. -/
@[expose] def edgeSendOfEssentialInfo
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) {e : E} {i : ℕ}
    (I : EdgeEssentialInfo P e i) (v : V) : MsgE :=
  P.sendE i e (I.stateTrace ⟨i, Nat.lt_succ_self i⟩) v

/-- **Observation 2 (node part)** (`obs:EssentialInformation`, Section 4): the essential
information `I^{Alg}_{v, i}` of hypergraph node `v` after round `i` determines the exact message
that `v` sends to any hyperedge `e` in round `i + 1`. -/
theorem vertexEssentialInfo_determines_send
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) (e : E) :
    vertexSendOfEssentialInfo P (vertexEssentialInfo P v i) e =
      P.sendV i v (P.vState i v) e :=
  rfl

/-- **Observation 2 (hyperedge part)** (`obs:EssentialInformation`, Section 4): the essential
information `I^{Alg}_{e, i}` of hyperedge `e` after round `i` determines the exact message that
`e` sends to any node `v` in round `i + 1`. -/
theorem edgeEssentialInfo_determines_send
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) (v : V) :
    edgeSendOfEssentialInfo P (edgeEssentialInfo P e i) v =
      P.sendE i e (P.eState i e) v :=
  rfl

/-- Deterministic one-round advance of `VertexEssentialInfo` given round-`i` incoming messages. -/
@[expose] def nextVertexEssentialInfo
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) {v : V} {i : ℕ}
    (I : VertexEssentialInfo P v i) (incE : E → Option MsgE) :
    VertexEssentialInfo P v (i + 1) where
  stateTrace r :=
    if h : r.val < i + 1 then I.stateTrace ⟨r.val, h⟩
    else P.recvV i v (I.stateTrace ⟨i, Nat.lt_succ_self i⟩) incE
  sentTrace r e :=
    if h : r.val < i then I.sentTrace ⟨r.val, h⟩ e
    else vertexSendOfEssentialInfo P I e
  recvTrace r e :=
    if h : r.val < i then I.recvTrace ⟨r.val, h⟩ e
    else incE e

/-- Deterministic one-round advance of `EdgeEssentialInfo` given round-`i` incoming messages. -/
@[expose] def nextEdgeEssentialInfo
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) {e : E} {i : ℕ}
    (I : EdgeEssentialInfo P e i) (incV : V → Option MsgV) :
    EdgeEssentialInfo P e (i + 1) where
  stateTrace r :=
    if h : r.val < i + 1 then I.stateTrace ⟨r.val, h⟩
    else P.recvE i e (I.stateTrace ⟨i, Nat.lt_succ_self i⟩) incV
  sentTrace r v :=
    if h : r.val < i then I.sentTrace ⟨r.val, h⟩ v
    else edgeSendOfEssentialInfo P I v
  recvTrace r v :=
    if h : r.val < i then I.recvTrace ⟨r.val, h⟩ v
    else incV v

/-- Advancing the canonical `vertexEssentialInfo P v i` with round-`i` hyperedge messages produces
`vertexEssentialInfo P v (i + 1)`. -/
theorem nextVertexEssentialInfo_eq
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (v : V) (i : ℕ) :
    let _ := Classical.decEq V
    nextVertexEssentialInfo P (vertexEssentialInfo P v i)
        (fun e => if v ∈ H.verts e then some (P.sendE i e (P.eState i e) v) else none) =
      vertexEssentialInfo P v (i + 1) := by
  apply VertexEssentialInfo.ext
  · funext r
    simp only [nextVertexEssentialInfo, vertexEssentialInfo_stateTrace]
    by_cases h : r.val < i + 1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have hr : r.val = i + 1 := by have := r.isLt; omega
      rw [hr]; rfl
  · funext r e
    simp only [nextVertexEssentialInfo, vertexEssentialInfo_sentTrace,
      vertexEssentialInfo_stateTrace, vertexSendOfEssentialInfo]
    by_cases h : r.val < i
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have hr : r.val = i := by have := r.isLt; omega
      rw [hr]
  · funext r e
    simp only [nextVertexEssentialInfo]
    rw [vertexEssentialInfo_recvTrace]
    by_cases h : r.val < i
    · rw [dite_eq_left h, vertexEssentialInfo_recvTrace]
    · rw [dite_eq_right h]
      have hr : r.val = i := by have := r.isLt; omega
      rw [hr]

/-- Advancing the canonical `edgeEssentialInfo P e i` with round-`i` node messages produces
`edgeEssentialInfo P e (i + 1)`. -/
theorem nextEdgeEssentialInfo_eq
    (P : HypergraphProtocol V E VState EState MsgV MsgE H) (e : E) (i : ℕ) :
    let _ := Classical.decEq V
    nextEdgeEssentialInfo P (edgeEssentialInfo P e i)
        (fun v => if v ∈ H.verts e then some (P.sendV i v (P.vState i v) e) else none) =
      edgeEssentialInfo P e (i + 1) := by
  apply EdgeEssentialInfo.ext
  · funext r
    simp only [nextEdgeEssentialInfo, edgeEssentialInfo_stateTrace]
    by_cases h : r.val < i + 1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have hr : r.val = i + 1 := by have := r.isLt; omega
      rw [hr]; rfl
  · funext r v
    simp only [nextEdgeEssentialInfo, edgeEssentialInfo_sentTrace,
      edgeEssentialInfo_stateTrace, edgeSendOfEssentialInfo]
    by_cases h : r.val < i
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have hr : r.val = i := by have := r.isLt; omega
      rw [hr]
  · funext r v
    simp only [nextEdgeEssentialInfo]
    rw [edgeEssentialInfo_recvTrace]
    by_cases h : r.val < i
    · rw [dite_eq_left h, edgeEssentialInfo_recvTrace]
    · rw [dite_eq_right h]
      have hr : r.val = i := by have := r.isLt; omega
      rw [hr]

end Observation2

/-! ### 2. Uniform ID-Based Hypergraph Protocols & Instantiation on `H_G` -/

section UniformHypergraph

/-- A graph-independent distributed protocol on ID-labeled hypergraphs: nodes are addressed by
`VId`, hyperedges by `EId`, and nodes receive local input of type `VInput` (e.g., `Unit` in the
unweighted case or `ℝ` edge weights in the weighted case). -/
structure UniformHypergraphProtocol (VId EId VInput VState EState MsgV MsgE : Type*) where
  /-- Initial state of a hypergraph node given its ID, local input, and incident hyperedge IDs. -/
  initV : VId → VInput → Finset EId → VState
  /-- Initial state of a hyperedge given its ID and incident node IDs. -/
  initE : EId → Finset VId → EState
  /-- Message sent by hypergraph node `vid` to incident hyperedge `eid` in round `r`. -/
  sendV : ℕ → VId → VState → EId → MsgV
  /-- Message sent by hyperedge `eid` to incident node `vid` in round `r`. -/
  sendE : ℕ → EId → EState → VId → MsgE
  /-- State transition of hypergraph node `vid` from its state and incoming hyperedge messages. -/
  recvV : ℕ → VId → VState → (EId → Option MsgE) → VState
  /-- State transition of hyperedge `eid` from its state and incoming node messages. -/
  recvE : ℕ → EId → EState → (VId → Option MsgV) → EState
  /-- Final cover membership decision for hypergraph node `vid`. -/
  outputV : VId → VState → Bool

/-- Instantiate a `UniformHypergraphProtocol` on a concrete `FinHypergraph V E` via ID maps
`vId : V → VId`, `eId : E → EId`, and node inputs `vInp : V → VInput`. -/
@[expose] noncomputable def UniformHypergraphProtocol.toHypergraphProtocol
    {V E VId EId VInput VState EState MsgV MsgE : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq VId] [DecidableEq EId]
    (U : UniformHypergraphProtocol VId EId VInput VState EState MsgV MsgE)
    (H : FinHypergraph V E) (vId : V → VId) (eId : E → EId) (vInp : V → VInput) :
    HypergraphProtocol V E VState EState MsgV MsgE H where
  initV v := U.initV (vId v) (vInp v) ((Finset.univ.filter fun e => v ∈ H.verts e).image eId)
  initE e := U.initE (eId e) ((H.verts e).image vId)
  sendV r v s e := U.sendV r (vId v) s (eId e)
  sendE r e s v := U.sendE r (eId e) s (vId v)
  recvV r v s inc :=
    U.recvV r (vId v) s fun eid =>
      let _ := Classical.propDecidable (∃ e : E, eId e = eid)
      if h : ∃ e : E, eId e = eid then inc (Classical.choose h) else none
  recvE r e s inc :=
    U.recvE r (eId e) s fun vid =>
      let _ := Classical.propDecidable (∃ v : V, vId v = vid)
      if h : ∃ v : V, vId v = vid then inc (Classical.choose h) else none
  outputV v s := U.outputV (vId v) s

/-- Initial vertex state of `U.toHypergraphProtocol`. -/
@[simp] theorem UniformHypergraphProtocol.toHypergraphProtocol_initV
    {V E VId EId VInput VState EState MsgV MsgE : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq VId] [DecidableEq EId]
    (U : UniformHypergraphProtocol VId EId VInput VState EState MsgV MsgE)
    (H : FinHypergraph V E) (vId : V → VId) (eId : E → EId) (vInp : V → VInput) (v : V) :
    (U.toHypergraphProtocol H vId eId vInp).initV v =
      U.initV (vId v) (vInp v) ((Finset.univ.filter fun e => v ∈ H.verts e).image eId) := rfl

/-- Initial hyperedge state of `U.toHypergraphProtocol`. -/
@[simp] theorem UniformHypergraphProtocol.toHypergraphProtocol_initE
    {V E VId EId VInput VState EState MsgV MsgE : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq VId] [DecidableEq EId]
    (U : UniformHypergraphProtocol VId EId VInput VState EState MsgV MsgE)
    (H : FinHypergraph V E) (vId : V → VId) (eId : E → EId) (vInp : V → VInput) (e : E) :
    (U.toHypergraphProtocol H vId eId vInp).initE e =
      U.initE (eId e) ((H.verts e).image vId) := rfl

/-- Canonical `Sym2 ℕ` identifier of a hypergraph node `e` in `reducedHypergraph G`. -/
@[expose] def edgeIdOf {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (id : V → ℕ)
    (e : {e : Sym2 V // e ∈ G.edgeFinset}) : Sym2 ℕ :=
  Sym2.map id e.1

/-- Canonical `Finset ℕ` identifier of a hyperedge `t` in `reducedHypergraph G`. -/
@[expose] def triIdOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (id : V → ℕ)
    (t : {t : Finset V // t ∈ G.cliqueFinset 3}) : Finset ℕ :=
  t.1.image id

/-- Image formula for `triIdOf`. -/
theorem triIdOf_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (id : V → ℕ)
    (t : {t : Finset V // t ∈ G.cliqueFinset 3}) :
    triIdOf id t = t.1.image id := rfl

theorem edgeIdOf_injective {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) :
    Function.Injective (edgeIdOf (G := G) id) := by
  intro e₁ e₂ h
  exact Subtype.ext (Sym2.map.injective hid h)

theorem triIdOf_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) :
    Function.Injective (triIdOf (G := G) id) := by
  intro t₁ t₂ h
  dsimp only [triIdOf] at h
  apply Subtype.ext
  ext x
  have h1 : id x ∈ t₁.1.image id ↔ id x ∈ t₂.1.image id := by rw [h]
  simpa only [Finset.mem_image, hid.eq_iff, exists_eq_right] using h1

/-- Given a node ID `a` and an edge ID `e = s(x, y)`, returns the opposite endpoint if `a ∈ e`. -/
@[expose] def otherEndpoint (a : ℕ) (e : Sym2 ℕ) : Option ℕ :=
  Sym2.lift ⟨fun x y => if x = a then some y else if y = a then some x else none, fun x y => by
    dsimp only
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]⟩ e

@[simp] theorem otherEndpoint_left (a b : ℕ) : otherEndpoint a s(a, b) = some b := by
  simp [otherEndpoint]

@[simp] theorem otherEndpoint_right (a b : ℕ) : otherEndpoint a s(b, a) = some b := by
  rw [Sym2.eq_swap]; simp [otherEndpoint]

/-- Local triangle recognition test at node `myId` using its neighbor set `myNbrs` and its
neighbors' neighbor sets `nbrsOf`. -/
@[expose] def isLocalTri (myId : ℕ) (myNbrs : Finset ℕ) (nbrsOf : ℕ → Finset ℕ)
    (tid : Finset ℕ) : Bool :=
  decide (myId ∈ tid ∧ tid.card = 3 ∧
    ∀ a ∈ tid.erase myId, a ∈ myNbrs ∧ ∀ b ∈ tid.erase myId, a ≠ b → b ∈ nbrsOf a)

/-- Edge IDs of a triangle ID `tid` (`{s(a, b) | a, b ∈ tid, a ≠ b}`). -/
@[expose] def triEdgeIds (tid : Finset ℕ) : Finset (Sym2 ℕ) :=
  tid.offDiag.image fun p => s(p.1, p.2)

/-- For an edge `e = {u, v}` of `G`, its incident hyperedge IDs in `reducedHypergraph G` equal the
triangles `{id u, id v, w}` over common neighbors `w ∈ N(u) ∩ N(v)`. -/
theorem incidentTriIds_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {u v : V} (huv : G.Adj u v) :
    let e : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
    (Finset.univ.filter fun t : {t : Finset V // t ∈ G.cliqueFinset 3} =>
        e ∈ (reducedHypergraph G).verts t).image (triIdOf id) =
      (((G.neighborFinset u).image id) ∩ ((G.neighborFinset v).image id)).image
        fun w => ({id u, id v, w} : Finset ℕ) := by
  ext tid
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset, mem_reducedHypergraph_verts_iff, edgeCoversTriangle_mk_iff,
    triIdOf]
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨hu, hv⟩, rfl⟩
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp ht
    have hcard : (t.erase u |>.erase v).card = 1 := by
      have hv' : v ∈ t.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv⟩
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hcl.2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ (t.erase u).erase v := by rw [hw]; simp
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
    have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
    have hwt : w ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
    have ht_eq : t = {u, v, w} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hzv : z = v
          · exact Or.inr (Or.inl hzv)
          · have hz' : z ∈ (t.erase u).erase v :=
              Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩
            rw [hw, Finset.mem_singleton] at hz'
            exact Or.inr (Or.inr hz')
      · rintro (rfl | rfl | rfl) <;> assumption
    refine ⟨id w, ⟨⟨w, hcl.1 hu hwt hwu.symm, rfl⟩, ⟨w, hcl.1 hv hwt hwv.symm, rfl⟩⟩, ?_⟩
    change ({id u, id v, id w} : Finset ℕ) = t.image id
    rw [ht_eq]
    simp [Finset.image_insert]
  · rintro ⟨wid, ⟨⟨w₁, huw, hw₁⟩, ⟨w₂, hvw, hw₂⟩⟩, rfl⟩
    have hw_eq : w₁ = w₂ := hid (hw₁.trans hw₂.symm)
    subst hw_eq
    have hcl : G.IsNClique 3 ({u, v, w₁} : Finset V) := by
      have huv_ne : u ≠ v := G.ne_of_adj huv
      have huw_ne : u ≠ w₁ := G.ne_of_adj huw
      have hvw_ne : v ≠ w₁ := G.ne_of_adj hvw
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huw
        · exact huv.symm
        · exact (hab rfl).elim
        · exact hvw
        · exact huw.symm
        · exact hvw.symm
        · exact (hab rfl).elim
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw_ne]
        · simp [huv_ne, huw_ne]
    refine ⟨⟨{u, v, w₁}, SimpleGraph.mem_cliqueFinset_iff.mpr hcl⟩, ⟨by simp, by simp⟩, ?_⟩
    simp [Finset.image_insert, hw₁]

/-- For a triangle `t` of `G`, the hypergraph vertex IDs incident to `t` in `reducedHypergraph G`
equal `triEdgeIds (triIdOf id t)`. -/
theorem triEdgeIds_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (t : {t : Finset V // t ∈ G.cliqueFinset 3}) :
    ((reducedHypergraph G).verts t).image (edgeIdOf id) = triEdgeIds (triIdOf id t) := by
  have hcl := SimpleGraph.mem_cliqueFinset_iff.mp t.2
  ext eid
  simp only [triEdgeIds, triIdOf, Finset.mem_image, Finset.mem_offDiag,
    mem_reducedHypergraph_verts_iff, edgeIdOf]
  constructor
  · rintro ⟨⟨e, he⟩, hcov, rfl⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj (G.mem_edgeFinset.mp he)
      obtain ⟨hx, hy⟩ := edgeCoversTriangle_mk_iff.mp hcov
      exact ⟨(id x, id y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hxy (hid h)⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩, rfl⟩
    have hxy : x ≠ y := fun h => hne (congrArg id h)
    have hadj : G.Adj x y := hcl.1 hx hy hxy
    exact ⟨⟨s(x, y), G.mem_edgeFinset.mpr hadj⟩, edgeCoversTriangle_mk_iff.mpr ⟨hx, hy⟩, rfl⟩

/-- Exact characterization of `isLocalTri` at vertex `u` once `u` knows its neighbors' neighbor
sets: `isLocalTri` accepts `tid` iff `tid = triIdOf id t` for a triangle `t` containing `u`. -/
theorem isLocalTri_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {u : V} {nbrsOf : ℕ → Finset ℕ}
    (hnbrs : ∀ v, G.Adj u v → nbrsOf (id v) = (G.neighborFinset v).image id)
    (tid : Finset ℕ) :
    isLocalTri (id u) ((G.neighborFinset u).image id) nbrsOf tid = true ↔
      ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 ∧ triIdOf id t = tid := by
  simp only [isLocalTri, decide_eq_true_eq]
  constructor
  · rintro ⟨hu_tid, hcard, hall⟩
    have herase_card : (tid.erase (id u)).card = 2 := by
      rw [Finset.card_erase_of_mem hu_tid, hcard]
    obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.mp herase_card
    have ha_er : a ∈ tid.erase (id u) := by rw [herase]; simp
    have hb_er : b ∈ tid.erase (id u) := by rw [herase]; simp
    obtain ⟨ha_nb, ha_adj⟩ := hall a ha_er
    obtain ⟨hb_nb, _⟩ := hall b hb_er
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp ha_nb
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hb_nb
    have huv₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁
    have huv₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂
    have hv₁v₂_mem : id v₂ ∈ nbrsOf (id v₁) := ha_adj (id v₂) hb_er hab
    rw [hnbrs v₁ huv₁] at hv₁v₂_mem
    obtain ⟨w, hw, hwid⟩ := Finset.mem_image.mp hv₁v₂_mem
    have hw_eq : w = v₂ := hid hwid
    subst hw_eq
    have hv₁v₂ : G.Adj v₁ w := (G.mem_neighborFinset v₁ w).mp hw
    have hcl : G.IsNClique 3 ({u, v₁, w} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact huv₁
        · exact huv₂
        · exact huv₁.symm
        · exact (hxy rfl).elim
        · exact hv₁v₂
        · exact huv₂.symm
        · exact hv₁v₂.symm
        · exact (hxy rfl).elim
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [G.ne_of_adj hv₁v₂]
        · simp [G.ne_of_adj huv₁, G.ne_of_adj huv₂]
    refine ⟨⟨{u, v₁, w}, SimpleGraph.mem_cliqueFinset_iff.mpr hcl⟩, by simp, ?_⟩
    have htid : tid = insert (id u) (tid.erase (id u)) := (Finset.insert_erase hu_tid).symm
    rw [htid, herase]
    simp [triIdOf, Finset.image_insert]
  · rintro ⟨⟨t, ht⟩, hu, rfl⟩
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp ht
    refine ⟨Finset.mem_image_of_mem id hu, ?_, ?_⟩
    · dsimp only [triIdOf]
      rw [Finset.card_image_of_injective _ hid, hcl.2]
    · intro a ha
      obtain ⟨ha_ne, ha_img⟩ := Finset.mem_erase.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha_img
      have huv_ne : u ≠ v := fun h => ha_ne (congrArg id h.symm)
      have huv : G.Adj u v := hcl.1 hu hv huv_ne
      refine ⟨Finset.mem_image_of_mem id ((G.mem_neighborFinset u v).mpr huv), ?_⟩
      intro b hb hab
      obtain ⟨_, hb_img⟩ := Finset.mem_erase.mp hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb_img
      have hvw_ne : v ≠ w := fun h => hab (congrArg id h)
      rw [hnbrs v huv]
      exact Finset.mem_image_of_mem id ((G.mem_neighborFinset v w).mpr (hcl.1 hv hw hvw_ne))

/-- Helper: extracting the unique neighbor `v` with `id v = nb` from `P.incoming`. -/
theorem localProtocol_incoming_eq {V ID Input State Msg Out : Type*}
    (P : LocalProtocol ID Input State Msg Out) (G : SimpleGraph V) {id : V → ID}
    (hid : Function.Injective id) (r : ℕ) (st : V → State) {u v : V} (huv : G.Adj u v) :
    P.incoming G id r st u (id v) = some (P.send r (st v) (id u)) :=
  P.incoming_eq_some_of_adj G hid r st huv

end UniformHypergraph

/-! ### 3. `LOCAL` Simulation of Uniform Hypergraph Protocols (Claim 10 & Claim 9 Item 1) -/

section LocalSimulation

/-- Local state of a node `u` in `simLocal U`: tracks its neighbor map (filled after round 1),
current simulated hypergraph states `vStates` / `eStates`, and full simulation traces for
`VertexEssentialInfo` / `EdgeEssentialInfo` coherency. -/
structure SimLocalState (VInput VState EState MsgV : Type*) where
  /-- Node identifier `id u`. -/
  myId : ℕ
  /-- Incident edge inputs `id v ↦ vInp {u, v}`. -/
  myInp : ℕ → VInput
  /-- Neighbor identifier set `(G.neighborFinset u).image id`. -/
  myNbrs : Finset ℕ
  /-- Neighbor sets learned from each neighbor in round `0 → 1`. -/
  nbrsOf : ℕ → Finset ℕ
  /-- Current simulated hypergraph node state for each incident edge ID `s(myId, nb)`. -/
  vStates : Sym2 ℕ → Option VState
  /-- Current simulated hypergraph edge state for each incident triangle ID `{myId, a, b}`. -/
  eStates : Finset ℕ → Option EState
  /-- Historical node states `r ↦ vStates` for `VertexEssentialInfo` extraction. -/
  vTrace : ℕ → Sym2 ℕ → Option VState
  /-- Historical hyperedge states `r ↦ eStates` for `EdgeEssentialInfo` extraction. -/
  eTrace : ℕ → Finset ℕ → Option EState
  /-- Historical incoming node messages to each incident triangle at hypergraph round `r`. -/
  eRecvTrace : ℕ → Finset ℕ → Sym2 ℕ → Option MsgV

/-- Messages exchanged in `simLocal U`: neighbor sets in round `0`, and bundled `v^e → e^t`
hypergraph messages in rounds `i + 1`. -/
inductive SimLocalMsg (MsgV : Type*) where
  | initNbrs (nbrs : Finset ℕ)
  | hyperMsgs (msgs : ℕ → Option MsgV)

/-- Round-`0 → 1` triangle-discovery and coherent initialization step shared by `simLocal` and
`simCongest`. -/
@[expose] def simInitHypergraphState {VInput VState EState MsgV MsgE : Type*}
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (myId : ℕ) (myInp : ℕ → VInput) (myNbrs : Finset ℕ) (nbrsOf : ℕ → Finset ℕ) :
    (Sym2 ℕ → Option VState) × (Finset ℕ → Option EState) :=
  (fun eid =>
    match otherEndpoint myId eid with
    | some nb =>
        if nb ∈ myNbrs then
          let incTris := (myNbrs ∩ nbrsOf nb).image fun w => ({myId, nb, w} : Finset ℕ)
          some (U.initV s(myId, nb) (myInp nb) incTris)
        else none
    | none => none,
   fun tid =>
    if isLocalTri myId myNbrs nbrsOf tid then
      some (U.initE tid (triEdgeIds tid))
    else none)

/-- One-round hypergraph transition step at node `myId` given incoming opposite-edge messages
`oppMsg (senderId) (thirdId)` (implementing Claim 10 Items 2, 3, 4). -/
@[expose] def simStepHypergraphState {VInput VState EState MsgV MsgE : Type*}
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (i : ℕ) (myId : ℕ) (myNbrs : Finset ℕ)
    (vStates : Sym2 ℕ → Option VState) (eStates : Finset ℕ → Option EState)
    (oppMsg : ℕ → ℕ → Option MsgV) :
    (Sym2 ℕ → Option VState) × (Finset ℕ → Option EState) × (Finset ℕ → Sym2 ℕ → Option MsgV) :=
  let eRecv : Finset ℕ → Sym2 ℕ → Option MsgV := fun tid vid =>
    if vid ∈ triEdgeIds tid then
      if myId ∈ vid then
        (vStates vid).map fun vs => U.sendV i vid vs tid
      else
        Sym2.lift ⟨fun x y => oppMsg (min x y) (max x y),
          fun x y => by simp [min_comm, max_comm]⟩ vid
    else none
  let vStates' : Sym2 ℕ → Option VState := fun eid =>
    match vStates eid, otherEndpoint myId eid with
    | some vs, some nb =>
        if nb ∈ myNbrs then
          some (U.recvV i eid vs fun tid =>
            if myId ∈ tid ∧ nb ∈ tid then
              (eStates tid).map fun es => U.sendE i tid es eid
            else none)
        else none
    | _, _ => none
  let eStates' : Finset ℕ → Option EState := fun tid =>
    match eStates tid with
    | some es => some (U.recvE i tid es (eRecv tid))
    | none => none
  (vStates', eStates', eRecv)

/-- Graph-independent `LOCAL` compiler simulating any `UniformHypergraphProtocol` `U` on
`reducedHypergraph G` over `G` in `r + 1` rounds (`1` round for triangle discovery plus `1` round
per hypergraph round). -/
@[expose] def simLocal {VInput VState EState MsgV MsgE : Type*}
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE) :
    LocalProtocol ℕ (ℕ → VInput) (SimLocalState VInput VState EState MsgV)
      (SimLocalMsg MsgV) (ℕ → Bool) where
  init myId inp nbrs :=
    { myId := myId
      myInp := inp
      myNbrs := nbrs
      nbrsOf := fun _ => ∅
      vStates := fun _ => none
      eStates := fun _ => none
      vTrace := fun _ _ => none
      eTrace := fun _ _ => none
      eRecvTrace := fun _ _ _ => none }
  send r st destId :=
    match r with
    | 0 => SimLocalMsg.initNbrs st.myNbrs
    | i + 1 =>
        SimLocalMsg.hyperMsgs fun thirdId =>
          if thirdId ∈ st.myNbrs ∧ thirdId ∈ st.nbrsOf destId then
            (st.vStates s(st.myId, thirdId)).map fun vs =>
              U.sendV i s(st.myId, thirdId) vs {st.myId, destId, thirdId}
          else none
  recv r st inc :=
    match r with
    | 0 =>
        let nbrsOf' : ℕ → Finset ℕ := fun nb =>
          match inc nb with
          | some (SimLocalMsg.initNbrs s) => s
          | _ => ∅
        let initPair := simInitHypergraphState U st.myId st.myInp st.myNbrs nbrsOf'
        { st with
          nbrsOf := nbrsOf'
          vStates := initPair.1
          eStates := initPair.2
          vTrace := fun k eid => if k = 0 then initPair.1 eid else none
          eTrace := fun k tid => if k = 0 then initPair.2 tid else none }
    | i + 1 =>
        let oppMsg : ℕ → ℕ → Option MsgV := fun sender third =>
          match inc sender with
          | some (SimLocalMsg.hyperMsgs f) => f third
          | _ => none
        let step := simStepHypergraphState U i st.myId st.myNbrs st.vStates st.eStates oppMsg
        { st with
          vStates := step.1
          eStates := step.2.1
          vTrace := fun k eid => if k = i + 1 then step.1 eid else st.vTrace k eid
          eTrace := fun k tid => if k = i + 1 then step.2.1 tid else st.eTrace k tid
          eRecvTrace := fun k tid vid =>
            if k = i then step.2.2 tid vid else st.eRecvTrace k tid vid }
  output st nbId :=
    match st.vStates s(st.myId, nbId) with
    | some vs => U.outputV s(st.myId, nbId) vs
    | none => false

/-- Shared correctness lemma for `simInitHypergraphState` (Claim 10 Item 1 + base coherency). -/
theorem simInitHypergraphState_spec {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (u : V) {nbrsOf : ℕ → Finset ℕ}
    (hnbrs : ∀ v, G.Adj u v → nbrsOf (id v) = (G.neighborFinset v).image id) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    let res := simInitHypergraphState U (id u) (inp u) ((G.neighborFinset u).image id) nbrsOf
    (∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 →
      res.1 (edgeIdOf id e) = some (P.vState 0 e)) ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
      res.2 (triIdOf id t) = some (P.eState 0 t)) ∧
    (∀ tid, res.2 tid ≠ none →
      ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 ∧ triIdOf id t = tid) ∧
    (∀ eid, res.1 eid ≠ none →
      ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 ∧ edgeIdOf id e = eid) := by
  intro P res
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨e, he⟩ hu
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.mp he
      have hsub : ∀ v (huv : G.Adj u v),
          res.1 (edgeIdOf id ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩) =
            some (P.vState 0 ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩) := by
        intro v huv
        have hnb : id v ∈ (G.neighborFinset u).image id :=
          Finset.mem_image_of_mem id ((G.mem_neighborFinset u v).mpr huv)
        have heid : edgeIdOf id ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ = s(id u, id v) := rfl
        dsimp only [res, simInitHypergraphState]
        rw [heid, otherEndpoint_left]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hnb), hnbrs v huv, hinp u v huv]
        change some (U.initV s(id u, id v) _ _) = some (U.initV s(id u, id v) _ _)
        congr 2
        exact (incidentTriIds_eq hid huv).symm
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hsub y hxy
      · have hsymm : (⟨s(x, u), he⟩ : {e : Sym2 V // e ∈ G.edgeFinset}) =
            ⟨s(u, x), G.mem_edgeFinset.mpr hxy.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [hsymm]
        exact hsub x hxy.symm
  · intro t hu
    have htri : isLocalTri (id u) ((G.neighborFinset u).image id) nbrsOf (triIdOf id t) = true :=
      (isLocalTri_eq_true_iff hid hnbrs (triIdOf id t)).mpr ⟨t, hu, rfl⟩
    dsimp only [res, simInitHypergraphState]
    rw [ite_eq_left_of_eq_true _ _ (eq_true htri)]
    change some (U.initE (triIdOf id t) (triEdgeIds (triIdOf id t))) =
      some (U.initE (triIdOf id t) (((reducedHypergraph G).verts t).image (edgeIdOf id)))
    rw [triEdgeIds_eq hid t]
  · intro tid hne
    dsimp only [res, simInitHypergraphState] at hne
    by_cases htri : isLocalTri (id u) ((G.neighborFinset u).image id) nbrsOf tid = true
    · exact (isLocalTri_eq_true_iff hid hnbrs tid).mp htri
    · simp [htri] at hne
  · intro eid hne
    dsimp only [res, simInitHypergraphState] at hne
    cases hoth : otherEndpoint (id u) eid with
    | none => simp [hoth] at hne
    | some nb =>
      rw [hoth] at hne
      by_cases hnb : nb ∈ (G.neighborFinset u).image id
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hnb
        have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        refine ⟨⟨s(u, v), G.mem_edgeFinset.mpr huv⟩, by simp, ?_⟩
        induction eid using Sym2.ind with
        | _ a b =>
          simp only [otherEndpoint, Sym2.lift_mk] at hoth
          split_ifs at hoth with ha hb
          · cases hoth; subst ha; rfl
          · cases hoth; subst hb; exact Sym2.eq_swap
      · simp [hnb] at hne

/-- Shared inductive step lemma for `simStepHypergraphState` (Claim 10 Items 2–4). -/
theorem simStepHypergraphState_spec {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput)
    (i : ℕ) (u : V)
    {vStates : Sym2 ℕ → Option VState} {eStates : Finset ℕ → Option EState}
    {oppMsg : ℕ → ℕ → Option MsgV}
    (hv_eq : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 →
      vStates (edgeIdOf id e) =
        some ((U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id)
          (triIdOf id) vInp).vState i e))
    (he_eq : ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
      eStates (triIdOf id t) =
        some ((U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id)
          (triIdOf id) vInp).eState i t))
    (he_supp : ∀ tid, eStates tid ≠ none →
      ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 ∧ triIdOf id t = tid)
    (hv_supp : ∀ eid, vStates eid ≠ none →
      ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 ∧ edgeIdOf id e = eid)
    (hopp : ∀ (t : {t : Finset V // t ∈ G.cliqueFinset 3}) (x y : V)
      (_hu : u ∈ t.1) (hx : x ∈ t.1) (hy : y ∈ t.1) (_hxu : x ≠ u) (_hyu : y ≠ u) (hxy : x ≠ y)
      (_hlt : id x < id y),
      let exy : {e : Sym2 V // e ∈ G.edgeFinset} :=
        ⟨s(x, y), G.mem_edgeFinset.mpr ((SimpleGraph.mem_cliqueFinset_iff.mp t.2).1 hx hy hxy)⟩
      let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
      oppMsg (id x) (id y) = some (P.sendV i exy (P.vState i exy) t)) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    let step := simStepHypergraphState U i (id u)
      ((G.neighborFinset u).image id) vStates eStates oppMsg
    (∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 →
      step.1 (edgeIdOf id e) = some (P.vState (i + 1) e)) ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
      step.2.1 (triIdOf id t) = some (P.eState (i + 1) t)) ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 →
      ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
        step.2.2 (triIdOf id t) (edgeIdOf id e) =
          if e ∈ (reducedHypergraph G).verts t then some (P.sendV i e (P.vState i e) t) else none) ∧
    (∀ tid, step.2.1 tid ≠ none →
      ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, u ∈ t.1 ∧ triIdOf id t = tid) ∧
    (∀ eid, step.1 eid ≠ none →
      ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 ∧ edgeIdOf id e = eid) := by
  intro P step
  -- First prove the `eRecv` specification (Item 2 of Claim 10).
  have hrecvE_eq : ∀ (t : {t : Finset V // t ∈ G.cliqueFinset 3}), u ∈ t.1 →
      ∀ (vid : Sym2 ℕ),
        step.2.2 (triIdOf id t) vid =
          let _ := Classical.propDecidable (∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e =
            vid)
          if h : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = vid then
            if Classical.choose h ∈ (reducedHypergraph G).verts t then
              some (P.sendV i (Classical.choose h) (P.vState i (Classical.choose h)) t)
            else none
          else none := by
    intro t hu vid
    dsimp only [step, simStepHypergraphState]
    by_cases hmem : vid ∈ triEdgeIds (triIdOf id t)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
      rw [← triEdgeIds_eq hid t] at hmem
      obtain ⟨e, he_in, rfl⟩ := Finset.mem_image.mp hmem
      have hex : ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = edgeIdOf id e := ⟨e, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have he_eq' : Classical.choose hex = e := edgeIdOf_injective hid (Classical.choose_spec hex)
      rw [he_eq', ite_eq_left_of_eq_true _ _ (eq_true he_in)]
      by_cases hu_e : id u ∈ edgeIdOf id e
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hu_e)]
        have hu_e1 : u ∈ e.1 := by
          rcases e with ⟨e1, he1⟩
          induction e1 using Sym2.ind with
          | _ a b =>
            change id u ∈ s(id a, id b) at hu_e
            simp only [Sym2.mem_iff, hid.eq_iff] at hu_e ⊢
            exact hu_e
        rw [hv_eq e hu_e1]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu_e)]
        rcases e with ⟨e1, he1⟩
        induction e1 using Sym2.ind with
        | _ x y =>
          have hcov : EdgeCoversTriangle s(x, y) t.1 := mem_reducedHypergraph_verts_iff.mp he_in
          obtain ⟨hx, hy⟩ := edgeCoversTriangle_mk_iff.mp hcov
          have hxy : x ≠ y := G.ne_of_adj (G.mem_edgeFinset.mp he1)
          have hxu : x ≠ u := fun h => hu_e (by subst h; change id x ∈ s(id x, id y); simp)
          have hyu : y ≠ u := fun h => hu_e (by subst h; change id y ∈ s(id x, id y); simp)
          change oppMsg (min (id x) (id y)) (max (id x) (id y)) = _
          rcases lt_or_gt_of_ne (fun h => hxy (hid h)) with hlt | hgt
          · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
            exact hopp t x y hu hx hy hxu hyu hxy hlt
          · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
            have hswap : (⟨s(y, x), G.mem_edgeFinset.mpr
                ((SimpleGraph.mem_cliqueFinset_iff.mp t.2).1 hy hx hxy.symm)⟩ :
                {e : Sym2 V // e ∈ G.edgeFinset}) = ⟨s(x, y), he1⟩ := Subtype.ext Sym2.eq_swap
            have h := hopp t y x hu hy hx hyu hxu hxy.symm hgt
            rwa [hswap] at h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
      by_cases hex : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = vid
      · rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hnot : Classical.choose hex ∉ (reducedHypergraph G).verts t := by
          intro hin
          apply hmem
          rw [← triEdgeIds_eq hid t]
          exact Finset.mem_image.mpr ⟨Classical.choose hex, hin, Classical.choose_spec hex⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · rw [dite_eq_right_of_eq_false (eq_false hex)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Item 3 + Node update (`vStates'`)
    intro ⟨e, he⟩ hu
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.mp he
      have hsub : ∀ v (huv : G.Adj u v),
          step.1 (edgeIdOf id ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩) =
            some (P.vState (i + 1) ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩) := by
        intro v huv
        let e0 : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        have hnb : id v ∈ (G.neighborFinset u).image id :=
          Finset.mem_image_of_mem id ((G.mem_neighborFinset u v).mpr huv)
        dsimp only [step, simStepHypergraphState]
        rw [hv_eq e0 (by simp [e0])]
        have hoth : otherEndpoint (id u) (edgeIdOf id e0) = some (id v) := by
          change otherEndpoint (id u) s(id u, id v) = some (id v); exact otherEndpoint_left _ _
        rw [hoth]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hnb)]
        change some (U.recvV i (edgeIdOf id e0) (P.vState i e0) _) =
          some (U.recvV i (edgeIdOf id e0) (P.vState i e0) _)
        congr 2
        funext tid
        by_cases hmem : id u ∈ tid ∧ id v ∈ tid
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
          by_cases hest : eStates tid = none
          · rw [hest]; dsimp only [Option.map]
            by_cases hex : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid
            · rw [dite_eq_left_of_eq_true (eq_true hex)]
              have hnot : e0 ∉ (reducedHypergraph G).verts (Classical.choose hex) := by
                intro hin
                have hu_t : u ∈ (Classical.choose hex).1 :=
                  (edgeCoversTriangle_mk_iff.mp (mem_reducedHypergraph_verts_iff.mp hin)).1
                have hsome := he_eq (Classical.choose hex) hu_t
                rw [Classical.choose_spec hex, hest] at hsome
                cases hsome
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
            · rw [dite_eq_right_of_eq_false (eq_false hex)]
          · obtain ⟨t, hu_t, htid⟩ := he_supp tid hest
            subst htid
            rw [he_eq t hu_t]
            have hex : ∃ t' : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t' =
              triIdOf id t :=
              ⟨t, rfl⟩
            rw [dite_eq_left_of_eq_true (eq_true hex)]
            have ht_eq : Classical.choose hex = t :=
              triIdOf_injective hid (Classical.choose_spec hex)
            rw [ht_eq]
            have hv_t : v ∈ t.1 := by
              obtain ⟨z, hz, hzid⟩ := Finset.mem_image.mp hmem.2
              rwa [hid hzid] at hz
            have he0_in : e0 ∈ (reducedHypergraph G).verts t :=
              mem_reducedHypergraph_verts_iff.mpr (edgeCoversTriangle_mk_iff.mpr ⟨hu_t, hv_t⟩)
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true he0_in)]
            rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
          by_cases hex : ∃ t : {t : Finset V // t ∈ G.cliqueFinset 3}, triIdOf id t = tid
          · rw [dite_eq_left_of_eq_true (eq_true hex)]
            have hnot : e0 ∉ (reducedHypergraph G).verts (Classical.choose hex) := by
              intro hin
              have hcov : EdgeCoversTriangle s(u, v) (Classical.choose hex).1 :=
                mem_reducedHypergraph_verts_iff.mp hin
              obtain ⟨hu_t, hv_t⟩ := edgeCoversTriangle_mk_iff.mp hcov
              apply hmem
              rw [← Classical.choose_spec hex]
              exact ⟨Finset.mem_image_of_mem id hu_t, Finset.mem_image_of_mem id hv_t⟩
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
          · rw [dite_eq_right_of_eq_false (eq_false hex)]
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hsub y hxy
      · have hsymm : (⟨s(x, u), he⟩ : {e : Sym2 V // e ∈ G.edgeFinset}) =
            ⟨s(u, x), G.mem_edgeFinset.mpr hxy.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [hsymm]
        exact hsub x hxy.symm
  · -- Hyperedge update (`eStates'`)
    intro t hu
    dsimp only [step, simStepHypergraphState]
    rw [he_eq t hu]
    change some (U.recvE i (triIdOf id t) (P.eState i t) (step.2.2 (triIdOf id t))) =
      some (U.recvE i (triIdOf id t) (P.eState i t) _)
    congr 2
    funext vid
    rw [hrecvE_eq t hu vid]
    by_cases hex : ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e = vid
    · rw [dite_eq_left hex, dite_eq_left hex]
      dsimp only
      by_cases hin : Classical.choose hex ∈ (reducedHypergraph G).verts t
      · rw [ite_eq_left hin, ite_eq_left hin]; rfl
      · rw [ite_eq_right hin, ite_eq_right hin]
    · rw [dite_eq_right hex, dite_eq_right hex]
  · -- `eRecv` on edge IDs
    intro t hu e
    rw [hrecvE_eq t hu (edgeIdOf id e)]
    have hex : ∃ e' : {e : Sym2 V // e ∈ G.edgeFinset}, edgeIdOf id e' = edgeIdOf id e := ⟨e, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have he_eq' : Classical.choose hex = e := edgeIdOf_injective hid (Classical.choose_spec hex)
    rw [he_eq']
  · -- `eStates'` support
    intro tid hne
    dsimp only [step, simStepHypergraphState] at hne
    cases hest : eStates tid with
    | none => simp [hest] at hne
    | some _ => exact he_supp tid (by simp [hest])
  · -- `vStates'` support
    intro eid hne
    dsimp only [step, simStepHypergraphState] at hne
    cases hvst : vStates eid with
    | none => simp [hvst] at hne
    | some _ => exact hv_supp eid (by simp [hvst])

/-- Exact round-by-round simulation invariant for `simLocal U`: after `r + 1` rounds, every node
`u` holds the exact round-`r` state and full trace of every incident edge `e` and incident triangle
`t` of `reducedHypergraph G`. -/
theorem simLocal_state_spec {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    ∀ u : V,
      let st := (simLocal U).state G id inp (r + 1) u
      st.myId = id u ∧
      st.myNbrs = (G.neighborFinset u).image id ∧
      (∀ v, G.Adj u v → st.nbrsOf (id v) = (G.neighborFinset v).image id) ∧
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
  have hnb0 : ∀ w : V,
      ((simLocal U).state G id inp 0 w).myNbrs = (G.neighborFinset w).image id := by
    intro w
    simp only [LocalProtocol.state_zero, simLocal]
    congr 1; ext z; simp [SimpleGraph.mem_neighborFinset]
  induction r with
  | zero =>
    intro u
    have hnbrs : ∀ v, G.Adj u v →
        ((simLocal U).state G id inp 1 u).nbrsOf (id v) = (G.neighborFinset v).image id := by
      intro v huv
      rw [LocalProtocol.state_succ]
      change (match (simLocal U).incoming G id 0 ((simLocal U).state G id inp 0) u (id v) with
        | some (SimLocalMsg.initNbrs s) => s | _ => ∅) = _
      rw [localProtocol_incoming_eq _ _ hid 0 _ huv]
      exact hnb0 v
    have hinit := simInitHypergraphState_spec U G hid hinp u hnbrs
    have hmyNbrs : ((simLocal U).state G id inp 1 u).myNbrs = (G.neighborFinset u).image id :=
      hnb0 u
    refine ⟨rfl, hmyNbrs, hnbrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e hu
      rw [LocalProtocol.state_succ]
      change (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).1 _ = _
      rw [hnb0 u]
      exact hinit.1 e hu
    · intro t hu
      rw [LocalProtocol.state_succ]
      change (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).2 _ = _
      rw [hnb0 u]
      exact hinit.2.1 t hu
    · intro tid hne
      rw [LocalProtocol.state_succ] at hne
      change (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).2 _ ≠ _ at hne
      rw [hnb0 u] at hne
      exact hinit.2.2.1 tid hne
    · intro eid hne
      rw [LocalProtocol.state_succ] at hne
      change (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).1 _ ≠ _ at hne
      rw [hnb0 u] at hne
      exact hinit.2.2.2 eid hne
    · intro k hk e hu
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [LocalProtocol.state_succ]
      change (if (0 : ℕ) = 0 then (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).1 _ else none) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hnb0 u]
      exact hinit.1 e hu
    · intro k hk t hu
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [LocalProtocol.state_succ]
      change (if (0 : ℕ) = 0 then (simInitHypergraphState U (id u) (inp u)
        ((simLocal U).state G id inp 0 u).myNbrs _).2 _ else none) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hnb0 u]
      exact hinit.2.1 t hu
    · intro k hk; omega
  | succ r ih =>
    intro u
    obtain ⟨hmyId, hmyNbrs, hnbrs, hv_eq, he_eq, he_supp, hv_supp, hvTr, heTr, heRecvTr⟩ := ih u
    have hopp : ∀ (t : {t : Finset V // t ∈ G.cliqueFinset 3}) (x y : V)
        (_hu : u ∈ t.1) (hx : x ∈ t.1) (hy : y ∈ t.1) (_hxu : x ≠ u) (_hyu : y ≠ u) (hxy : x ≠ y)
        (_hlt : id x < id y),
        let exy : {e : Sym2 V // e ∈ G.edgeFinset} :=
          ⟨s(x, y), G.mem_edgeFinset.mpr ((SimpleGraph.mem_cliqueFinset_iff.mp t.2).1 hx hy hxy)⟩
        (match (simLocal U).incoming G id (r + 1) ((simLocal U).state G id inp (r +
          1)) u (id x) with
          | some (SimLocalMsg.hyperMsgs f) => f (id y) | _ => none) =
          some (P.sendV r exy (P.vState r exy) t) := by
      intro t x y hu hx hy hxu hyu hxy _ exy
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp t.2
      have hux : G.Adj u x := hcl.1 hu hx hxu.symm
      have huy : G.Adj u y := hcl.1 hu hy hyu.symm
      have hxy_adj : G.Adj x y := hcl.1 hx hy hxy
      rw [localProtocol_incoming_eq _ _ hid (r + 1) _ hux]
      obtain ⟨hxId, hxNbrs, hxNbrsOf, hxv, _, _, _, _, _, _⟩ := ih x
      set stx := (simLocal U).state G id inp (r + 1) x
      change (if id y ∈ stx.myNbrs ∧ id y ∈ stx.nbrsOf (id u) then
          (stx.vStates s(stx.myId, id y)).map fun vs =>
            U.sendV r s(stx.myId, id y) vs {stx.myId, id u, id y}
        else none) = _
      rw [hxId, hxNbrs, hxNbrsOf u hux.symm]
      have hy_in_x : id y ∈ (G.neighborFinset x).image id :=
        Finset.mem_image_of_mem id ((G.mem_neighborFinset x y).mpr hxy_adj)
      have hy_in_u : id y ∈ (G.neighborFinset u).image id :=
        Finset.mem_image_of_mem id ((G.mem_neighborFinset u y).mpr huy)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy_in_x, hy_in_u⟩)]
      have hvx : stx.vStates s(id x, id y) = some (P.vState r exy) := hxv exy (by simp [exy])
      rw [hvx]
      have htid : ({id x, id u, id y} : Finset ℕ) = triIdOf id t := by
        have ht3 : t.1 = {x, u, y} := by
          have hsub : ({x, u, y} : Finset V) ⊆ t.1 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({x, u, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hyu.symm]
            · simp [hxu, hxy]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcl.2])).symm
        simp [triIdOf, ht3, Finset.image_insert]
      rw [htid]
      rfl
    let st := (simLocal U).state G id inp (r + 1) u
    let oppMsg : ℕ → ℕ → Option MsgV := fun sender third =>
      match (simLocal U).incoming G id (r + 1) ((simLocal U).state G id inp (r + 1)) u sender with
      | some (SimLocalMsg.hyperMsgs f) => f third
      | _ => none
    have hstep := simStepHypergraphState_spec U G hid vInp r u
      (oppMsg := oppMsg) hv_eq he_eq he_supp hv_supp hopp
    refine ⟨hmyId, hmyNbrs, hnbrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e hu
      rw [LocalProtocol.state_succ]
      change (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).1 _ = _
      rw [hmyId, hmyNbrs]
      exact hstep.1 e hu
    · intro t hu
      rw [LocalProtocol.state_succ]
      change (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).2.1 _ = _
      rw [hmyId, hmyNbrs]
      exact hstep.2.1 t hu
    · intro tid hne
      rw [LocalProtocol.state_succ] at hne
      change (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).2.1 _ ≠ _
        at hne
      rw [hmyId, hmyNbrs] at hne
      exact hstep.2.2.2.1 tid hne
    · intro eid hne
      rw [LocalProtocol.state_succ] at hne
      change (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).1 _ ≠ _
        at hne
      rw [hmyId, hmyNbrs] at hne
      exact hstep.2.2.2.2 eid hne
    · intro k hk e hu
      rw [LocalProtocol.state_succ]
      change (if k = r + 1 then
        (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).1 _
        else st.vTrace k _) = _
      by_cases hkr : k = r + 1
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hmyId, hmyNbrs]
        exact hstep.1 e hu
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]; exact hvTr k (by omega) e hu
    · intro k hk t hu
      rw [LocalProtocol.state_succ]
      change (if k = r + 1 then
        (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).2.1 _
        else st.eTrace k _) = _
      by_cases hkr : k = r + 1
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hmyId, hmyNbrs]
        exact hstep.2.1 t hu
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]; exact heTr k (by omega) t hu
    · intro k hk t hu e
      rw [LocalProtocol.state_succ]
      change (if k = r then
        (simStepHypergraphState U r st.myId st.myNbrs st.vStates st.eStates oppMsg).2.2 _ _
        else st.eRecvTrace k _ _) = _
      by_cases hkr : k = r
      · subst hkr; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hmyId, hmyNbrs]
        exact hstep.2.2.1 t hu e
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]; exact heRecvTr k (by omega) t hu e

/-- Local extraction of `VertexEssentialInfo` for edge `e` after `r` hypergraph rounds from node
`u`'s `SimLocalState` (witnessing `V_e`-coherency in Claim 10 Item 4). -/
@[expose] noncomputable def extractLocalVertexInfo {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput)
    (r : ℕ) (e : {e : Sym2 V // e ∈ G.edgeFinset})
    (st : SimLocalState VInput VState EState MsgV) :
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

/-- Local extraction of `EdgeEssentialInfo` for triangle `t` after `r` hypergraph rounds from node
`u`'s `SimLocalState` (witnessing `V_t`-coherency in Claim 10 Item 4). -/
@[expose] noncomputable def extractLocalEdgeInfo {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput)
    (r : ℕ) (t : {t : Finset V // t ∈ G.cliqueFinset 3})
    (st : SimLocalState VInput VState EState MsgV) :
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

/-- **Claim 10 (`LOCAL` coherency)** (`clm:AlgorithmReductionSimulation`, Items 1–4):
After `r + 1` rounds of `simLocal U` on `G`, for every edge `e` of `G` its endpoints `V_e` are
`I^{Alg}_{v^e, r}`-coherent, and for every triangle `t` of `G` its vertices `V_t` are
`I^{Alg}_{e^t, r}`-coherent. -/
theorem simLocal_coherent {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    (∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
      IsCoherent {u : V | u ∈ e.1}
        (fun u => extractLocalVertexInfo U G id vInp r e ((simLocal U).state G id inp (r + 1) u))
        (vertexEssentialInfo P e r)) ∧
    (∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
      IsCoherent (t.1 : Set V)
        (fun u => extractLocalEdgeInfo U G id vInp r t ((simLocal U).state G id inp (r + 1) u))
        (edgeEssentialInfo P t r)) := by
  intro P
  have hspec := simLocal_state_spec U G hid hinp r
  refine ⟨?_, ?_⟩
  · intro e
    rw [isCoherent_iff]
    intro u hu
    obtain ⟨_, _, _, _, _, _, _, hvTr, heTr, _⟩ := hspec u
    have hcond : (∀ k : Fin (r + 1),
          (((simLocal U).state G id inp (r + 1) u).vTrace k.val (edgeIdOf id e)).isSome) ∧
        (∀ k : Fin r, ∀ t : {t : Finset V // t ∈ G.cliqueFinset 3},
          e ∈ (reducedHypergraph G).verts t →
            (((simLocal U).state G id inp (r + 1) u).eTrace k.val (triIdOf id t)).isSome) := by
      refine ⟨fun k => by rw [hvTr k.val (by omega) e hu]; rfl, fun k t ht => ?_⟩
      have hcov : EdgeCoversTriangle e.1 t.1 := mem_reducedHypergraph_verts_iff.mp ht
      rw [heTr k.val (by omega) t (hcov u hu)]
      rfl
    dsimp only [extractLocalVertexInfo]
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
    obtain ⟨_, _, _, _, _, _, _, _, heTr, heRecvTr⟩ := hspec u
    have hcond : ∀ k : Fin (r + 1),
        (((simLocal U).state G id inp (r + 1) u).eTrace k.val (triIdOf id t)).isSome :=
      fun k => by rw [heTr k.val (by omega) t hu]; rfl
    dsimp only [extractLocalEdgeInfo]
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
      change (((simLocal U).state G id inp (r + 1) u).eRecvTrace k.val (triIdOf id t)
        (edgeIdOf id e)) = _
      rw [h1]
      by_cases hin : e ∈ (reducedHypergraph G).verts t
      · rw [ite_eq_left hin, ite_eq_left hin]
      · rw [ite_eq_right hin, ite_eq_right hin]

/-- **Claim 9, Item 1 (uniform version)** (`clm:AlgorithmReductionComplexity`, Section 4):
Simulating a `UniformHypergraphProtocol` `U` on `reducedHypergraph G` via `simLocal U` for `r + 1`
rounds selects the exact same edge set as `P.outputCover r`. -/
theorem simLocal_selectedEdges {V VInput VState EState MsgV MsgE : Type*}
    [Fintype V] [DecidableEq V]
    (U : UniformHypergraphProtocol (Sym2 ℕ) (Finset ℕ) VInput VState EState MsgV MsgE)
    (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {vInp : {e : Sym2 V // e ∈ G.edgeFinset} → VInput}
    {inp : V → ℕ → VInput}
    (hinp : ∀ u v (h : G.Adj u v), inp u (id v) = vInp ⟨s(u, v), G.mem_edgeFinset.mpr h⟩)
    (r : ℕ) :
    let P := U.toHypergraphProtocol (reducedHypergraph G) (edgeIdOf id) (triIdOf id) vInp
    selectedEdges G id ((simLocal U).run G id inp (r + 1)) =
      (P.outputCover r).map (Function.Embedding.subtype _) := by
  have hspec := simLocal_state_spec U G hid hinp r
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_selectedEdges_iff]
    simp only [Finset.mem_map, Function.Embedding.coe_subtype,
      HypergraphProtocol.mem_outputCover_iff,
      Subtype.exists, exists_and_right, exists_eq_right, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨huv, hout⟩
      refine ⟨huv, ?_⟩
      let e0 : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
      rcases hout with hu_out | hv_out
      · obtain ⟨huId, _, _, huv_st, _, _, _, _, _, _⟩ := hspec u
        set stu := (simLocal U).state G id inp (r + 1) u
        change (match stu.vStates s(stu.myId, id v) with
          | some vs => U.outputV s(stu.myId, id v) vs | none => false) = true at hu_out
        rw [huId] at hu_out
        have h1 : stu.vStates s(id u, id v) = some _ := huv_st e0 (by simp [e0])
        rw [h1] at hu_out
        exact hu_out
      · obtain ⟨hvId, _, _, hvu_st, _, _, _, _, _, _⟩ := hspec v
        set stv := (simLocal U).state G id inp (r + 1) v
        change (match stv.vStates s(stv.myId, id u) with
          | some vs => U.outputV s(stv.myId, id u) vs | none => false) = true at hv_out
        rw [hvId, Sym2.eq_swap] at hv_out
        have h1 : stv.vStates s(id u, id v) = some _ := hvu_st e0 (by simp [e0])
        rw [h1] at hv_out
        exact hv_out
    · rintro ⟨huv, hout⟩
      refine ⟨huv, Or.inl ?_⟩
      let e0 : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
      obtain ⟨huId, _, _, huv_st, _, _, _, _, _, _⟩ := hspec u
      set stu := (simLocal U).state G id inp (r + 1) u
      change (match stu.vStates s(stu.myId, id v) with
        | some vs => U.outputV s(stu.myId, id v) vs | none => false) = true
      rw [huId]
      have h1 : stu.vStates s(id u, id v) = some _ := huv_st e0 (by simp [e0])
      rw [h1]
      exact hout

end LocalSimulation

end Papers.arxiv_2402_13985
